#!/usr/bin/env python3
"""Couplet: checks how strong a Rattle function's `ensures` contract is.

For each pub function, it asks AnTT one question: can two different results both meet the
contract for the same input? It never edits the crate: it works on a copy under work/.

    couplet check <crate>...                 verdicts for each crate (a folder under rattle/)
    couplet strengthen <crate> <fn> --ensures EXPR    try one more clause against a loose case
    couplet accept <fn> --reason "..." [--keep EXPR]  mark a loose function (a COUPLET) as loose on purpose
"""

import argparse
import ast
import contextlib
import fcntl
import hashlib
import itertools
import json
import os
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent            # playground/couplet
ROOT = HERE.parent.parent                         # the rattle/ Bazel module
WORK = HERE / "work"                              # copies of crates; safe to delete when no run is going
# A check only writes under work/. The published files in evidence/ and reports/ stay put, so no run can
# quietly replace a result.
EVIDENCE = WORK / "evidence"                      # the two bodies behind each COUPLET
REPORTS = WORK / "reports"
ATTEMPTS = Path(os.environ.get("COUPLET_ATTEMPTS", HERE / "attempts"))                     # proof attempts for DRAFT functions, one TOML per function
ATTEMPT_LOG = Path(os.environ.get("COUPLET_ATTEMPT_LOG", WORK / "attempts.log"))  # every attempt and AnTT's answer, one JSON line each
ATTEMPT_LIMIT = 3                                # tries per function, then give up
LEDGER = Path(os.environ.get("COUPLET_LEDGER", HERE / "couplet.ledger.json"))   # tests point it elsewhere
LAST_RUN = WORK / "last_run.json"

# Unsigned integer types and their width in bits. A clause sees them as ℕ below 2^bits.
# usize is 64 bits on x86-64, but a crate without `#![targets("x86_64-linux")]` must also hold at 32 bits.
# So uniqueness is proved below 2^64, which covers both, and a counterexample stays below 2^32, to be real on both.
WIDTHS = {"u8": 8, "u16": 16, "u32": 32, "u64": 64, "usize": 64}
SLICE = "&[u8]"
SLICE_LIMIT = 96    # bytes: room for a 64-byte zlib match and 32 more
SUPPORTED = set(WIDTHS) | {"bool"}
CRATE_LIMIT = 600   # seconds for all of one crate's builds; then the rest is DRAFT
BATCH_LIMIT = 1500  # seconds: no new crate starts after this, so a run stays under 30 minutes


# ---------------------------------------------------------------- reading the .rt source

class Function:
    def __init__(self, name, params, ret, attrs, has_ensures, has_requires, body_open):
        self.name = name            # e.g. "bigger"
        self.params = params        # [(name, type)]
        self.ret = ret              # type of the result, e.g. "u8"
        self.total = "#[total]" in attrs
        self.has_ensures = has_ensures
        self.has_requires = has_requires
        self.levels, self.level_generic, self.logic_level = 0, False, "𝓁"
        self.body_open = body_open  # index of the body's `{` in the source text
        self.skip = None            # a reason, if couplet can't check it
        self.file = None            # its source file, relative to src/
        self.module = ""            # its module path, "" for the crate root
        self.used_types = set()     # Rust type names used in signature and struct fields
        self.used_structs = []      # supported struct names used in signature
        self.method = False         # a fn in an `impl Type` block
        self.private = False
        self.usize_bits = 32        # the fewest bits a usize can have in this crate
        self.unnamed = []           # the parameters written as `_`: no contract and no body can speak of them

    @property
    def cname(self):
        """The name Rattle gives its contract: `tables-length_symbol` for `tables::length_symbol`, and
        `bits-impl-Bits-skip` for the method `bits::Bits::skip`."""
        parts = self.name.split("::")
        if self.method:
            parts = parts[:-2] + ["impl"] + parts[-2:]
        return "-".join(parts)


def antt_comment_end(text, i):
    """Where the AnTT block comment that opens at `i` ends, or None if it never does. They nest."""
    depth = 0
    for m in re.compile(r"\{-|-\}").finditer(text, i):
        depth += 1 if m[0] == "{-" else -1
        if depth == 0:
            return m.end()
    return None


# Where Rattle's grammar takes AnTT text besides clauses: `ghost {`, `ghost n: {`, `ghost n = {`, `prove! {` and
# `for "abi" {`, whose string is blank by then.
GHOST_HEAD = re.compile(r"\bghost(?:\s+\w+\s*[:=])?\s*$|\bprove\s*!\s*$|\bfor\s*$")
TOKEN = re.compile(r"""\{-|[{}]|//[^\n]*|/\*|\*/|[bc]?r(#*)"|"|'(?:\\.|[^'\\\n])'|--[^\n]*|«[^»\n]*»?""")


def strip_comments(text, antt=True):
    """Blank out comments and strings, so a `fn` inside one isn't taken for a function. Everything else keeps its
    place, because the witness bodies go in by position.
    A contract holds AnTT, where `--` starts a comment and `//` doesn't. In Rust it's the other way round. If the two
    would end a piece of a contract in different places, Couplet stops instead of guessing. With `antt` off, all of
    it is read as Rust."""
    masked = list(text)
    i = head = depth = 0   # head: just after the last brace in Rust. depth: how many braces deep in AnTT, 0 in Rust
    typed = False          # the last AnTT text was the type in `ghost n: { .. } = { .. }`
    if re.match(r"\ufeff?#!(?!\s*\[)", text):
        raise ValueError("the first line starts with `#!`, and Rattle may not read that line")

    def odd(what):
        raise ValueError(f"a contract has {what} in it, on line {text.count(chr(10), 0, m.start()) + 1}")

    while m := TOKEN.search(text, i):
        i, kind = m.end(), m[0][:2]
        if not depth and kind in ("{", "{-"):
            before = "".join(masked[head:m.start()])
            if antt and (CLAUSE_HEAD.search(before) or GHOST_HEAD.search(before) or typed and before.strip() == "="):
                depth = 1
            typed = depth == 1 and before.rstrip().endswith(":")
            i = head = m.start() + 1
            continue
        if not depth and kind == "}":
            head, typed = i, False
            continue
        in_word = kind == "--" and text[m.start() - 1] not in ' \n(){}.;,@"»⦃⦄'   # like `a--b`
        if in_word or not depth and (kind in ("--", "*/") or kind[0] == "«"):
            i = m.start() + 1
            continue
        if kind in ("{", "}"):
            depth += bracket_delta(kind)
            head = i
            continue
        if kind in ("--", "{-"):
            if kind == "{-":
                i = antt_comment_end(text, m.start()) or odd("an unfinished comment")
            if re.search(r'["{}]|//|/\*|\*/', text[m.start() + 2:i - 2 if kind == "{-" else i]):
                odd("a comment with a quote, a brace or a Rust comment mark")
        elif depth and kind in ("//", "/*", "*/"):
            odd(f"`{kind}`")
        elif depth and (m[1] is not None or kind[0] in "'«" and re.search(r'["{}]|--|//|/\*|\*/', m[0])):
            odd("a quote")
        elif kind[0] == "«":
            continue
        elif kind == "/*":
            level = 1
            while level and i < len(text):
                if text.startswith("/*", i):
                    level += 1
                    i += 2
                elif text.startswith("*/", i):
                    level -= 1
                    i += 2
                else:
                    i += 1
            if level:
                raise ValueError("unfinished block comment")
        elif m[1] is not None:
            end = '"' + m[1]
            i = text.index(end, i) + len(end)
        elif kind == '"':
            while i < len(text) and text[i] != '"':
                i += 2 if text[i] == "\\" else 1
            if i >= len(text):
                raise ValueError("unfinished string")
            i += 1
            if depth and "\n" in text[m.start():i]:
                odd("a quote")
        masked[m.start():i] = re.sub(r"[^\n]", " ", text[m.start():i])
    return "".join(masked)


def bracket_delta(c):
    if c in "{([":
        return 1
    if c in "})]":
        return -1
    return 0


def matching_close(text, open_index, open_char, close_char):
    depth = 0
    for i in range(open_index, len(text)):
        if text[i] == open_char:
            depth += 1
        elif text[i] == close_char:
            depth -= 1
            if depth == 0:
                return i
    raise ValueError("unbalanced " + open_char)


def split_top(text, sep):
    """Split at `sep`, but not inside brackets."""
    parts, depth, start, i = [], 0, 0, 0
    while i < len(text):
        c = text[i]
        if c in "([{":
            depth += 1
        elif c in ")]}":
            depth -= 1
        elif depth == 0 and text.startswith(sep, i):
            parts.append(text[start:i])
            start = i + len(sep)
            i += len(sep)
            continue
        i += 1
    parts.append(text[start:])
    return [p.strip() for p in parts]


CLAUSE_WORDS = r"(requires|ensures|always|spec|total_if|panics_only_if|io|limited_to|allows|canceled)"
# `requires*` and `ensures io` are clauses about memory and system calls, beside the plain ones.
CLAUSE_HEAD = re.compile(r"\b" + CLAUSE_WORDS + r"\b\s*(\*)?(\s*\bio\b)?(\s+[A-Za-z_][A-Za-z0-9_-]*)?\s*$")
MORE_HEAD = re.compile(r"\s*(\{|" + CLAUSE_WORDS + r"\b)")


# The crate's plain structs: name -> [(field, type)], set by read_structs for the crate being checked.
STRUCTS = {}
STRUCT_NAMES = {}   # a submodule's struct is `bits-Bits` in AnTT
IDENT = re.compile(r"\b[A-Za-z_][A-Za-z0-9_]*\b")
STRUCT_DEF = re.compile(r"\bstruct\s+([A-Za-z_][A-Za-z0-9_]*)\s*\{")
TYPE_DEF = re.compile(r"\b(?:struct|enum|union|type|trait)\s+([A-Za-z_][A-Za-z0-9_]*)\b")
USE_STMT = re.compile(r"\buse\s+")
COUPLET_IS = re.compile(r"\bcouplet_is_[A-Za-z0-9_]*\b")


def type_names_in(text):
    return set(IDENT.findall(text))


def used_types(f, file_structs):
    names = set()
    for ty in [f.ret] + [t for _, t in f.params]:
        names |= type_names_in(ty)
        if ty in file_structs:
            for _, ft in file_structs[ty]:
                names |= type_names_in(ft)
    return names


def use_names(text):
    """Names brought into scope by the body of a `use ...;` statement."""
    names = []
    for part in split_top(text, ","):
        if not part:
            continue
        if "{" in part:
            open_i = part.index("{")
            try:
                close_i = matching_close(part, open_i, "{", "}")
            except ValueError:
                continue
            names += use_names(part[open_i + 1:close_i])
            continue
        alias = re.search(r"\bas\s+([A-Za-z_][A-Za-z0-9_]*)\s*$", part)
        if alias:
            if alias.group(1) != "_":
                names.append(alias.group(1))
            continue
        last = part.rsplit("::", 1)[-1].strip()
        if last not in ("*", "self", "super", "crate", "_") and re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", last):
            names.append(last)
    return names


def type_defs(source):
    """Every (name, depth, kind) from type definitions ('def') and use imports ('use') in a file."""
    text = strip_comments(source)
    defs, depth, i = [], 0, 0
    while i < len(text):
        delta = bracket_delta(text[i])
        if delta:
            depth += delta
            i += 1
            continue
        if i == 0 or not (text[i - 1].isalnum() or text[i - 1] in "_#."):
            m = USE_STMT.match(text, i)
            if m:
                j, local = m.end(), 0
                while j < len(text):
                    dj = bracket_delta(text[j])
                    if dj < 0 and local == 0:
                        break
                    if dj:
                        local += dj
                    elif text[j] == ";" and local == 0:
                        break
                    j += 1
                for name in use_names(text[m.end():j]):
                    defs.append((name, depth, "use"))
                i = j + 1 if j < len(text) and text[j] == ";" else j
                continue
            m = TYPE_DEF.match(text, i)
            if m:
                defs.append((m.group(1), depth, "def"))
                i = m.end()
                continue
        i += 1
    return defs


def read_structs(source):
    """Top-level `struct Name { field: type, ... }` whose fields are all unsigned integers or bool,
    with no generics, no ghost fields, plain field names and no model. Others stay unsupported:
    one missed field could make a loose contract look tight."""
    text = strip_comments(source)
    found, depth, i = {}, 0, 0
    while i < len(text):
        delta = bracket_delta(text[i])
        if delta:
            depth += delta
            i += 1
            continue
        if depth == 0 and (i == 0 or not (text[i - 1].isalnum() or text[i - 1] == "_")):
            m = STRUCT_DEF.match(text, i)
            if m:
                close = matching_close(text, m.end() - 1, "{", "}")
                body = text[m.end():close]
                fields = []
                for part in split_top(body, ","):
                    part = part.strip()
                    if not part:
                        continue
                    part = re.sub(r"^pub(?:\([^)]*\))?\s+", "", part)
                    if ":" not in part or part.startswith("ghost"):
                        fields = None
                        break
                    name, ty = (x.strip() for x in part.split(":", 1))
                    if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", name) or name == "_":
                        fields = None
                        break
                    fields.append((name, ty))
                has_model = re.search(r"\bimpl\s+Model\s+for\s+" + m.group(1) + r"\b", text)
                if m.group(1) not in SUPPORTED and fields and not has_model and all(t in SUPPORTED for _, t in fields):
                    found[m.group(1)] = fields
                i = close + 1
                continue
        i += 1
    return found


FN = r"((?:(?:const|unsafe|async|extern|asm)\s+)*)fn\s+([A-Za-z_][A-Za-z0-9_]*)"
ANY_FN = re.compile(r"\b(?:(pub(?:\([^)]*\))?)\s+)?" + FN)


def read_functions(source, private=False):
    """Read top-level functions and inherent methods, public by default."""
    STRUCTS.clear()
    STRUCTS.update(read_structs(source))
    file_structs = dict(STRUCTS)
    text = strip_comments(source)
    all_fns = scan_functions(text)
    defs = type_defs(source)
    counts = {}
    for name, _, _ in defs:
        counts[name] = counts.get(name, 0) + 1
    # Names can lie. If a file renames `u8`, or defines `P` twice, Couplet can't tell which type a contract
    # means. Those functions stay DRAFT.
    renamed = {name for name, d, _ in defs if d == 0 and name in SUPPORTED}
    repeated = {name for name, count in counts.items() if count > 1 and name not in SUPPORTED}
    fn_counts = {}
    for f in all_fns:
        fn_counts[f.name] = fn_counts.get(f.name, 0) + 1
    has_couplet_is = bool(COUPLET_IS.search(text))
    for f in all_fns:
        f.used_types = used_types(f, file_structs)
        f.used_structs = sorted(f.used_types & set(file_structs))
        if fn_counts[f.name] > 1:
            f.skip = f"the name {f.name} is defined more than once in this file"
        elif not f.skip and has_couplet_is:
            f.skip = "the file already uses a name starting with couplet_is_"
        elif not f.skip and (hit := sorted(renamed & f.used_types)):
            f.skip = f"{hit[0]} is renamed in this file"
        elif not f.skip and (hit := sorted(repeated & f.used_types)):
            f.skip = f"the name {hit[0]} is defined more than once in this file"
    # Without --private, helpers like zlib's `same_run` get skipped. That one was loose, and Couplet walked right past it.
    return [f for f in all_fns if private or not f.private]


def scan_functions(text):
    """Every top-level function and inherent method in a file whose comments and strings are hidden."""
    all_fns, depth, i = [], 0, 0
    while i < len(text):
        c = text[i]
        delta = bracket_delta(c)
        if delta:
            depth += delta
        elif depth == 0:
            m = ANY_FN.match(text, i)
            if m and (i == 0 or not (text[i - 1].isalnum() or text[i - 1] == "_")):
                fn, i = read_one(text, m)
                all_fns.append(fn)
                continue
            # `impl Bits { ... }` (not `impl Trait for Bits`): its pub methods are `Bits::skip`.
            m = IMPL.match(text, i)
            if m and (i == 0 or not (text[i - 1].isalnum() or text[i - 1] == "_")):
                close = matching_close(text, m.end() - 1, "{", "}")
                all_fns += read_methods(text, m.end(), close, m.group(1), ANY_FN)
                i = close + 1
                continue
        i += 1
    return all_fns


IMPL = re.compile(r"\bimpl\s+([A-Za-z_][A-Za-z0-9_]*)\s*\{")


def read_methods(text, start, end, owner, pattern):
    """Read methods directly inside an impl block with `self` as a parameter."""
    found, depth, i = [], 0, start
    while i < end:
        delta = bracket_delta(text[i])
        if delta:
            depth += delta
            i += 1
            continue
        m = pattern.match(text, i) if depth == 0 else None
        if m and not (text[i - 1].isalnum() or text[i - 1] == "_"):
            fn, i = read_one(text, m, owner)
            fn.name = f"{owner}::{fn.name}"
            fn.method = True
            found.append(fn)
            continue
        i += 1
    return found


# On a parameter, these attributes change nothing. Any other one, like cfg, could.
PLAIN_ATTRIBUTES = re.compile(r"(?:#\[\s*(?:allow|expect|warn|deny|doc)\b[^\]]*\]\s*)+")


def read_one(text, m, owner=None):
    visibility, modifiers, name = m.groups()
    # The attributes are the `#[...]` lines just above. A line that holds more, like `#[inline] fn g() {}`, belongs to
    # another item, and so do the lines above it.
    above = text[:m.start()].rstrip().split("\n")
    attrs = []
    while above and re.fullmatch(r"\s*(#\[[^\]]*\]\s*)+", above[-1]):
        attrs.append(above.pop().strip())
    i = m.end()
    generic = text[i] == "<"
    levels_only = False
    if generic:
        close = matching_close(text, i, "<", ">")
        # `<level l, level m>` are logic levels, not types: the contract just takes them as levels.
        generics = split_top(text[i + 1:close], ",")
        levels_only = all(g.startswith("level ") for g in generics)
        i = close + 1
    open_paren = text.index("(", i)
    close_paren = matching_close(text, open_paren, "(", ")")
    params, unnamed, words = [], [], set(re.findall(r"\w+", text[open_paren:close_paren])) - {"_"}
    for p in split_top(text[open_paren + 1:close_paren], ","):
        p = PLAIN_ATTRIBUTES.sub("", p, count=1) if p.startswith("#") else p
        if not p:
            continue
        if ":" not in p:
            # `self` and `mut self` pass the struct itself; `&self` is a reference, which isn't supported.
            by_value = owner and p.strip().removeprefix("mut ").strip() == "self"
            params.append(("self", owner) if by_value else (p, "self"))
        else:
            pname, ptype = p.split(":", 1)
            if re.fullmatch(r"\s*&\s*\[\s*u8\s*\]\s*", ptype):
                ptype = SLICE
            pname = pname.strip().removeprefix("mut ").strip()
            if pname == "_":   # no name at all: the first one is `_` here, and the next ones are `_2`, `_3` and so on
                pname = next(n for n in itertools.chain(["_"], (f"_{k}" for k in itertools.count(2))) if n not in words)
                words.add(pname)
                unnamed.append(pname)
            params.append((pname, ptype.strip()))
    # After the parameters: `-> T`, then clauses with braces, then the body's `{`.
    i = close_paren + 1
    clauses, ret, body_open = [], None, None
    head_start = i
    signature_end = None
    while i < len(text):
        if text[i] == "{":
            before = text[head_start:i]
            word = CLAUSE_HEAD.search(before)
            close = matching_close(text, i, "{", "}")
            if word:
                if signature_end is None:
                    signature_end = head_start + word.start()
                clauses.append(word.group(1) + ("*" if word.group(2) or word.group(3) else ""))
                head_start = close + 1
                i = close + 1
                continue
            body_open = i
            break
        i += 1
    signature = text[close_paren + 1:signature_end or body_open]
    result = signature.strip().removeprefix("->").strip()
    result = re.split(r"\b(?:where|logic)\b", result, maxsplit=1)[0]
    ret = " ".join(result.split()) or "()"
    if ret.replace(" ", "") == SLICE:
        ret = SLICE
    if ret == "Self" and owner:
        ret = owner
    fn = Function(name, params, ret, attrs, "ensures" in clauses, "requires" in clauses, body_open)
    fn.unnamed = unnamed
    fn.private = visibility != "pub"
    fn.clauses_text = text[signature_end:body_open] if signature_end is not None and body_open is not None else ""
    fn.levels = len(generics) if generic and levels_only else 0
    fn.logic_level, fn.level_generic = "𝓁", generic and levels_only
    logic = re.search(r"\blogic\s+([A-Za-z_][A-Za-z0-9_]*)", signature)
    if fn.levels and logic:
        fn.levels -= 1   # `logic l` makes that level the logic's own, which the contract already has
        least = re.search(r"\b" + logic.group(1) + r"\s*>=\s*(\d+)\b", signature)
        if least:
            fn.logic_level = f"{least.group(1)} ⊔ 𝓁"   # `where l >= 1`: the logic's level is at least 1
    if modifiers:
        fn.skip = "unsupported " + " ".join(modifiers.split()) + " fn"
    elif generic and not levels_only:
        fn.skip = "generic over a type (its contract takes the type and its trait members)"
    elif not fn.has_ensures:
        fn.skip = "no ensures"
    elif "spec" in clauses:
        fn.skip = "it has a spec clause, which can take the place of the others"
    elif any(c in ("requires*", "ensures*", "always*", "io") for c in clauses):
        fn.skip = "its contract also covers memory or IO"
    elif ret != SLICE and ret not in SUPPORTED and ret not in STRUCTS:
        fn.skip = f"result type {ret} is unsupported"
    else:
        for pname, ptype in params:
            if ptype == "self":
                fn.skip = f"unsupported receiver {pname}"
                break
            if not pname.isidentifier():
                fn.skip = "one of its parameters isn't a plain name"
                break
            if ptype != SLICE and ptype not in SUPPORTED and ptype not in STRUCTS:
                fn.skip = f"parameter {pname}: {ptype} is unsupported"
                break
    end = matching_close(text, body_open, "{", "}") + 1 if body_open is not None else len(text)
    if MORE_HEAD.match(text, end):   # that wasn't the body, but a clause Couplet doesn't know
        fn.skip = fn.skip or "Couplet can't read one of its clauses"
    return fn, end


# ---------------------------------------------------------------- the crate and its copy

class CoupletError(Exception):
    """A problem the caller can fix."""


def module_path(crate_dir):
    return crate_dir.resolve().relative_to(ROOT)


# Settings that pick the files by hand or leave proofs out. With one of these, a build that passes may prove less
# than it seems to.
BY_HAND = ("root", "srcs", "specs", "proofs", "unproved", "axioms")
RULES = {"rattle_library": "//bazel:rules.bzl", "rattle_binary": "//bazel:rules.bzl",
         "program_test": "//tests:defs.bzl"}   # and the file each one must come from


def origins(tree, name):
    """The files a build file loads this name from. "here" stands for a name the file sets or renames itself."""
    nodes = list(ast.walk(tree))
    found = ["here" for n in nodes if isinstance(n, ast.Name) and n.id == name and isinstance(n.ctx, ast.Store)]
    for n in nodes:
        if isinstance(n, ast.Call) and getattr(n.func, "id", "") == "load" and n.args:
            if name in [getattr(a, "value", "") for a in n.args[1:]]:
                found.append(str(getattr(n.args[0], "value", "")).removeprefix("@rattle"))
            found += ["here" for k in n.keywords if k.arg == name]
    return found


def crate_rule(crate_dir):
    """The rule and name of the crate's one target. A build file is close enough to Python for ast to read it,
    so comments don't count. Anything but one plain target stops here: Couplet might read the wrong files."""
    path = crate_dir / "BUILD.bazel"
    try:
        tree = ast.parse(path.read_text())
    except (SyntaxError, ValueError, RecursionError):
        raise CoupletError(f"couplet: Couplet can't read {path}.")
    nodes = list(ast.walk(tree))
    uses = [n for n in nodes if isinstance(n, ast.Name) and n.id in RULES]
    if not uses:
        raise CoupletError(f"couplet: {path} has no rattle_library or rattle_binary, so it isn't a Rattle crate.")
    if len(uses) > 1:
        raise CoupletError(f"couplet: {path} has more than one Rattle target, so Couplet can't tell which to check.")
    rule = uses[0].id
    calls = [n.value for n in tree.body if isinstance(n, ast.Expr) and isinstance(n.value, ast.Call)]
    call = next((n for n in calls if n.func is uses[0]), None)
    name = next((k.value for k in call.keywords if k.arg == "name"), None) if call else None
    if not isinstance(name, ast.Constant) or not isinstance(name.value, str):
        raise CoupletError(f"couplet: in {path}, {rule} isn't a plain top-level target with a name.")
    for k in call.keywords:
        if k.arg is None or k.arg in BY_HAND:
            raise CoupletError(f"couplet: {path} sets {k.arg or 'arguments'} by hand, so Couplet can't tell what counts.")
    loads = [n for n in calls if isinstance(n.func, ast.Name) and n.func.id == "load"]
    if origins(tree, rule) != [RULES[rule]]:
        raise CoupletError(f"couplet: {path} doesn't load {rule} from {RULES[rule]}.")
    inside = f"//{crate_dir.resolve().relative_to(ROOT)}" if crate_dir.resolve().is_relative_to(ROOT) else "//"
    for n in loads:
        origin = str(getattr(n.args[0], "value", "") if n.args else "").removeprefix("@rattle").removeprefix("@@")
        if not origin.startswith(("//", "@")) or (origin + "/").startswith((inside + "/", inside + ":")):
            raise CoupletError(f"couplet: {path} loads a file of its own, so Couplet's copy might not build the same crate.")
    # Couplet builds a copy in another folder, with a few files more. A build file that computes something, say with
    # `glob`, can tell, and could turn its proofs off there. One made of plain values can't.
    loaded = {getattr(a, "value", "") for n in loads for a in n.args[1:]} | {k.arg for n in loads for k in n.keywords}
    for n in tree.body:
        value = n.value if isinstance(n, ast.Expr) else n
        parts = value.args + [k.value for k in value.keywords] if isinstance(value, ast.Call) else [value]
        for part in parts:
            if not is_literal(part) and not (isinstance(part, ast.Name) and part.id in loaded):
                raise CoupletError(f"couplet: in {path}, `{ast.unparse(part)[:60]}` isn't a plain value, so Couplet's copy "
                                   "might not build the same crate.")
    return rule, name.value


def is_literal(node):
    try:
        ast.literal_eval(node)
        return True
    except ValueError:
        return False


def crate_target(crate_dir):
    return crate_rule(crate_dir)[1]


def is_third_party(path, real):
    """Rattle keeps others' code in third_party/NAME/ folders, and links to it from the same path without those two."""
    if not (path.is_relative_to(ROOT) and real.is_relative_to(ROOT)):
        return False
    parts = real.relative_to(ROOT).parts
    return any(part == "third_party" and parts[:i] + parts[i + 2:] == path.relative_to(ROOT).parts
               for i, part in enumerate(parts))


def bad_link(crate_dir):
    """One line about a link that would take Couplet out of the crate or round in circles, or None."""
    crate = crate_dir.resolve()
    for folder, folders, names in os.walk(crate):
        for path in (Path(folder) / n for n in folders + names):
            if not path.is_symlink():
                continue
            real = Path(os.path.realpath(path))
            if not real.exists():
                return f"{path} is a broken link"
            if not real.is_relative_to(crate) and not is_third_party(path, real):
                return f"{path} points outside the crate"
            if path.is_relative_to(real):
                return f"{path} points to a folder it is in"
    return None


def find_crate(arg):
    """The crate folder that `arg` names, tried from the current folder, then Couplet's, then rattle/.
    A mistake stops the run with one line that says what to type instead."""
    given = Path(arg)
    tries = [given] if given.is_absolute() else [Path.cwd() / given, HERE / given, ROOT / given]
    crate = next((t.resolve() for t in tries if t.is_dir()), None)
    if crate is None:
        raise CoupletError(f"couplet: there is no folder {arg}. Give a crate folder, like examples/bigger_weak.")
    if not crate.is_relative_to(ROOT):
        raise CoupletError(f"couplet: {arg} is outside the Rattle checkout ({ROOT}). Move the crate inside it, "
                         "for example under playground/.")
    if not (crate / "BUILD.bazel").exists():
        raise CoupletError(f"couplet: {arg} has no BUILD.bazel, so it isn't a crate. Give the folder that holds BUILD.bazel.")
    if problem := bad_link(crate):
        raise CoupletError(f"couplet: {problem}, so Couplet won't read this crate.")
    if root_file(crate) is None:
        raise CoupletError(f"couplet: {arg} has no src/lib.rt or src/main.rt, so there is nothing to check.")
    return crate


def root_file(crate_dir):
    rule, _ = crate_rule(crate_dir)
    stem = "lib" if rule == "rattle_library" else "main"
    rs = crate_dir / "src" / f"{stem}.rs"
    rt = crate_dir / "src" / f"{stem}.rt"
    if rs.exists() and rt.exists():
        raise CoupletError(f"couplet: {crate_dir} has both src/{stem}.rs and src/{stem}.rt; Couplet can't pick the root.")
    if rs.exists():
        raise CoupletError(f"couplet: {crate_dir}/src/{stem}.rs is a .rs file; Couplet only reads .rt crates.")
    return rt if rt.exists() else None


# Couplet proves things about a copy, and a crate can ask where it is: `file!()` gives the path, `include_str!` gives
# the text, and the copy's are longer. Then a proof about the copy says nothing about the crate.
ASKS_WHERE = re.compile(r"\b(?:file|include_str)\b")
COMMENT_LINE = re.compile(r'(?m)^[ \t]*//(?:(?!\*/)[^"}\n])*$')   # with a `"`, `}` or `*/`, code could follow on the line
PATH_ATTRIBUTE = re.compile(r"#\s*!?\s*\[(?:[^\]]*\bpath|\s*\$\w+)\s*=")


def source_files(folder):
    """Every `.rt` and `.rs` file in its src/, by the path that leads to it, with its text. Links are followed."""
    found = sorted(Path(f) / n for f, _, names in os.walk(folder / "src", followlinks=True) for n in names)
    return {path: path.read_text(errors="replace") for path in found if path.suffix in (".rt", ".rs") and path.is_file()}


def loads_by_path(text):
    """Whether this source may use `#[path]`. Rattle then loads a module from any file in src/, whatever its name, even
    one that is a module already. A macro can write the attribute too."""
    try:
        text = strip_comments(text, antt=False)
    except (ValueError, IndexError):
        pass
    return bool(PATH_ATTRIBUTE.search(text))


def other_file(folder):
    """A file in its src/ that isn't `.rt` or `.rs`, or None. Only `#[path]` can make Rattle read one as source."""
    return next((path for f, _, names in os.walk(folder / "src", followlinks=True) for path in (Path(f) / n for n in names)
                 if path.suffix not in (".rt", ".rs")), None)


def says_path(folder):
    """Whether its source has the word `path` anywhere. Without it, no macro can put a `#[path]` together."""
    return any(re.search(r"\bpath\b", text) for text in source_files(folder).values())


def unfollowed(folder):
    """Why Couplet can't tell which files Rattle reads for this crate, or None."""
    for path, text in source_files(folder).items():
        if loads_by_path(text):
            return f"{path.relative_to(folder)} uses #[path], and Couplet can't follow what that loads"
    if (other := other_file(folder)) and says_path(folder):
        return (f"the source has the word `path`, so it may load {other.relative_to(folder)} with #[path], and Couplet "
                "can't follow that")
    return None


def build_target(folder, name):
    """The rule and the arguments of this target, from its build file, or None if Couplet can't tell."""
    try:
        tree = ast.parse((folder / "BUILD.bazel").read_text())
    except (OSError, SyntaxError, ValueError, RecursionError):
        return None
    for call in [n.value for n in tree.body if isinstance(n, ast.Expr) and isinstance(n.value, ast.Call)]:
        args = {k.arg: k.value for k in call.keywords}
        if isinstance(call.func, ast.Name) and getattr(args.get("name"), "value", None) == name:
            rule = call.func.id
            known = origins(tree, rule) == ([] if rule == "alias" else [RULES.get(rule)])
            return (rule, args) if known and not {None, "root", "srcs"} & set(args) else None
    return None


def labels_in(node):
    """The labels in a list, a `select`, or a sum of them. None if there's anything else in it."""
    if isinstance(node, ast.Constant) and isinstance(node.value, str):
        return [node.value]
    if isinstance(node, ast.List):
        parts = node.elts
    elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Add):
        parts = [node.left, node.right]
    elif isinstance(node, ast.Call) and getattr(node.func, "id", "") == "select" and node.args \
            and isinstance(node.args[0], ast.Dict):
        parts = node.args[0].values
    else:
        return None
    found = [labels_in(part) for part in parts]
    return None if None in found else sum(found, [])


def asks_where(crate_dir):
    """Why Couplet's copy might not mean the same as the crate, or None. A macro from another crate can ask too, so
    this reads the crates below as well. Rattle's own library has no such macro."""
    queue, seen = [(crate_dir, crate_target(crate_dir), "the crate", None)], set()
    while queue:
        folder, name, shown, other = queue.pop()   # other: a file that a macro from here could load, see `other_file`
        if (folder, name, other) in seen:
            continue
        seen.add((folder, name, other))
        found = build_target(folder, name)
        labels = labels_in(found[1].get("actual" if found[0] == "alias" else "deps", ast.List([]))) if found else None
        if labels is None:
            return f"Couplet can't tell what {shown} is made of, so its copy might not mean the same"
        if found[0] != "alias":
            for path, text in source_files(folder).items():
                if ASKS_WHERE.search(COMMENT_LINE.sub("", text)):
                    return (f"{shown} may use `file!` or `include_str!` (in {path.relative_to(folder)}), and Couplet's copy "
                            "would get another answer")
            if why := unfollowed(folder):
                return f"in {shown}, {why}"
            if other and says_path(folder):
                return f"a macro from {shown} may load {other.name} with #[path], and Couplet can't follow that"
            other = other or other_file(folder)
        for label in labels:
            package, _, target = label.removeprefix("@rattle").partition(":")
            if package.startswith("//library/"):
                continue
            if package and not package.startswith("//"):
                return f"Couplet can't follow {label}, so its copy might not mean the same"
            below = ROOT / package[2:] if package else folder
            queue.append((below, target or below.name, label, other))
    return None


CFG = re.compile(r"#\s*!?\s*\[\s*cfg(?:_attr)?\b")
CFG_MOD = re.compile(r"#\s*\[\s*cfg\s*\([^()]*\)\s*\]\s*(?:#\s*\[[^\[\]]*\]\s*)*(?:pub\s+)?mod\s+\w+\s*[;{]")


def differs_in_tests(source):
    """Whether anything but a whole module depends on `cfg`. Rattle builds a crate twice, with and without its
    tests. Couplet reads the text once, so such code could show it a function that the real build doesn't have."""
    text = strip_comments(source)
    return len(CFG.findall(text)) > len(CFG_MOD.findall(text))


def declared_mods(source):
    """Module names declared with `mod x;` at the top level of a source file."""
    text = strip_comments(source)
    text = CFG_MOD.sub(lambda m: re.sub(r"[^\n{]", " ", m[0]), text)   # a test module isn't in the real build
    pattern = re.compile(r"\bmod\s+([A-Za-z_][A-Za-z0-9_]*)\s*;")
    mods, depth, i = [], 0, 0
    while i < len(text):
        delta = bracket_delta(text[i])
        if delta:
            depth += delta
        elif depth == 0:
            m = pattern.match(text, i)
            if m and (i == 0 or not (text[i - 1].isalnum() or text[i - 1] == "_")):
                if m.group(1) not in mods:
                    mods.append(m.group(1))
                i = m.end()
                continue
        i += 1
    return mods


def module_files(crate_dir, root):
    """The crate's source files with their module path, walked from the root:
    `mod x;` counts only at the top level of a file that is itself part of the crate. A file that is a link to
    another one is still a module of its own."""
    src = crate_dir / "src"
    found, queue = [(root, "")], [(root, ())]
    while queue:
        current, parts = queue.pop(0)
        folder = src if current == root else current.with_suffix("")
        for name in declared_mods(current.read_text()):
            if name in ("lib", "main", "mod"):
                continue
            child = folder / f"{name}.rt"
            if child.exists():
                child_parts = parts + (name,)
                found.append((child, "::".join(child_parts)))
                queue.append((child, child_parts))
    return sorted(found, key=lambda item: (item[1] != "", item[1]))


GAP = r"(?:\s|/\*.*?\*/|//[^\n]*\n)+"
PUBLIC_FN = re.compile(rf"\bpub{GAP}(?:[a-z]+{GAP})*?fn\b", re.S)
TRAIT = re.compile(r"\b(?:(impl)|pub\s+(?:[a-z]+\s+)*trait)\b")
MOD_BLOCK = re.compile(r"\bmod\s+\w+\s*\{")
MACRO_CALL = re.compile(r"(?:^|[;{}\])])\s*(?:::\s*)?(?:\w+\s*::\s*)*(?!macro_rules\b)(?:r#)?\w+\s*!\s*[({\[]")
DERIVE = re.compile(r"#\s*\[\s*derive(?:_where)?\s*\(")
MACRO_NAME = re.compile(r"\bmacro_rules\s*!\s*(?:r#)?(\w+)")
FOREIGN_USE = re.compile(r"\buse\s+(?!(?:::\s*)?(?:core|std|rust)\b)([^;]*)")
OWN_DERIVE = re.compile(r"(?:(?:::)?(?:core|std|rust)::(?:\w+::)*)?(Clone|Copy|Drop|Debug|Default|(?:Loose)?(?:Hash|(?:Partial)?(?:Eq|Ord)))")


def outside_bodies(text):
    """The text with the bodies of functions blanked, also inside `mod` blocks."""
    spans = [(f.body_open + 1, matching_close(text, f.body_open, "{", "}"))
             for f in scan_functions(text) if f.body_open is not None]
    for start, end in spans:
        text = text[:start] + re.sub(r"[^\n]", " ", text[start:end]) + text[end:]
    i = 0
    while m := MOD_BLOCK.search(text, i):
        end = matching_close(text, m.end() - 1, "{", "}")
        text = text[:m.end()] + outside_bodies(text[m.end():end]) + text[end:]
        i = end
    return text


def block_open(text, i):
    """The `{` that opens the block of the trait or impl whose header is at `i`, or None if it has none.
    One inside other brackets is a constant, and so is a `;` there: `[u8; 1]`."""
    depth = 0
    while i < len(text):
        c = text[i]
        if c == "{":
            if depth <= 0:
                return i
            i = matching_close(text, i, "{", "}")
        elif c == ";" and depth <= 0:
            return None
        elif c in "([<":
            depth += 1
        elif c in ")]" or c == ">" and text[i - 1] not in "-=" and text[i + 1:i + 2] != "=":
            depth -= 1
        i += 1
    return None


def macro_writes(text, macros=()):
    """How many macro calls outside bodies and derives in this text may write a function: all but Rattle's own derives.
    `macros` are the names of the crate's macros, which may be called Clone too."""
    count = len(MACRO_CALL.findall(outside_bodies(text)))
    named = {word for used in FOREIGN_USE.findall(text) for word in re.findall(r"\w+", used)}.union(macros)
    for m in DERIVE.finditer(text):
        inside = text[m.end():matching_close(text, m.end() - 1, "(", ")")]
        for name in split_top(inside.split(";")[0], ","):
            known = OWN_DERIVE.fullmatch(name)
            count += bool(name) and (not known or known[1] in named)
    return count


def public_functions(source, macros=()):
    """How many functions in this file are public, at any depth. Those of a trait or its impl need no `pub`.
    A macro call outside a body may write a function, so it counts as one, and so does a derive that isn't Rattle's."""
    # Text that looks like a comment or a string may be code to Rattle, so only whole `//` lines don't count here.
    loud = len(PUBLIC_FN.findall(re.sub(r"(?m)^\s*//.*$", "", source)))
    text, written = source, 0
    for antt in (False, True):   # in Rust, the `--` of `5 --1` starts no comment
        try:
            text = strip_comments(source, antt)
            written = max(written, macro_writes(text, macros))
        except (ValueError, IndexError):
            pass
    count = 0
    for m in TRAIT.finditer(text):
        try:
            start = block_open(text, m.end())
        except ValueError:
            start = None
        if start is None:
            count += not m[1]   # a trait whose block Couplet can't find
            continue
        if m[1] and not re.search(r"\bfor\b", text[m.end():start]):
            continue
        depth = 1
        for word in re.finditer(r"[{}]|\bfn\b", text[start + 1:]):
            if word[0] == "fn":
                count += depth == 1
                continue
            depth += bracket_delta(word[0])
            if not depth:
                break
    return max(loud, len(PUBLIC_FN.findall(text))) + count + written


def unread_public(crate_dir, functions):
    """How many public functions in src/ the report doesn't list, counted file by file. Left out in silence, they
    would look like a pass."""
    listed, sources = {}, source_files(crate_dir)   # bad_link has refused links that go round
    for f in functions:
        if not f.private:
            path = crate_dir / "src" / f.file
            listed[path] = listed.get(path, 0) + 1
    macros = {name for source in sources.values() for name in MACRO_NAME.findall(source)}
    return sum(max(0, public_functions(source, macros) - listed.get(path, 0)) for path, source in sources.items())


def only_64_bits(source):
    """Whether the crate's root file says that it's only for x86_64-linux. Then every usize has 64 bits. Without that line,
    Rattle wants its contracts to hold for 32 bits too. The line has to stand before any code."""
    text = strip_comments(source)
    head = re.match(r"(?:\s*#!\[[^\]]*\])*", text).end()
    return any(source[m.start():m.end()] == '#![targets("x86_64-linux")]' for m in re.finditer(r"#!\[[^\]]*\]", text[:head]))


def read_crate(crate_dir, root, private=False):
    """Read the functions in the crate's module files."""
    functions, structs, names, def_counts, test_only = [], {}, {}, {}, False
    usize_bits = 64 if only_64_bits(root.read_text()) else 32
    for rt, module in module_files(crate_dir, root):
        source = rt.read_text()
        test_only |= differs_in_tests(source)
        file_defs = {n for n, _, kind in type_defs(source) if kind == "def"}
        for name in file_defs:
            def_counts[name] = def_counts.get(name, 0) + 1
        for f in read_functions(source, private):   # this sets STRUCTS to this file's structs
            f.file = rt.relative_to(crate_dir / "src")
            f.module = module
            f.usize_bits = usize_bits
            if module:
                f.name = f"{module}::{f.name}"
            functions.append(f)
        for name, fields in STRUCTS.items():
            if name in structs:
                structs[name] = None
                continue
            structs[name] = fields
            if module:
                names[name] = module.replace("::", "-") + "-" + name
    # Two files can each define a `P`, and Couplet looks structs up by name. So a function that uses one stays DRAFT.
    clashes = {n for n, count in def_counts.items() if count > 1 and n not in SUPPORTED}
    clashes |= {n for n, fields in structs.items() if fields is None}
    for f in functions:
        if test_only:
            f.skip = f.skip or "the crate uses cfg on more than a module, so its real build may have other functions"
        if not f.skip and clashes & f.used_types:
            f.skip = "uses a struct whose name two of the crate's files define"
    STRUCTS.clear()
    STRUCTS.update({n: fields for n, fields in structs.items() if fields is not None and n not in clashes})
    STRUCT_NAMES.clear()
    STRUCT_NAMES.update({n: v for n, v in names.items() if n in STRUCTS})
    return functions


def work_name(crate_dir):
    """The crate's folder under work/. Two crates can get the same one, like a/b_c and a_b/c."""
    return re.sub(r"[^A-Za-z0-9_]", "_", str(module_path(crate_dir)))


@contextlib.contextmanager
def only_run_in(name):
    """Hold a folder under work/ for one run. Two runs in it could build each other's files, and one would trust the
    other's answer. The system frees the lock when Couplet ends, even after a crash. The lock file stays, because
    deleting it could let two runs each hold a lock."""
    WORK.mkdir(parents=True, exist_ok=True)
    with open(WORK / f"{name}.lock", "a") as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            raise CoupletError(f"couplet: another run is using {WORK / name}. Wait for it to end, then try again.") from None
        yield


def make_copy(crate_dir, tag=""):
    """Work on a copy under work/. The real crate is never touched."""
    copy = WORK / (work_name(crate_dir) + tag)
    if copy.exists():
        shutil.rmtree(copy)
    shutil.copytree(crate_dir, copy)
    lib = copy / "proofs" / "Lib.antt"
    lib.parent.mkdir(exist_ok=True)
    if lib.exists():
        lib.write_bytes(b"pub mod Couplet\n" + lib.read_bytes())
    else:
        lib.write_text("pub mod Couplet\nfrom RattleGenerated.Prelude use ThisTarget\n"
                       "mod proofs ⦃this_target : ThisTarget⦄ where\n")
    return copy


def bazel_build(copy, target, timeout=CRATE_LIMIT):
    label = f"//{module_path(copy)}:{target}"
    start = time.time()
    try:
        # A copy lives in playground/, so targets that are visible only to the crate's own folder would
        # refuse it. Turning the visibility check off changes no file and no code that gets built.
        run = subprocess.run(["bazel", "build", "--check_visibility=false", label], cwd=ROOT, capture_output=True,
                             text=True, timeout=max(timeout, 1))
        output, ok = run.stdout + run.stderr, run.returncode == 0
    except subprocess.TimeoutExpired as e:
        output, ok = f"TIMEOUT after {timeout:.0f} s\n", False
    return ok, output, time.time() - start


JUDGED = re.compile(r"`(?:omega|grind)`|expected type|the two types|does not follow")   # AnTT read the lemma and refused it


def errors_by_line(output, file_name):
    """Each AnTT error as (file, line, text)."""
    found = []
    for block in re.split(r"\n(?=error)", output):
        if not block.startswith("error"):
            continue
        where = re.search(r"-->\s*(\S+?):(\d+):\d+", block)
        if where:
            found.append((where.group(1), int(where.group(2)), block))
    return found


# ---------------------------------------------------------------- AnTT text

HEADER = """from RattleGenerated.Prelude use ThisTarget
mod Couplet ⦃this_target : ThisTarget⦄ where

from RattleGenerated.Prelude use Bool, false, inl, inr, true, ℕ, ◌≡◌, ◌≢◌, ◌≤◌, ◌<◌, ◌⊎◌, refl
from RattleDescriptions.Calls use ThisCall
from RattleOwnership.Formula.Forms use Trivial
{contracts}{types}"""

# What `some_lemma` needs to say how many bits a usize has.
USIZE_IMPORTS = ["from RattleGenerated.Prelude use usize_bits, ◌^◌", "from RattleStatements.ThisTarget use usize_bits_cases"]


class Lemmas:
    """Builds Couplet.antt and remembers which lines belong to which lemma. AnTT gives its errors by line, so
    that is how Couplet knows which lemma failed."""

    def __init__(self, crate, functions, imports=(), type_imports=()):
        contracts = ""
        for private, module in [(False, "contracts"), (True, "crate.contracts")]:
            names = [f"{f.cname}-ensures, {f.cname}-requires" for f in functions if f.private == private]
            if private and type_imports:
                names += list(type_imports)
            if names:
                contracts += f"from Rattle.{crate}.{module} use {', '.join(names)}\n"
        used = sorted({Ty(t).antt for f in functions for t in [f.ret] + [t for _, t in f.params] if t in STRUCTS})
        types = f"from Rattle.{crate}.types use {', '.join(used)}\n" if used else ""
        if any(has_slice(f) for f in functions):
            types += "from RattleOwnership.References use RefValue\nfrom RattleGenerated.Prelude use List, [], ◌∷◌\n"
            types += "from native.List use replicate\n"
        self.text = HEADER.format(contracts=contracts, types=types) + "".join(i + "\n" for i in imports)
        self.imports = tuple(imports)
        self.type_imports = tuple(type_imports)
        self.ranges = []  # (first line, last line, key)
        self.texts = {}   # key: the lemma's text
        self.crate, self.functions = crate, functions

    def add(self, key, text):
        first = self.text.count("\n") + 2
        self.text += "\n" + text.rstrip() + "\n"
        self.ranges.append((first, self.text.count("\n"), key))
        self.texts[key] = text

    def without(self, failed):
        """A new file with only the lemmas without a reported failure."""
        rest = Lemmas(self.crate, self.functions, self.imports, self.type_imports)
        for _, _, key in self.ranges:
            if key not in failed:
                rest.add(key, self.texts[key])
        return rest

    def key_at(self, line):
        for first, last, key in self.ranges:
            if first <= line <= last:
                return key
        return None


def has_slice(f):
    return f.ret == SLICE or any(t == SLICE for _, t in f.params)


def list_literal(value):
    return " ∷ ".join([str(byte) for byte in value] + ["[]"])


class Ty:
    """How a Rust type looks to AnTT: u8..u64 and usize are ℕ below 2^bits, bool is Bool, and a plain
    struct is its record in the crate's `types`, made of those."""

    def __init__(self, rust):
        self.rust = rust
        self.fields = STRUCTS.get(rust)
        self.bound = 2 ** WIDTHS[rust] if rust in WIDTHS else None
        self.antt = STRUCT_NAMES.get(rust, rust) if self.fields else ("Bool" if rust == "bool" else "ℕ")

        if rust == SLICE:
            # A byte is just a small number. Prove it for every list of numbers, and every real slice comes along.
            self.antt = "RefValue (List ℕ)"

    def ranges(self, name, usize=2 ** 64):
        """The facts that bound a value of this type, one per number in it."""
        if self.fields:
            return [r for f, t in self.fields for r in Ty(t).ranges(f"{name}.{f}", usize)]
        return [f"{name} < {usize if self.rust == 'usize' else self.bound}"] if self.bound else []

    def real_ranges(self, value, usize_bits=32):
        """For a literal: a usize value must fit 32 bits too, unless the crate is only for 64."""
        if self.fields:
            return [r for f, t in self.fields for r in Ty(t).real_ranges(value[f], usize_bits)]
        if self.rust == SLICE:
            return [f"{byte} < 256" for byte in sorted(set(value))] + [f"{2 * len(value)} < {2 ** 32}"]
        if self.rust == "usize":
            return [f"{value} < {2 ** usize_bits}"]
        return [f"{value} < {self.bound}"] if self.bound else []

    def samples(self, limit=9):
        if self.rust == SLICE:
            return [[], [0], [1], [255], [0, 1], [1, 0], [0, 0, 0], [0] * 8, [0] * 16, [0] * 32]
        if self.fields:
            combos = itertools.product(*[Ty(t).samples() for _, t in self.fields])
            return [dict(zip([f for f, _ in self.fields], c)) for c in itertools.islice(combos, limit)]
        top = 2 ** 32 - 1 if self.rust == "usize" else (self.bound or 0) - 1
        return [0, 1, top] if self.bound else ["false", "true"]

    def literal(self, value):
        if self.rust == SLICE:
            return "record { now = " + list_literal(value) + " }"
        if self.fields:
            return "record { " + "; ".join(f"{f} = {Ty(t).literal(value[f])}" for f, t in self.fields) + " }"
        return str(value)

    def rust_literal(self, value):
        if self.fields:
            return self.rust + " { " + ", ".join(f"{f}: {Ty(t).rust_literal(value[f])}" for f, t in self.fields) + " }"
        return str(value)

    def same(self, r, s):
        """Uniqueness: two values are the same, field by field for a struct."""
        if self.rust == SLICE:
            return [(f"{r}.now ≡ {s}.now", SLICE)]
        if self.fields:
            return [(f"{r}.{f} ≡ {s}.{f}", t) for f, t in self.fields]
        return [(f"{r} ≡ {s}", self.rust)]

    def differ(self, r, s):
        """A statement that the literals r and s differ, and a term that proves it."""
        if self.rust == SLICE:
            goal = f"◌≢◌ {{A = List ℕ}} ({list_literal(r)}) ({list_literal(s)})"
            return goal, "λ e. grind (e)"
        if self.fields:
            for f, t in self.fields:
                if r[f] != s[f]:
                    return Ty(t).differ(r[f], s[f])
            return None
        if self.bound:
            return f"◌≢◌ {{A = ℕ}} {r} {s}", "λ e. absurd (omega e)"
        return f"◌≢◌ {{A = Bool}} {r} {s}", "λ e. grind (e)"


def ctx(f):
    """A level-generic function's contract takes its levels too: give each one 𝓁, and let AnTT work out
    the level of `ct` (with `where l >= 1` it is 1 ⊔ 𝓁)."""
    return "(ct : Trivial {_}) (cc : ThisCall)" if f.level_generic else "(ct : Trivial {𝓁}) (cc : ThisCall)"


def level_args(f):
    if not f.level_generic:
        return ""
    return " {" + ", ".join([f.logic_level] + ["𝓁"] * f.levels) + "}"


def ens_name(f):
    return f"{f.cname}-ensures" + level_args(f)


def req_name(f):
    return f"{f.cname}-requires" + level_args(f)


def inputs(f):
    """Binders, argument names, and named range facts for the inputs."""
    names = [f"in_{p}" for p, _ in f.params]
    binds = "".join(f"(in_{p} : {Ty(t).antt}) " for p, t in f.params)
    facts = [(f"rg_{p}_{i}", r) for p, t in f.params for i, r in enumerate(Ty(t).ranges(f"in_{p}"))]
    return names, " ".join(names), binds, facts


def type_check_line(ty):
    """One private Rust function that Rattle accepts only if `ty` is still the type Couplet read."""
    if ty == "bool":
        return "fn couplet_is_bool() -> bool { 0u8 < 1u8 }"
    if ty in WIDTHS:
        return f"fn couplet_is_{ty}() -> {ty} {{ 0{ty} }}"
    fields = STRUCTS[ty]
    names = ", ".join(name for name, _ in fields)
    checks = " ".join(f"let _{name}: {ft} = {name};" for name, ft in fields)
    return f"fn couplet_is_{ty}(v: {ty}) -> u8 {{ let {ty} {{ {names} }} = v; {checks} 0u8 }}"


def signature_line(f, n):
    """One private Rust function that Rattle accepts only if `f` really has the types Couplet read. Nothing runs
    after `return`, so there is nothing to prove."""
    params = ", ".join(t for _, t in f.params)
    result = "" if f.ret == "()" else f" -> {f.ret}"
    name = f.name.removeprefix(f.module + "::") if f.module else f.name
    return f"fn couplet_is_fn_{n}() -> u8 {{ return 0u8; let _f: fn({params}){result} = {name}; }}"


def write_type_checks(copy, checked, orig_texts):
    """Couplet reads types from text, and text can fool it. So each checked source file in the copy gets a few
    small functions at its end, and Rattle accepts them only if Couplet read the types right."""
    by_file = {}
    for f in checked:
        if f.file is None:
            continue
        prefix = f.module.replace("::", "-") + "-" if f.module else ""
        entry = by_file.setdefault(f.file, {"prefix": prefix, "types": set(), "functions": []})
        entry["functions"].append(f)
        entry["types"] |= f.used_types & (SUPPORTED | set(STRUCTS))
    info = {}
    for rel in sorted(set(by_file) | set(orig_texts)):
        path = copy / "src" / rel
        if rel not in orig_texts:
            orig_texts[rel] = path.read_text()
        orig = orig_texts[rel]
        if rel not in by_file or not by_file[rel]["types"]:
            path.write_text(orig)
            continue
        types = sorted(by_file[rel]["types"])
        # Couplet's checks go at the very end, after a blank line. Nothing above moves, so the line numbers in
        # Rattle's errors still point at the right check.
        head = orig + ("\n" if orig.endswith("\n") else "\n\n")
        base = head.count("\n") + 1
        lines = {base + idx: ty for idx, ty in enumerate(types)}
        appended = [type_check_line(ty) for ty in types]
        for n, f in enumerate(by_file[rel]["functions"]):
            lines[base + len(appended)] = f
            appended.append(signature_line(f, n))
        path.write_text(head + "\n".join(appended) + "\n")
        prefix = by_file[rel]["prefix"]
        info[rel] = {"prefix": prefix, "lines": lines, "types": types, "import": f"{prefix}couplet_is_{types[0]}-ensures"}
    return info


def type_check_failures(output, type_info, lemmas):
    """Find appended couplet_is_ compile errors or failed couplet_is_ contract imports."""
    bad_types, bad_files = set(), set()
    for path, line, block in errors_by_line(output, "Couplet.antt"):
        if path.endswith("Couplet.antt") and lemmas.key_at(line) is None:
            for rel, data in type_info.items():
                imp = data["import"]
                if re.search(rf"(?<![A-Za-z0-9_-]){re.escape(imp)}(?![A-Za-z0-9_-])", block):
                    bad_files.add(rel)
            continue
        for rel, data in type_info.items():
            posix = rel.as_posix()
            if (path == posix or path == f"src/{posix}" or path.endswith(f"/src/{posix}")) and line in data["lines"]:
                bad_types.add((rel, data["lines"][line]))
    return bad_types, bad_files


def used_structs(functions):
    return sorted({t for f in functions for t in f.used_structs if t in STRUCTS})


def fields_lemma(name):
    """AnTT confirms that Couplet listed every field of the struct. A field left out could hide a second answer."""
    ty = Ty(name)
    fields = "; ".join(f"{fl} = v.{fl}" for fl, _ in ty.fields)
    return (f"pub couplet-fields-{ty.antt} : (v : {ty.antt}) → v ≡ record {{ {fields} }}\n"
            f"couplet-fields-{ty.antt} v = refl")


def probe_lemmas(f, lemmas):
    """Two lemmas that are wrong on purpose. AnTT refuses them, and its refusal says what the contract computes to."""
    _, args, binds, _ = inputs(f)
    rt = Ty(f.ret).antt
    lemmas.add(("probe-ens", f.name),
               f"couplet-probe-ens-{f.cname} {{𝓁}} : {ctx(f)} {binds}(res_r : {rt}) → "
               f"{ens_name(f)} ct cc {args} res_r → ⊥\n"
               f"couplet-probe-ens-{f.cname} ct cc {args} res_r h = h")
    lemmas.add(("probe-req", f.name),
               f"couplet-probe-req-{f.cname} {{𝓁}} : {ctx(f)} {binds}→ "
               f"{req_name(f)} ct cc {args} → ⊥\n"
               f"couplet-probe-req-{f.cname} ct cc {args} h = h")


HASH_PREFIX = "full2-"
# Signs that AnTT cut the text or left a name folded. Couplet never hashes text like that.
FULL_BAD = ("…", "cut:", "(unfolded", "couplet_old_", "-as-written")


def contract_hash(text, f=None, files=()):
    """A fingerprint of the contract: the text AnTT printed, the types in the signature, and the crate's files it can
    take a definition from. If any of that changes, FREE VERSE becomes REVISED. Other crates aren't covered."""
    signature = [(name, ty, STRUCTS.get(ty)) for name, ty in f.params + [("result", f.ret)]] if f else []
    data = json.dumps([text, signature, list(files)], ensure_ascii=False)
    return HASH_PREFIX + hashlib.sha256(data.encode()).hexdigest()[:32]


def contract_files(crate_dir):
    """[path, SHA-256] of each file in the crate that can change what a contract means: its source, its specs and
    lemmas, the proofs Rattle reads for contracts, any AnTT library inside the crate, and its build files.
    Function bodies count too: a contract can depend on one through a macro, `line!()` or `include_str!`."""
    found = []
    libraries = [p.parent for p in crate_dir.rglob("BUILD*") if p.parent != crate_dir]
    for path in sorted(p for p in crate_dir.rglob("*") if p.is_file()):
        rel = path.relative_to(crate_dir).as_posix()
        if not (rel.startswith(("src/", "specs/", "lemmas/", "proofs/Impls/")) or rel == "proofs/Impls.antt"
                or path.name in ("BUILD", "BUILD.bazel", "antt-project.json") or path.suffix == ".bzl"
                or path.suffix == ".antt" and (not rel.startswith("proofs/")
                                               or any(path.is_relative_to(p) for p in libraries))):
            continue
        found.append((rel, hashlib.sha256(path.read_bytes()).hexdigest()))
    return found


def is_full_hash(value):
    return isinstance(value, str) and value.startswith(HASH_PREFIX)


def probe_is_full(text):
    return isinstance(text, str) and "…" not in text


def full_contract_lemma(f):
    """AnTT shortens a long contract in most messages. When a proof has a hole, it says what the hole still needs,
    and that text goes much further. So this lemma leaves a hole on purpose. The `simp` fills in the spec names;
    a plain `?` leaves them folded."""
    olds = [f"couplet_old_{i}" for i in range(len(f.params))] + ["couplet_old_result"]
    news = [f"couplet_in_{i}" for i in range(len(f.params))] + ["couplet_res"]
    eqs = [f"couplet_eq_{i}" for i in range(len(f.params))] + ["couplet_eq_result"]
    types = [Ty(t).antt for _, t in f.params] + [Ty(f.ret).antt]
    binds = " ".join(f"({name} : {ty})" for name, ty in zip(olds + news, types + types))
    eq_types = " → ".join(f"{old} ≡ {new}" for old, new in zip(olds, news))
    old_args = " ".join(olds[:-1])
    req_call = f"{req_name(f)} ct cc {old_args}" if old_args else f"{req_name(f)} ct cc"
    ens_call = f"{ens_name(f)} ct cc {old_args} {olds[-1]}" if old_args else f"{ens_name(f)} ct cc {olds[-1]}"
    vars_ = " ".join(olds + news + eqs)
    return (f"couplet-full-{f.cname} {{𝓁}} : {ctx(f)} {binds}\n"
            f"    → {eq_types}\n"
            f"    → {req_call} × {ens_call}\n"
            f"couplet-full-{f.cname} ct cc {vars_} = simp ({', '.join(eqs)}) ?")


# Cut text can hide a change. AnTT trims long contracts, and if Couplet compared only the trimmed copy, someone could
# edit the missing part and still see FREE VERSE. So one sign of scissors is enough to refuse it.
def cut_reason(text):
    if "more than 65536 bytes are shown" in text:
        return "AnTT cut it: it is over 65536 bytes"
    if "the first 4096 of" in text and "bytes are shown" in text:
        return "AnTT cut it: it is over 16384 bytes"
    if "[cut: the text would exceed the display's cap]" in text:
        return "AnTT cut it: it hit the display cap"
    if "…[not reached]" in text:
        return "AnTT cut it: not reached"
    for bad in FULL_BAD:
        if bad in text:
            return f"full contract text contains {bad}"
    return None


def full_contract_text(block):
    """Return (text, None) only when the hole error holds the whole unfolded contract.
    AnTT prints short types on one line and wraps wide types across the `-->` source snippet."""
    if not isinstance(block, str) or not block:
        return None, "AnTT gave no hole error"
    lines = block.splitlines()
    prefix = "error: this hole needs `"
    if not lines[0].startswith(prefix):
        return None, "error is not a hole error"
    rest = lines[0][len(prefix):]
    if err := cut_reason(rest):
        return None, err
    if rest.rstrip().endswith("`"):
        text = rest.rstrip()[:-1]
    elif "`" in rest:
        return None, "hole error did not keep the full contract on its first line"
    else:
        if (len(lines) < 6
                or not re.match(r"\s*-->\s+\S+:\d+:\d+\s*$", lines[1])
                or not re.fullmatch(r"\s*\|", lines[2])
                or not re.match(r"\s*\d+\s*\|", lines[3])
                or not re.fullmatch(r"\s*\|[\s^~-]*", lines[4])):
            return None, "hole error did not close its backtick on the first line"
        parts = [rest]
        closed = False
        for line in lines[5:]:
            if err := cut_reason(line):
                return None, err
            if not line.strip() or re.match(r"(error:|found \d+ errors?)", line):
                break
            if line.rstrip().endswith("`"):
                parts.append(line.rstrip()[:-1])
                closed = True
                break
            parts.append(line)
        if not closed:
            return None, "hole error did not close its backtick"
        text = "\n".join(parts)
    if err := cut_reason(text):
        return None, err
    idx = text.rfind("(`")
    if idx > 0 and text[idx - 1].isspace() and "computes no further" in text[idx:] and text.endswith(")"):
        text = text[:idx].rstrip()
    if "`" in text:
        return None, "hole error kept unexpected backticks in the contract"
    if not text.strip():
        return None, "hole error printed an empty contract"
    return text, None


def is_unit(text):
    """Whether AnTT printed exactly Unit (with its level), not a longer name that starts that way."""
    return re.fullmatch(r"Unit( \{[^{}]*\})?", text.strip()) is not None


def vacuous_lemma(f, grind=False):
    """No input meets requires. Then any promise holds, and ONE-LINER would mean nothing.
    Omega first; grind also knows some facts about products and lists."""
    _, args, binds, facts = inputs(f)
    hyps = [h for _, h in facts] + [f"{req_name(f)} ct cc {args}"]
    names = [n for n, _ in facts] + ["hq"]
    tactic, name = ("grind", "vacuous-grind") if grind else ("omega", "vacuous")
    return (f"pub couplet-{name}-{f.cname} {{𝓁}} : {ctx(f)} {binds}→ {' → '.join(hyps)} → ⊥\n"
            f"couplet-{name}-{f.cname} ct cc {args} {' '.join(names)} = {tactic} ({', '.join(names)})")


def has_bool(rust):
    return rust == "bool" or any(t == "bool" for _, t in STRUCTS.get(rust, []))


def uses_bool(f):
    return has_bool(f.ret) or any(has_bool(t) for _, t in f.params)


# Two different answers can both keep the same promise. Take the bigger of two numbers and promise only that the
# result is at least `x` and at least `y`. For 0 and 0, 0 passes and so does 1. The proof is fine. The promise is
# the weak part.
def unique_head(f, suffix, req, extra=False, goal=None):
    """The question Couplet is built on, as a lemma: if res_r and res_s both meet the contract for the same input,
    they are equal. With `goal`, it claims that instead of "they are equal".
    Returns the statement, the facts to pass a tactic, and the goal's parts."""
    _, args, binds, facts = inputs(f)
    rt = Ty(f.ret)
    hyps = facts + [(f"rgr{i}", h) for i, h in enumerate(rt.ranges("res_r"))]
    hyps += [(f"rgs{i}", h) for i, h in enumerate(rt.ranges("res_s"))]
    hyps += [("hq", f"{req_name(f)} ct cc {args}"), ("hr", f"{ens_name(f)} ct cc {args} res_r"),
             ("hs", f"{ens_name(f)} ct cc {args} res_s")]
    if extra:
        hyps += [("pr", f"couplet-extra {args} res_r"), ("ps", f"couplet-extra {args} res_s")]
    names = [n for n, _ in hyps]
    used = [n for n in names if not (n == "hq" and is_unit(req))]   # omega refuses a Unit
    parts = [(goal, None)] if goal is not None else rt.same("res_r", "res_s")
    goal_text = " × ".join(f"({g})" for g, _ in parts) if len(parts) > 1 else parts[0][0]
    head = (f"pub couplet-{suffix}-{f.cname} {{𝓁}} : {ctx(f)} {binds}(res_r res_s : {rt.antt}) → "
            f"{' → '.join(h for _, h in hyps)} → {goal_text}\n"
            f"couplet-{suffix}-{f.cname} ct cc {args} res_r res_s {' '.join(names)} = ")
    return head, used, parts


def each_part(parts, call):
    """One tactic call per part of the goal, as a tuple if there are several."""
    calls = [call for _ in parts]
    return calls[0] if len(calls) == 1 else "(" + ", ".join(calls) + ")"


def unique_omega(f, req):
    head, names, parts = unique_head(f, "unique", req)
    return head + each_part(parts, f"omega ({', '.join(names)})")


def unique_grind(f, req):
    """Grind can also reason about booleans and lists."""
    head, names, parts = unique_head(f, "unique-grind", req)
    return head + each_part(parts, f"grind ({', '.join(names)})")


LEIBNIZ = re.compile(r"^Lift \{[^}]*\} \(\(P : [^)]*\) → P (.+) → P res_r\)$")


def unique_leibniz(f, ens, req):
    """For an ensures that says "res_r has every property E has" (a Leibniz equality). Apply it to the property
    "equals E" to get E ≡ res_r, then omega (grind for a bool). None if ensures isn't in that form."""
    m = LEIBNIZ.match(ens.strip())
    head, names, parts = unique_head(f, "unique-leibniz", req)
    if not m or len(parts) > 1 or "…" in ens:   # cut text can't go into a lemma
        return None
    e = m.group(1)
    eq = lambda h: f"{h}.lower (λ v. {e} ≡ v) (λ i. {e})"
    rest = [n for n in names if n not in ("hr", "hs")]
    tactic = "grind" if uses_bool(f) else "omega"   # omega doesn't reason about Bool
    return head + f"{tactic} ({', '.join(rest + [eq('hr'), eq('hs')])})"


def unique_split(f, shape, req, limit=64):
    """Case-split each ⊎ of hr and hs, then omega in each case. None if there is no ⊎."""
    head, names, parts = unique_head(f, "unique-split", req)
    counter = itertools.count()
    leaves = [0]

    def gen(pending, facts):
        while pending:
            term, tree = pending[0]
            pending = pending[1:]
            kind = tree[0]
            if kind == "lift":
                pending = [(term + ".lower", tree[1])] + pending
            elif kind == "and":
                pending = [(f"{term}.{i}", t) for i, t in enumerate(tree[1])] + pending
            elif kind == "or":
                a, b = f"cs{next(counter)}", f"cs{next(counter)}"
                rest = [x for x in facts if x != term]   # a split variable can't be used in its own arms
                left = gen([(a, tree[1])] + pending, rest + [a])
                right = gen([(b, tree[2])] + pending, rest + [b])
                return f"elim {term} [ inl {a} ↦ {left} | inr {b} ↦ {right} ]"
        leaves[0] += 1
        return each_part(parts, f"omega ({', '.join(facts)})")

    if not has_or(shape):
        return None
    body = gen([("hr", shape), ("hs", shape)], names)
    if leaves[0] > limit:
        return None
    return head + body


# ---------------------------------------------------------------- the shape of a contract

def parse_shape(text):
    """Turn AnTT's computed type into ("lift", t) | ("and", [t]) | ("or", a, b) | ("atom", s)."""
    text = text.strip()
    try:
        while text.startswith("(") and matching_close(text, 0, "(", ")") == len(text) - 1:
            text = text[1:-1].strip()
        m = re.match(r"Lift \{[^}]*\} \(", text)
        if m and matching_close(text, m.end() - 1, "(", ")") == len(text) - 1:
            return ("lift", parse_shape(text[m.end():-1]))
    except ValueError:
        return ("atom", text)
    # AnTT prints `A ⊎ B × C` for `A ⊎ (B × C)`: × binds tighter, and ⊎ groups to the right.
    ors = split_top(text, " ⊎ ")
    if len(ors) > 1:
        return ("or", parse_shape(ors[0]), parse_shape(" ⊎ ".join(ors[1:])))
    ands = split_top(text, " × ")
    if len(ands) > 1:
        return ("and", [parse_shape(a) for a in ands])
    return ("atom", text)


def read_shape(text):
    """parse_shape, for text AnTT may have cut in the middle: brackets that don't match say nothing."""
    try:
        return parse_shape(text) if text else ("atom", "?")
    except ValueError:
        return ("atom", "?")


def has_or(shape):
    kind = shape[0]
    return kind == "or" or (kind == "lift" and has_or(shape[1])) or \
        (kind == "and" and any(has_or(t) for t in shape[1]))


def proof_of(shape_text):
    """A term that proves a contract at concrete numbers, if it holds there."""
    if shape_text is None:
        return "grind"
    t = shape_text.strip()
    if is_unit(t):
        return "tt"
    if t.startswith("Lift"):
        return "record { lower = grind }"
    return "grind"


def computed_types(output, lemmas, file_name):
    """From the probes' refusals, the computed type of each ensures and requires."""
    found = {}
    for path, line, block in errors_by_line(output, file_name):
        if not path.endswith(file_name):
            continue
        key = lemmas.key_at(line)
        m = re.search(r"computed as far as they go, the two types are `[^`]*` \(expected\) and `([^`]*)`\s*\(found\)", block)
        if key:
            found[key] = m.group(1) if m else None   # refused, but in a way we can't read
    return found


def counterexample(block, f):
    """The values in a refusal by omega, as inputs and two results. Missing numbers are 0.
    This is only a lead. It counts once confirm_lemma passes."""
    m = re.search(r"at ((?:`[^`]+` = \d+(?:, )?)+)", block)
    rt = Ty(f.ret)
    # omega answers in numbers. It can't say which bytes are in a slice, so there's no lead here.
    if has_slice(f) or not m or not (rt.bound or rt.fields):
        return None
    values = dict(re.findall(r"`([^`]+)` = (\d+)", m.group(1)))

    def value(name, rust):
        ty = Ty(rust)
        if ty.fields:
            return {fl: value(f"{name}.{fl}", t) for fl, t in ty.fields}
        return int(values.get(name, 0)) if ty.bound else "false"

    if not any(k.startswith("res_") for k in values):
        return None
    return {"inputs": {p: value(f"in_{p}", t) for p, t in f.params},
            "r": value("res_r", f.ret), "s": value("res_s", f.ret)}


def searched_counterexamples(f, limit=27, req=""):
    """For a bool result, the only possible pair is true and false: try them at sample inputs. For a
    struct with a bool field (where omega prints no values), try results that differ in one field."""
    ty = Ty(f.ret)
    if not has_slice(f) and f.ret != "bool" and not (ty.fields and has_bool(f.ret)):
        return []
    samples = candidate_inputs(f, limit, req)
    if f.ret == "bool":
        return [{"inputs": c, "r": "true", "s": "false"} for c in samples]
    if f.ret == SLICE:
        # The whole slice can be too long to be an allowed answer. So try a short one first: just one byte.
        slices = [(c, c[p]) for c in samples for p, t in f.params if t == SLICE and c[p]]
        pairs = [{"inputs": c, "r": [], "s": s[:1]} for c, s in slices]
        pairs += [{"inputs": c, "r": [], "s": s} for c, s in slices if len(s) > 1]
        return pairs[:limit]
    if has_slice(f) and ty.bound:
        if samples and ("most", "usize") in f.params:
            # zlib's `match_about` may go up to 32 bytes past `most`, so make the slices that long.
            # Inputs with most = 0 go last: stopping short of a real limit says more.
            large = dict(samples[0], most=64)
            for p, t in f.params:
                if t == SLICE:
                    large[p] = [0] * (large["most"] + 32)
            samples[-1] = large
            samples.sort(key=lambda c: c["most"] == 0)
        return [{"inputs": c, "r": 0, "s": 1} for c in samples]
    if not ty.fields:
        return []
    results = ty.samples()
    pairs = [(r, s) for i, r in enumerate(results) for s in results[i + 1:]
             if sum(r[k] != s[k] for k in r) == 1]
    found = []
    for c in samples:
        for r, s in pairs:
            found.append({"inputs": c, "r": r, "s": s})
            if len(found) >= limit:
                return found
    return found


def plain_pairs(f, req, refusals):
    """Two plain results, such as 0 and 1, at up to three inputs that requires is likely to allow. omega names no results
    for a contract it can't read, like `ensures { ⊤ }`. These are only leads too, and AnTT decides."""
    r, s = ("true", "false") if f.ret == "bool" else Ty(f.ret).samples()[:2]
    return [{"inputs": at, "r": r, "s": s} for at in allowed_inputs(f, req, refusals)[:3]]


def literal_args(f, at):
    return " ".join(f"({Ty(t).literal(at[p])})" for p, t in f.params)


def confirm_lemma(f, cex, req_text, ens_text, tag, unfolding=""):
    """No COUPLET without this one. AnTT checks that the input is allowed, that the two results differ, and that
    both meet ensures."""
    r, s = cex["r"], cex["s"]
    return passing_lemma(f, f"confirm{tag}", cex["inputs"], [r, s], [Ty(f.ret).differ(r, s)], req_text, ens_text, unfolding)


def answer_lemma(f, at, result, req_text, ens_text, tag, unfolding=""):
    """AnTT checks that the input is allowed and that this result meets ensures."""
    return passing_lemma(f, f"answer{tag}", at, [result], [], req_text, ens_text, unfolding)


def some_lemma(f, at, tag, unfolding="", proof="grind (usize_bits_cases)"):
    """If requires allows this input, some result fits its type and meets ensures. grind looks for that result by itself.
    A usize has 32 or 64 bits, and usize_bits_cases says so. A contract may depend on that number."""
    args, rt = literal_args(f, at), Ty(f.ret)
    fits = "".join(f"({fact}) × " for fact in rt.ranges("res_r", 2 ** 64 if f.usize_bits == 64 else "2 ^ usize_bits"))
    return (f"pub couplet-some{tag}-{f.cname} {{𝓁}} : {ctx(f)} → {req_name(f)} ct cc {args} → "
            f"(res_r : {rt.antt}) × {fits}({ens_name(f)} ct cc {args} res_r)\n"
            f"{unfold_line(f, unfolding)}"
            f"couplet-some{tag}-{f.cname} ct cc hq = {proof}")


def unfold_line(f, names=""):
    """AnTT works out take and drop by itself. For replicate it wants to be asked. It refuses a name that comes twice,
    and dict.fromkeys drops those."""
    names = (["replicate"] if has_slice(f) else []) + names.split()
    return f"unfolding {' '.join(dict.fromkeys(names))}\n" if names else ""


def passing_lemma(f, name, at, results, extra, req_text, ens_text, unfolding):
    """The input and the results fit their types, the input meets requires, and each result meets ensures. `unfolding`
    names the specs that the proof may look inside. The statement stays the same."""
    args = literal_args(f, at)
    rt = Ty(f.ret)
    parts = [(fact, "omega") for p, t in f.params for fact in Ty(t).real_ranges(at[p], f.usize_bits)]
    parts += [(fact, "omega") for v in results for fact in rt.real_ranges(v, f.usize_bits)] + extra
    parts += [(f"{req_name(f)} ct cc {args}", proof_of(req_text))]
    parts += [(f"{ens_name(f)} ct cc {args} ({rt.literal(v)})", proof_of(ens_text)) for v in results]
    return (f"pub couplet-{name}-{f.cname} {{𝓁}} : {ctx(f)} → "
            f"{' × '.join('(' + p + ')' for p, _ in parts)}\n"
            f"{unfold_line(f, unfolding)}"
            f"couplet-{name}-{f.cname} ct cc = ({', '.join(q for _, q in parts)})")


# A contract can ask for something no answer can meet, like a number below 3 and above 5. That's easy to do before the
# code exists. "At most one answer" is even true of it, so without this check it could pass for a ONE-LINER.
def impossible_lemma(f, at, req_text, tag, grind=False, unfolding=""):
    """At this input, requires holds and no result meets ensures. omega is quick, so it goes first, unless the result has a
    bool. grind can do more, and its refusals name a result that passes."""
    args = literal_args(f, at)
    rt = Ty(f.ret)
    facts = rt.ranges("res_r")
    names = [f"rgr{i}" for i in range(len(facts))]
    no_result = f"(res_r : {rt.antt}) → " + "".join(f"{h} → " for h in facts) + f"{ens_name(f)} ct cc {args} res_r → ⊥"
    tactic = "grind" if grind or has_bool(f.ret) else "omega"
    proof = f"λ res_r {' '.join(names + ['hr'])}. {tactic} ({', '.join(names + ['hr'])})"
    return (f"pub couplet-impossible{tag}-{f.cname} {{𝓁}} : {ctx(f)} → "
            f"({req_name(f)} ct cc {args}) × ({no_result})\n"
            f"{unfold_line(f, unfolding) if grind else ''}"
            f"couplet-impossible{tag}-{f.cname} ct cc = ({proof_of(req_text)}, {proof})")


def allowed_lemma(f, at, req_text, tag):
    """AnTT checks that this input fits its types and meets requires."""
    args = literal_args(f, at)
    parts = [(fact, "omega") for p, t in f.params for fact in Ty(t).real_ranges(at[p], f.usize_bits)]
    parts += [(f"{req_name(f)} ct cc {args}", proof_of(req_text))]
    return (f"pub couplet-allowed{tag}-{f.cname} {{𝓁}} : {ctx(f)} → "
            f"{' × '.join('(' + p + ')' for p, _ in parts)}\n"
            f"{unfold_line(f)}"
            f"couplet-allowed{tag}-{f.cname} ct cc = ({', '.join(q for _, q in parts)})")


def slice_samples(name, req):
    """Use a literal length bound as a hint. AnTT still checks the entire requires."""
    samples = Ty(SLICE).samples()
    length = rf"length\s+in_{re.escape(name)}\.now\b"
    # AnTT prints strict bounds as ≤ and equality as Path.
    bounds = re.findall(rf"\b(\d{{1,3}}) ≤ {length}", req)
    bounds += re.findall(rf"Path ℕ \({length}\) (\d{{1,3}})\b", req)
    n = max(map(int, bounds), default=0)
    if not 2 <= n <= SLICE_LIMIT:
        return samples
    choices = [[0] * n, [i % 2 for i in range(n)], [1] + [0] * (n - 1), [255] * n]
    return choices + [s for s in samples if len(s) > n]


def candidate_inputs(f, limit=27, req=""):
    # The last parameter changes fastest, so slices go last. Otherwise the tries run out on offsets.
    params = sorted(f.params, key=lambda param: param[1] == SLICE)
    names = [p for p, _ in params]
    choices = [slice_samples(p, req) if t == SLICE else Ty(t).samples() for p, t in params]
    return [dict(zip(names, combo)) for combo in itertools.islice(itertools.product(*choices), limit)]


def sample_inputs(f):
    """The inputs that every contract is tried at. The first 27 combinations never change the first of many parameters.
    So after them, each number, bool and slice also takes each of its values once, with the rest left alone."""
    found = candidate_inputs(f)

    def changes(rust, value):
        ty = Ty(rust)
        if ty.fields:
            return [dict(value, **{name: v}) for name, t in ty.fields for v in changes(t, value[name])]
        return ty.samples() + ([2 ** 64 - 1] if rust == "usize" and f.usize_bits == 64 else [])

    found += [dict(found[0], **{p: v}) for p, t in f.params for v in changes(t, found[0][p])]
    return [at for k, at in enumerate(found) if at not in found[:k]]


def fits(rust, value, usize_bits=32):
    """Whether a value found in AnTT's text is a real one of this type (usize as in real_ranges)."""
    ty = Ty(rust)
    if ty.fields:
        return all(fits(t, value[name], usize_bits) for name, t in ty.fields)
    if rust == SLICE:
        return len(value) <= SLICE_LIMIT and all(byte < 256 for byte in value)
    return not ty.bound or value < (2 ** usize_bits if rust == "usize" else ty.bound)


def printed_values(block):
    """The values a refusal names, like `in_x` = 5 or `in_s.now` = `1 ∷ 2 ∷ []`. A list that AnTT cuts off isn't one."""
    return dict(re.findall(r"`([^`]+)` = `?((?:\d+ ∷ )*\[\]|\d+\b(?! ∷)|true\b|false\b)", block))


def value_of(printed, name, rust):
    """One value of this type, from the ones a refusal names. Missing numbers are 0."""
    ty = Ty(rust)
    if ty.fields:
        return {fl: value_of(printed, f"{name}.{fl}", t) for fl, t in ty.fields}
    if rust == SLICE:
        if f"{name}.now" in printed:
            return [int(byte) for byte in re.findall(r"\d+", printed[f"{name}.now"])]
        n = int(printed.get(f"length {name}.now", 0))
        return [0] * min(n, SLICE_LIMIT + 1)   # one too many doesn't fit
    return printed.get(name, "false") if rust == "bool" else int(printed.get(name, 0))


def allowed_inputs(f, req, refusals, limit=80, small=range(2, 17)):
    """Inputs that may meet requires, most likely first: the values in the tactics' refusals to call requires
    impossible, the usual samples, the numbers written in requires, then small numbers. AnTT decides."""
    found = []

    def add(at):
        if at not in found and all(fits(t, at[p], f.usize_bits) for p, t in f.params):
            found.append(at)

    def everywhere(rust, n):
        """The number n in every place of this type that holds a number."""
        ty = Ty(rust)
        if ty.fields:
            return {fl: everywhere(t, n) for fl, t in ty.fields}
        if rust == SLICE:
            return [0] * min(n, SLICE_LIMIT + 1)
        return "true" if rust == "bool" else n

    for block in refusals:
        printed = printed_values(block)
        if any("in_" in name for name in printed):
            add({p: value_of(printed, f"in_{p}", t) for p, t in f.params})
    samples = candidate_inputs(f, req=req)
    for at in samples:
        add(at)
    # After a refusal, each number in the contract counts. They go in before the neighbours below, because the list has an
    # end. AnTT leaves out the middle of a long contract, so they come from the source too.
    said = "" if small else f"{req} {getattr(f, 'clauses_text', '')}"
    for n in sorted(set(map(int, re.findall(r"(?<![\w-])\d{1,20}(?![\w-])", said)))):
        add({p: everywhere(t, n) for p, t in f.params})
        for p, t in f.params:
            add(dict(samples[0], **{p: everywhere(t, n)}))
    numbers = sorted({n + d for n in map(int, re.findall(r"(?<![\w-])\d+(?![\w-])", req)) for d in (-1, 0, 1) if n + d >= 0})
    for n in numbers:
        add({p: everywhere(t, n) for p, t in f.params})
        for p, t in f.params:
            for base in samples[:2]:
                add(dict(base, **{p: everywhere(t, n)}))
    found = found[:limit - 15]
    for n in small:
        add({p: everywhere(t, n) for p, t in f.params})
    return found


def out_of_reach(f, refusals):
    """An input that a refusal names, as text, if Couplet can't try it: too many bytes, or too big for a usize of 32 bits."""
    for block in refusals:
        printed = printed_values(block)
        for p, t in f.params:
            for name in ([f"length in_{p}.now"] if t == SLICE else number_terms(f"in_{p}", t, ("usize",))):
                size = int(printed[name]) if printed.get(name, "").isdigit() else 0
                if size > (SLICE_LIMIT if t == SLICE else 2 ** f.usize_bits - 1):
                    return f"{name.replace('in_', '', 1)} = {size}"
    return None


def results_to_try(f, at, refusals):
    """Results that may pass at this input, most likely first: the ones a refusal names, then the inputs of the result's
    type, then the usual samples. AnTT decides."""
    printed = [values for values in map(printed_values, refusals) if any("res_r" in name for name in values)]
    results = [value_of(values, "res_r", f.ret) for values in printed]
    results += [at[p] for p, t in f.params if t == f.ret] + Ty(f.ret).samples()
    return [r for k, r in enumerate(results) if fits(f.ret, r, f.usize_bits) and r not in results[:k]]


def names_to_unfold(refusals):
    """AnTT can refuse a proof because a tactic doesn't look inside a spec by itself. Its refusal then gives the
    `unfolding` line that helps. Only plain names count, as in a saved attempt."""
    for block in refusals:
        if m := re.search(r"write the line `unfolding ([^`]+)` under the signature", block):
            names = " ".join(m[1].split())
            if re.fullmatch(f"{NAME}( {NAME})*", names):
                return names
    return None


# ---------------------------------------------------------------- an answer for every input, asked once

EVERY_IMPORTS = ["from RattleGenerated.Prelude use min, max, ◌+◌, ◌-◌, ◌*◌, ◌/◌, ◌%◌, bit_and, bit_or, bit_xor, cond, ltb, leb, "
                 "length, take, drop, ◌++◌", "from Prim.Native.Nat use suc", "from RattleChecker.Goals.EachItem use EachItem"]


def usize_top(f):
    """The first number that doesn't fit a usize, as AnTT text."""
    return str(2 ** 64) if f.usize_bits == 64 else "2 ^ usize_bits"


def real_facts(f, rust, name):
    """What is true of every real value of this type. Rattle's own goals assume the same."""
    ty = Ty(rust)
    if ty.fields:
        return [fact for fl, t in ty.fields for fact in real_facts(f, t, f"{name}.{fl}")]
    if rust == SLICE:
        return [f"2 * length {name}.now < {usize_top(f)}", f"EachItem {{0, 0}} ℕ (λ item. item < 256) {name}.now"]
    return ty.ranges(name, usize_top(f))


def cut_at(text, signs):
    """[left, sign, right] at the first of these signs outside every bracket, or None. The signs stand between spaces."""
    depth = 0
    for i, c in enumerate(text):
        depth += (c in "({[") - (c in ")}]")
        if depth == 0 and c == " ":
            for sign in signs:
                if text.startswith(f" {sign} ", i):
                    return text[:i], sign, text[i + len(sign) + 2:]
    return None


def closing(text, i):
    """Where the bracket at `i` closes, or None. AnTT cuts a long contract in the middle, and then a bracket may never close."""
    try:
        return matching_close(text, i, text[i], ")" if text[i] == "(" else "}")
    except ValueError:
        return None


def bare(text):
    """The text without the brackets around all of it."""
    text = text.strip()
    while text.startswith("(") and closing(text, 0) == len(text) - 1:
        text = text[1:-1].strip()
    return text


def words_of(text):
    """The words of a call: each is a name, a number or a bracketed term."""
    found, i = [], 0
    while i < len(text):
        if text[i] == " ":
            i += 1
        elif text[i] in "({":
            if (close := closing(text, i)) is None:
                return []
            found.append(text[i:close + 1])
            i = close + 1
        else:
            m = re.compile(r"[^\s(){}]+").match(text, i)
            if not m:
                return []
            found.append(m[0])
            i = m.end()
    return found


def solved(side, other):
    """Terms for the result, or a part of it, that would make `side` equal to `other`. A guess: AnTT decides."""
    side = bare(side)
    if m := re.fullmatch(r"res_r((?:\.[\w-]+)*)", side):
        return [(m[1], other)]
    if side.startswith("suc "):
        return solved(side[4:], f"({other} - 1)")
    for signs in (("+", "-"), ("*", "/", "%")):
        if parts := cut_at(side, signs):
            left, sign, right = parts
            if "res_r" in left and "res_r" in right:
                return []
            term, rest = (left, right) if "res_r" in left else (right, left)
            back = {"+": f"({other} - {rest})", "*": f"({other} / {rest})", "/": f"({other} * {rest})", "%": other,
                    "-": f"({other} + {rest})" if term == left else f"({rest} - {other})"}[sign]
            return solved(term, back)
    return []


def suggested(text):
    """Terms that the printed contract compares the result with, solved for the result: [(part of the result, term)]."""
    text = bare(text)
    if m := re.match(r"Lift \{[^}]*\} ", text):
        return suggested(text[m.end():])
    if m := LEIBNIZ.match(text):
        return [("", f"({m[1]})")]
    for signs in (("→",), ("⊎",), ("×",)):
        if parts := cut_at(text, signs):
            return suggested(parts[0]) + suggested(parts[2])
    if not balanced_parens(text):   # one of its brackets opens in the part that AnTT left out
        return []
    if parts := cut_at(text, ("≤",)):
        pairs = [(parts[0], parts[2])]
    elif text.startswith("Path ") and len(args := words_of(text)) == 4:
        pairs = [(args[2], args[3])]
    else:
        return []
    found = []
    for left, right in pairs:
        for a, b in ((left, right), (right, left)):
            if "res_r" in a and "res_r" not in b:
                found += solved(a, bare(b) if re.fullmatch(r"[\w.-]+", bare(b)) else f"({bare(b)})")
    return found


def readable(term):
    """AnTT prints ltb and leb unfolded. Fold them back, because their insides aren't names a lemma can use."""
    while (i := term.find("is_le (compare ")) >= 0 and (close := closing(term, i + 6)) is not None:
        a, b = (words_of(term[i + 15:close]) + ["", ""])[:2]
        a = bare(a)
        term = term[:i] + (f"ltb {a[4:]} {b}" if a.startswith("suc ") and " " not in a[4:] else f"leb ({a}) {b}") + term[close + 1:]
    return term


GUESS_WORDS = set("+ - * / % ^ ++ min max bit_and bit_or bit_xor cond ltb leb length take drop suc".split())


def is_plain(f, term):
    """Whether a guess is made only of numbers, the inputs and the names above. The text comes from a stranger's contract, so
    anything else is dropped: it could be out of scope, or say more than a value."""
    inputs = "|".join(re.escape(f"in_{p}") for p, _ in f.params) or "$^"
    return "\n" not in term and all(word in GUESS_WORDS or re.fullmatch(rf"[0-9]+|({inputs})(\.[A-Za-z][\w-]*)*", word)
                                    for word in re.findall(r"[^\s()]+", term))


def number_terms(name, rust, kinds=WIDTHS):
    ty = Ty(rust)
    if ty.fields:
        return [term for fl, t in ty.fields for term in number_terms(f"{name}.{fl}", t, kinds)]
    return [name] if rust in kinds else []


def answers_to_suggest(f, ens, limit=16):
    """Results that may pass, written with the inputs: what the contract compares the result with, then the inputs, then the
    numbers in the contract. Only guesses. If they aren't enough, AnTT refuses the lemma."""
    terms = {}
    for part, term in suggested(ens):
        term = readable(term)
        if is_plain(f, term):
            terms.setdefault(part, []).append(term)
    numbers = [n for p, t in f.params for n in number_terms(f"in_{p}", t)]
    numbers += sorted(set(re.findall(r"(?<![\w.-])[0-9]+(?![\w-])", ens)), key=int) + ["0"]

    def of(rust, part):
        if rust == "bool":
            return ["true", "false"]
        if rust == SLICE:
            return terms.get(part + ".now", []) + [f"in_{p}.now" for p, t in f.params if t == SLICE] + ["[]"]
        found = terms.get(part, [])
        return found + [f"({a} - {a} % {b})" for a in found[:2] for b in re.findall(r"res_r[\w.-]* % ([0-9]+)", ens)[:1]] + numbers

    def values(rust, part):
        ty = Ty(rust)
        if ty.fields:
            parts = [[f"{fl} = {v}" for v in dict.fromkeys(values(t, f"{part}.{fl}"))][:6] for fl, t in ty.fields]
            return ["(record {" + "; ".join(c) + "})" for c in itertools.islice(itertools.product(*parts), limit)]
        found = of(rust, part)
        return [f"(record {{now = {v}}})" for v in found] if rust == SLICE else found
    return list(dict.fromkeys(values(f.ret, "")))[:limit]


def every_lemmas(f, req, ens, tag, unfolding=""):
    """For every input that requires allows, a result passes. First the other way round: it can't be that no result passes,
    since these ones can't all fail. Then straight: grind looks for a result by itself. Either one is enough.
    The statements don't depend on the guesses, so a wrong guess can only make AnTT refuse."""
    _, args, binds, _ = inputs(f)
    facts = [fact for p, t in f.params for fact in real_facts(f, t, f"in_{p}")]
    hyps = [(f"rg{i}", fact) for i, fact in enumerate(facts)] + [("hq", f"{req_name(f)} ct cc {args}")]
    names = [n for n, _ in hyps if not (n == "hq" and is_unit(req))]
    if any("usize_bits" in fact for fact in facts + real_facts(f, f.ret, "res_r")):
        names.append("usize_bits_cases")
    rt, fits = Ty(f.ret), real_facts(f, f.ret, "res_r")
    ends = f"{ens_name(f)} ct cc {args} res_r"
    given = f"{{𝓁}} : {ctx(f)} {binds}→ " + "".join(f"{h} → " for _, h in hyps)
    left = f"ct cc {args} {' '.join(n for n, _ in hyps)}"
    none = f"((res_r : {rt.antt}) → {''.join(h + ' → ' for h in fits)}{ends} → ⊥)"
    some = f"(res_r : {rt.antt}) × {''.join(f'({h}) × ' for h in fits)}({ends})"
    tries = ", ".join(names + [f"hno {c}" for c in answers_to_suggest(f, ens)])
    return {"every": f"pub couplet-every{tag}-{f.cname} {given}{none} → ⊥\n{unfold_line(f, unfolding)}"
                     f"couplet-every{tag}-{f.cname} {left} hno = grind ({tries})",
            "every-direct": f"pub couplet-direct{tag}-{f.cname} {given}{some}\n{unfold_line(f, unfolding)}"
                            f"couplet-direct{tag}-{f.cname} {left} = grind" + (f" ({', '.join(names)})" if names else "")}


def settle_inputs(places, names, refusals, shapes, new_file, run_all, limit=60):
    """At each place, a function and an input, AnTT has to find a result that passes, unless requires rules that input
    out. `places` maps (function name, number) to (function, input, whether to show the result). `names` lists the specs
    that a function's proofs may look inside. Gives AnTT's answer for each place: its key, lemma and result.

    The first builds also ask about every input at once. If AnTT says yes, only the input to show is left. If it refuses, the
    input it names and the numbers in the contract become places too. Gives those answers, and the refusals, as well."""
    found, asked_before, broken = {}, set(), None
    every, doubts, functions = {}, {name: [] for name in names}, {name: f for (name, _), (f, _, _) in places.items()}

    def is_open(place):
        """No answer yet, or a result to show and none known. If nothing passes at one input, the others don't matter."""
        if any(p[0] == place[0] and a["key"][0] == "impossible-grind" for p, a in found.items()):
            return False
        if place[0] in every and not places[place][2]:
            return False
        return place not in found or places[place][2] and found[place]["result"] is None

    def questions(step, place):
        """What to ask next. In step a, grind finds most results by itself. Step b asks again if there's more to unfold.
        In step c, its refusal to call the place impossible names a result that passes. The rest are guesses, and at last
        the small numbers: a spec that counts bits has a small answer, but grind can't work out which one."""
        f, at, show = places[place]
        some = [] if f.ret == SLICE else [("some", None)]   # nothing would keep the bytes of that slice below 256
        ruled_out = [] if is_unit(shapes[f.name][0]) else [("ruled-out", None)]
        results = [("answer", result) for result in results_to_try(f, at, refusals[place])]
        if step in "ab":
            return (some or ruled_out) + (results[:1] if show else [])
        small = [("answer", n) for n in range(2, 17)] if Ty(f.ret).bound else []
        return some + ruled_out + {"c": [("impossible-grind", None)], "d": results[:1], "e": results + small}[step]

    def lemma(f, at, kind, result, tag):
        if kind == "some":
            return some_lemma(f, at, tag, names[f.name])
        if kind == "ruled-out":
            return some_lemma(f, at, tag, names[f.name], "absurd (grind (hq))")
        if kind == "impossible-grind":
            return impossible_lemma(f, at, shapes[f.name][0], tag, True, names[f.name])
        return answer_lemma(f, at, result, *shapes[f.name][:2], tag, names[f.name])

    for step in "abcde":
        lemmas, asked = new_file(), {}
        for name in names:
            todo = [(place, *q) for place in places if place[0] == name and is_open(place) for q in questions(step, place)]
            todo = [q for q in todo if str((q, names[name])) not in asked_before]
            for place, kind, result in todo[:limit] if step == "e" else todo:
                asked_before.add(str(((place, kind, result), names[name])))
                key = (kind, name, f"{step}{len(asked)}")
                asked[key] = (place, result)
                lemmas.add(key, lemma(*places[place][:2], kind, result, key[2]))
        wide = {}
        for name, f in functions.items() if step in "ab" else ():   # b, only if there is something new to unfold
            if name not in every and str((name, names[name])) not in asked_before:
                asked_before.add(str((name, names[name])))
                for kind, text in every_lemmas(f, *shapes[name][:2], step, names[name]).items():
                    wide[(kind, name, step)] = name
                    lemmas.add((kind, name, step), text)
        if not asked and not wide:
            continue
        refused, broken = run_all(lemmas, f"answer-{step}")
        if broken:
            break
        for key, name in wide.items():
            if key not in refused:
                every.setdefault(name, {"key": key, "lemma": lemmas.texts[key]})
        for name in dict.fromkeys(wide.values()):
            blocks = [block for key in wide if wide[key] == name for block in refused.get(key, [])]
            if name in every:
                continue
            doubts[name][:0] = blocks
            names[name] = names_to_unfold(blocks) or names[name]
            f, known = functions[name], [at for (g, _), (_, at, _) in places.items() if g == name]
            new = [at for at in allowed_inputs(f, " ".join(shapes[name][:2]), blocks, small=()) if at not in known]
            for at in new:
                place = (name, 1 + max(k for g, k in places if g == name))
                places[place], refusals[place] = (f, at, False), []
        for key, (place, result) in asked.items():
            if key in refused:
                refusals[place][:0] = refused[key]   # the newest first
                names[place[0]] = names_to_unfold(refused[key]) or names[place[0]]
            elif place not in found or key[0] not in ("ruled-out", "some"):
                found[place] = {"key": key, "lemma": lemmas.texts[key], "result": result}
    return found, broken, every, doubts


# ---------------------------------------------------------------- trying one more ensures

def proposal_lemmas(target, f, clause, cex, req, ens):
    """Keep the original contract in every goal. The proposal only adds a condition."""
    args = " ".join(p for p, _ in f.params)
    binds = "".join(f"({p} : {Ty(t).antt}) " for p, t in f.params)
    rt = Ty(f.ret)
    imports = ["from Prim.Native.Nat use ◌+◌, ◌-◌"]
    if has_slice(f):
        imports.append("from native.List use length, take, drop")
    imports += [f"abbrev couplet-extra : {binds}(result : {rt.antt}) → Type 0",
                f"couplet-extra {args} result = {clause}"]
    trial = Lemmas(target, [f], imports)
    head, names, parts = unique_head(f, "strong", req, extra=True)
    trial.add(("unique", f.name), head + each_part(parts, f"grind ({', '.join(names)})"))
    if rt.bound and "→" in clause:
        # "The longest match" is a promise about every other answer too. So hold each answer up against the other one.
        head, _, _ = unique_head(f, "maximal", req, extra=True)
        trial.add(("maximal", f.name), head + "omega (pr res_s (omega hs) (grind (hs)), "
                                               "ps res_r (omega hr) (grind (hr)))")

    at = cex["inputs"]
    actual = literal_args(f, at)
    unfold = "unfolding replicate\n" if has_slice(f) else ""
    r, s = (rt.literal(cex[k]) for k in ("r", "s"))
    trial.add(("exclude", f.name),
              f"pub couplet-exclude : couplet-extra {actual} ({r}) → couplet-extra {actual} ({s}) → ⊥\n"
              f"{unfold}couplet-exclude pr ps = grind (pr, ps)")

    # Look for an answer that still passes, too. A clause nothing can meet also rules out the loose pair.
    values = [cex["r"], cex["s"]]
    if rt.bound:
        for v in at.values():
            n = len(v) if isinstance(v, list) else v
            bound = 2**32 if f.ret == "usize" else rt.bound
            if type(n) is int and 0 <= n < bound and n not in values:
                values.append(n)
    for i, value in enumerate(values):
        literal = rt.literal(value)
        trial.add(("live", f.name, i),
                  f"pub couplet-live{i} {{𝓁}} : {ctx(f)} → ({ens_name(f)} ct cc {actual} ({literal})) × "
                  f"(couplet-extra {actual} ({literal}))\n"
                  f"{unfold}couplet-live{i} ct cc = ({proof_of(ens)}, grind)")
    return trial, values


def check_proposal(target, f, clause, entry, req, ens, run_all, run):
    """Try one more ensures clause. Does it rule out the loose pair, and does it leave at most one answer?"""
    result = {"ensures": clause, "case": "unknown", "uniqueness": "unknown"}
    if entry["verdict"] != "loose":
        return dict(result, why="no confirmed loose case to retry")
    trial, values = proposal_lemmas(target, f, clause, entry["counterexample"], req, ens)
    failed, broken = run_all(trial, "proposal")
    if broken:
        return dict(result, why="couldn't check the clause, see couplet-proposal.log")
    final = trial.without(failed)
    if not final.ranges:
        return dict(result, why="AnTT could not settle the proposal")
    ok, _, _, _ = run(final, "proposal-final")
    if not ok:
        return dict(result, why="the final proposal build failed")
    unique = any((k, f.name) in final.texts for k in ("unique", "maximal"))
    live = [i for i in range(len(values)) if ("live", f.name, i) in final.texts]
    if unique:
        result["uniqueness"] = "proved"
    if unique or ("exclude", f.name) in final.texts:
        result["case"] = "excluded"
    elif 0 in live and 1 in live:
        result.update(case="remains", uniqueness="refuted")
    if live:
        result["survivor"] = values[live[0]]
    return result


# ---------------------------------------------------------------- kept part of a loose contract

EXPR_CHARS = r"\w .(),:+*\-"
PROP_CHARS = "≡≢≤<≥>×⊎→"
KEEP_TYPES = ("ℕ", "Bool", "List ℕ")


def balanced_parens(text):
    depth = 0
    for ch in text:
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
            if depth < 0:
                return False
    return depth == 0


def keep_text_error(text):
    """Why this kept part is refused, or None. It goes straight into a lemma, so it has to be one plain value that
    uses `result`."""
    if not isinstance(text, str):
        return "kept part must be text"
    if "\n" in text or "\r" in text:
        return "kept part must fit on one line"
    text = text.strip()
    if not text:
        return "kept part is empty"
    if bad := BANNED.search(text):
        return f"kept part uses {bad[0]}"
    if "--" in text:
        return "kept part contains --"
    if bad := re.search(f"[^{EXPR_CHARS}]", text):
        if bad[0] in PROP_CHARS:
            return f"kept part must be a value, not a claim (found {bad[0]})"
        return f"kept part uses disallowed character {bad[0]!r}"
    if not balanced_parens(text):
        return "kept part has unbalanced brackets"
    if not re.search(r"(?<![\w-])result(?![\w-])", text):
        return "kept part must use result"
    return None


def keep_param_error(f, text):
    words = {"min"} | ({"length", "take", "drop", "replicate"} if has_slice(f) else set())
    for p, _ in f.params:
        if p == "result":
            return "parameter result clashes with the return value"
        if p in words and re.search(rf"(?<![\w.-]){re.escape(p)}(?![\w-])", text):
            return f"parameter {p} has the same name as an imported word"
    return None


def keep_imports(f, text=None, kept_type=None, with_hints=False, include_list=False):
    imports = ["from Prim.Native.Nat use min, ◌+◌, ◌-◌, ◌*◌"]
    if has_slice(f):
        imports.append("from native.List use length, take, drop" + (", get_or-take" if with_hints else ""))
    elif include_list:
        imports.append("from RattleGenerated.Prelude use List")
    if text is not None and kept_type is not None:
        args = " ".join(p for p, _ in f.params)
        binds = "".join(f"({p} : {Ty(t).antt}) " for p, t in f.params)
        lhs = f"couplet-kept {args} result" if args else "couplet-kept result"
        imports += [f"abbrev couplet-kept : {binds}(result : {Ty(f.ret).antt}) → {kept_type}",
                    f"{lhs} = {text}"]
    return imports


def take_hints(ens, f=None):
    """For each `take res_r (X)` in AnTT's ensures text, make get_or-take hints.
    If AnTT shortened the probe output with `…`, fall back to `take result (X)` in f's clauses."""
    def collect(text, var, rename=None):
        found = []
        pat = (re.compile(r"(?<![\w.-])(" + "|".join(re.escape(p) for p in rename) + r")(?![\w-])")
               if rename else None)
        for m in re.finditer(rf"\btake {var} \(", text):
            try:
                close = matching_close(text, m.end() - 1, "(", ")")
            except ValueError:
                continue
            expr = text[m.end():close]
            if "…" in expr or "\n" in expr or "\r" in expr or "--" in expr or BANNED.search(expr):
                continue
            if pat:
                expr = pat.sub(lambda hit: "in_" + hit[1], expr)
            for a, b in (("res_s", "res_r"), ("res_r", "res_s")):
                hint = f"get_or-take {a} ({expr}) {b} 0"
                if hint not in found:
                    found.append(hint)
        return found

    hints = collect(ens, "res_r")
    if "…" in ens and f is not None and getattr(f, "clauses_text", ""):
        names = [p for p, _ in f.params]
        for hint in collect(f.clauses_text, "result", names):
            if hint not in hints:
                hints.append(hint)
    return hints


def varies_samples(f, req, limit=27):
    """Sample inputs with pairs of in-range results (not required to meet ensures)."""
    samples = candidate_inputs(f, limit=limit, req=req)
    if ("most", "usize") in f.params:
        base = samples[0] if samples else {p: 0 for p, _ in f.params}
        large = dict(base, most=64)
        for p, t in f.params:
            if t == SLICE:
                large[p] = [0] * (large["most"] + 32)
        samples = [large] + [c for c in samples if c != large]
    rt = Ty(f.ret)
    bound = 2 ** 32 if f.ret == "usize" else rt.bound
    per_input = []
    for at in samples:
        if f.ret == "bool":
            pairs = [("false", "true")]
        elif f.ret == SLICE:
            pairs = [([], [0])]
        elif rt.bound:
            values = [0, 1]
            for v in at.values():
                if type(v) is int and 0 <= v < bound and v not in values:
                    values.append(v)
            pairs = [(0, v) for v in values[1:]]
        elif rt.fields:
            results = rt.samples()
            pairs = [(r, s) for i, r in enumerate(results) for s in results[i + 1:]]
        else:
            pairs = []
        if pairs:
            per_input.append((at, pairs))
    found = []
    half = (limit + 1) // 2
    for at, pairs in per_input[:half]:
        found.append((at, pairs[0][0], pairs[0][1]))
    for round_i in range(1, max((len(p) for _, p in per_input), default=0)):
        for at, pairs in per_input:
            if round_i < len(pairs) and len(found) < limit:
                found.append((at, pairs[round_i][0], pairs[round_i][1]))
    for at, pairs in per_input[half:]:
        if len(found) < limit:
            found.append((at, pairs[0][0], pairs[0][1]))
    return found


def varies_lemma(f, at, r, s, req_text, kept_type, tag):
    """AnTT checks that this input meets requires, both results fit in range, and couplet-kept differs.
    A kept part that is always the same, like `result - result`, would promise nothing."""
    args = literal_args(f, at)
    rt = Ty(f.ret)
    kr = f"couplet-kept {args} ({rt.literal(r)})" if args else f"couplet-kept ({rt.literal(r)})"
    ks = f"couplet-kept {args} ({rt.literal(s)})" if args else f"couplet-kept ({rt.literal(s)})"
    diff = "λ e. absurd (omega e)" if kept_type == "ℕ" else "λ e. grind (e)"
    parts = [(fact, "omega") for p, t in f.params for fact in Ty(t).real_ranges(at[p])]
    parts += [(fact, "omega") for v in (r, s) for fact in rt.real_ranges(v)]
    parts += [(f"{req_name(f)} ct cc {args}" if args else f"{req_name(f)} ct cc", proof_of(req_text)),
              (f"(◌≡◌ {{A = {kept_type}}} ({kr}) ({ks})) → ⊥", diff)]
    unfold = "unfolding replicate\n" if has_slice(f) else ""
    return (f"pub couplet-varies{tag}-{f.cname} {{𝓁}} : {ctx(f)} → "
            f"{' × '.join('(' + p + ')' for p, _ in parts)}\n"
            f"{unfold}"
            f"couplet-varies{tag}-{f.cname} ct cc = ({', '.join(q for _, q in parts)})")


def first_antt_error(failed, log_path):
    for blocks in failed.values():
        if blocks:
            return " ".join(blocks[0].splitlines()[0].split())[:160]
    if log_path.exists():
        for line in log_path.read_text().splitlines():
            if line.startswith("error"):
                return " ".join(line.split())[:160]
    return "AnTT rejected it"


def check_keep(target, f, text, req, ens, run_all, run, copy):
    """Two proofs, or the kept part is refused: any two allowed results agree on it, and it does depend on the
    result."""
    if err := keep_text_error(text):
        return {"ok": False, "why": err}
    text = text.strip()
    if err := keep_param_error(f, text):
        return {"ok": False, "why": err}
    args = " ".join(p for p, _ in f.params)
    binds = "".join(f"({p} : {Ty(t).antt}) " for p, t in f.params)
    type_label = f"keep-type-{f.cname}"
    type_trial = Lemmas(target, [f], keep_imports(f, include_list=True))
    for i, ty in enumerate(KEEP_TYPES):
        lhs = f"couplet-kept-{i} {args} result" if args else f"couplet-kept-{i} result"
        type_trial.add(("keep-type", f.name, i),
                       f"abbrev couplet-kept-{i} : {binds}(result : {Ty(f.ret).antt}) → {ty}\n{lhs} = {text}")
    failed, broken = run_all(type_trial, type_label)
    if broken == "timeout":
        return {"ok": False, "why": "over the 10 minute limit for one crate"}
    kept_type = None if broken else next((ty for i, ty in enumerate(KEEP_TYPES)
                                          if ("keep-type", f.name, i) not in failed), None)
    if kept_type is None:
        return {"ok": False, "why": "kept part doesn't type-check: " + first_antt_error(failed, copy / f"couplet-{type_label}.log")}

    hints = take_hints(ens, f)
    _, in_args, _, _ = inputs(f)
    kept_call = lambda r: f"couplet-kept {in_args} {r}" if in_args else f"couplet-kept {r}"
    kept_goal = f"{kept_call('res_r')} ≡ {kept_call('res_s')}"
    kept_defs = []
    head, names, _ = unique_head(f, "kept-omega", req, goal=kept_goal)
    kept_defs.append((("kept-omega", f.name), "omega", head + f"omega ({', '.join(names)})"))
    head, names, _ = unique_head(f, "kept-grind", req, goal=kept_goal)
    kept_defs.append((("kept-grind", f.name), "grind", head + f"grind ({', '.join(names)})"))
    if hints:
        head, names, _ = unique_head(f, "kept-hints", req, goal=kept_goal)
        kept_defs.append((("kept-hints", f.name), "grind with get_or-take", head + f"grind ({', '.join(names + hints)})"))

    samples = varies_samples(f, req)
    trial_label = f"keep-{f.cname}"
    trial = Lemmas(target, [f], keep_imports(f, text, kept_type, with_hints=bool(hints)))
    for key, _, lemma in kept_defs:
        trial.add(key, lemma)
    for k, (at, r, s) in enumerate(samples):
        trial.add(("varies", f.name, k), varies_lemma(f, at, r, s, req, kept_type, k))
    failed, broken = run_all(trial, trial_label)
    if broken == "timeout":
        return {"ok": False, "why": "over the 10 minute limit for one crate"}
    if broken:
        return {"ok": False, "why": "couldn't check the kept part: " + first_antt_error(failed, copy / f"couplet-{trial_label}.log")}

    won_kept = next(((key, strat, lemma) for key, strat, lemma in kept_defs if key not in failed), None)
    if won_kept is None:
        last_key = kept_defs[-1][0]
        detail = first_antt_error({last_key: failed.get(last_key, [])}, copy / f"couplet-{trial_label}.log")
        note = f", {len(hints)} hints" if hints else ", no hints"
        return {"ok": False, "why": f"couldn't prove the kept part stays fixed ({kept_defs[-1][1]}{note}: {detail})"}
    won_varies = next((k for k in range(len(samples)) if ("varies", f.name, k) not in failed), None)
    if won_varies is None:
        return {"ok": False, "why": "couldn't confirm the kept part depends on the result"}

    final_imports = keep_imports(f, text, kept_type, with_hints=(won_kept[0][0] == "kept-hints"))
    final_keep = Lemmas(target, [f], final_imports)
    final_keep.add(won_kept[0], won_kept[2])
    at, r, s = samples[won_varies]
    final_keep.add(("varies", f.name, won_varies), varies_lemma(f, at, r, s, req, kept_type, won_varies))
    ok, output, _, _ = run(final_keep, f"keep-final-{f.cname}")
    if not ok:
        why = ("over the 10 minute limit for one crate" if output.startswith("TIMEOUT")
               else "the final build for the kept part failed")
        return {"ok": False, "why": why}
    return {"ok": True, "keep": text, "type": kept_type, "strategy": won_kept[1]}


# ---------------------------------------------------------------- one crate

def check_crate(crate_dir, **options):
    """Check one crate, with its folder under work/ to itself. The options are those of check_held_crate."""
    crate_dir = (ROOT / crate_dir).resolve() if not Path(crate_dir).is_absolute() else Path(crate_dir)
    with only_run_in(work_name(crate_dir)):
        return check_held_crate(crate_dir, **options)


def check_held_crate(crate_dir, witness=True, log=lambda text: print(text, file=sys.stderr), private=False,
                     only=None, clause=None, ledger=None):
    """One crate, start to finish: read it, ask AnTT, decide, then build the winning proofs once more.
    What Couplet can't settle is DRAFT, never a pass."""
    target, root = crate_target(crate_dir), root_file(crate_dir)
    if root is None:
        return {"crate": str(module_path(crate_dir)), "error": "no src/lib.rt or src/main.rt", "functions": []}
    try:
        if why := unfollowed(crate_dir):
            raise ValueError(why)
        functions = read_crate(crate_dir, root, private)
    except (ValueError, IndexError) as error:
        return {"crate": str(module_path(crate_dir)), "target": target, "functions": [],
                "error": f"couldn't read the source ({error})"}
    copy_differs = asks_where(crate_dir)
    for f in functions:
        f.skip = f.skip or copy_differs
    if only is not None:
        functions = [f for f in functions if f.name == only]
        if len(functions) != 1:
            raise CoupletError(f"couplet: can't select {only}. Use its module path and --private for private functions.")
    checked = [f for f in functions if not f.skip]
    results = {f.name: {"function": f.name, "verdict": "unknown", "reason": "unsupported",
                        "why": "not checked: " + f.skip} for f in functions if f.skip}
    crate_name = target
    report = {"crate": str(module_path(crate_dir)), "target": target, "functions": []}
    if only is None:
        report["unread_public"] = unread_public(crate_dir, functions)
    if not checked:
        report["functions"] = list(results.values())
        return report

    copy = make_copy(crate_dir)
    files = contract_files(copy)   # before Couplet adds its own lines to src/
    couplet_file = copy / "proofs" / "Couplet.antt"
    deadline = time.time() + CRATE_LIMIT

    def run(lemmas, label):
        couplet_file.write_text(lemmas.text)
        ok, output, secs = bazel_build(copy, target, deadline - time.time())
        log(f"  {label}: {'ok' if ok else 'refused'} in {secs:.0f} s")
        (copy / f"couplet-{label}.log").write_text(output)
        (copy / f"couplet-{label}.antt").write_text(lemmas.text)
        errors = errors_by_line(output, "Couplet.antt")
        outside = [e for e in errors if not e[0].endswith("Couplet.antt")]
        return ok, output, errors, outside

    interrupted = {}

    def run_all(lemmas, label):
        failed, reason = collect_errors(lemmas, label)
        if reason:
            for _, _, key in lemmas.ranges:
                if key[0] == "fields":
                    for f in checked:
                        if key[1] in f.used_structs:
                            interrupted[f.name] = reason
                else:
                    interrupted[key[1]] = reason
        return failed, reason

    def collect_errors(lemmas, label):
        """One wrong lemma fails the whole build, so work out which ones AnTT refused. If its errors don't add up,
        Couplet uses none of them."""
        failed, round_ = {}, 1
        while True:
            ok, output, errors, outside = run(lemmas, label if round_ == 1 else f"{label}{round_}")
            if output.startswith("TIMEOUT"):
                return failed, "timeout"
            if outside:
                return failed, "build"
            if ok:
                return failed, None
            totals = [int(n) for n in re.findall(r"found (\d+) errors?", output)]
            expected = sum(totals)
            if not errors or not totals or expected < len(errors):
                return failed, "build"
            for _, line, block in errors:
                key = lemmas.key_at(line)
                if key is None:  # An import or another error outside the lemmas.
                    return failed, "build"
                seen = failed.setdefault(key, [])
                if block not in seen:
                    seen.append(block)
            if expected == len(errors) and (len({line for _, line, _ in errors}) > 1 or JUDGED.search(errors[0][2])):
                return failed, None
            # AnTT only prints so many errors, and it stops at a lemma it can't read, with that one error. Ask again about
            # every lemma it didn't mention: silence isn't a proof.
            lemmas = lemmas.without(failed)
            if not lemmas.ranges:
                return failed, None
            round_ += 1

    # 1. Probe: verify the types in Rattle, then ask what each contract computes to.
    orig_texts = {}
    probe_round = 0
    while True:
        type_info = write_type_checks(copy, checked, orig_texts)
        type_imports = [data["import"] for data in type_info.values()]
        lemmas = Lemmas(crate_name, checked, type_imports=type_imports)
        for f in checked:
            probe_lemmas(f, lemmas)
        label = "probe" if probe_round == 0 else f"probe{probe_round + 1}"
        ok, output, errors, outside = run(lemmas, label)
        bad_types, bad_files = type_check_failures(output, type_info, lemmas) if not ok else (set(), set())
        if bad_types or bad_files:
            dropped = set()
            # A wrong type also spoils the signatures that use it, so the types go first.
            for rel, ty in sorted(bad_types, key=lambda b: (isinstance(b[1], Function), str(b[0]), getattr(b[1], "name", b[1]))):
                whole = isinstance(ty, Function)
                why = ("Rattle says its signature isn't the one Couplet read" if whole else
                       f"Rattle says {ty} isn't the plain {ty} here" if ty in SUPPORTED
                       else f"Rattle says {ty} isn't the struct Couplet read")
                for f in checked:
                    if f is ty or not whole and f.file == rel and ty in f.used_types:
                        if f.name not in dropped:
                            results[f.name] = {"function": f.name, "verdict": "unknown", "reason": "unsupported",
                                               "why": "not checked: " + why}
                        dropped.add(f.name)
            for rel in sorted(bad_files):
                for f in checked:
                    if f.file == rel and f.name not in dropped:
                        results[f.name] = {"function": f.name, "verdict": "unknown", "reason": "unsupported",
                                           "why": "not checked: Rattle didn't find this file at the module Couplet read"}
                        dropped.add(f.name)
            if dropped:
                checked = [f for f in checked if f.name not in dropped]
                if not checked:
                    write_type_checks(copy, checked, orig_texts)
                    report["functions"] = [results[f.name] for f in functions]
                    return report
                probe_round += 1
                continue
        break
    # The probes are wrong on purpose, so AnTT must refuse them. A passing build means that this crate's
    # proofs aren't checked (as with `proved = False`), and then no lemma would mean anything.
    if outside or output.startswith("TIMEOUT") or ok:
        why = (f"the crate doesn't build; see why with: bazel build //{module_path(crate_dir)}:{target}" if outside else
               "over the 10 minute limit for one crate" if not ok else
               "its proofs aren't checked (the deliberately wrong probes passed)")
        for f in checked:
            results[f.name] = {"function": f.name, "verdict": "unknown", "why": why,
                               "reason": "timeout" if output.startswith("TIMEOUT") else "build"}
        report["functions"] = [results[f.name] for f in functions]
        report["log"] = str(copy / f"couplet-{label}.log")
        return report
    types = computed_types(output, lemmas, "Couplet.antt")
    unread = [f for f in checked if ("probe-ens", f.name) not in types or ("probe-req", f.name) not in types]
    if unread:
        # Every probe is wrong on purpose. One that AnTT never answered means the copy didn't get that far.
        antt = [b.split("\n")[0] for path, line, b in errors_by_line(output, "Couplet.antt") if path.endswith("Couplet.antt")
                and lemmas.key_at(line) and "computed as far as they go" not in b]
        first = next((line for line in output.splitlines() if line.startswith("ERROR")), "no AnTT answer")
        for f in checked:
            results[f.name] = {"function": f.name, "verdict": "unknown", "reason": "build",
                               "why": ("AnTT couldn't state the lemma: " + antt[0][:150]) if antt
                               else "the copy doesn't build: " + first[:160]}
        report["functions"] = [results[f.name] for f in functions]
        report["log"] = str(copy / f"couplet-{label}.log")
        return report
    shapes, contract_text = {}, {}
    for f in checked:
        # No refusal at all means the type is ⊥ already. A refusal we can't read leaves it unknown.
        ens = types.get(("probe-ens", f.name), "⊥")
        req = types.get(("probe-req", f.name), "⊥")
        shapes[f.name] = (req or "?", ens or "?", read_shape(ens))
        contract_text[f.name] = f"requires: {req}\nensures: {ens}"

    # 2. The real questions, all in one build. Can requires be met? Can ensures? Is there at most one result?
    check_structs = used_structs(checked)
    tried_inputs = {f.name: sample_inputs(f) for f in checked}   # a lemma's number is its place in this list
    lemmas = Lemmas(crate_name, checked, type_imports=type_imports)
    for name in check_structs:
        lemmas.add(("fields", name), fields_lemma(name))
    for f in checked:
        req, ens, shape = shapes[f.name]
        if not is_unit(req):
            lemmas.add(("vacuous", f.name), vacuous_lemma(f))
            lemmas.add(("vacuous-grind", f.name), vacuous_lemma(f, grind=True))
        for k, inputs in enumerate(tried_inputs[f.name]):
            lemmas.add(("impossible", f.name, k), impossible_lemma(f, inputs, req, k))
        lemmas.add(("unique", f.name), unique_omega(f, req))
        split = unique_split(f, shape, req)
        if split:
            lemmas.add(("unique-split", f.name), split)
        if uses_bool(f) or has_slice(f):
            lemmas.add(("unique-grind", f.name), unique_grind(f, req))
        leibniz = unique_leibniz(f, ens, req)
        if leibniz:
            lemmas.add(("unique-leibniz", f.name), leibniz)
    failed, broken = run_all(lemmas, "check")
    proved = set() if broken else {r[2] for r in lemmas.ranges if r[2] not in failed}
    bad_structs = {name for name in check_structs if ("fields", name) not in proved}
    bad_fields = lambda f: [s for s in f.used_structs if s in bad_structs]

    # 3. Calling a contract loose takes proof too. A counterexample is only a rumor until AnTT confirms it.
    candidates, sampled = {}, set()   # the pairs to try, and whose pairs don't come from omega
    for f in checked:
        if bad_fields(f):
            continue
        req, found = shapes[f.name][0], []
        for key in [("unique", f.name), ("unique-split", f.name)]:
            for block in failed.get(key, []):
                cex = counterexample(block, f)
                if cex and cex["r"] != cex["s"] and cex not in found:
                    found.append(cex)
        candidates[f.name] = found[:3]
        if not found:
            sampled.add(f.name)
            searched = searched_counterexamples(f, req=req)
            refusals = failed.get(("vacuous", f.name), []) + failed.get(("vacuous-grind", f.name), [])
            candidates[f.name] = searched + [cex for cex in plain_pairs(f, req, refusals) if cex not in searched]
    confirm = Lemmas(crate_name, checked)
    for f in checked:
        if bad_fields(f):
            continue
        req, ens, _ = shapes[f.name]
        if not any((kind, f.name) in proved for kind in ("unique", "unique-split", "unique-grind", "unique-leibniz")):
            for k, cex in enumerate(candidates[f.name]):
                confirm.add(("confirm", f.name, k), confirm_lemma(f, cex, req, ens, k))
    confirmed = set()
    if confirm.ranges:
        bad, broken = run_all(confirm, "confirm")
        if not broken:
            confirmed = {r[2] for r in confirm.ranges if r[2] not in bad}

    # 3b. Still undecided? Try the saved attempts, if there are any. Anyone can suggest a proof, but only AnTT's
    # answer counts.
    attempts, attempt_cex, accepted = {}, {}, set()
    undecided = [f for f in checked
                 if not bad_fields(f)
                 and not any((kind, f.name) in proved for kind in ("vacuous", "vacuous-grind", "unique", "unique-split", "unique-grind", "unique-leibniz"))
                 and not any(k[0] == "impossible" and k[1] == f.name for k in proved)
                 and not any(k[1] == f.name for k in confirmed)]
    for f in undecided:
        for n, a in enumerate(load_attempts(crate_dir, f), 1):
            if a["refused_before_build"]:
                log_attempt(crate_dir, f, n, a, "refused before building: " + a["refused_before_build"])
                continue
            attempts[(f, n)] = a
    imports = sorted({i for a in attempts.values() for i in a.get("imports", [])})
    if attempts:
        trial = Lemmas(crate_name, checked, imports)
        for (f, n), a in attempts.items():
            req, ens, _ = shapes[f.name]
            text, cex = attempt_lemma(f, a, n, req, ens)
            trial.add(("attempt", f.name, n), text)
            if cex:
                attempt_cex[(f.name, n)] = cex
        bad, broken = run_all(trial, "attempt")
        for (f, n), a in attempts.items():
            key = ("attempt", f.name, n)
            if broken:
                result = "not checked: the attempt build broke"
            elif key in bad:
                result = "refused by AnTT: " + bad[key][0].split("\n")[0][:200]
            else:
                result = "accepted by AnTT (still needs the final build)"
                accepted.add(key)
            log_attempt(crate_dir, f, n, a, result)
        attempt_texts = trial.texts

    # 3c. "At most one result" says little if requires allows no input. So each function that would be tight
    # needs one input that AnTT confirms is allowed, unless it has no requires at all.
    found_tight = [f for f in checked if not bad_fields(f) and (
        any((kind, f.name) in proved for kind in ("unique", "unique-split", "unique-grind", "unique-leibniz"))
        or any(k[1] == f.name and (f.name, k[2]) not in attempt_cex for k in accepted))]
    allowed, allowed_broken = {}, None
    trial = Lemmas(crate_name, checked)
    for f in found_tight:
        req, _, _ = shapes[f.name]
        if is_unit(req) and not f.has_requires:
            continue
        refusals = failed.get(("vacuous", f.name), []) + failed.get(("vacuous-grind", f.name), [])
        first = len(tried_inputs[f.name])
        tried_inputs[f.name] = tried_inputs[f.name] + allowed_inputs(f, req, refusals)
        for k, at in list(enumerate(tried_inputs[f.name]))[first:]:
            trial.add(("allowed", f.name, k), allowed_lemma(f, at, req, k))
            trial.add(("impossible", f.name, k), impossible_lemma(f, at, req, k))
    needs_input = {key[1] for _, _, key in trial.ranges}
    if trial.ranges:
        bad, allowed_broken = run_all(trial, "allowed")
        failed.update(bad)
        if not allowed_broken:
            for _, _, key in trial.ranges:
                if key not in bad and key[0] == "allowed":
                    allowed.setdefault(key[1], []).append(key)
                elif key not in bad:
                    proved.add(key)

    # 3d. "At most one result" is true of a contract that no result meets, too. And a result at one input says nothing about
    # the others. So AnTT has to find a result at every input tried, unless requires rules that input out. `#[total]`
    # isn't enough: Rattle accepts any contract for a body that always runs out of memory.
    places, names = {}, {}
    for f in found_tight:
        nothing_passes = any(k[0] in ("vacuous", "vacuous-grind", "impossible") and k[1] == f.name for k in proved)
        if nothing_passes or (f.name in needs_input and f.name not in allowed):
            continue
        attempt = next((a for (g, n), a in attempts.items() if g is f and ("attempt", f.name, n) in accepted), {})
        names[f.name] = attempt.get("unfolding", "")
        shown = allowed[f.name][0][2] if f.name in needs_input else 0
        inputs = tried_inputs[f.name]
        places.update({(f.name, k): (f, at, k == shown) for k, at in enumerate(inputs) if at not in inputs[k + 1:]})
    refusals = {(name, k): list(failed.get(("impossible", name, k), [])) for name, k in places}
    imports += USIZE_IMPORTS + EVERY_IMPORTS
    settled, settle_broken, every, doubts = settle_inputs(
        places, names, refusals, shapes, lambda: Lemmas(crate_name, checked, imports), run_all)

    # 4. Decide. A contract nobody can meet is caught before ONE-LINER, because "at most one result" is true of it too.
    # Then build once more with only the winning proofs. If that fails, every verdict here becomes DRAFT.
    final = Lemmas(crate_name, checked, imports, type_imports=type_imports)
    keep = {}
    for f in checked:
        req, ens, shape = shapes[f.name]
        both_full = probe_is_full(types.get(("probe-req", f.name))) and probe_is_full(types.get(("probe-ens", f.name)))
        entry = {"function": f.name, "contract": contract_text[f.name],
                 "hash": contract_hash(contract_text[f.name], f, files) if both_full else None}
        grind_name = "grind" if has_slice(f) else "grind (for bool)"
        impossible = [k for k in proved if k[0] == "impossible" and k[1] == f.name]
        bad_struct = bad_fields(f)
        if bad_struct:
            s = bad_struct[0]
            reason = interrupted.get(f.name, "build")
            if reason == "timeout":
                why = "over the 10 minute limit for one crate"
            else:
                blocks = failed.get(("fields", s), [])
                detail = blocks[0].split("\n")[0][:120] if blocks else "AnTT didn't confirm its field list"
                why = f"field list for {s} wasn't confirmed ({detail})"
            entry.update(verdict="unknown", reason=reason, why=why)
            keep[f.name] = []
        elif ("vacuous", f.name) in proved or ("vacuous-grind", f.name) in proved:
            kind, tactic = ("vacuous", "omega") if ("vacuous", f.name) in proved else ("vacuous-grind", "grind")
            entry.update(verdict="impossible", strategy=tactic, why="requires is contradictory: no input is allowed")
            keep[f.name] = [(kind, f.name)]
        elif impossible:
            k = sorted(impossible)[0]
            entry.update(verdict="impossible", strategy="omega",
                         why="no result meets ensures at this input", example=tried_inputs[f.name][k[2]])
            keep[f.name] = [k]
        elif nothing := [place for place, a in settled.items() if place[0] == f.name and a["key"][0] == "impossible-grind"]:
            entry.update(verdict="impossible", strategy="grind",
                         why="no result meets ensures at this input", example=places[nothing[0]][1])
            keep[f.name] = [settled[nothing[0]]["key"]]
        elif ("unique", f.name) in proved:
            entry.update(verdict="tight", strategy="omega")
            keep[f.name] = [("unique", f.name)]
        elif ("unique-split", f.name) in proved:
            entry.update(verdict="tight", strategy="split ⊎ + omega")
            keep[f.name] = [("unique-split", f.name)]
        elif ("unique-grind", f.name) in proved:
            entry.update(verdict="tight", strategy=grind_name)
            keep[f.name] = [("unique-grind", f.name)]
        elif ("unique-leibniz", f.name) in proved:
            entry.update(verdict="tight", strategy="Leibniz equality + " + ("grind" if uses_bool(f) else "omega"))
            keep[f.name] = [("unique-leibniz", f.name)]
        elif any(k[1] == f.name for k in accepted):
            key = sorted(k for k in accepted if k[1] == f.name)[0]
            a = attempts[(f, key[2])]
            by = f" ({a['author']})" if a.get("author") else ""
            if (f.name, key[2]) in attempt_cex:
                entry.update(verdict="loose", counterexample=attempt_cex[(f.name, key[2])],
                             strategy=f"counterexample from proof attempt {key[2]}{by}, confirmed by AnTT")
            else:
                entry.update(verdict="tight", strategy=f"proof attempt {key[2]}{by}, checked by AnTT")
            keep[f.name] = [key]
        else:
            done = sorted(k for k in confirmed if k[1] == f.name)
            if done:
                cex = candidates[f.name][done[0][2]]
                how = "sample inputs" if f.name in sampled else "omega counterexample"
                entry.update(verdict="loose", strategy=f"{how}, confirmed by grind",
                             counterexample=cex)
                keep[f.name] = [done[0]]
            else:
                reason = interrupted.get(f.name, "undecided")
                why = unknown_reason(failed, f)
                if reason == "timeout":
                    why = "over the 10 minute limit for one crate"
                elif reason == "build":
                    why = "a proof build failed without a complete answer"
                tried = [n for (g, n) in attempts if g is f]
                if tried and reason == "undecided":
                    why += f"; {len(tried)} proof attempt{'s' if len(tried) > 1 else ''} refused (see the attempt log)"
                entry.update(verdict="unknown", reason=reason, why=why)
                keep[f.name] = []
        if entry["verdict"] == "tight" and f.name in needs_input:
            if f.name in allowed:
                entry["allowed_input"] = tried_inputs[f.name][allowed[f.name][0][2]]
                keep[f.name].append(allowed[f.name][0])   # one is enough
            elif allowed_broken:
                entry.update(verdict="unknown", reason=allowed_broken,
                             why="over the 10 minute limit for one crate" if allowed_broken == "timeout"
                             else "the build that looks for an allowed input failed")
            else:
                entry.update(verdict="unknown", reason="no_input", allowed_input=None,
                             why="at most one result passes, but Couplet found no input that requires allows")
        if entry["verdict"] == "tight":
            mine = [place for place in places if place[0] == f.name and (places[place][2] or f.name not in every)]
            missing = [place for place in mine if place not in settled]
            if missing and settle_broken:
                entry.update(verdict="unknown", reason=settle_broken,
                             why="over the 10 minute limit for one crate" if settle_broken == "timeout"
                             else "the build that looks for a result that passes failed")
            elif f.name not in every and (far := out_of_reach(f, doubts[f.name])):
                entry.update(verdict="unknown", reason="no_answer",
                             why=f"at most one result passes, but maybe none does at {far}, and Couplet can't try that input")
            elif missing:
                at = places[missing[0]][1]
                entry.update(verdict="unknown", reason="no_answer", example=at,
                             why="at most one result passes, but Couplet found no result that does at " + shown_inputs(at))
            else:
                entry["answer"], = [{"inputs": places[place][1], "result": settled[place]["result"]}
                                    for place in mine if places[place][2]]
                keep[f.name] += [settled[place]["key"] for place in mine] + ([every[f.name]["key"]] if f.name in every else [])
        if entry["verdict"] in ("tight", "loose"):
            entry["existence"] = ("total and verified; " if f.total else "") + (
                "a result exists for every allowed input" if f.name in every and entry["verdict"] == "tight" else
                "a result confirmed at every allowed input tried, other inputs weren't checked" if entry["verdict"] == "tight"
                else "not refuted at sample inputs")
        entry["strategies"] = {
            "omega": "proved" if ("unique", f.name) in proved else "not proved",
            "split ⊎ + omega": ("proved" if ("unique-split", f.name) in proved else "not proved")
            if has_or(shape) else "no ⊎ to split"}
        tried = [n for (g, n) in attempts if g is f]
        if tried:
            entry["strategies"]["proof attempts"] = f"{sum(('attempt', f.name, n) in accepted for n in tried)} of {len(tried)} accepted"
        if uses_bool(f) or has_slice(f):
            entry["strategies"][grind_name] = "proved" if ("unique-grind", f.name) in proved else "not proved"
        results[f.name] = entry

    settled_texts = {a["key"]: a["lemma"] for a in [*settled.values(), *every.values()]}
    for name in check_structs:
        if name not in bad_structs:
            final.add(("fields", name), fields_lemma(name))
    for f in checked:
        req, ens, shape = shapes[f.name]
        for key in keep[f.name]:
            kind = key[0]
            if kind == "vacuous":
                final.add(key, vacuous_lemma(f))
            elif kind == "vacuous-grind":
                final.add(key, vacuous_lemma(f, grind=True))
            elif kind == "allowed":
                final.add(key, allowed_lemma(f, tried_inputs[f.name][key[2]], req, key[2]))
            elif kind == "impossible":
                final.add(key, impossible_lemma(f, tried_inputs[f.name][key[2]], req, key[2]))
            elif kind == "unique":
                final.add(key, unique_omega(f, req))
            elif kind == "unique-split":
                final.add(key, unique_split(f, shape, req))
            elif kind == "unique-grind":
                final.add(key, unique_grind(f, req))
            elif kind == "unique-leibniz":
                final.add(key, unique_leibniz(f, ens, req))
            elif kind == "confirm":
                final.add(key, confirm_lemma(f, candidates[f.name][key[2]], req, ens, key[2]))
            elif kind == "attempt":
                final.add(key, attempt_texts[key])
            elif key in settled_texts:
                final.add(key, settled_texts[key])
    ok, output, errors, outside = run(final, "final")
    report["final_build"] = "passed" if ok else "FAILED"
    for f in checked:
        for key in keep[f.name]:
            if key[0] == "attempt":
                log_attempt(crate_dir, f, key[2], attempts[(f, key[2])],
                            "final build passed: verdict stands" if ok else "final build FAILED: verdict dropped")
    if not ok:
        why = ("over the 10 minute limit for one crate" if output.startswith("TIMEOUT")
               else "the final build of the winning proofs failed")
        for f in checked:
            results[f.name] = {"function": f.name, "verdict": "unknown", "why": why,
                               "reason": "timeout" if output.startswith("TIMEOUT") else "build"}
    else:
        # AnTT shortened these contracts. Read them in full before hashing, or the ledger could miss a change.
        need_full = [f for f in checked
                     if not probe_is_full(types.get(("probe-req", f.name)))
                     or not probe_is_full(types.get(("probe-ens", f.name)))]
        if need_full:
            full_lemmas = Lemmas(crate_name, need_full)
            for f in need_full:
                full_lemmas.add(("full", f.name), full_contract_lemma(f))
            saved_interrupted = dict(interrupted)
            full_failed, full_broken = run_all(full_lemmas, "full")
            interrupted.clear()
            interrupted.update(saved_interrupted)
            for f in need_full:
                entry = results[f.name]
                key = ("full", f.name)
                if full_broken == "timeout":
                    text, err = None, "over the 10 minute limit for one crate"
                elif full_broken:
                    text, err = None, "the full-contract build failed"
                elif not full_failed.get(key):
                    text, err = None, "the hole did not fail, so AnTT didn't print the full contract"
                else:
                    text, err = full_contract_text(full_failed[key][0])
                if text is not None:
                    entry["contract"] = text
                    entry["hash"] = contract_hash(text, f, files)
                else:
                    entry["hash"] = None
                    entry["hash_error"] = " ".join(err.split())
        # The last test for COUPLET: write a body for each of the two answers, and let Rattle judge both.
        for f in checked:
            entry = results[f.name]
            if entry["verdict"] != "loose":
                continue
            bodies = build_witness(crate_dir, target, root, f, entry["counterexample"], log)
            if sorted(bodies.values()) != ["accepted", "accepted"]:
                entry.update(verdict="unknown", reason="build", why="Rattle couldn't verify both witness bodies")
            if witness:
                entry["witness"] = bodies
        if clause is not None:
            f, = checked
            req, ens, _ = shapes[f.name]
            report["proposal"] = check_proposal(target, f, clause, results[f.name], req, ens, run_all, run)
        if ledger is not None:
            keep_checks = {}
            for f in checked:
                entry = results[f.name]
                if entry["verdict"] != "loose":
                    continue
                item = ledger.get(f"{report['crate']}:{f.name}")
                if item and is_full_hash(entry.get("hash")) and item.get("hash") == entry["hash"] and "keep" in item:
                    req, ens, _ = shapes[f.name]
                    keep_checks[f"{report['crate']}:{f.name}"] = check_keep(
                        target, f, item["keep"], req, ens, run_all, run, copy)
            if keep_checks:
                report["_keep_checks"] = keep_checks

    report["functions"] = [results[f.name] for f in functions]
    return report


def unknown_reason(failed, f):
    blocks = failed.get(("unique", f.name), []) + failed.get(("unique-split", f.name), [])
    text = " ".join(blocks)
    if "limit" in text:
        return "a tactic hit its step limit"
    if "does not follow" in text:
        return "omega found no proof, and no counterexample it printed held up"
    if blocks:
        return "AnTT refused the lemma: " + blocks[0].split("\n")[0][:120]
    return "no strategy applied"


# ---------------------------------------------------------------- proof attempts for DRAFT

# Words that skip a proof, or look like they might. An attempt that uses one is refused before it's built.
# A comment mark is here too: a lemma inside a comment gives no error, so it would pass for a proved one.
BANNED = re.compile(r"unproved|axiom|postulate|proved\s*=\s*false|believe|sorry|admit|trust|\?|\{!|\{-|-\}", re.I)
# A name on an `unfolding` line. Never two dashes in a row, since those can start a comment.
NAME = r"[A-Za-z][A-Za-z0-9_]*([.-][A-Za-z0-9_]+)*"


def valid_bytes(value):
    return isinstance(value, list) and all(type(b) is int and 0 <= b < 256 for b in value)


def has_values(names, value):
    """Whether an attempt gives each of these names a value of its type, and nothing more. The report prints them all."""
    return isinstance(value, dict) and value.keys() == dict(names).keys() and all(is_value(t, value[n]) for n, t in names)


def is_value(rust, value):
    """Whether a value from an attempts file has the shape of this type. AnTT checks its size."""
    ty = Ty(rust)
    if ty.fields:
        return has_values(ty.fields, value)
    return valid_bytes(value) if rust == SLICE else type(value) is (bool if rust == "bool" else int)


def refused_attempt(a, f=None):
    """Why this attempt is refused before it's built, or None."""
    if f and a.get("kind") == "counterexample" and has_slice(f):
        if f.ret == SLICE and (not all(valid_bytes(a.get(k)) for k in ("r", "s")) or a["r"] == a["s"]):
            return "slice results need two different lists of bytes"
        inputs = a["inputs"] if isinstance(a.get("inputs"), dict) else {}
        for name, ty in f.params:
            if ty == SLICE and not valid_bytes(inputs.get(name)):
                return f"{name} needs a list of bytes"
    if f and a.get("kind") == "counterexample":
        if not has_values(f.params, a.get("inputs")) or not all(is_value(f.ret, a.get(k)) for k in ("r", "s")):
            return "a counterexample needs the function's inputs, r and s, each with a value of its type and nothing more"
    elif f and "body" not in a:
        return "it has no body"
    if not isinstance(a.get("author", ""), str) or not a.get("author", "").isprintable():
        return "author has to be one line of plain text"
    imports = a.get("imports", [])
    if not isinstance(imports, list) or not all(
        isinstance(i, str) and re.fullmatch(r"from [A-Za-z0-9_.]+ use [^\r\n]+", i) for i in imports
    ):
        return "an import isn't a plain `from .. use ..` line"
    for part in [a.get("body", ""), a.get("unfolding", ""), *imports]:
        if not isinstance(part, str) or len(part.splitlines()) > 1 or "\r" in part or "\n" in part:
            return "each proof body, unfolding and import must fit on one line"
        if bad := BANNED.search(part):
            return f"uses {bad[0]}"
    if a.get("unfolding") and not re.fullmatch(f"{NAME}( {NAME})*", a["unfolding"]):
        return "unfolding takes only names, made of letters, digits, _, - and dots, with one space between two names"
    return None


def load_attempts(crate_dir, f):
    """The attempts written for this function, in attempts/<crate>/<contract name>.toml: at most
    ATTEMPT_LIMIT. Each is a body for Couplet's own uniqueness statement, or a counterexample that
    Couplet's own confirm lemma checks. An attempt can't change what is being proved."""
    import tomllib
    path = ATTEMPTS / re.sub(r"[^A-Za-z0-9_]", "_", str(module_path(crate_dir))) / f"{f.cname}.toml"
    if not path.exists():
        return []
    try:
        attempts = tomllib.loads(path.read_text(encoding="utf-8")).get("attempt", [])
    except (tomllib.TOMLDecodeError, UnicodeError) as error:
        raise CoupletError(f"couplet: can't read {path}: {str(error).splitlines()[0]}") from error
    if not isinstance(attempts, list) or not all(isinstance(a, dict) for a in attempts):
        raise CoupletError(f"couplet: {path} needs each attempt under [[attempt]]")
    found = []
    for a in attempts[:ATTEMPT_LIMIT]:
        a["refused_before_build"] = refused_attempt(a, f)
        found.append(a)
    return found


def attempt_lemma(f, a, n, req, ens):
    if a.get("kind") == "counterexample":
        def value(v):
            return {k: value(x) for k, x in v.items()} if isinstance(v, dict) else ("true" if v is True else "false" if v is False else v)
        cex = {"inputs": value(a["inputs"]), "r": value(a["r"]), "s": value(a["s"])}
        return confirm_lemma(f, cex, req, ens, f"-attempt{n}", a.get("unfolding", "")), cex
    head, _, _ = unique_head(f, f"attempt{n}", req)
    statement, clause = head.split("\n", 1)
    unfolding = f"\nunfolding {a['unfolding']}" if a.get("unfolding") else ""
    return f"{statement}{unfolding}\n{clause}{a['body'].strip()}", None


def log_attempt(crate_dir, f, n, a, result):
    ATTEMPT_LOG.parent.mkdir(exist_ok=True)
    with ATTEMPT_LOG.open("a") as out:
        out.write(json.dumps({"time": time.strftime("%Y-%m-%d %H:%M"), "crate": str(module_path(crate_dir)),
                              "function": f.name, "attempt": n, "kind": a.get("kind", "unique"),
                              **({"author": a["author"]} if a.get("author") else {}), "result": result},
                             ensure_ascii=False, default=str) + "\n")   # str: TOML has dates, JSON doesn't


# ---------------------------------------------------------------- witnesses for COUPLET

def witness_proof(output, target, f):
    """Rattle names any return goal its default tactic missed. Retry with literal lists unfolded."""
    pattern = rf"from Rattle\.{re.escape(target)}\.crate\.needs use ({f.cname}-returns[-\w]*)-goal\s*$"
    goals = sorted(set(re.findall(pattern, output, re.MULTILINE)))
    if not goals or not has_slice(f):
        return ""
    proof = "from native.List use replicate\n"
    for goal in goals:
        proof += (f"from Rattle.{target}.crate.needs use {goal}-goal\n"
                  f"pub {goal} {{𝓁}} : {goal}-goal {{𝓁}}\n"
                  f"unfolding replicate\n{goal} known = grind_qf\n")
    return proof


def build_witness(crate_dir, target, root, f, cex, log):
    """Two bodies that differ only at the counterexample input: one returns r, one s.
    If Rattle verifies both, the contract really allows two results there."""
    EVIDENCE.mkdir(parents=True, exist_ok=True)
    def equal(name, rust, value):
        ty = Ty(rust)
        if ty.fields:
            return [c for fl, t in ty.fields for c in equal(f"{name}.{fl}", t, value[fl])]
        return [f"{name} == {value}"]
    named = [(p, t) for p, t in f.params if p not in f.unnamed]
    test = " && ".join(c for p, t in named if t != SLICE for c in equal(p, t, cex["inputs"][p]))
    rt = Ty(f.ret)
    outcome = {}
    for which in ["r", "s"]:
        copy = make_copy(crate_dir, f"__witness_{f.cname}_{which}")
        source = (copy / "src" / f.file).read_text()
        value = cex[which]
        literal = rt.rust_literal(value)
        if f.ret == SLICE:
            # A returned slice has to be borrowed from somewhere. If an input starts with these bytes, borrow it there.
            source_name = next((p for p, t in named if t == SLICE and cex["inputs"][p][:len(value)] == value), None)
            literal = f"{source_name}.split_at({len(value)}).0" if source_name else f"&{value}"
        patch = f" return {literal};"
        if test or not named:
            patch = f" if {test or 'true'} {{{patch} }}"
        # Match the slice with a pattern: it checks length and bytes at once, and keeps `len` out of the proof.
        for p, t in named:
            if t == SLICE:
                patch = f" if let {cex['inputs'][p]} = {p} {{{patch} }}"
        patched = source[:f.body_open + 1] + patch + source[f.body_open + 1:]
        (copy / "src" / f.file).write_text(patched)
        proof_file = copy / "proofs" / "Couplet.antt"
        header = "from RattleGenerated.Prelude use ThisTarget\nmod Couplet ⦃this_target : ThisTarget⦄ where\n"
        proof_file.write_text(header)
        ok, output, secs = bazel_build(copy, target)
        proof = "" if ok else witness_proof(output, target, f)
        if proof:
            proof_file.write_text(header + proof)
            ok, output, retry = bazel_build(copy, target)
            secs += retry
        shown = show_value(cex[which])
        log(f"  witness {f.name} returning {shown}: {'accepted' if ok else 'refused'} in {secs:.0f} s")
        name = f"{re.sub(r'[^A-Za-z0-9_]', '_', str(module_path(crate_dir)))}__{f.cname}__returns_{which}"
        (EVIDENCE / f"{name}.rt").write_text(patched)
        if proof:
            (EVIDENCE / f"{name}.antt").write_text(header + proof)
        tail = "\n".join(output.strip().splitlines()[-15:])
        (EVIDENCE / f"{name}.log").write_text(tail + "\n")
        outcome[shown] = "accepted" if ok else "refused"
        shutil.rmtree(copy)   # the real crate was never touched; drop the patched copy
    return outcome


# ---------------------------------------------------------------- ledger

def load_ledger():
    ledger = json.loads(LEDGER.read_text()) if LEDGER.exists() else {}
    if not isinstance(ledger, dict):
        raise CoupletError(f"couplet: {LEDGER} isn't a list of accepted functions")
    for key, item in ledger.items():
        if not isinstance(item, dict) or not isinstance(item.get("reason"), str):
            raise CoupletError(f"couplet: in {LEDGER}, {key} has no reason. Accept it again with --reason.")
    return ledger


def apply_ledger(report, ledger=None):
    """Turn an accepted COUPLET into FREE VERSE, but only while its contract is the one that was accepted.
    If it changed, or can't be read in full, or an older Couplet saved it, it shows REVISED. If its kept part
    no longer proves, it stays a COUPLET."""
    ledger = load_ledger() if ledger is None else ledger
    keep_checks = report.pop("_keep_checks", {})
    for entry in report["functions"]:
        key = f"{report['crate']}:{entry['function']}"
        if key in ledger and entry.get("verdict") == "loose":
            item = ledger[key]
            stored = item.get("hash")
            current = entry.get("hash")
            if not is_full_hash(current):
                entry["verdict"] = "changed"
                reason = entry.get("hash_error") or "the full contract couldn't be read"
                entry["why"] = f"the full contract couldn't be read ({reason}); not FREE VERSE"
            elif not is_full_hash(stored):
                entry["verdict"] = "changed"
                entry["why"] = (f"it was saved by an older Couplet that hashed less; "
                                f"run `couplet accept {entry['function']} --reason ...` again")
            elif stored != current:
                entry["verdict"] = "changed"
                same = item.get("contract") == entry.get("contract")
                entry["why"] = (f"{'a file the contract can depend on' if same else 'the contract'} changed since it was accepted "
                                f"({item['reason']}){', though its own text did not' if same else ''}; "
                                f"run `couplet accept {entry['function']} --reason ...` again if it is still meant to be loose")
            elif "keep" in item:
                checked = keep_checks.get(key)
                if checked and checked["ok"]:
                    entry["verdict"] = "accepted"
                    entry["why"] = item["reason"]
                    entry["keep"] = checked["keep"]
                else:
                    why = "kept part must be text" if not isinstance(item["keep"], str) else (
                        checked["why"] if checked else "kept part was not checked")
                    entry["keep_error"] = why
            else:
                entry["verdict"] = "accepted"
                entry["why"] = item["reason"]


def accept(fn, reason, keep=None):
    """Save a COUPLET as loose on purpose, with a reason. Couplet won't accept a contract it couldn't read in full."""
    if not LAST_RUN.exists():
        raise CoupletError("run `couplet check` first")
    last = json.loads(LAST_RUN.read_text())
    # CRATE:NAME uses one colon; NAME itself may hold `::`, as in `inner::half`.
    single = re.search(r"(?<!:):(?!:)", fn)
    crate_hint, name = (fn[:single.start()], fn[single.end():]) if single else ("", fn)
    matches = [(r["crate"], e) for r in last for e in r["functions"]
               if e["function"] == name and (not crate_hint or r["crate"].endswith(crate_hint))]
    if not matches:
        raise CoupletError(f"{fn} wasn't in the last check")
    if len(matches) > 1:
        raise CoupletError(f"{fn} is in several crates; write CRATE:{name}, e.g. " +
                         ", ".join(f"{c}:{name}" for c, _ in matches))
    crate, entry = matches[0]
    if entry.get("verdict") not in ("loose", "changed", "accepted"):
        raise CoupletError(f"{fn} is {entry.get('verdict')}, not loose, so there is nothing to accept")
    if entry.get("hash_error"):
        raise CoupletError(f"couldn't read the full contract for {crate}:{name} ({entry['hash_error']})")
    if "hash" in entry and entry["hash"] is None:
        raise CoupletError(f"couldn't read the full contract for {crate}:{name}")
    if not is_full_hash(entry.get("hash")):
        raise CoupletError("run `couplet check` first")
    keep_text = None
    if keep is not None:
        if err := keep_text_error(keep):
            raise CoupletError(f"couplet: {err}")
        require_bazel()
        keep_text = keep.strip()
        # Check it again now. The last check may be old, and the kept part has to be proved before it's saved.
        report = check_crate(find_crate(crate), witness=False, log=lambda _: None, private=True, only=name,
                             ledger={f"{crate}:{name}": {"hash": entry["hash"], "keep": keep_text}})
        if report.get("error") or not report["functions"]:
            why = report.get("error") or f"couldn't check {crate}:{name}"
            raise CoupletError(f"couplet: {why}")
        fresh = report["functions"][0]
        if fresh.get("hash_error") or not is_full_hash(fresh.get("hash")):
            why = fresh.get("hash_error") or "no full contract hash"
            raise CoupletError(f"couldn't read the full contract for {crate}:{name} ({why})")
        if fresh["hash"] != entry["hash"]:
            raise CoupletError(f"couplet: {crate}:{name} changed since the last check; run `couplet check` first")
        if fresh.get("verdict") != "loose":
            why = fresh.get("why")
            raise CoupletError(f"couplet: {crate}:{name} is {fresh.get('verdict')}, not loose"
                               + (f" ({why})" if why else ""))
        checked = report.pop("_keep_checks", {}).get(f"{crate}:{name}")
        if not checked or not checked["ok"]:
            raise CoupletError(f"couplet: {checked['why'] if checked else 'kept part was not checked'}")
        entry = fresh
        keep_text = checked["keep"]
    ledger = load_ledger()
    item = {"hash": entry["hash"], "contract": entry["contract"],
            "counterexample": entry.get("counterexample"), "reason": reason,
            "accepted": time.strftime("%Y-%m-%d %H:%M")}
    if keep_text is not None:
        item["keep"] = keep_text
    ledger[f"{crate}:{name}"] = item
    LEDGER.write_text(json.dumps(ledger, indent=2, ensure_ascii=False) + "\n")
    suffix = f" (keeps {keep_text})" if keep_text is not None else ""
    print(visible(f"accepted {crate}:{name}: {reason}{suffix}"))


# ---------------------------------------------------------------- output

__version__ = "0.7.0"

# plain key: (poetic name, plain name, default color). Listed worst first, the order of the report.
VERDICTS = {
    "impossible": ("WRITER'S BLOCK", "impossible", "#e5534b"),   # red
    "loose":      ("COUPLET", "loose", "#e0a030"),               # amber
    "changed":    ("REVISED", "changed", "#e8d44d"),             # yellow
    "unknown":    ("DRAFT", "unknown", "#8b8b8b"),               # grey
    "accepted":   ("FREE VERSE", "accepted", "#b9a3e3"),         # soft purple
    "tight":      ("ONE-LINER", "tight", "#57ab5a"),             # green
}


def load_settings(plain_flag):
    """couplet.toml, from the current folder or beside this script. `--plain` wins."""
    import tomllib
    settings = {"plain": False, "colors": {}}
    for place in [Path.cwd() / "couplet.toml", HERE / "couplet.toml"]:
        if place.exists():
            try:
                found = tomllib.loads(place.read_text(encoding="utf-8"))
            except (tomllib.TOMLDecodeError, UnicodeError) as error:
                raise CoupletError(f"couplet: can't read {place}: {str(error).splitlines()[0]}") from error
            plain, colors = found.get("plain", False), found.get("colors", {})
            if not isinstance(plain, bool):
                raise CoupletError(f"couplet: {place} needs true or false for plain")
            if not isinstance(colors, dict) or not all(
                isinstance(value, str) and re.fullmatch(r"#?[0-9a-fA-F]{6}", value) for value in colors.values()
            ):
                raise CoupletError(f"couplet: use [colors] with values like \"#ff0000\" in {place}")
            settings.update(plain=plain, colors=colors)
            break
    if plain_flag:
        settings["plain"] = True
    return settings


def color_for(key, settings):
    """The color for a verdict: couplet.toml may name it by its poetic or plain name."""
    poetic, plain, default = VERDICTS[key]
    colors = settings["colors"]
    for name in [key, plain, poetic.lower(), poetic]:
        if name in colors:
            return colors[name]
    return default


def paint(text, hex_color, use_color):
    if not use_color:
        return text
    r, g, b = (int(hex_color.lstrip("#")[i:i + 2], 16) for i in (0, 2, 4))
    return f"\x1b[1;38;2;{r};{g};{b}m{text}\x1b[0m"


def visible(text):
    """Text from a ledger or a crate, safe to print. A line break in it could print a made-up row, and a terminal code
    could hide a real one. So those show as \\n or \\x1b."""
    return "".join(c if c.isprintable() else c.encode("unicode_escape").decode() for c in text)


def show_value(v):
    if isinstance(v, dict):
        return "{" + ", ".join(f"{k}: {show_value(x)}" for k, x in v.items()) + "}"
    return str(v)


def shown_inputs(at):
    return " ".join(f"{name}={show_value(value)}" for name, value in at.items()) or "(no inputs)"


def detail_of(e):
    if e["verdict"] == "unknown":
        return f"{e['reason']}: {e['why']}"
    if "counterexample" in e:
        c = e["counterexample"]
        text = f"{shown_inputs(c['inputs'])} → both {show_value(c['r'])} and {show_value(c['s'])} pass"
        if "witness" in e:
            accepted = [v for v, ok in e["witness"].items() if ok == "accepted"]
            text += f"; Rattle verified bodies returning {' and '.join(accepted)}" if len(accepted) == 2 \
                else "; witness bodies: " + ", ".join(f"{v} {ok}" for v, ok in e["witness"].items())
        if e["verdict"] == "accepted" and "keep" in e:
            text += f" (keeps {e['keep']}; {e['why']})"
        elif e["verdict"] in ("accepted", "changed"):
            text += f" ({e['why']})"
        elif e["verdict"] == "loose" and "keep_error" in e:
            text += f" (kept part wasn't proved: {e['keep_error']})"
        return text
    if "example" in e:
        return f"{shown_inputs(e['example'])} → {e['why']}"
    if e["verdict"] == "tight":
        some = "weren't checked" in e.get("existence", "")
        return f"proved by {e['strategy']}" + "; a result exists at the inputs tried, others weren't checked" * some
    return e.get("why", "")


def show(reports, settings):
    use_color = sys.stdout.isatty() and not os.environ.get("NO_COLOR")
    plain = settings["plain"]
    rows = []
    for r in reports:
        crate = r["crate"].rsplit("/", 1)[-1]
        for e in r["functions"]:
            rows.append((list(VERDICTS).index(e["verdict"]), visible(f"{crate}::{e['function']}"), e))
    rows.sort(key=lambda row: (row[0], row[1]))
    total = len(rows)
    print(f"couplet {__version__}: {total} function{'s' * (total != 1)} in {len(reports)} crate{'s' * (len(reports) != 1)}")
    for r in reports:
        if "error" in r:
            print(visible(f"{r['crate']}: {r['error']}"))
        elif "skipped" in r:
            print(visible(f"{r['crate']}: {r['skipped']}"))
        elif not r["functions"]:
            print(visible(f"{r['crate']}: no functions selected."))
    if rows:
        show_rows(rows, settings, use_color, plain)
    for r in reports:
        if n := r.get("unread_public"):
            print(visible(r["crate"].rsplit("/", 1)[-1]) + f": {n} public function{'s' * (n != 1)} not read, so not checked "
                  "(in a mod block, a trait, an impl that is generic or of a trait, a file the crate doesn't declare, or maybe a macro)")


def show_rows(rows, settings, use_color, plain):
    print()
    name_width = max([len(name) for _, name, _ in rows] + [0])
    label = lambda key: VERDICTS[key][1] if plain else VERDICTS[key][0]
    verdict_width = max(len(label(k)) for k in VERDICTS)
    for _, name, e in rows:
        word = label(e["verdict"]).ljust(verdict_width)
        print(f"  {name.ljust(name_width)}  {paint(word, color_for(e['verdict'], settings), use_color)}  {visible(detail_of(e))}")
    counts = [(k, sum(1 for _, _, e in rows if e["verdict"] == k)) for k in VERDICTS]
    print()
    print(", ".join(paint(f"{n} {label(k).lower()}", color_for(k, settings), use_color) for k, n in counts if n))


def exit_code(reports, no_fail=False):
    if any("error" in r or "skipped" in r for r in reports):
        return 2
    if no_fail:
        return 0
    verdicts = {e["verdict"] for r in reports for e in r["functions"]}
    if verdicts & {"unknown", "impossible"} or any(r.get("unread_public") for r in reports):
        return 2
    if verdicts & {"loose", "changed"}:
        return 1
    return 0


def print_json(reports, code, **extra):
    data = {"schema_version": 1, "version": __version__, "exit_code": code, "crates": reports, **extra}
    text = json.dumps(data, indent=2, ensure_ascii=False)
    # The same data to a program, but a terminal code in it shows as \\u001b.
    print("".join(c if c.isprintable() or c == "\n" else json.dumps(c)[1:-1] for c in text))


def strengthen(args):
    clause = args.ensures.strip()
    if not clause or not re.fullmatch(f"[{EXPR_CHARS}{PROP_CHARS}]+", clause) or "--" in clause or BANNED.search(clause):
        raise CoupletError("couplet: give --ensures one plain AnTT expression on one line")
    report = check_crate(find_crate(args.crate), private=args.private, only=args.fn, clause=clause)
    for entry in report["functions"]:
        entry["name"] = VERDICTS[entry["verdict"]][0]
    proposal = report.setdefault("proposal", {"ensures": clause, "case": "unknown", "uniqueness": "unknown",
                                              "why": "couldn't check the original contract"})
    code = 2
    if proposal["case"] == "remains":
        code = 1
    elif proposal["uniqueness"] == "proved" and "survivor" in proposal:
        code = 0
    if args.json:
        print_json([report], code)
    else:
        print("Original contract")
        show([report], load_settings(args.plain))
        print(f"\nAdded ensures {{ {clause} }}")
        print(f"Original pair {proposal['case']}. Uniqueness {proposal['uniqueness']}.")
        if "why" in proposal:
            print(proposal["why"])
        elif "survivor" in proposal:
            print(f"At this input, {show_value(proposal['survivor'])} passes.")
        else:
            print("No result confirmed at this input.")
        print("The body was checked only against the original contract.")
    return code


def main():
    parser = argparse.ArgumentParser(prog="couplet", description=__doc__.split("\n\n")[0])
    parser.add_argument("--version", action="version", version=f"couplet {__version__}")
    sub = parser.add_subparsers(dest="command", required=True)
    check = sub.add_parser("check", help="check each pub function's contract")
    check.add_argument("crates", nargs="+", help="crate folders: from here, from Couplet's folder, from rattle/, or absolute")
    check.add_argument("--no-witness", action="store_true", help="hide witness details in the report")
    check.add_argument("--private", action="store_true", help="include private functions and methods")
    check.add_argument("--no-fail", action="store_true", help="exit 0 for any verdict, still fail on errors or skipped crates")
    check.add_argument("--plain", action="store_true", help="plain verdict names: tight, loose, unknown...")
    check.add_argument("--json", action="store_true", help="print machine-readable JSON instead of the table")
    strong = sub.add_parser("strengthen", help="test one more ensures clause against a loose contract")
    strong.add_argument("crate")
    strong.add_argument("fn", help="function name, including any module path")
    strong.add_argument("--ensures", required=True, help="one extra AnTT condition using the parameters and result")
    strong.add_argument("--private", action="store_true", help="include private functions and methods")
    strong.add_argument("--plain", action="store_true", help="use plain verdict names")
    strong.add_argument("--json", action="store_true", help="include the proposal in a JSON report")
    acc = sub.add_parser("accept", help="mark a loose function as loose on purpose")
    acc.add_argument("fn", help="the function's name, or CRATE:NAME")
    acc.add_argument("--reason", required=True)
    acc.add_argument("--keep", help="one line of AnTT naming the part of the answer that must stay fixed")
    args = parser.parse_args()

    if args.command == "accept":
        accept(args.fn, args.reason, args.keep)
        return
    try:
        return run_check(args)
    except (CoupletError, OSError, UnicodeError, json.JSONDecodeError) as error:
        if args.json:
            print_json([], 2, error=str(error))
        raise


def require_bazel():
    if not (ROOT / "bazel" / "rules.bzl").exists():
        raise CoupletError(f"couplet: no Rattle checkout around {HERE}. Clone Couplet into rattle/playground/couplet "
                         "of a built Rattle checkout (see Install in the README).")
    if not shutil.which("bazel"):
        raise CoupletError("couplet: bazel isn't on your PATH. Install bazelisk (it runs as `bazel`), then try again.")


def run_check(args):
    require_bazel()
    if args.command == "strengthen":
        return strengthen(args)
    crates = [(arg, find_crate(arg)) for arg in args.crates]
    settings = load_settings(args.plain)
    ledger = load_ledger()
    WORK.mkdir(exist_ok=True)
    REPORTS.mkdir(parents=True, exist_ok=True)
    log = lambda text: print(visible(text), file=sys.stderr)   # progress goes to stderr, results to stdout
    reports = []
    batch_start = time.time()
    for crate, crate_dir in crates:
        if time.time() - batch_start > BATCH_LIMIT:
            log(f"{crate}: not started, the run is near 30 minutes")
            reports.append({"crate": crate, "functions": [], "skipped": "not started: the run was near 30 minutes"})
            continue
        log(f"{crate}:")
        start = time.time()
        report = check_crate(crate_dir, witness=not args.no_witness, log=log, private=args.private, ledger=ledger)
        report["seconds"] = round(time.time() - start)
        apply_ledger(report, ledger)
        for entry in report["functions"]:
            entry["name"] = VERDICTS[entry["verdict"]][0]
        reports.append(report)
        name = re.sub(r"[^A-Za-z0-9_]", "_", report["crate"])
        (REPORTS / f"{name}.json").write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n")
    LAST_RUN.write_text(json.dumps(reports, indent=2, ensure_ascii=False) + "\n")
    code = exit_code(reports, args.no_fail)
    if args.json:
        print_json(reports, code)
    else:
        show(reports, settings)
    return code


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (CoupletError, OSError, UnicodeError, json.JSONDecodeError) as error:
        print(visible(str(error)), file=sys.stderr)
        sys.exit(2)
    except KeyboardInterrupt:
        print("couplet: stopped.", file=sys.stderr)
        sys.exit(130)
