#!/usr/bin/env python3
"""Couplet: checks how strong a Rattle function's `ensures` contract is.

For each pub function, it asks AnTT one question: can two different results both meet the
contract for the same input? It never edits the crate: it works on a copy under work/.

    couplet skim <crate>...                  a quick look first, what it finds is only likely
    couplet check <crate>...                 verdicts for each crate, which is a folder
    couplet read <crate> <fn> [--at x=3 y=9]  what one contract allows and refuses, by example
    couplet compare <old> <new>              whether a new version still promises what the old one did
    couplet strengthen <crate> <fn> --ensures EXPR    try one more clause against a loose case
    couplet accept <fn> --reason "..." [--keep EXPR]  mark a loose function (a COUPLET) as loose on purpose
"""

import argparse
import ast
import contextlib
import fcntl
import hashlib
import io
import itertools
import json
import math
import os
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import threading
import time
import traceback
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
WIDTHS = {"u8": 8, "u16": 16, "u32": 32, "u64": 64, "u128": 128, "usize": 64}
# Signed ones. A clause sees them as ℤ, which has two cases: `pos n` is n, and `negsuc n` is -(n + 1). Couplet treats them like
# an enum with those two. What a case of i32 holds is a number below 2^31, and Couplet calls that type "<i32".
SIGNED = {"i8": 8, "i16": 16, "i32": 32, "i64": 64, "i128": 128, "isize": 64}
TEXTS = {"&str", "String"}   # a clause sees the bytes of a text
SLICE = "&[u8]"
SLICE_LIMIT = 96    # bytes: room for a 64-byte zlib match and 32 more
SUPPORTED = set(WIDTHS) | set(SIGNED) | TEXTS | {"bool", "char"}
BYTES = {"bool": 1, "char": 4, **{name: bits // 8 for name, bits in [*WIDTHS.items(), *SIGNED.items()]}}
PAGE = 4096         # bytes: no type that Couplet reads starts at a multiple of more than this
MILLION = 10 ** 6
SHORT_LISTS = " with lists of up to a million items, longer ones weren't checked"
NUMBER_LIMIT = 512  # numbers in one value; with more, a lemma takes minutes
CRATE_LIMIT = 600   # seconds for all of one crate's builds; then the rest is DRAFT
BATCH_LIMIT = 1500  # seconds: no new crate starts after this, so a run stays under 30 minutes
SKIM = None   # `couplet skim` puts its way to ask here while it runs, see skim.py. It ends before the verdicts


# ---------------------------------------------------------------- reading the .rt source

class Function:
    def __init__(self, name, params, ret, attrs, has_ensures, has_requires, body_open):
        self.name = name            # e.g. "bigger"
        self.params = params        # [(name, type)]
        self.ret = ret              # type of the result, e.g. "u8"
        self.total = "#[total]" in attrs
        self.gives_result = self.total   # whether Rattle's proof says that a result exists every time, see GIVES_UP
        self.has_ensures = has_ensures
        self.has_requires = has_requires
        self.levels, self.level_generic, self.logic_level = 0, False, "𝓁"
        self.start = 0
        self.body_open = body_open  # index of the body's `{` in the source text
        self.skip = None            # a reason, if couplet can't check it
        self.file = None            # its source file, relative to src/
        self.module = ""            # its module path, "" for the crate root
        self.used_types = set()     # Rust type names used in signature and struct fields
        self.used_structs = []      # supported struct names used in signature
        self.method = False         # a fn in an `impl Type` block
        self.block = 1              # and in which one, if the file has more than one for this type
        self.private = False
        self.usize_bits = 32        # the fewest bits a usize can have in this crate
        self.unnamed = []           # the parameters written as `_`: no contract and no body can speak of them
        self.promises = []          # its ensures clauses as written: [(name or "", text)]
        self.refs = {}              # the parameters behind a reference: name -> "&" or "&mut". Their type is what it points to
        self.returns = ret          # what the function returns. `ret` is the whole answer, see `answer`
        self.returns_ref = False    # whether it returns a `&`
        self.answer = ["result"]    # what an answer is made of: a value after the call for each `&mut` parameter, then the result
        self.lifetimes = False
        self.first = self.end = 0   # where its attributes start and its body ends
        self.signature = ""         # its head without the clauses, as text
        self.is_const = False
        self.half_read = False      # whether it has a clause that Couplet can't read. Then that one and those behind it aren't here
        self.bare_skip = None       # what would keep a function with no ensures from being checked, if it had one
        self.side = ""              # `old-` or `new-` while two versions are compared, in front of its contract's name

    @property
    def types(self):
        """The type of each parameter, and of the result."""
        return [t for _, t in self.params] + [self.returns]

    @property
    def cname(self):
        """The name Rattle gives its contract: `tables-length_symbol` for `tables::length_symbol`, and
        `bits-impl-Bits-skip` for the method `bits::Bits::skip`. In the file's second `impl Bits` it's `bits-impl-Bits-2-skip`."""
        parts = self.name.split("::")
        if self.method:
            parts = parts[:-2] + ["impl", parts[-2]] + [str(self.block)] * (self.block > 1) + parts[-1:]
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
MORE_HEAD = re.compile(r"\s*(?:\{|for\b|(?P<ghost>ghost\s+[^\s:;{}()]+\s*:\s*\{)|" + CLAUSE_WORDS + r"\b)")
GOES_ON = re.compile(r"\s*(?:[]>),.=+*/%&|^-]|as\b|::)")   # behind the `}` of a constant in a type, like `[u8; { 2 * 2 }]`


# The crate's plain structs: name -> [(field, type)], set by read_structs for the crate being checked.
STRUCTS = {}
STRUCT_NAMES = {}   # a submodule's struct is `bits-Bits` in AnTT
ENUMS = {}          # the crate's own enums: name -> [(variant, [(field or None, type)])]
HOMES = {}          # where each of those types is defined: name -> (file, module)
BUILT_IN = {"Option": "core::option::Option", "Result": "core::result::Result", "Vec": "alloc::vec::Vec", "String": "std::string::String"}
SUM_WORDS = {"Option", "Result", "Some", "None", "Ok", "Err"}
CAN_DROP = set()    # the crate's own types that a body may simply leave behind. Rattle says when it can't
# AnTT keeps these words for itself, so a field or a case with such a name goes between marks there, as in `p.«data»`.
ANTT_WORDS = set("""data record module package open elim axiom abbrev unfold unfolding unfoldable ruleset mutual infix infixl infixr
                    Type coe fcoe tcoe com hcom deriving""".split())
ANTT_TYPES = {"List", "Bool", "RefValue", "MutValue", "Trivial", "EachItem", "ItemsEnded", "ThisTarget"}   # and a lemma can use these
IDENT = re.compile(r"\b[A-Za-z_][A-Za-z0-9_]*\b")
STRUCT_DEF = re.compile(r"\bstruct\s+([A-Za-z_][A-Za-z0-9_]*)\s*\{")
TYPE_DEF = re.compile(r"\b(?:struct|enum|union|type|trait)\s+([A-Za-z_][A-Za-z0-9_]*)\b")
USE_STMT = re.compile(r"\buse\s+")
GHOST_BLOCK = re.compile(r"ghost\s*\{")   # AnTT. Its `use` brings a name into contracts and means nothing in Rust
COUPLET_IS = re.compile(r"\bcouplet_is_[A-Za-z0-9_]*\b")


def type_names_in(text):
    return set(IDENT.findall(text))


def read_type(text, own):
    """The type in one spelling, or None if Couplet can't read it. `own` holds the names of the structs and enums it can.
    `[u8]` only shows up behind a `&mut`, see read_reference."""
    text = re.sub(r"^(?:\w+\s*::\s*)+(?=\w)", "", " ".join(text.split()))   # Rattle checks which type a path leads to
    text = re.sub(r"^& str$", "&str", text)
    if text in SUPPORTED or text in own or text == "()":
        return text
    if m := re.fullmatch(r"&\s*\[(.*)\]", text):
        item = read_type(m[1], own)
        return f"&[{item}]" if item in {*WIDTHS, *SIGNED} else None
    if m := re.fullmatch(r"\[(.*);\s*(\d+)(?:usize)?\s*\]", text):
        item = read_type(m[1], own)
        return f"[{item}; {m[2]}]" if item and int(m[2]) <= SLICE_LIMIT else None
    if m := re.fullmatch(r"\[([^;]*)\]", text):
        item = read_type(m[1], own)
        return f"[{item}]" if item in {*WIDTHS, *SIGNED} else None
    if text.startswith("(") and text.endswith(")"):
        parts = [read_type(p, own) for p in split_types(text[1:-1])]
        return f"({', '.join(parts)}{',' if len(parts) == 1 else ''})" if parts and all(parts) else None
    if (m := re.fullmatch(r"(Option|Result|Vec)\s*<(.*)>", text)):
        parts = [read_type(p, own) for p in split_types(m[2])]
        if all(parts) and len(parts) == (2 if m[1] == "Result" else 1):
            return f"{m[1]}<{', '.join(parts)}>"
    return None


def read_reference(text, own):
    """(reference, type) for the type of a parameter or a result: ("&mut", "u8") for `&mut u8`. The reference is "" for a plain
    type. A slice `&[u8]` stays one type."""
    text = re.sub(r"&\s*'\w+\s*", "&", " ".join(text.split()))
    if whole := read_type(text, own):
        return ("", whole) if not whole.startswith("[") or ";" in whole else ("", None)
    if m := re.fullmatch(r"&\s*(mut\b)?\s*(.*)", text):
        inner = read_type(m[2], own)
        if inner and inner != "()" and (m[1] or not inner.startswith("[") or ";" in inner):
            return "&mut" if m[1] else "&", inner
    return "", None


def split_types(text):
    """Split at commas that aren't inside any bracket, `<` and `>` too."""
    parts, depth, start = [], 0, 0
    for i, c in enumerate(text):
        depth += (c in "([{<") - (c in ")]}>")
        if c == "," and depth == 0:
            parts.append(text[start:i])
            start = i + 1
    return [p.strip() for p in parts + [text[start:]] if p.strip()]


def how_many_numbers(rust, most):
    """How many numbers and bools a value of this type holds, counted until there are more than `most`. A list without a fixed
    length counts as one item, and a signed number as one number."""
    ty, found = Ty(rust), 0
    for t in inside_of(rust) if rust not in SIGNED else ():
        found += how_many_numbers(t, most) * (1 if ty.length is None else ty.length) if found <= most else 0
    return max(found, 1)


def inside_of(rust):
    """The types a type is made of, one step down."""
    ty = Ty(rust)
    return [t for _, t in ty.fields or ()] + [t for _, _, ts in ty.variants or () for _, t in ts] + ([ty.item] if ty.item else [])


def parts_of(rust, seen=None):
    """This type and every type inside it, the fields of the crate's own types too."""
    seen = {} if seen is None else seen
    if rust not in seen:
        seen[rust] = True
        for t in inside_of(rust):
            parts_of(t, seen)
    return seen


def type_places(f):
    """What Rattle has to agree with before Couplet trusts a signature: {(file, type)}. The crate's own types are checked in the
    file that defines them, since only that one sees private fields, and so are the types they hold."""
    found, todo = set(), [(f.file, t) for t in f.types]
    while todo:
        file, ty = todo.pop()
        if ty in own_types():
            file = HOMES.get(ty, (file,))[0]
        if (file, ty) not in found:
            found.add((file, ty))
            todo += [(file, t) for t in inside_of(ty)]
    return {(file, ty) for file, ty in found if ty in SUPPORTED or ty in own_types() or re.search(r"\b(Option|Result|Vec)<", ty)}


def seen_from(file, text):
    """Rust that Couplet writes into this file. A type from another file of the crate needs its full path there."""
    far = {name: "::".join(filter(None, ["crate", module, name])) for name, (home, module) in HOMES.items() if home != file}
    return re.sub(r"(?<![\w:.])([A-Za-z_]\w*)\b(?!\s*:(?!:))", lambda m: far.get(m[1], m[1]), text)


def used_types(f, file_structs):
    names = set()
    for ty in f.types:
        names |= type_names_in(ty)
        if ty == "self" or read_type(ty, own_types()) is None:
            continue
        for part in parts_of(ty):
            names |= type_names_in(part)
    return names


def own_types():
    return set(STRUCTS) | set(ENUMS)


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
            if m := GHOST_BLOCK.match(text, i):
                i = matching_close(text, m.end() - 1, "{", "}") + 1
                continue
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


OWN_DEF = re.compile(r"\b(struct|enum)\s+([A-Za-z_][A-Za-z0-9_]*)\s*([{(])")
# On a field or a case, these attributes change nothing. Any other one, like cfg, could.
PLAIN_ATTRIBUTES = re.compile(r"(?:#\[\s*(?:default|allow|expect|warn|deny|doc)\b[^\]]*\]\s*)+")


def raw_types(source):
    """The top-level structs and enums of a file, still as text: {name: (kind, body, whether a body can leave one behind)}."""
    text = strip_comments(source)
    raw, depth, i = {}, 0, 0
    while i < len(text):
        delta = bracket_delta(text[i])
        if delta:
            depth += delta
            i += 1
            continue
        if depth == 0 and (i == 0 or not (text[i - 1].isalnum() or text[i - 1] == "_")):
            if m := OWN_DEF.match(text, i):
                open_i = m.end() - 1
                close = matching_close(text, open_i, m[3], ")" if m[3] == "(" else "}")
                after = re.match(r"\s*(\w*)", text[close + 1:])[1]
                body = text[open_i + 1:close]
                above = re.search(r"(?:#\[[^\]]*\]\s*)*(?:pub(?:\([^)]*\))?\s+)?$", text[:i])[0]
                drops = re.search(r"\bderive\([^)]*\b(Copy|Drop)\b", above) or re.search(rf"\bimpl\s+Drop\s+for\s+{m[2]}\b", text)
                page = all(int(n) <= PAGE for n in re.findall(r"\balign\s*\(\s*(\d+)", above))
                if m[2] not in {*SUPPORTED, *BUILT_IN, *ANTT_WORDS, *ANTT_TYPES, *with_model(text)} and after != "where" and page:
                    raw[m[2]] = (m[1] + m[3], body, bool(drops))
                i = close + 1
                continue
        i += 1
    return raw


def with_model(text):
    """The types a file gives a model. A contract sees the model, not the fields."""
    return set(re.findall(r"\bimpl\s+(?:\w+::)*Model\s+for\s+(?:\w+::)*(\w+)", text))


def read_structs(source, others=None):
    """The top-level structs and enums that Couplet can read, as {name: fields} and {name: variants}. No generics, no ghost
    fields, plain field names and no model. Others stay unsupported: one missed field could make a loose contract look
    tight. A type that holds itself never becomes readable. `others` has the types of the crate's other files, as raw_types
    gives them."""
    raw = {**(others or {}), **raw_types(source)}

    def parts_in(body):
        """The fields or cases, each without the attributes that change nothing. Any other one makes it unreadable."""
        return [part[m.end():] if (m := PLAIN_ATTRIBUTES.match(part)) else part for part in split_types(body)]

    def fields_in(body, tuple_like, known):
        """[(name, type)], or None if one of them can't be read."""
        found = []
        for n, part in enumerate(parts_in(body)):
            part = re.sub(r"^pub(?:\([^)]*\))?\s+", "", part)
            name, colon, ty = part.partition(":") if not tuple_like else (f"field-{n}", ":", part)
            ty = read_type(ty, known)
            if not colon or part.startswith("ghost") or ty is None or not re.fullmatch(r"(?!_$)[A-Za-z_][\w-]*", name.strip()):
                return None
            found.append((name.strip(), ty))
        return found

    structs, enums = {}, {}
    changed = True
    while changed:
        changed, known = False, set(structs) | set(enums)
        for name, (kind, body, _) in raw.items():
            if name in known:
                continue
            if kind.startswith("struct"):
                fields = fields_in(body, kind == "struct(", known)
                if fields:
                    structs[name], changed = fields, True
                continue
            variants = []
            for part in parts_in(body):
                m = re.fullmatch(r"([A-Za-z_]\w*)\s*(?:([({])(.*)[)}])?", part, re.S)
                fields = fields_in(m[3], m[2] == "(", known) if m and m[2] else [] if m else None
                if fields is None:
                    variants = None
                    break
                variants.append((m[1], fields))
            if variants:
                enums[name], changed = variants, True
    CAN_DROP.clear()
    CAN_DROP.update(name for name, (_, _, drops) in raw.items() if drops)
    return structs, enums


FN = r"((?:(?:const|unsafe|async|extern|asm)\s+)*)fn\s+([A-Za-z_][A-Za-z0-9_]*)"
ANY_FN = re.compile(r"\b(?:(pub(?:\([^)]*\))?)\s+)?" + FN)


def case_names(source):
    """The names of all enum cases in a file, nested enums too."""
    text, found = strip_comments(source), set()
    for m in re.finditer(r"\benum\s+\w+[^{;]*\{", text):
        body = re.sub(r"#\[[^\]]*\]", "", text[m.end():matching_close(text, m.end() - 1, "{", "}")])
        found |= {name[0] for part in split_top(body, ",") if (name := re.match(r"\s*[A-Za-z_]\w*", part))}
    return {name.strip() for name in found}


def renamed_types(defs):
    """The built-in types that a file gives a meaning of its own."""
    return {name for name, depth, kind in defs
            if depth == 0 and name in SUPPORTED - TEXTS or kind == "def" and name in {*SUM_WORDS, "Vec", "String"}}


def read_functions(source, private=False, others=None, bare=False):
    """Read top-level functions and inherent methods, public by default. With `bare`, those with no ensures count too."""
    STRUCTS.clear()
    ENUMS.clear()
    structs, enums = read_structs(source, others)
    STRUCTS.update(structs)
    ENUMS.update(enums)
    file_structs = {**STRUCTS, **ENUMS}
    text = strip_comments(source)
    all_fns = scan_functions(text)
    defs = type_defs(source)
    counts = {}
    for name, _, _ in defs:
        counts[name] = counts.get(name, 0) + 1
    # Names can lie. If a file renames `u8`, or defines `P` twice, Couplet can't tell which type a contract
    # means. Those functions stay DRAFT.
    renamed = renamed_types(defs)
    repeated = {name for name, count in counts.items() if count > 1 and name not in SUPPORTED}
    fn_counts = {}
    for f in all_fns:
        fn_counts[f.name] = fn_counts.get(f.name, 0) + 1
    has_couplet_is = bool(COUPLET_IS.search(text))
    for f in all_fns:
        if bare and f.skip == "no ensures":
            f.skip = f.bare_skip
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
    all_fns, blocks, depth, i = [], [], 0, 0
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
                blocks.append(m[1])
                methods = read_methods(text, m.end(), close, m[1], ANY_FN)
                for fn in methods:
                    fn.block = blocks.count(m[1])
                all_fns += methods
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
    levels_only = lifetimes = False
    if generic:
        close = matching_close(text, i, "<", ">")
        # `<level l, level m>` are logic levels, not types: the contract just takes them as levels. It doesn't see lifetimes.
        generics = [g for g in split_top(text[i + 1:close], ",") if g]
        lifetimes = any(g.startswith("'") for g in generics)
        generics = [g for g in generics if not g.startswith("'")]
        generic, levels_only = bool(generics), all(g.startswith("level ") for g in generics)
        i = close + 1
    open_paren = text.index("(", i)
    close_paren = matching_close(text, open_paren, "(", ")")
    params, refs, unnamed, words = [], {}, [], set(re.findall(r"\w+", text[open_paren:close_paren])) - {"_"}
    own_name = lambda ty: re.sub(r"\bSelf\b", owner, ty) if owner else ty
    for p in split_types(text[open_paren + 1:close_paren]):
        p = PLAIN_ATTRIBUTES.sub("", p, count=1) if p.startswith("#") else p
        if ":" not in p:
            # `self` and `mut self` pass the value itself, `&self` and `&mut self` a reference to it.
            me = re.fullmatch(r"(&)?\s*(?:'\w+\s+)?(mut\s+)?self", p) if owner else None
            pname, ptype = ("self", f"{'&' if me[1] else ''}{'mut ' if me[1] and me[2] else ''}{owner}") if me else (p, "self")
        else:
            pname, ptype = p.split(":", 1)
            pname, ptype = pname.strip().removeprefix("mut ").strip(), own_name(ptype.strip())
            if pname == "_":   # no name at all: the first one is `_` here, and the next ones are `_2`, `_3` and so on
                pname = next(n for n in itertools.chain(["_"], (f"_{k}" for k in itertools.count(2))) if n not in words)
                words.add(pname)
                unnamed.append(pname)
        ref, readable_type = read_reference(ptype, own_types())
        if ref and readable_type:
            refs[pname] = ref
        params.append((pname, readable_type or ptype))
    # After the parameters: `-> T`, then clauses with braces, then the body's `{`.
    i = close_paren + 1
    clauses, promises, ret, body_open = [], [], None, None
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
                if word.group(1) == "ensures":
                    promises.append(((word.group(4) or "").strip(), " ".join(text[i + 1:close].split())))
                head_start = close + 1
            elif not GOES_ON.match(text, close + 1):
                body_open = i
                break
            i = close
        i += 1
    signature = text[close_paren + 1:signature_end or body_open]
    result = signature.strip().removeprefix("->").strip()
    result = re.split(r"\b(?:where|logic)\b", result, maxsplit=1)[0]
    ret = own_name(" ".join(result.split()) or "()")
    ref, readable_type = read_reference(ret, own_types())
    changing = ref == "&mut"   # its caller decides what a returned `&mut` holds in the end
    ret = readable_type if readable_type and not changing else ret
    fn = Function(name, params, ret, attrs, "ensures" in clauses, "requires" in clauses, body_open)
    fn.refs, fn.returns_ref, fn.lifetimes = refs, ref == "&", lifetimes
    if after := [(p, t) for p, t in params if refs.get(p) == "&mut"]:
        parts = after + ([("result", ret)] if ret != "()" else [])
        fn.answer = [p for p, _ in parts]
        fn.ret = parts[0][1] if len(parts) == 1 else f"({', '.join(t for _, t in parts)})"
    fn.unnamed, fn.promises = unnamed, promises
    fn.private = visibility != "pub"
    fn.start = m.start()
    fn.first = len("\n".join(above)) + bool(above) if attrs else m.start()
    fn.is_const = "const" in modifiers.split()
    fn.clauses_text = text[signature_end:body_open] if signature_end is not None and body_open is not None else ""
    fn.signature = " ".join(text[m.start():signature_end or body_open].split())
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
    elif "spec" in clauses:
        fn.skip = "it has a spec clause, which can take the place of the others"
    elif any(c in ("requires*", "ensures*", "always*", "io") for c in clauses):
        fn.skip = "its contract also covers memory or IO"
    elif changing or readable_type is None:
        fn.skip = f"result type {ret} is unsupported"
    elif refs.get("result") == "&mut":
        fn.skip = "a parameter is called result"
    else:
        for pname, ptype in params:
            if ptype == "self":
                fn.skip = f"unsupported receiver {pname}"
                break
            if not pname.isidentifier():
                fn.skip = "one of its parameters isn't a plain name"
                break
            if pname in unnamed and refs.get(pname) == "&mut":
                fn.skip = "a `&mut` parameter without a name"
                break
            if read_type(ptype, own_types()) is None:
                fn.skip = f"parameter {pname}: {ptype} is unsupported"
                break
        if not fn.skip and (big := next((t for t in [t for _, t in params] + [fn.ret] if how_many_numbers(t, NUMBER_LIMIT) > NUMBER_LIMIT), None)):
            fn.skip = f"a {big} holds more than {NUMBER_LIMIT} numbers"
        if not fn.skip and ret == "()" and not after:
            fn.skip = "it returns nothing and changes none of its inputs"
    if not fn.has_ensures and not modifiers and (not generic or levels_only):
        fn.bare_skip, fn.skip = fn.skip, "no ensures"
    end = matching_close(text, body_open, "{", "}") + 1 if body_open is not None else len(text)
    more = MORE_HEAD.match(text, end)
    if more and more["ghost"]:   # `ghost n: { ℕ } = { 3 };` is the next item, and without the `=` it's another clause
        more = not re.compile(r"\s*=").match(text, matching_close(text, more.end() - 1, "{", "}") + 1)
    if more:   # that wasn't the body, but a clause Couplet doesn't know
        fn.skip = fn.skip or "Couplet can't read one of its clauses"
        fn.half_read = True
    fn.end = end
    return fn, end


# ---------------------------------------------------------------- the crate and its copy

class CoupletError(Exception):
    """A problem the caller can fix."""


def in_checkout(path):
    """Whether Bazel can build this folder: it's in the Rattle checkout around Couplet, if there is one."""
    return (ROOT / "bazel" / "rules.bzl").exists() and path.resolve().is_relative_to(ROOT)


def project_of(crate_dir):
    """The project a crate outside the checkout belongs to: the nearest folder above it that is a repository or a Bazel module,
    else the crate itself."""
    folder = crate_dir.resolve()
    return next((f for f in [folder, *folder.parents] if (f / ".git").exists() or (f / "MODULE.bazel").exists()), folder)


def module_path(crate_dir):
    """The crate's path as reports and the ledger show it: from the checkout, or from its own project's folder."""
    if in_checkout(crate_dir):
        return crate_dir.resolve().relative_to(ROOT)
    project = project_of(crate_dir)
    return Path(project.name) / crate_dir.resolve().relative_to(project)


# ---------------------------------------------------------------- crates outside a checkout
# The Rattle Foundation's `cargo-rattle prove` proves a crate with a prebuilt compiler, no Bazel and no checkout. It wants a
# Rattle.json with every crate below one folder, so Couplet writes one in its copy.

LIBRARY = re.compile(r"(?:@rattle)?//library/([a-z][a-z0-9_]*)(?::\1)?")
CRATE_PARTS = ("src", "specs", "lemmas", "proofs")
SOURCE_SETTINGS = {"crate_edition", "crate_env", "crate_features", "debug_assertions", "processor"}   # with these, the same source can mean another thing


def read_manifest(crate_dir):
    """(name, {name: entry}, folder) from the Rattle.json that lists this crate, in its folder or above it, or None."""
    here = crate_dir.resolve()
    for folder in [here, *here.parents]:
        if (folder / "Rattle.json").is_file():
            try:
                crates = json.loads((folder / "Rattle.json").read_text())["crates"]
                for name, entry in crates.items():
                    if (folder / entry.get("path", ".")).resolve() == here:
                        return name, crates, folder
            except (ValueError, KeyError, AttributeError, TypeError, RecursionError):
                raise CoupletError(f"couplet: Couplet can't read {folder / 'Rattle.json'}.") from None
        if (folder / ".git").exists():
            break
    return None


def read_graph(crate_dir):
    """Every crate this one is made of, itself first: [(name, folder, [the names it needs], other settings)]. A name ends up in a
    path and in AnTT, so it has to be a plain one. Like cargo-rattle, this refuses a link in the folders it reads."""
    graph = find_graph(crate_dir)
    for name, folder, _, _ in graph:
        if not re.fullmatch(r"[a-z][a-z0-9_]*", name):
            raise CoupletError(f"couplet: cargo-rattle takes no crate called {name}. It wants lowercase letters, digits and _.")
        parts = [folder / part for part in CRATE_PARTS]
        inside = [Path(f) / n for part in parts if not part.is_symlink() for f, folders, names in os.walk(part) for n in folders + names]
        if link := next((path for path in parts + inside if path.is_symlink()), None):
            raise CoupletError(f"couplet: {link} is a symbolic link, and cargo-rattle takes no crate with one.")
    return graph


def own_label(project, build_file):
    """A label in this build file that looks like Rattle's, though the project has a folder of its own there, or None."""
    module = project / "MODULE.bazel"
    if module.exists() and re.search(r'^module\(\s*name\s*=\s*"rattle"', module.read_text(errors="replace"), re.M):
        return None   # the project is Rattle itself
    said = [n.value for n in ast.walk(ast.parse(build_file.read_text())) if isinstance(n, ast.Constant) and isinstance(n.value, str)]
    return next((label for label in said if label.startswith("//") and (label in RULES.values() or LIBRARY.fullmatch(label))
                 and (project / label[2:].partition(":")[0]).exists()), None)


def find_graph(crate_dir):
    """The crates of read_graph, not yet looked at. A crate names them in a Rattle.json or a BUILD.bazel. One with neither gets
    std. Rattle's own library crates are only names here."""
    if found := read_manifest(crate_dir):
        first, crates, folder = found
        graph, todo = {}, [first]
        while todo:
            name = todo.pop(0)
            if name in graph or name not in crates:   # not here: one of Rattle's library, or cargo-rattle says so
                continue
            entry, deps = crates[name], crates[name].get("deps", [])
            if not isinstance(deps, list) or not all(isinstance(d, str) for d in deps):
                raise CoupletError(f"couplet: Couplet can't read {folder / 'Rattle.json'}.")
            graph[name] = (name, (folder / entry.get("path", ".")).resolve(), deps,
                           {k: v for k, v in entry.items() if k not in ("path", "deps")})
            todo += graph[name][2]
        return list(graph.values())
    if not (crate_dir / "BUILD.bazel").exists():
        return [(re.sub(r"[^a-z0-9_]", "_", crate_dir.resolve().name.lower()).lstrip("0123456789_") or "crate_", crate_dir.resolve(), ["std"], {})]
    here = crate_dir.resolve()
    project = next((f for f in [here, *here.parents] if (f / "MODULE.bazel").exists()), project_of(here))   # what `//` stands for
    graph, todo = {}, [(here, crate_rule(crate_dir)[1])]
    while todo:
        folder, name = todo.pop(0)
        if name in graph:
            if graph[name][1] != folder:
                raise CoupletError(f"couplet: two crates are called {name}, and cargo-rattle knows a crate by its name alone.")
            continue
        rule, args = build_target(folder, name) or (None, {})
        labels = labels_in(args.get("deps", ast.List([]))) if rule and rule != "alias" else None
        if labels is None:
            raise CoupletError(f"couplet: Couplet can't tell what {name} in {folder} needs.")
        if own := own_label(project, folder / "BUILD.bazel"):
            raise CoupletError(f"couplet: {folder / 'BUILD.bazel'} names {own}, and {project} has a folder of its own there. "
                               f"If you mean Rattle's, write @rattle{own}.")
        if odd := sorted(SOURCE_SETTINGS & set(args)):
            raise CoupletError(f"couplet: {name} sets {odd[0]}. cargo-rattle can't do that, so it might not prove the same crate.")
        deps = []
        for label in labels:
            if known := LIBRARY.fullmatch(label):
                deps.append(known[1])
                continue
            package, _, target = label.partition(":")
            if package and not package.startswith("//"):
                raise CoupletError(f"couplet: {name} needs {label}, and Couplet can't follow that outside a checkout.")
            below = (project / package[2:]).resolve() if package else folder
            deps.append(target or below.name)
            todo.append((below, deps[-1]))
        graph[name] = (name, folder, deps, {})
    return list(graph.values())


KIT_COPIES = set()   # the copies that cargo-rattle builds


def copy_parts(folder, place, kept="lib"):
    """What cargo-rattle reads of one crate. It wants one root: a program next to a library is a crate of its own, so it stays out."""
    for part in CRATE_PARTS:
        if (folder / part).is_dir():
            shutil.copytree(folder / part, place / part)
    for other in {"lib", "main"} - {kept}:
        (place / "src" / f"{other}.rt").unlink(missing_ok=True)


def write_manifest(copy, crates):
    (copy / "Rattle.json").write_text(json.dumps({"name": "couplet-copy", "version": "0.1.0", "crates": crates}, indent=2) + "\n")
    KIT_COPIES.add(copy)


def kit_copy(crate_dir, copy):
    """A copy with only what cargo-rattle reads, the crates it needs below it, and a Rattle.json for all of them."""
    crates, root = {}, root_file(crate_dir)
    for k, (name, folder, deps, settings) in enumerate(read_graph(crate_dir)):
        place = "." if k == 0 else f"needs/{name}"
        copy_parts(folder, copy / place, root.stem if k == 0 and root else "lib")
        crates[name] = {**settings, "path": place, "deps": deps}
    write_manifest(copy, crates)


def cargo_rattle():
    """The Foundation's command, or None. With its full path, since it runs in the copy's folder."""
    found = shutil.which(os.environ.get("COUPLET_CARGO_RATTLE") or "cargo-rattle")
    return found and os.path.abspath(found)


def prove_command():
    """`cargo-rattle prove` with the compiler next to it. On its own it may pick one from another package than `checker_of` names."""
    package = Path(cargo_rattle()).resolve().parent
    return [cargo_rattle(), "prove"] + (["--compiler", str(package)] if (package / "prove").is_dir() else [])


CHECKOUT = "the Rattle checkout around Couplet"


def checker_of(crate_dir):
    """Which build of Rattle judged this crate, in words."""
    if in_checkout(crate_dir):
        return CHECKOUT
    said = subprocess.run([cargo_rattle(), "--version"], capture_output=True, text=True).stdout.strip()
    return f"{said}, the Rattle Foundation's build of a modified copy of Rattle"


def name_checker(reports, indent=""):
    """Say which build judged these crates, unless it's the checkout around Couplet."""
    for said in dict.fromkeys(r["checker"] for r in reports if r.get("checker", CHECKOUT) != CHECKOUT):
        print(visible(f"{indent}Checked with {said}."))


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


def library_of(crate_dir):
    """Where Vec lives for this crate. One that has only alloc can't say `std::`, and the other way round. Rattle checks it."""
    if not in_checkout(crate_dir):
        return "std" if "std" in read_graph(crate_dir)[0][2] else "alloc"
    words = [str(n.value) for n in ast.walk(ast.parse((crate_dir / "BUILD.bazel").read_text())) if isinstance(n, ast.Constant)]
    return "std" if any(w.endswith(("//library/std", "//library/std:std")) for w in words) else "alloc"


def is_literal(node):
    try:
        ast.literal_eval(node)
        return True
    except ValueError:
        return False


def crate_target(crate_dir):
    return crate_rule(crate_dir)[1] if in_checkout(crate_dir) else read_graph(crate_dir)[0][0]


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
    if not in_checkout(crate):
        if not cargo_rattle():
            raise CoupletError(f"couplet: {arg} isn't in a Rattle checkout around Couplet, and `cargo-rattle` isn't on your PATH. "
                               "Install one of the two (see Install in the README).")
    elif not (crate / "BUILD.bazel").exists():
        raise CoupletError(f"couplet: {arg} has no BUILD.bazel, so it isn't a crate. Give the folder that holds BUILD.bazel.")
    if problem := bad_link(crate):
        raise CoupletError(f"couplet: {problem}, so Couplet won't read this crate.")
    if root_file(crate) is None:
        raise CoupletError(f"couplet: {arg} has no src/lib.rt or src/main.rt, so there is nothing to check.")
    return crate


def root_file(crate_dir):
    if in_checkout(crate_dir) or (crate_dir / "BUILD.bazel").exists():
        stem = "lib" if crate_rule(crate_dir)[0] == "rattle_library" else "main"
    else:
        stem = "lib" if (crate_dir / "src" / "lib.rt").exists() else "main"
    rs = crate_dir / "src" / f"{stem}.rs"
    rt = crate_dir / "src" / f"{stem}.rt"
    if rs.exists() and rt.exists():
        raise CoupletError(f"couplet: {crate_dir} has both src/{stem}.rs and src/{stem}.rt; Couplet can't pick the root.")
    if rs.exists():
        raise CoupletError(f"couplet: {crate_dir}/src/{stem}.rs is a .rs file; Couplet only reads .rt crates.")
    return rt if rt.exists() else None


# Couplet proves things about a copy, and a crate can ask where it is: `file!()` gives the path, `include_str!` and
# `include_bytes!` give the text, and the copy's are longer. Then a proof about the copy says nothing about the crate.
ASKS_WHERE = re.compile(r"\b(?:file|include_str|include_bytes)\b")
# A variable called file asks nothing. Rattle takes the word for its macro only before a `!`, maybe with a comment between
# them, and `use core::file as here` gives the macro another name. Only a macro could put the word and the `!` together from
# pieces, so in a crate made with no macro of its own, what comes after the word settles it.
ASKS_WITHOUT_MACROS = re.compile(r"\binclude_(?:str|bytes)\b|\bfile\b(?=\s*(?:!(?!=)|/|as\b))")
# Rattle's proof of `#[total]` says that a function gives a result or runs out of memory. These run out of it on purpose, and code
# does that where no result fits. So with one of them, `#[total]` is no proof that a result exists.
GIVES_UP = re.compile(r"\b(?:out_of_memory|handle_alloc_error|heap_overflow)\b")
# `module_path!()` starts with the crate's name. `compare` gives the old version another one, since both stand in one build.
SAYS_ITS_NAME = re.compile(r"\bmodule_path\b")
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


def asked_in(crates, asks_in_macros=ASKS_WHERE, asks_without=None):
    """Which of these crates, as (words for it, folder), may ask where its source is, in words. None if none does. With one pattern of
    its own, a caller gets that one with and without macros."""
    asks_without = asks_without or (ASKS_WITHOUT_MACROS if asks_in_macros is ASKS_WHERE else asks_in_macros)
    texts = [(shown, path.relative_to(folder), COMMENT_LINE.sub("", text)) for shown, folder in crates
             for path, text in source_files(folder).items()]
    asks = asks_in_macros if any("macro_rules" in text for _, _, text in texts) else asks_without
    for shown, path, text in texts:
        if asks.search(text):
            return f"{shown} may use `file!`, `include_str!` or `include_bytes!` (in {path}), and Couplet's copy would get another answer"
    return None


def asks_where(crate_dir, *asks):
    """Why Couplet's copy might not mean the same as the crate, or None. A macro from another crate can ask too, so
    this reads the crates below as well. Rattle's own library has no such macro. `asks` are other words to look for."""
    crates = []   # this one and those below, as (words for it, folder)
    if not in_checkout(crate_dir):
        for k, (name, folder, _, _) in enumerate(read_graph(crate_dir)):
            shown = "the crate" if k == 0 else name
            crates.append((shown, folder))
            if why := unfollowed(folder):
                return f"in {shown}, {why}"
        others = [path for _, folder in crates if (path := other_file(folder))]
        if others and any(says_path(folder) for _, folder in crates):   # a macro of one crate could load a file of another
            return f"a macro may load {others[0].name} with #[path], and Couplet can't follow that"
        return asked_in(crates, *asks)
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
            crates.append((shown, folder))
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
    return asked_in(crates, *asks)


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


def crate_types(sources):
    """The structs and enums of the whole crate as raw_types gives them, and the names that more than one file defines. Couplet
    looks types up by name, so it leaves out any name that could mean two things."""
    raw, homes, counts, models = {}, {}, {}, set()
    for file, module, source in sources:
        defs = type_defs(source)
        names = [name for name, _, _ in defs]
        for name in {name for name, _, kind in defs if kind == "def"}:
            counts[name] = counts.get(name, 0) + 1
        models |= with_model(strip_comments(source))
        renamed, busy = renamed_types(defs), COUPLET_IS.search(strip_comments(source))
        for name, found in raw_types(source).items():
            homes[name] = (file, module)
            if names.count(name) == 1 and not renamed & type_names_in(found[1]) and not busy:
                raw[name] = found
    clashes = {name for name, count in counts.items() if count > 1 and name not in SUPPORTED}
    return {name: found for name, found in raw.items() if name not in clashes | models}, homes, clashes


def read_crate(crate_dir, root, private=False, bare=False):
    """Read the functions in the crate's module files."""
    sources = [(rt.relative_to(crate_dir / "src"), module, rt.read_text()) for rt, module in module_files(crate_dir, root)]
    raw, homes, clashes = crate_types(sources)
    HOMES.clear()
    HOMES.update(homes)
    functions, usize_bits = [], 64 if only_64_bits(root.read_text()) else 32
    test_only = any(differs_in_tests(source) for _, _, source in sources)
    for file, module, source in sources:
        others = {name: found for name, found in raw.items() if homes[name][0] != file}
        for f in read_functions(source, private, others, bare):   # this sets STRUCTS to the types this file can name
            f.file = file
            f.module = module
            f.usize_bits = usize_bits
            if module:
                f.name = f"{module}::{f.name}"
            functions.append(f)
    # Two files can each define a `P`, and Couplet looks structs up by name. So a function that uses one stays DRAFT.
    for f in functions:
        if test_only:
            f.skip = f.skip or "the crate uses cfg on more than a module, so its real build may have other functions"
        if not f.skip and clashes & f.used_types:
            f.skip = "uses a struct whose name two of the crate's files define"
    structs, enums = read_structs("", raw)
    STRUCTS.clear()
    STRUCTS.update(structs)
    ENUMS.clear()
    ENUMS.update(enums)
    # `crate_types` left out every type with a model. The file that defines one can't tell if the model is in another file.
    for f in functions:
        if not f.skip and set(f.used_structs) - own_types():
            f.skip = "uses a type that has its model in another file"
    # Rattle's rules: a submodule's type is `shapes-Shape`, and one of the root that shares its name with an enum case `Name-Type`.
    cases = set().union(*(case_names(source) for _, _, source in sources))
    STRUCT_NAMES.clear()
    for name in own_types():
        module = homes[name][1].replace("::", "-")
        STRUCT_NAMES[name] = f"{module}-{name}" if module else name + "-Type" * (name in cases)
    return functions


WORK_NAMES = {}   # a version out of git: its folder -> its name under work/


def work_name(crate_dir):
    """The crate's folder under work/. Two crates can get the same one, like a/b_c and a_b/c."""
    if crate_dir in WORK_NAMES:
        return WORK_NAMES[crate_dir]
    name = re.sub(r"[^A-Za-z0-9_]", "_", str(module_path(crate_dir)))
    # Two projects can have the same name, so the place of one outside the checkout counts too.
    return name if in_checkout(crate_dir) else name + "_" + hashlib.sha256(str(crate_dir.resolve()).encode()).hexdigest()[:8]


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
    if in_checkout(crate_dir):
        shutil.copytree(crate_dir, copy)
    else:
        kit_copy(crate_dir, copy)
    lib = copy / "proofs" / "Lib.antt"
    lib.parent.mkdir(exist_ok=True)
    if lib.exists():
        lib.write_bytes(b"pub mod Couplet\n" + lib.read_bytes())
    else:
        lib.write_text("pub mod Couplet\nfrom RattleGenerated.Prelude use ThisTarget\n"
                       "mod proofs ⦃this_target : ThisTarget⦄ where\n")
    return copy


STOPPED = threading.Event()   # Ctrl-C only reaches the main thread. This is how the others hear of it


def run_group(command, timeout, **more):
    """Like subprocess.run, but when the time is up, or someone presses Ctrl-C, everything the command started ends
    too. cargo-rattle starts the compiler, and that one would go on alone."""
    end = time.monotonic() + timeout   # time.time() would also count the hours that the computer sleeps
    with subprocess.Popen(command, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, start_new_session=True,
                          **more) as run:
        try:
            while True:
                if STOPPED.is_set():
                    raise KeyboardInterrupt
                try:
                    out, err = run.communicate(timeout=max(0, min(1, end - time.monotonic())))
                    break
                except subprocess.TimeoutExpired:
                    if time.monotonic() >= end:
                        raise
        except BaseException:
            with contextlib.suppress(ProcessLookupError):
                os.killpg(run.pid, signal.SIGKILL)
            raise
    return subprocess.CompletedProcess(command, run.returncode, out, err)


def build(copy, target, timeout=CRATE_LIMIT):
    """Prove the copy, with Bazel or with cargo-rattle. Both print AnTT's errors the same way."""
    start = time.time()
    try:
        if SKIM:
            run = SKIM.ask(copy, max(timeout, 1))
        elif copy in KIT_COPIES:
            # cargo-rattle keeps a record of what it proved in the user's folder. This one belongs under work/. It also keeps
            # what AnTT worked out, for the next run. A witness's copy goes away, so there that would only fill the disk.
            kept = {"CARGO_RATTLE_PROVE_CACHE": "0"} if "__witness_" in copy.name else {}
            run = run_group(prove_command(), max(timeout, 1), cwd=copy,
                            env={**os.environ, "CARGO_RATTLE_HOME": str(WORK / "cargo-rattle"), **kept})
        else:
            # A copy lives in playground/, so targets that are visible only to the crate's own folder would
            # refuse it. Turning the visibility check off changes no file and no code that gets built.
            run = subprocess.run(["bazel", "build", "--check_visibility=false", f"//{module_path(copy)}:{target}"],
                                 cwd=ROOT, capture_output=True, text=True, timeout=max(timeout, 1))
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


MARKS_NEEDED = re.compile(r"(?:(?<=[\w»]\.)({0})(?![\w-])|(?<=[{{;] )({0})(?= = )|(?<=\{{)({0})(?= = ))".format("|".join(ANTT_WORDS)))


def part_imports(parts):
    """What lemmas about these types use, besides the crate's own types."""
    lines = []
    if any(Ty(t).item for t in parts):
        lines += ["from RattleOwnership.References use RefValue", "from RattleGenerated.Prelude use List, [], ◌∷◌", "from native.List use replicate",
                  "from RattleGenerated.Prelude use length"]
    if any(t in SIGNED for t in parts):
        lines += ["from RattleGenerated.Prelude use ℤ", "from RattleIntegers.Integer use pos, negsuc"]
    if "isize" in parts:   # how far it reaches is written with `2 *`
        lines.append("from RattleGenerated.Prelude use ◌*◌")
    return lines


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
        parts = {p for f in functions for t in f.types for p in parts_of(t)}
        used = sorted({Ty(t).antt for t in parts if t in STRUCTS or t in ENUMS})
        types = f"from Rattle.{crate}.types use {', '.join(used)}\n" if used else ""
        types += "".join(line + "\n" for line in part_imports(parts) if "◌*◌" not in line or not any("◌*◌" in i for i in imports))
        types += "from RattleGenerated.Prelude use Option, None, Some, Result, Ok, Err, ⊤\n"
        self.text = HEADER.format(contracts=contracts, types=types) + "".join(i + "\n" for i in imports)
        self.imports = tuple(imports)
        self.type_imports = tuple(type_imports)
        self.ranges = []  # (first line, last line, key)
        self.texts = {}   # key: the lemma's text
        self.crate, self.functions = crate, functions

    def add(self, key, text):
        text = MARKS_NEEDED.sub(r"«\g<0>»", text)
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
    """Whether a list of numbers takes part: a slice, an array or a Vec, also inside another type."""
    return any(Ty(p).item for t in f.types for p in parts_of(t))


def list_literal(value):
    return " ∷ ".join([str(byte) for byte in value] + ["[]"])


class Ty:
    """How a Rust type looks to AnTT. A number is ℕ below 2^bits and bool is Bool. The rest is made of others: `fields` for a
    struct or a tuple, `variants` for an Option, a Result or an own enum, `item` for a slice, an array or a Vec."""

    def __init__(self, rust):
        self.rust = rust
        self.bound = 2 ** WIDTHS[rust] if rust in WIDTHS else 2 ** (SIGNED[rust[1:]] - 1) if rust[0] == "<" and rust[1:] in SIGNED else \
            0x110000 if rust == "char" else None
        self.sized = {"usize": 1, "<isize": 2}.get(rust)   # 32 or 64 bits: how often it fits into a usize
        self.fields = self.variants = self.item = self.length = None
        self.wrapped = rust.startswith("&")   # a slice is a record with its list in `now`
        self.before = ""
        self.antt = "Bool" if rust == "bool" else "ℕ"
        inside = rust[rust.find("<") + 1:-1]
        if rust in SIGNED:
            self.antt, self.variants = "ℤ", [(case, case, [("field-0", "<" + rust)]) for case in ("pos", "negsuc")]
        elif rust in STRUCTS:
            self.fields, self.antt = STRUCTS[rust], STRUCT_NAMES.get(rust, rust)
        elif rust in ENUMS:
            self.antt = STRUCT_NAMES.get(rust, rust)
            self.before = self.antt + "."   # `Shape.Dot`, since two enums can each have a `Dot`
            self.variants = [(v, f"{rust}::{v}", fields) for v, fields in ENUMS[rust]]
        elif rust == "()":
            self.fields, self.antt = [], "⊤"
        elif rust.startswith("("):
            self.fields = [(str(i), t) for i, t in enumerate(split_types(rust[1:-1]))]
            self.antt = " × ".join(f"({Ty(t).antt})" for _, t in self.fields)
        elif rust.startswith("Option<"):
            self.antt = f"Option ({Ty(inside).antt})"
            self.variants = [("None", "None", []), ("Some", "Some", [("field-0", inside)])]
        elif rust.startswith("Result<"):
            ok, err = split_types(inside)
            self.antt = f"Result ({Ty(ok).antt}) ({Ty(err).antt})"
            self.variants = [("Ok", "Ok", [("field-0", ok)]), ("Err", "Err", [("field-0", err)])]
        elif rust.startswith("Vec<") or rust.startswith("[") or self.wrapped or rust in TEXTS:
            # Not every list of bytes is a text. Below 128 each one is, so Couplet only makes texts of those.
            self.item = "<i8" if rust in TEXTS else inside if rust.startswith("Vec<") else rust.strip("&")[1:-1].split(";")[0]
            if rust.startswith("[") and ";" in rust:
                self.item, _, n = rust[1:-1].rpartition(";")
                self.length = int(n)
            # A number in a list is just ℕ here. Prove it for every list, and every real one comes along.
            self.antt = f"List ({Ty(self.item).antt})"
            if self.wrapped:
                self.antt = f"RefValue ({self.antt})"

    @property
    def is_tuple(self):
        return self.rust.startswith("(") and self.rust != "()"

    def flat(self):
        """A number, or a struct of numbers: what omega can take apart by itself. A char isn't, because of the gap in its numbers."""
        return all(Ty(t).bound and t != "char" for t in ([t for _, t in self.fields] if self.fields else [self.rust]))

    def ranges(self, name, usize=2 ** 64, depth=0, room=None, given=False):
        """The facts that every real value of this type meets: a bound for each number, and the length of an array. With `room`,
        which gives the facts about any other list's length, the items count too. Then the facts describe a real value exactly, but
        for a text. Not every list of bytes is one, and AnTT isn't told which ones are. So the facts hold for some texts, the ones
        with bytes below 128, or with `given` for every text and more."""
        if self.fields is not None:
            return [r for f, t in self.fields for r in Ty(t).ranges(f"{name}.{f}", usize, depth, room, given)]
        if self.variants:
            arms, any_facts = [], False
            for ctor, _, fields in self.variants:
                names = [f"v{depth}-{i}" for i in range(len(fields))]
                facts = [r for v, (_, t) in zip(names, fields) for r in Ty(t).ranges(v, usize, depth + 1, room, given)]
                any_facts |= bool(facts)
                arms.append(f"{' '.join([self.before + ctor] + names)} ↦ {' × '.join(f'({r})' for r in facts) or '⊤'}")
            return [f"elim {name} [ {' | '.join(arms)} ]"] if any_facts else []
        if self.item:
            seen = name + (".now" if self.wrapped else "")
            facts = [f"length {seen} ≡ {self.length}"] if self.length is not None else []
            if room:
                inner = Ty("u8" if given and self.rust in TEXTS else self.item).ranges("item", usize, depth + 1, room, given)
                facts += [] if self.length is not None else room(self.item, f"length {seen}")
                facts += [f"EachItem {{0, 0}} ({Ty(self.item).antt}) (λ item. {' × '.join(f'({r})' for r in inner)}) {seen}"] if inner else []
            return facts
        if self.rust == "char" and room:   # no char has a number from 55296 to 57343
            return [f"({name} < 55296) ⊎ ((57343 < {name}) × ({name} < {self.bound}))"]
        if self.sized:
            return [f"{'2 * ' * (self.sized - 1)}{name} < {usize}"]
        return [f"{name} < {self.bound}"] if self.bound else []

    def real_ranges(self, value, usize_bits=32):
        """For a literal: a usize value must fit 32 bits too, unless the crate is only for 64."""
        if self.fields is not None:
            return [r for f, t in self.fields for r in Ty(t).real_ranges(value[f], usize_bits)]
        if self.variants:
            return [r for (_, t), v in zip(self.payload(value), value[1:]) for r in Ty(t).real_ranges(v, usize_bits)]
        if self.item:
            facts = [r for v in value for r in Ty(self.item).real_ranges(v, usize_bits)]
            return list(dict.fromkeys(facts)) + [f"{2 * len(value)} < {2 ** 32}"]
        if self.rust == "char":
            return [f"{value} < 55296"] if value < 55296 else [f"57343 < {value}", f"{value} < {self.bound}"]
        return [f"{value} < {2 ** usize_bits // self.sized if self.sized else self.bound}"] if self.bound else []

    def payload(self, value):
        return next(fields for ctor, _, fields in self.variants if ctor == value[0])

    def samples(self, limit=9):
        if self.rust == SLICE:
            return [[], [0], [1], [255], [0, 1], [1, 0], [0, 0, 0], [0] * 8, [0] * 16, [0] * 32]
        if self.fields is not None:
            combos = itertools.product(*[Ty(t).samples() for _, t in self.fields])
            return [dict(zip([f for f, _ in self.fields], c)) for c in itertools.islice(combos, limit)]
        if self.rust in SIGNED:
            zero, one, top = Ty("<" + self.rust).samples()
            return [["pos", zero], ["pos", one], ["negsuc", zero], ["pos", top], ["negsuc", top]]
        if self.rust in TEXTS:
            return [[], [97], [98], [97, 98]]
        if self.rust == "char":
            return [97, 98, 0, self.bound - 1]
        if self.variants:
            rows = [[[ctor, *c] for c in itertools.islice(itertools.product(*[Ty(t).samples() for _, t in fields]), limit)]
                    for ctor, _, fields in self.variants]
            return [v for group in itertools.zip_longest(*rows) for v in group if v is not None][:limit]
        if self.item:
            some = Ty(self.item).samples()[:3]
            if self.length == 0:
                return [[]]   # once, because two samples count as two results to try
            if self.length is not None:
                return [[v] * self.length for v in some] + ([[some[1]] + [some[0]] * (self.length - 1)] if self.length and len(some) > 1 else [])
            return [[], some[:1], some[1:2], some[:1] * 2, some[:2]]
        top = (2 ** 32 // self.sized if self.sized else self.bound or 0) - 1
        return [0, 1, top] if self.bound else ["false", "true"]

    def every_value(self, most):
        """All values of this type, or None if there are more than `most` of them."""
        if self.rust == "bool":
            return ["false", "true"]
        if self.fields is not None or self.variants:
            found = []
            for case in [[]] if self.fields is not None else [[ctor] for ctor, _, _ in self.variants]:
                parts = [Ty(t).every_value(most) for _, t in (self.payload(case) if case else self.fields)]
                if None in parts:
                    return None
                found += [[*case, *c] for c in itertools.islice(itertools.product(*parts), most + 1)]
            found = found if self.variants else [dict(zip([f for f, _ in self.fields], c)) for c in found]
        elif self.item and self.length is not None and (items := Ty(self.item).every_value(most)):
            found = [list(c) for c in itertools.islice(itertools.product(items, repeat=self.length), most + 1)]
        else:
            return None
        return found if len(found) <= most else None

    def literal(self, value):
        if self.is_tuple:
            return "(" + ", ".join(Ty(t).literal(value[f]) for f, t in self.fields) + ")"
        if self.rust == "()":
            return "tt"
        if self.fields:
            return "record { " + "; ".join(f"{f} = {Ty(t).literal(value[f])}" for f, t in self.fields) + " }"
        if self.variants:
            return " ".join([self.before + value[0]] + [f"({Ty(t).literal(v)})" for (_, t), v in zip(self.payload(value), value[1:])])
        if self.item:
            now = list_literal([f"({Ty(self.item).literal(v)})" if type(v) is not int else v for v in value])
            return "record { now = " + now + " }" if self.wrapped else now
        return str(value)

    def rust_literal(self, value, vec=None):
        """The value in Rust. `vec` is what goes around the items of a Vec."""
        vec = vec or BUILT_IN["Vec"].removesuffix("Vec") + "from_array({})"
        if self.rust in SIGNED:
            return str(value[1] if value[0] == "pos" else -value[1] - 1)
        if self.rust in TEXTS or self.rust == "char":
            quote = "'" if self.rust == "char" else '"'
            text = "".join(rf"\u{{{ord(c):x}}}" if not c.isprintable() else "\\" + c if c in ("\\", quote) else c
                           for c in map(chr, value if self.item else [value]))
            return f"{BUILT_IN['String']}::from({quote}{text}{quote})" if self.rust == "String" and "vec!" not in vec else f"{quote}{text}{quote}"
        if self.is_tuple:
            return "(" + ", ".join(Ty(t).rust_literal(value[f], vec) for f, t in self.fields) + "," * (len(self.fields) == 1) + ")"
        if self.rust == "()":
            return "()"
        if self.fields:
            return self.rust + self.rust_fields(self.fields, [value[f] for f, _ in self.fields], vec)
        if self.variants:
            name = next(r for ctor, r, _ in self.variants if ctor == value[0])
            return name + self.rust_fields(self.payload(value), value[1:], vec)
        if self.item:
            items = "[" + ", ".join(Ty(self.item).rust_literal(v, vec) for v in value) + "]"
            return vec.format(items) if self.rust.startswith("Vec<") else ("&" if self.wrapped else "") + items
        return str(value)

    @staticmethod
    def rust_fields(fields, values, vec):
        shown = [Ty(t).rust_literal(v, vec) for (_, t), v in zip(fields, values)]
        if not fields:
            return ""
        if fields[0][0].startswith("field-"):
            return "(" + ", ".join(shown) + ")"
        return " { " + ", ".join(f"{f}: {v}" for (f, _), v in zip(fields, shown)) + " }"

    def same(self, r, s):
        """Uniqueness: two values are the same, field by field for a struct or a tuple."""
        if self.fields:
            return [part for f, t in self.fields for part in Ty(t).same(f"{r}.{f}", f"{s}.{f}")]
        now = ".now" if self.wrapped else ""
        return [(f"{r}{now} ≡ {s}{now}", self.rust)]

    def differ(self, r, s):
        """A statement that the literals r and s differ, and a term that proves it."""
        if self.fields is not None:
            for f, t in self.fields:
                if r[f] != s[f]:
                    return Ty(t).differ(r[f], s[f])
            return None
        if self.variants and r[0] == s[0]:   # the same case, so something inside differs
            return next((Ty(t).differ(a, b) for (_, t), a, b in zip(self.payload(r), r[1:], s[1:]) if a != b), None)
        if self.wrapped:
            inner = Ty(f"Vec<{self.item}>")
            return f"◌≢◌ {{A = {inner.antt}}} ({inner.literal(r)}) ({inner.literal(s)})", "λ e. grind (e)"
        if self.bound:
            return f"◌≢◌ {{A = ℕ}} {r} {s}", "λ e. absurd (omega e)"
        return f"◌≢◌ {{A = {self.antt}}} ({self.literal(r)}) ({self.literal(s)})", "λ e. grind (e)"

    def show(self, value):
        """The value as a person would write it in Rust."""
        return self.rust_literal(value, "vec!{}")


def ctx(f):
    """A level-generic function's contract takes its levels too: give each one 𝓁, and let AnTT work out
    the level of `ct` (with `where l >= 1` it is 1 ⊔ 𝓁)."""
    return "(ct : Trivial {_}) (cc : ThisCall)" if f.level_generic else "(ct : Trivial {𝓁}) (cc : ThisCall)"


def level_args(f):
    if not f.level_generic:
        return ""
    return " {" + ", ".join([f.logic_level] + ["𝓁"] * f.levels) + "}"


def ens_name(f):
    return f"{f.side}{f.cname}-ensures" + level_args(f)


def req_name(f):
    return f"{f.side}{f.cname}-requires" + level_args(f)


def call_args(f, args, after=None):
    """The arguments as the contract takes them. A `&` parameter is a record with its value in `now`. A `&mut` one has `old` and
    `new`, its value before the call and after it."""
    found = []
    for (p, _), text in zip(f.params, args):
        if f.refs.get(p) == "&":
            text = f"(record {{now = {text}}})"
        elif f.refs.get(p) == "&mut":
            text = f"(record {{old = {text}; new = {after[p] if after else text}}})"
        found.append(text)
    return " ".join(found)


def answer_parts(f, answer):
    """{name: text} for an answer: the value after the call for each `&mut` parameter, then the result."""
    if len(f.answer) == 1:
        return {f.answer[0]: answer}
    if re.fullmatch(r"[\w-]+", answer):
        return {name: f"{answer}.{i}" for i, name in enumerate(f.answer)}
    return {name: f"({bare(part)})" for name, part in zip(f.answer, split_top(bare(answer), ","))}


def requires_at(f, args, after=None):
    """The contract's requires. A `&mut` parameter has a `new` there too, and steady_lemma proves that it doesn't matter."""
    return f"{req_name(f)} ct cc {call_args(f, args, after)}".rstrip()


def ensures_at(f, args, answer):
    parts = answer_parts(f, answer)
    result = parts.get("result", "tt")
    return f"{ens_name(f)} ct cc {call_args(f, args, parts)} {f'(record {{now = {result}}})' if f.returns_ref else result}"


def kept_lengths(f, args, answer):
    """A `&mut` slice is as long after the call as it was before."""
    parts, long = answer_parts(f, answer), "length {{A = {}}} {}".format
    return [f"{long(Ty(Ty(t).item).antt, parts[p])} ≡ {long(Ty(Ty(t).item).antt, text)}"
            for (p, t), text in zip(f.params, args) if f.refs.get(p) == "&mut" and is_open_list(t)]


def inputs(f):
    """Binders, argument names, and named range facts for the inputs."""
    names = [f"in_{p}" for p, _ in f.params]
    binds = "".join(f"(in_{p} : {Ty(t).antt}) " for p, t in f.params)
    facts = [(f"rg_{p}_{i}", r) for p, t in f.params for i, r in enumerate(Ty(t).ranges(f"in_{p}"))]
    return names, " ".join(names), binds, facts


def has_cases(rust):
    """Whether a value of this type is one of several cases, like None and Some. A list isn't taken apart."""
    ty = Ty(rust)
    return bool(ty.variants) or any(has_cases(t) for _, t in ty.fields or ())


def is_made_of_parts(rust):
    """Like has_cases, but a struct or a tuple counts too: anything but a number, a bool or a list."""
    return bool(Ty(rust).variants or Ty(rust).fields)


def cases_of(rust, name, apart=has_cases):
    """One entry per case: how AnTT writes the value, and {name: type} for what is inside. An Option in `in_x` gives
    `None` and `(Some in_x-0)`. A number, a bool, a list or a plain struct is one case, its own name. `apart` says which
    types to take apart."""
    ty = Ty(rust)
    if not apart(rust):
        return [(name, {name: rust})]
    found = []
    for ctor, fields in [(ctor, fields) for ctor, _, fields in ty.variants] if ty.variants else [(None, ty.fields)]:
        for row in itertools.product(*[cases_of(t, f"{name}-{i}", apart) for i, (_, t) in enumerate(fields)]):
            texts = [text for text, _ in row]
            if ctor:
                text = f"({' '.join([ty.before + ctor, *texts])})" if texts else ty.before + ctor
            elif ty.is_tuple:
                text = "(" + ", ".join(texts) + ")"
            else:
                text = "(record {" + "; ".join(f"{fl} = {v}" for (fl, _), v in zip(fields, texts)) + "})"
            found.append((text, {k: v for _, names in row for k, v in names.items()}))
            if len(found) > 1000:
                return found   # far above every limit. A struct of 60 Options has 2 ^ 60 cases
    return found


def split_function(f, limit=24, apart=has_cases):
    """The cases of the inputs, each with its texts (one per parameter) and names, and the cases of the result. Past the
    limit nothing is split."""
    rows = list(itertools.islice(itertools.product(*[cases_of(t, f"in_{p}", apart) for p, t in f.params]), limit + 1))
    results = cases_of(f.ret, "res_r", apart)
    if len(rows) * len(results) > limit:
        rows, results = [tuple((f"in_{p}", {f"in_{p}": t}) for p, t in f.params)], [("res_r", {"res_r": f.ret})]
    return [([text for text, _ in row], {k: v for _, names in row for k, v in names.items()}) for row in rows], results


def type_check_line(ty, n=0):
    """One private Rust function that Rattle accepts only if `ty` is still the type Couplet read."""
    if ty == "bool":
        return "fn couplet_is_bool() -> bool { 0u8 < 1u8 }"
    if ty in WIDTHS or ty in SIGNED:
        return f"fn couplet_is_{ty}() -> {ty} {{ 0{ty} }}"
    if ty == "char":
        return "fn couplet_is_char() -> char { 'a' }"
    if ty in TEXTS:
        return 'fn couplet_is_str() -> &\'static str { "" }' if ty == "&str" else f"fn couplet_is_String(v: String) -> {BUILT_IN[ty]} {{ v }}"
    head = f"fn couplet_is_{re.sub('[^A-Za-z0-9_]', '_', ty)}_{n}(v: {ty}) -> "
    def rebuilt(name, fields):
        """The pattern that takes a value apart, and the block that names each part's type and puts it back."""
        names = [f"p{i}" for i in range(len(fields))]
        if fields and fields[0][0].startswith("field-"):
            whole = pattern = f"{name}({', '.join(names)})"
        else:
            pattern = whole = name + (" { " + ", ".join(f"{f}: {p}" for (f, _), p in zip(fields, names)) + " }" if fields else "")
        return pattern, "{ " + " ".join(f"let {p}: {t} = {p};" for p, (_, t) in zip(names, fields)) + f" {whole} }}"
    if ty in STRUCTS:
        pattern, block = rebuilt(ty, STRUCTS[ty])
        return head + f"{ty} {{ let {pattern} = v; {block} }}"
    if ty in ENUMS:
        arms = ", ".join("{} => {}".format(*rebuilt(f"{ty}::{v}", fields)) for v, fields in ENUMS[ty])
        return head + f"{ty} {{ match v {{ {arms} }} }}"
    full = re.sub(r"\b(Option|Result|Vec)<", lambda m: BUILT_IN[m[1]] + "<", ty)
    return (head + full + " { v }").replace("&", "&'static ")   # with two of them, as in `Result<&str, &str>`, Rust wants to know which is which


def signature_line(f, n):
    """One private Rust function that Rattle accepts only if `f` really has the types Couplet read. Nothing runs
    after `return`, so there is nothing to prove."""
    shown = {"&": "&{}", "&mut": "&mut {}"}
    params = ", ".join(shown.get(f.refs.get(p), "{}").format(t) for p, t in f.params)
    result = "" if f.returns == "()" else f" -> {'&' * f.returns_ref}{f.returns}"
    if "&" not in params and not f.lifetimes:   # then only something that lives forever can be behind a `&`
        result = result.replace("&", "&'static ")
    name = f.name.removeprefix(f.module + "::") if f.module else f.name
    lifetime, whole = "", f"fn({params}){result}"
    if f.lifetimes or "self" in f.refs and "&" in result:   # a method can leave them out where this line can't
        # One lifetime for all of them will do: any function with more fits that too.
        lifetime, whole = "<'a>", whole.replace("&", "&'a ")
    return f"fn couplet_is_fn_{n}{lifetime}() -> u8 {{ return 0u8; let _f: {whole} = {name}; }}"


def write_type_checks(copy, checked, orig_texts):
    """Couplet reads types from text, and text can fool it. So each checked source file in the copy gets a few
    small functions at its end, and Rattle accepts them only if Couplet read the types right."""
    by_file = {}
    for f in checked:
        if f.file is None:
            continue
        modules = {**dict(HOMES.values()), f.file: f.module}
        for file, ty in {(f.file, None)} | type_places(f):
            prefix = modules[file].replace("::", "-") + "-" if modules[file] else ""
            entry = by_file.setdefault(file, {"prefix": prefix, "types": set(), "functions": []})
            entry["types"] |= {ty} - {None}
        by_file[f.file]["functions"].append(f)
    info = {}
    for rel in sorted(set(by_file) | set(orig_texts)):
        path = copy / "src" / rel
        if rel not in orig_texts:
            orig_texts[rel] = path.read_text()
        orig = orig_texts[rel]
        if rel not in by_file or not by_file[rel]["types"]:
            path.write_text(orig)
            continue
        types = sorted(by_file[rel]["types"], key=lambda ty: (ty not in SUPPORTED, ty))
        # Couplet's checks go at the very end, after a blank line. Nothing above moves, so the line numbers in
        # Rattle's errors still point at the right check.
        head = orig + ("\n" if orig.endswith("\n") else "\n\n")
        base = head.count("\n") + 1
        lines = {base + idx: ty for idx, ty in enumerate(types)}
        appended = [type_check_line(ty, n) for n, ty in enumerate(types)]
        first = re.match(r"fn (\w+)", appended[0])[1]
        for n, f in enumerate(by_file[rel]["functions"]):
            lines[base + len(appended)] = f
            appended.append(signature_line(f, n))
        path.write_text(head + "\n".join(seen_from(rel, line) for line in appended) + "\n")
        prefix = by_file[rel]["prefix"]
        info[rel] = {"prefix": prefix, "lines": lines, "types": types, "import": f"{prefix}{first}-ensures"}
    return info


def type_check_failures(output, type_info, lemmas):
    """Find appended couplet_is_ compile errors or failed couplet_is_ contract imports."""
    bad_types, bad_files = set(), set()
    for path, line, block in errors_by_line(output, "Couplet.antt"):
        if path.endswith("Couplet.antt") and lemmas.key_at(line) is None:
            if missing := re.search(r"module `Rattle\.[^`]*\.types` has no `([^`]+)`", block):   # it has a model, for one
                bad_types |= {(rel, ty) for rel, data in type_info.items() for ty in data["types"]
                              if ty in own_types() and Ty(ty).antt == missing[1]}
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
    return sorted({t for f in functions for ty in f.types for t in parts_of(ty) if t in STRUCTS})


def fields_lemma(name):
    """AnTT confirms that Couplet listed every field of the struct. A field left out could hide a second answer."""
    ty = Ty(name)
    fields = "; ".join(f"{fl} = v.{fl}" for fl, _ in ty.fields)
    return (f"pub couplet-fields-{ty.antt} : (v : {ty.antt}) → v ≡ record {{ {fields} }}\n"
            f"couplet-fields-{ty.antt} v = refl")


def probe_lemmas(f, lemmas):
    """Two lemmas that are wrong on purpose. AnTT refuses them, and its refusal says what the contract computes to."""
    names, args, binds, _ = inputs(f)
    rt = Ty(f.ret).antt
    lemmas.add(("probe-ens", f.name),
               f"couplet-probe-ens-{f.cname} {{𝓁}} : {ctx(f)} {binds}(res_r : {rt}) → "
               f"{ensures_at(f, names, 'res_r')} → ⊥\n"
               f"couplet-probe-ens-{f.cname} ct cc {args} res_r h = h")
    lemmas.add(("probe-req", f.name),
               f"couplet-probe-req-{f.cname} {{𝓁}} : {ctx(f)} {binds}→ "
               f"{requires_at(f, names)} → ⊥\n"
               f"couplet-probe-req-{f.cname} ct cc {args} h = h")
    # AnTT doesn't look inside an `elim` on a name. At each case it does, and prints what the contract says there.
    rows, results = split_function(f)
    if len(rows) * len(results) == 1:
        return
    def ask(key, name, texts, names):
        asked = requires_at(f, texts) if key[0] == "probe-req" else ensures_at(f, texts[:-1], texts[-1])
        lemmas.add(key, f"couplet-{name}-{f.cname} {{𝓁}} : {ctx(f)} {''.join(f'({n} : {Ty(t).antt}) ' for n, t in names.items())}→ "
                        f"{asked} → ⊥\ncouplet-{name}-{f.cname} ct cc {' '.join([*names, 'h'])} = h")
    for i, (texts, names) in enumerate(rows):
        ask(("probe-req", f.name, i), f"probe-req{i}", texts, names)
        for j, (text, inside) in enumerate(results):
            ask(("probe-ens", f.name, i, j), f"probe-ens{i}-{j}", texts + [text], {**names, **inside})


def all_said(cases, results=True):
    """What the contract says at every case, as one text to look for numbers in."""
    return " ".join(text for _, _, req, answers in cases for text in [req] + ([ens for _, _, ens in answers] if results else []))


def contract_cases(f, types):
    """What the contract says at each case: [(texts, names, requires, [(text, names, ensures)])]."""
    rows, results = split_function(f)
    whole = len(rows) * len(results) == 1
    def said(*key):
        return types.get((key[0], f.name) if whole else (key[0], f.name, *key[1:]), "⊥") or "?"
    return [(texts, names, said("probe-req", i), [(text, inside, said("probe-ens", i, j)) for j, (text, inside) in enumerate(results)])
            for i, (texts, names) in enumerate(rows)]


HASH_PREFIX = "full2-"
# Signs that AnTT cut the text or left a name folded. Couplet never hashes text like that.
FULL_BAD = ("…", "cut:", "(unfolded", "couplet_old_", "-as-written")


def is_first_type(rust):
    """Whether Couplet could read this type from the start: a number, a bool, `&[u8]`, or a struct of numbers and bools."""
    plain, fields = {"u8", "u16", "u32", "u64", "usize", "bool"}, STRUCTS.get(rust)
    return rust in plain or rust == SLICE or bool(fields) and all(t in plain for _, t in fields)


def has_old_hash(f):
    """Whether the ledger keeps this contract as it did before there were other types. Its guesses stay the same, too."""
    return not (f.refs or f.returns_ref) and all(is_first_type(t) for t in [f.ret] + [t for _, t in f.params])


def has_first_types(f):
    """Whether a result at a few inputs is enough for a ONE-LINER, with a note that says so. A struct needs names for its fields:
    `struct Wrap(u64)` came later, so it needs a proof for every input."""
    names = [name for t in [f.ret] + [t for _, t in f.params] for name, _ in STRUCTS.get(t, [])]
    return has_old_hash(f) and not any(name.startswith("field-") for name in names)


def contract_hash(text, f=None, files=()):
    """A fingerprint of the contract: the text AnTT printed, the types in the signature, and the crate's files it can
    take a definition from. If any of that changes, FREE VERSE becomes REVISED. Other crates aren't covered."""
    signature = [(name, ty, STRUCTS.get(ty)) for name, ty in f.params + [("result", f.returns)]] if f else []
    # The first types Couplet read keep the hash they had, so an accepted contract stays accepted.
    signature += [(p, STRUCTS.get(p) or ENUMS.get(p)) for _, ty, fields in signature for p in parts_of(ty) if not is_first_type(ty)]
    if f and (f.refs or f.returns_ref):
        signature.append([f.refs, f.returns_ref])
    data = json.dumps([text, signature, list(files)], ensure_ascii=False)
    return HASH_PREFIX + hashlib.sha256(data.encode()).hexdigest()[:32]


def saved_text(f, text, functions):
    """The contract as the ledger keeps it. AnTT prints a name by the imports of the file it reads, here Couplet's own for these
    functions. That file has more imports now, so for the first types this puts back what AnTT printed before. An accepted contract
    stays accepted."""
    if not has_old_hash(f):
        return text

    def imports(some):
        return set(re.findall(r"[\w'?-]+", " ".join(re.findall(r"(?m)^from \S+ use (.*)", Lemmas("", some).text))))
    new = {"Option", "Some", "None", "Result", "Ok", "Err", "length"} | imports(functions) - imports([g for g in functions if has_old_hash(g)])
    word = r'"(?:\\.|[^"\\])*"|[\w.?\'-]+'   # a string stays as it is
    text = re.sub(word, lambda m: {"Some": "some", "None": "none"}.get(m[0], m[0]), text)   # Rust's own, before they were imported
    words = set(re.findall(word, text))

    def short(m):
        """Something else with a new import's name has its whole path now, like a `None` of the crate's specs, or AnTT's `Prim.Unit`.
        Before, it had that only beside the thing that is imported now."""
        name = m[0].rpartition(".")[2]
        return name if name in new - words and re.match(r"(Rattle\w*|Prim|std|native)\.", m[0]) else m[0]
    return re.sub(word, short, text)


def as_accepted(text, item):
    """The ledger's own text, if the two only differ in how far a name is written out. AnTT prints `Prim.Path` where the file it reads
    imports another `Path`, and what Couplet's file imports depends on the functions that this run asks about. A name has to stand for
    the same one all through the text: of two specs in it that are both called `low`, one can't pass for the other. Which spec a
    lone `low` was, the text doesn't say."""
    accepted = item.get("contract") if item else None
    word = r'"(?:\\.|[^"\\])*"|[\w?\'-]+(?:\.[\w?\'-]+)*|\S'   # a string is one word. The dot after `λ low.` isn't part of the name
    old, new = (re.findall(word, str(said)) for said in (accepted, text))
    longer = lambda a, b: a.endswith("." + b) and re.match(r"(Rattle\w*|Prim|std|native)\.", a)
    pairs, was, now = set(zip(old, new)), set(old), set(new)
    if len(old) != len(new) or not len(pairs) == len(was) == len(now):
        return text
    # A text with the short form of a name never has its long one too. The short one may have been another thing's before.
    same = lambda a, b: a == b or longer(a, b) and a not in now or longer(b, a) and b not in was
    return accepted if all(same(a, b) for a, b in pairs) else text


def contract_files(crate_dir):
    """[path, SHA-256] of each file in the crate that can change what a contract means: its source, its specs and
    lemmas, the proofs Rattle reads for contracts, any AnTT library inside the crate, and its build files.
    Function bodies count too: a contract can depend on one through a macro, `line!()` or `include_str!`."""
    found = []
    libraries = [p.parent for p in crate_dir.rglob("BUILD*") if p.parent != crate_dir]
    for path in sorted(p for p in crate_dir.rglob("*") if p.is_file()):
        rel = path.relative_to(crate_dir).as_posix()
        if crate_dir in KIT_COPIES and rel.startswith("needs/"):   # another crate
            continue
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
    req_call, ens_call = requires_at(f, olds[:-1]), ensures_at(f, olds[:-1], olds[-1])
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
    places, args, binds, facts = inputs(f)
    hyps = [h for _, h in facts] + [requires_at(f, places)]
    names = [n for n, _ in facts] + ["hq"]
    tactic, name = ("grind", "vacuous-grind") if grind else ("omega", "vacuous")
    return (f"pub couplet-{name}-{f.cname} {{𝓁}} : {ctx(f)} {binds}→ {' → '.join(hyps)} → ⊥\n"
            f"couplet-{name}-{f.cname} ct cc {args} {' '.join(names)} = {tactic} ({', '.join(names)})")


def late_params(f):
    """The `&mut` parameters: what they hold after the call is part of the answer."""
    return [(p, t) for p, t in f.params if f.refs.get(p) == "&mut"]


def steady_lemma(f, grind=False):
    """What requires says can't depend on the value a `&mut` parameter has after the call. Rattle refuses a plain `x.new` there,
    but a spec can hide one, and then nobody could tell which inputs are allowed."""
    names, args, binds, _ = inputs(f)
    late = late_params(f)
    one, two = ({p: f"{word}_{p}" for p, _ in late} for word in ("one", "two"))
    more = "".join(f"({v[p]} : {Ty(t).antt}) " for v in (one, two) for p, t in late)
    kind = "steady-grind" if grind else "steady"
    return (f"pub couplet-{kind}-{f.cname} {{𝓁}} : {ctx(f)} {binds}{more}→ {requires_at(f, names, one)} → {requires_at(f, names, two)}\n"
            f"couplet-{kind}-{f.cname} ct cc {args} {' '.join([*one.values(), *two.values()])} hq = {'grind (hq)' if grind else 'hq'}")


def has_bool(rust):
    """Whether omega can't take a value of this type apart, because of a bool or something with cases or items."""
    return not Ty(rust).flat() and not Ty(rust).item


def uses_bool(f):
    return has_bool(f.ret) or any(has_bool(t) for _, t in f.params)


# Two different answers can both keep the same promise. Take the bigger of two numbers and promise only that the
# result is at least `x` and at least `y`. For 0 and 0, 0 passes and so does 1. The proof is fine. The promise is
# the weak part.
def unique_head(f, suffix, req, extra=False, goal=None):
    """The question Couplet is built on, as a lemma: if res_r and res_s both meet the contract for the same input,
    they are equal. With `goal`, it claims that instead of "they are equal".
    Returns the statement, the facts to pass a tactic, and the goal's parts."""
    places, args, binds, facts = inputs(f)
    rt = Ty(f.ret)
    hyps = facts + [(f"rgr{i}", h) for i, h in enumerate(rt.ranges("res_r") + kept_lengths(f, places, "res_r"))]
    hyps += [(f"rgs{i}", h) for i, h in enumerate(rt.ranges("res_s") + kept_lengths(f, places, "res_s"))]
    hyps += [("hq", requires_at(f, places)), ("hr", ensures_at(f, places, "res_r")), ("hs", ensures_at(f, places, "res_s"))]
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
    """grind reads what omega doesn't: booleans, lists, own types, and a contract written case by case with `→` or `cond`."""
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


def proof_of(shape_text, tactic="grind"):
    """A term that proves a contract at concrete numbers, if it holds there."""
    if shape_text is None:
        return tactic
    t = shape_text.strip()
    if is_unit(t):
        return "tt"
    if t.startswith("Lift"):
        return f"record {{ lower = {tactic} }}"
    return tactic


# How AnTT says what the type of a wrong proof computes to.
COMPUTED = re.compile(r"computed as far as they go, the two types are `[^`]*` \(expected\) and `([^`]*)`\s*\(found\)")


def computed_types(output, lemmas, file_name):
    """From the probes' refusals, the computed type of each ensures and requires."""
    found = {}
    for path, line, block in errors_by_line(output, file_name):
        if not path.endswith(file_name):
            continue
        key = lemmas.key_at(line)
        m = COMPUTED.search(block)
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
    if not any(k.startswith("res_") for k in values):
        return None
    return {"inputs": {p: value_of(values, f"in_{p}", t) for p, t in f.params},
            "r": value_of(values, "res_r", f.ret), "s": value_of(values, "res_s", f.ret)}


def is_open_list(rust):
    """`[u8]`, what a `&mut [u8]` points to. An array `[u8; 4]` isn't one."""
    return rust.startswith("[") and ";" not in rust


def answer_values(f, answer):
    """{name: value} for an answer: the value after the call for each `&mut` parameter, then the result."""
    return {name: answer if len(f.answer) == 1 else answer[str(i)] for i, name in enumerate(f.answer)}


def answers_near(f, at, limit=9):
    """A few whole answers for this input. For a `&mut` parameter the first value to try is the one it had."""
    choices, after = [], {p: t for p, t in late_params(f)}
    for name in f.answer:
        t = after.get(name, f.returns)
        found = [at[name], *changes(t, at[name]), *Ty(t).samples()] if name in after else Ty(t).samples()
        choices.append([v for k, v in enumerate(found) if v not in found[:k]])
    rows = [row[0] if len(row) == 1 else {str(i): v for i, v in enumerate(row)} for row in itertools.islice(itertools.product(*choices), 40 * limit)]
    return [row for row in rows if fits_input(f, at, row)][:limit]


def fits_input(f, at, answer):
    """Whether this answer is a real one: each part fits its type, and a `&mut` slice keeps its length."""
    return fits(f.ret, answer, f.usize_bits) and all(
        len(answer_values(f, answer)[p]) == len(at[p]) for p, t in late_params(f) if is_open_list(t))


def searched_counterexamples(f, limit=27, req=""):
    """For a bool result, the only possible pair is true and false: try them at sample inputs. For a
    struct with a bool field (where omega prints no values), try results that differ in one field."""
    ty = Ty(f.ret)
    if late_params(f):
        found = [{"inputs": at, "r": r, "s": s} for at in candidate_inputs(f, 9, req) for r in answers_near(f, at, 3)
                 for s in changes(f.ret, r)[:4] if fits_input(f, at, s)]
        return found[:limit]
    if ty.variants or ty.item and f.ret != SLICE or ty.fields and not all(Ty(t).bound or t == "bool" for _, t in ty.fields):
        found = [{"inputs": at, "r": r, "s": s} for at in candidate_inputs(f, 6, req) for r in ty.samples()[:3] for s in changes(f.ret, r)[:3]]
        return [cex for cex in found if fits(f.ret, cex["s"])][:limit]
    if not has_slice(f) and f.ret != "bool" and not (ty.fields and has_bool(f.ret)):
        return []
    samples = candidate_inputs(f, limit, req)
    if f.ret == "bool":
        return [{"inputs": c, "r": "true", "s": "false"} for c in samples]
    if f.ret == SLICE:
        # The whole slice can be too long to be an allowed answer. So try a short one first: just one byte.
        slices = [(c, c[p]) for c in samples for p, t in f.params if t == SLICE and c[p]] or [(c, [0]) for c in samples]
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
    pair = ["true", "false"] if f.ret == "bool" else Ty(f.ret).samples()[:2]
    found = [(at, answers_near(f, at)[:2] if late_params(f) else pair) for at in allowed_inputs(f, req, refusals)[:3]]
    return [{"inputs": at, "r": two[0], "s": two[1]} for at, two in found if len(two) == 2 and two[0] != two[1]]


def literal_args(f, at):
    return [f"({Ty(t).literal(at[p])})" for p, t in f.params]


def confirm_lemma(f, cex, req_text, ens_text, tag, unfolding=""):
    """No COUPLET without this one. AnTT checks that the input is allowed, that the two results differ, and that
    both meet ensures."""
    r, s = cex["r"], cex["s"]
    return passing_lemma(f, f"confirm{tag}", cex["inputs"], [r, s], [Ty(f.ret).differ(r, s)], req_text, ens_text, unfolding)


def answer_lemma(f, at, result, req_text, ens_text, tag, unfolding="", tactic="grind"):
    """AnTT checks that the input is allowed and that this result meets ensures."""
    return passing_lemma(f, f"answer{tag}", at, [result], [], req_text, ens_text, unfolding, tactic)


def value_lemma(f, at, tag, unfolding=""):
    """Wrong on purpose. AnTT's refusal prints what the contract says at this input, with every number worked out."""
    return (f"pub couplet-value{tag}-{f.cname} {{𝓁}} : {ctx(f)} (res_r : {Ty(f.ret).antt}) → "
            f"{ensures_at(f, literal_args(f, at), 'res_r')} → ⊥\n"
            f"{unfold_line(f, unfolding)}"
            f"couplet-value{tag}-{f.cname} ct cc res_r = λ h. h")


def some_lemma(f, at, tag, unfolding="", proof="grind (usize_bits_cases)"):
    """If requires allows this input, some result fits its type and meets ensures. grind looks for that result by itself.
    A usize has 32 or 64 bits, and usize_bits_cases says so. A contract may depend on that number."""
    args, rt = literal_args(f, at), Ty(f.ret)
    fits = real_facts(f, f.ret, "res_r") + kept_lengths(f, args, "res_r")
    return (f"pub couplet-some{tag}-{f.cname} {{𝓁}} : {ctx(f)} → {requires_at(f, args)} → "
            f"(res_r : {rt.antt}) × {''.join(f'({fact}) × ' for fact in fits)}({ensures_at(f, args, 'res_r')})\n"
            f"{unfold_line(f, unfolding)}"
            f"couplet-some{tag}-{f.cname} ct cc hq = {proof}")


def unfold_line(f, names=""):
    """AnTT works out take and drop by itself. For replicate it wants to be asked. It refuses a name that comes twice,
    and dict.fromkeys drops those."""
    names = (["replicate"] if has_slice(f) else []) + names.split()
    return f"unfolding {' '.join(dict.fromkeys(names))}\n" if names else ""


def passing_lemma(f, name, at, results, extra, req_text, ens_text, unfolding, tactic="grind"):
    """The input and the results fit their types, the input meets requires, and each result meets ensures. `unfolding`
    names the specs that the proof may look inside. The statement stays the same."""
    args = literal_args(f, at)
    rt = Ty(f.ret)
    parts = [(fact, "omega") for p, t in f.params for fact in Ty(t).real_ranges(at[p], f.usize_bits)]
    parts += [(fact, "omega") for v in results for fact in rt.real_ranges(v, f.usize_bits)] + extra
    parts += [(fact, "refl") for v in results for fact in kept_lengths(f, args, f"({rt.literal(v)})")]
    parts += [(requires_at(f, args), proof_of(req_text))]
    parts += [(ensures_at(f, args, f"({rt.literal(v)})"), proof_of(ens_text, tactic)) for v in results]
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
    facts = real_facts(f, f.ret, "res_r", given=True) if grind and not rt.flat() else rt.ranges("res_r")
    facts = facts + kept_lengths(f, args, "res_r")
    names = [f"rgr{i}" for i in range(len(facts))]
    no_result = f"(res_r : {rt.antt}) → " + "".join(f"{h} → " for h in facts) + f"{ensures_at(f, args, 'res_r')} → ⊥"
    tactic = "grind" if grind or has_bool(f.ret) else "omega"
    proof = f"λ res_r {' '.join(names + ['hr'])}. {tactic} ({', '.join(names + ['hr'])})"
    return (f"pub couplet-impossible{tag}-{f.cname} {{𝓁}} : {ctx(f)} → "
            f"({requires_at(f, args)}) × ({no_result})\n"
            f"{unfold_line(f, unfolding) if grind else ''}"
            f"couplet-impossible{tag}-{f.cname} ct cc = ({proof_of(req_text)}, {proof})")


def allowed_lemma(f, at, req_text, tag, unfolding=""):
    """AnTT checks that this input fits its types and meets requires."""
    parts = [(fact, "omega") for p, t in f.params for fact in Ty(t).real_ranges(at[p], f.usize_bits)]
    parts += [(requires_at(f, literal_args(f, at)), proof_of(req_text))]
    return (f"pub couplet-allowed{tag}-{f.cname} {{𝓁}} : {ctx(f)} → "
            f"{' × '.join('(' + p + ')' for p, _ in parts)}\n"
            f"{unfold_line(f, unfolding)}"
            f"couplet-allowed{tag}-{f.cname} ct cc = ({', '.join(q for _, q in parts)})")


def refused_lemma(f, at, result, req_text, ens_text, tag, unfolding="", more=()):
    """AnTT checks that the input is allowed, that this result fits its type, and that it can't meet ensures. `more` are facts that
    follow from `hr`, which says that it does."""
    args, rt = literal_args(f, at), Ty(f.ret)
    literal = f"({rt.literal(result)})"
    extra = [(fact, "omega") for fact in rt.real_ranges(result, f.usize_bits)] + [(fact, "refl") for fact in kept_lengths(f, args, literal)]
    extra += [(f"{ensures_at(f, args, literal)} → ⊥", f"λ hr. grind ({', '.join(['hr', *more])})")]
    return passing_lemma(f, f"refused{tag}", at, [], extra, req_text, ens_text, unfolding)


def ruled_out_lemma(f, at, tag, unfolding=""):
    """AnTT checks that requires doesn't allow this input."""
    return (f"pub couplet-ruledout{tag}-{f.cname} {{𝓁}} : {ctx(f)} → {requires_at(f, literal_args(f, at))} → ⊥\n"
            f"{unfold_line(f, unfolding)}"
            f"couplet-ruledout{tag}-{f.cname} ct cc hq = grind (hq)")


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
    params = sorted(f.params, key=lambda param: bool(Ty(param[1]).item))
    names = [p for p, _ in params]
    choices = [slice_samples(p, req) if t == SLICE else Ty(t).samples() for p, t in params]
    return [dict(zip(names, combo)) for combo in itertools.islice(itertools.product(*choices), limit)]


def sample_inputs(f):
    """The inputs that every contract is tried at. The first 27 combinations never change the first of many parameters.
    So after them, each number, bool, enum and slice also takes each of its values once, with the rest left alone.
    If there are at most 64 inputs in all, every one of them is tried."""
    found = candidate_inputs(f)

    def each_sample(rust, value):
        ty = Ty(rust)
        if ty.fields:
            return [dict(value, **{name: v}) for name, t in ty.fields for v in each_sample(t, value[name])]
        top = 2 ** 64 - 1
        more = {"usize": [top], "isize": [["pos", top // 2], ["negsuc", top // 2]]}.get(rust, []) if f.usize_bits == 64 else []
        return ty.samples(max(9, min(len(ty.variants or ()), 64))) + more   # of an enum, each case at least once, up to 64 of them

    found += [dict(found[0], **{p: v}) for p, t in f.params for v in each_sample(t, found[0][p])]
    whole = [Ty(t).every_value(64) for _, t in f.params]
    if None not in whole and math.prod(map(len, whole)) <= 64:
        found += [dict(zip([p for p, _ in f.params], c)) for c in itertools.product(*whole)]
    return [at for k, at in enumerate(found) if at not in found[:k]]


def fits(rust, value, usize_bits=32):
    """Whether a value found in AnTT's text is a real one of this type (usize as in real_ranges)."""
    ty = Ty(rust)
    if ty.fields is not None:
        return all(fits(t, value[name], usize_bits) for name, t in ty.fields)
    if ty.variants:
        return all(fits(t, v, usize_bits) for (_, t), v in zip(ty.payload(value), value[1:]))
    if ty.item:
        return len(value) <= SLICE_LIMIT and ty.length in (None, len(value)) and all(fits(ty.item, v, usize_bits) for v in value)
    return not ty.bound or value < (2 ** usize_bits // ty.sized if ty.sized else ty.bound) and not (rust == "char" and 0xD800 <= value < 0xE000)


def printed_values(block):
    """The values a refusal names, like `in_x` = `Some 5` or `in_s.now` = `1 ∷ 2 ∷ []`, as text. A list that AnTT cuts off
    isn't one."""
    block = block.replace("«", "").replace("»", "")
    return {name: a or b for name, a, b in re.findall(r"`([^`]+)` = (?:`([^`]*)`|([\w-]+(?:\.[\w-]+)*))", block) if "…" not in a}


VALUE_WORD = re.compile(r"\s*(\[\]|∷|[(){};,=]|[^\s(){};,=∷\[\]]+)")


def read_value(text, rust):
    """A value as AnTT prints it, like `Some record {lo = 2; hi = 3}`. None if it isn't one of this type."""
    words, i, text = [], 0, text.replace("«", "").replace("»", "")
    while i < len(text.rstrip()):
        if not (m := VALUE_WORD.match(text, i)):
            return None
        words.append(m[1])
        i = m.end()

    def take(word=None):
        found = words.pop(0)
        if word and found != word:
            raise ValueError(found)
        return found

    def opens(ty, whole):
        """Whether the bracket that comes next is a part of this value, and not only around it: a tuple's own, or the one around
        the first item of a list, as in `(Some 5) ∷ []`."""
        depth = 0
        for i, word in enumerate(words):
            depth += (word == "(") - (word == ")")
            if word == "," and depth == 1 and ty.is_tuple:
                return True
            if depth == 0:
                return bool(ty.item) and whole and words[i + 1:i + 2] == ["∷"]
        return ty.is_tuple

    def value(ty, whole):
        """`whole` is whether a case may take its payload here without brackets around it."""
        if ty.is_tuple and len(ty.fields) == 1:   # to AnTT, a tuple of one is the value in it
            return {"0": value(Ty(ty.fields[0][1]), whole)}
        if words[0] == "(" and not opens(ty, whole):
            take()
            found = value(ty, True)
            take(")")
            return found
        if ty.is_tuple:
            take("(")
            found = {}
            for n, (f, t) in enumerate(ty.fields):
                if n:
                    take(",")
                found[f] = value(Ty(t), True)
            take(")")
            return found
        if ty.rust == "()":
            return take("tt") and {}
        if ty.fields:
            take("record")
            take("{")
            found, types = {}, dict(ty.fields)
            while words[0] != "}":
                name = take()
                take("=")
                found[name] = value(Ty(types[name]), True)
                if words[0] == ";":
                    take()
            take()
            return found if found.keys() == types.keys() else take("nothing")
        if ty.variants:
            ctor = take()
            fields = next(fields for c, _, fields in ty.variants if c == ctor.rpartition(".")[2])
            return [ctor.rpartition(".")[2]] + [value(Ty(t), False) for _, t in fields]
        if ty.item:
            if ty.wrapped:
                take("record"), take("{"), take("now"), take("=")
            found = []
            while words[0] != "[]" or whole and words[1:2] == ["∷"]:   # an empty list can be an item, too
                found.append(value(Ty(ty.item), False))
                take("∷")
            take()
            if ty.wrapped:
                take("}")
            return found
        word = take()
        return word if ty.rust == "bool" and word in ("true", "false") else int(word)

    try:
        found = value(Ty(rust), True)
        return None if words else found
    except (ValueError, IndexError, KeyError, StopIteration):
        return None


def value_of(printed, name, rust):
    """One value of this type, from the ones a refusal names. What it doesn't name is the plainest one."""
    ty = Ty(rust)
    if name in printed and (found := read_value(printed[name], rust)) is not None:
        return found
    if ty.fields is not None:
        return {fl: value_of(printed, f"{name}.{fl}", t) for fl, t in ty.fields}
    if ty.variants:
        ctor, _, fields = next((v for v in ty.variants if printed.get(name, "").split(" ")[0].rpartition(".")[2] == v[0]), ty.variants[0])
        return [ctor] + [value_of({}, "", t) for _, t in fields]
    if ty.item:
        seen = name + (".now" if ty.wrapped else "")
        if seen in printed and (found := read_value(printed[seen], f"Vec<{ty.item}>")) is not None:
            return found
        n = printed.get(f"length {seen}", "0")
        n = ty.length if ty.length is not None else int(n) if n.isdigit() else 0
        return [97 if rust in TEXTS else value_of({}, "", ty.item)] * min(n, SLICE_LIMIT + 1)   # one too many doesn't fit
    word = printed.get(name, "")
    return (word if word in ("true", "false") else "false") if rust == "bool" else int(word) if word.isdigit() else 0


def named_input(f, block, cases=()):
    """The input that a refusal names, or None. In a proof with a line for each case, that line says which case it is."""
    printed = printed_values(block)
    texts = next((texts for texts, *_ in cases if len(cases) > 1 and f" ct cc {' '.join(texts)} " in block), None)
    if not texts:
        return {p: value_of(printed, f"in_{p}", t) for p, t in f.params} if any("in_" in name for name in printed) else None
    names = {n: t for case_texts, inside, *_ in cases if case_texts == texts for n, t in inside.items()}
    def filled(m):
        return f"({Ty(names[m[0]]).literal(value_of(printed, m[0], names[m[0]]))})" if m[0] in names else m[0]
    return {p: read_value(re.sub(r"in_[\w-]*", filled, text), t) for (p, t), text in zip(f.params, texts)}


def changes(rust, value):
    """This value with one thing in it changed, each time to something near."""
    ty = Ty(rust)
    if ty.fields is not None:
        return [dict(value, **{name: v}) for name, t in ty.fields for v in changes(t, value[name])]
    if ty.variants:
        inside = [[*value[:i + 1], v, *value[i + 2:]] for i, (_, t) in enumerate(ty.payload(value)) for v in changes(t, value[i + 1])]
        return inside + [v for v in ty.samples() if v[0] != value[0]]
    if ty.item:
        found = [value[:i] + [v] + value[i + 1:] for i in sorted({0, 1, len(value) - 1}) if 0 <= i < len(value)
                 for v in changes(ty.item, value[i])[:2]]
        return found if ty.length is not None else found + [v for v in ty.samples() if v != value][:3]
    if rust == "bool":
        return ["false" if value == "true" else "true"]
    return [value + 1, value - 1] if value else [1]


def printed_pairs(block, f):
    """Two results at one input that a refusal of uniqueness points at. Where it names only a part, one thing in the rest is
    changed. Only leads: each counts once confirm_lemma passes."""
    printed = printed_values(block)
    if not any(name.startswith("res_") or " res_" in name for name in printed):
        return []
    at = {p: value_of(printed, f"in_{p}", t) for p, t in f.params}
    r, s = value_of(printed, "res_r", f.ret), value_of(printed, "res_s", f.ret)
    pairs = [(r, s)] + [(r, v) for v in changes(f.ret, r)] + [(s, v) for v in changes(f.ret, s)]
    return [{"inputs": at, "r": a, "s": b} for a, b in pairs
            if a != b and fits(f.ret, a) and fits(f.ret, b) and all(fits(t, at[p]) for p, t in f.params)
            and fits_input(f, at, a) and fits_input(f, at, b)]


def allowed_inputs(f, req, refusals, limit=80, small=range(2, 17), cases=()):
    """Inputs that may meet requires, most likely first: the values in the tactics' refusals to call requires
    impossible, the usual samples, the numbers written in requires, then small numbers. AnTT decides."""
    found = []
    if not small and any(Ty(t).item for _, t in f.params):
        limit *= 2   # each number below also becomes the first item of a list, and that may push no other input off the end

    def add(at):
        if at not in found and all(at[p] is not None and fits(t, at[p], f.usize_bits) for p, t in f.params):
            found.append(at)

    def everywhere(rust, n, sign="pos"):
        """The number n in every place of this type that holds a number."""
        ty = Ty(rust)
        if ty.fields is not None:
            return {fl: everywhere(t, n, sign) for fl, t in ty.fields}
        if ty.variants:
            ctor, _, fields = max(ty.variants, key=lambda v: (len(v[2]), v[0] == sign))
            return [ctor] + [everywhere(t, n, sign) for _, t in fields]
        if ty.item:
            return [value_of({}, "", ty.item)] * (ty.length if ty.length is not None else min(n, SLICE_LIMIT + 1))
        return "true" if rust == "bool" else n

    def as_item(rust, n, sign="pos"):
        """A list with the number n as its first item, which is then its sum and its largest item, too. None for another type."""
        ty = Ty(rust)
        return [everywhere(ty.item, n, sign)] + [value_of({}, "", ty.item)] * ((ty.length or 1) - 1) if ty.item else None

    for block in refusals:
        if at := named_input(f, block, cases):
            add(at)
    samples = candidate_inputs(f, req=req)
    for at in samples:
        add(at)
    signs = ("pos", "negsuc") if any(p in SIGNED for _, t in f.params for p in parts_of(t)) else ("pos",)
    # After a refusal, each number in the contract counts. They go in before the neighbours below, because the list has an
    # end. AnTT leaves out the middle of a long contract, so they come from the source too.
    said = "" if small else f"{req} {getattr(f, 'clauses_text', '')}"
    for n, sign in itertools.product(sorted(set(map(int, re.findall(r"(?<![\w-])\d{1,39}(?![\w-])", said)))), signs):
        add({p: everywhere(t, n, sign) for p, t in f.params})
        for p, t in f.params:
            add(dict(samples[0], **{p: everywhere(t, n, sign)}))
            add(dict(samples[0], **{p: as_item(t, n, sign)}))
    numbers = sorted({n + d for n in map(int, re.findall(r"(?<![\w-])\d+(?![\w-])", req)) for d in (-1, 0, 1) if n + d >= 0})
    for n, sign in itertools.product(numbers, signs):
        add({p: everywhere(t, n, sign) for p, t in f.params})
        for p, t in f.params:
            for base in samples[:2]:
                add(dict(base, **{p: everywhere(t, n, sign)}))
    for n, sign in itertools.product(numbers, signs):
        for p, t in f.params:
            add(dict(samples[0], **{p: as_item(t, n, sign)}))
    found = found[:limit - 15]
    for n in small:
        add({p: everywhere(t, n) for p, t in f.params})
    return found


def open_lists(rust):
    """The lists in a type that can have any length."""
    return [t for t in parts_of(rust) if Ty(t).item and Ty(t).length is None]


def may_grow(f):
    """Whether the answer holds a list that can get longer, up to a length that no computer can hold. Items that take no room,
    like `[u8; 0]`, are different: a computer does hold the longest list of those."""
    return bool(open_lists(f.ret)) and all(bytes_of(Ty(t).item)[0] for ty in f.types for t in open_lists(ty))


def named_lengths(refusals):
    """How long the refusals say a list in the input is."""
    return [int(value) for block in refusals for name, value in printed_values(block).items()
            if name.startswith("length ") and "res_" not in name and value.isdigit()]


def out_of_reach(f, refusals, cases=()):
    """An input that a refusal names, as text, if Couplet can't try it: too many items, or too big for a usize of 32 bits."""
    places = {f"in_{p}": t for p, t in f.params}
    for _, names, *_ in cases:
        places.update(names)
    for block in refusals:
        printed = printed_values(block)
        for place, t in places.items():
            for name in ([f"length {place}{'.now' if Ty(t).wrapped else ''}"] if Ty(t).item else number_terms(place, t, ("usize", "<isize"))):
                size = int(printed[name]) if printed.get(name, "").isdigit() else 0
                if size > (SLICE_LIMIT if Ty(t).item else 2 ** f.usize_bits // (Ty(t).sized or 1) - 1):
                    # A part of a value, like the number inside an isize, says little. So then it's the whole value.
                    whole = next((p for p, _ in f.params if place.startswith(f"in_{p}-") and not Ty(t).item), None)
                    if whole and (at := named_input(f, block, cases)):
                        return f"{whole} = {show_value(shown_at(f, at)[whole])}"
                    return f"{name.replace('in_', '', 1)} = {size}"
    return None


def results_to_try(f, at, refusals):
    """Results that may pass at this input, most likely first: the ones a refusal names, then the inputs of the result's
    type, then the usual samples. AnTT decides."""
    printed = [values for values in map(printed_values, refusals) if any("res_r" in name for name in values)]
    results = [value_of(values, "res_r", f.ret) for values in printed]
    results += answers_near(f, at, 16) if late_params(f) else [at[p] for p, t in f.params if t == f.ret] + Ty(f.ret).samples()
    return [r for k, r in enumerate(results) if fits_input(f, at, r) and r not in results[:k]]


def worked_out(f, refusals):
    """The results that AnTT's refusals of `value_lemma` spell out: `Path ℕ res_r 42` says 42. Only whole ones: where AnTT got
    stuck, a name is left in the text."""
    found = []
    for block in refusals:
        parts = {}
        for part, term in suggested(m[1]) if (m := COMPUTED.search(block)) else ():
            parts.setdefault(part, bare(term))
        result = read_value(f"({parts['']})", f.ret) if "" in parts else None   # the brackets are part of a tuple
        if parts and "" not in parts and all(re.fullmatch(r"[0-9]+|true|false", term) for term in parts.values()):
            result = value_of({f"res_r{part}": term for part, term in parts.items()}, "res_r", f.ret)
        if result is not None and result not in found and fits(f.ret, result, f.usize_bits):
            found.append(result)
    return found


def names_to_unfold(refusals, names=""):
    """AnTT can refuse a proof because a tactic doesn't look inside a spec by itself. Its refusal then gives the `unfolding`
    line that helps, or lists what such a line may name. Gives the names so far and the new ones. Only plain names count, as in
    a saved attempt."""
    found = [m[1].split() for block in refusals
             if (m := re.search(rf"write the line `unfolding ({NAME}(?: {NAME})*)` under the signature", block))]
    found += [re.findall(r"`([^`]+)`", m[1]) for block in refusals
              if (m := re.search(r"an `unfolding` line may name them: (`[^`]+`(?:, `[^`]+`)*)", block))]
    for new in found:
        # usize_bits stays shut: usize_bits_cases says all that a proof needs of it.
        new = [name for name in new if re.fullmatch(NAME, name) and name.rpartition(".")[2] != "usize_bits"]
        if new:
            return " ".join(dict.fromkeys(names.split() + new))
    return names


# ---------------------------------------------------------------- an answer for every input, asked once

BIT_FACTS, BIT_BOUNDS = ["bit_and-le_left", "bit_and-le_right"], ["bit_or-lt-two-pow", "bit_xor-lt-two-pow"]
EVERY_IMPORTS = ["from RattleGenerated.Prelude use min, max, ◌+◌, ◌-◌, ◌*◌, ◌/◌, ◌%◌, bit_and, bit_or, bit_xor, cond, ltb, leb, "
                 "length, take, drop, ◌++◌", "from Prim.Native.Nat use suc", "from Prim.Native.Nat.Arith use arith",
                 "from RattleChecker.Goals.EachItem use EachItem, ItemsEnded",
                 f"from native.Bits use {', '.join(BIT_FACTS + BIT_BOUNDS)}",
                 "abbrev couplet-says {𝓁} : {A : Type 𝓁} {B : Type 0} → (A → B) → Type 0\ncouplet-says {B = B} _ = B"]


COMPUTE = "search (arith, usize_bits_cases)"   # AnTT works out both sides, with numbers of any size


def usize_top(f):
    """The first number that doesn't fit a usize, as AnTT text."""
    return str(2 ** 64) if f.usize_bits == 64 else "2 ^ usize_bits"


def bytes_of(rust, usize_bits=32):
    """The fewest and the most bytes that a value takes up. Rust promises an exact size only for numbers, bools and arrays of
    those. A struct or an enum can have gaps, so for each part count a whole page more."""
    rust = rust.removeprefix("<")   # a byte of a text is an "<i8"
    ty = Ty(rust)
    if rust in BYTES:
        return (usize_bits // 8 if rust in ("usize", "isize") else BYTES[rust]), BYTES[rust]
    if ty.length is not None:
        return tuple(ty.length * n for n in bytes_of(ty.item, usize_bits))
    if ty.item:
        return 4, 64   # an address and a number or two
    cases = [ty.fields] if ty.variants is None else [fields for *_, fields in ty.variants]
    sizes = [[bytes_of(t, usize_bits) for _, t in fields] for fields in cases]
    fewest = max(sum(n for n, _ in case) for case in sizes) or int(len(cases) > 1)   # something has to say which case it is
    return fewest, PAGE + sum(PAGE + n for case in sizes for _, n in case)


def real_facts(f, rust, name, given=False):
    """What is true of every real value of this type. All the items of a list together take up less than half of the bytes that
    a usize can count, so a list of u64 is never as long as the longest one of u8. A text needs a second look: without `given`
    these are values that surely exist, and with it there may be more than really exist. See Ty.ranges.
    ItemsEnded says the same as EachItem, item by item. So AnTT can work it out for a list that it knows."""
    top = usize_top(f)
    facts = Ty(rust).ranges(name, top, room=lambda item, length: [f"{max(2 * bytes_of(item, f.usize_bits)[0], 1)} * {length} < {top}"], given=given)
    return [fact.replace("EachItem {0, 0}", "ItemsEnded {0}") for fact in facts]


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
    if m := re.fullmatch(r"res_r([\w.-]*)", side):
        return [(m[1], other)]
    pairs = None
    if (a := cut_at(side, ("∷",))) and (b := cut_at(bare(other), ("∷",))):   # item by item
        pairs = [(a[0], b[0]), (a[2], b[2])]
    elif side.startswith("suc "):
        return solved(side[4:], f"({other} - 1)")
    elif " " in side and (a := words_of(side)) and (b := words_of(bare(other))) and a[0] == b[0] and (a[0][0].isupper() or a[0] in ("pos", "negsuc")):
        pairs = list(zip(a[1:], b[1:]))   # Some r against Some x
    if pairs:
        return [found for a, b in pairs if "res_r" in a for found in solved(a, b if re.fullmatch(r"[\w.-]+", b) else f"({bare(b)})")]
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


def suggested(text, named=True):
    """Terms that the printed contract compares the result with, solved for the result: [(part of the result, term)]. Clauses
    with names are read only if `named`."""
    text = bare(text)
    if m := re.match(r"Lift \{[^}]*\} ", text):
        return suggested(text[m.end():], named)
    if m := LEIBNIZ.match(text):
        return [("", f"({m[1]})")]
    if named and (m := re.fullmatch(r"record \{(.*)\}", text, re.S)):   # clauses with names: record {exact : …; bound : …}
        return [found for part in split_top(m[1], ";") for found in suggested(part.partition(" : ")[2])]
    for signs in (("→",), ("⊎",), ("×",)):
        if parts := cut_at(text, signs):
            return suggested(parts[0], named) + suggested(parts[2], named)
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


GUESS_WORDS = set("+ - * / % ^ ++ ∷ [] true false min max bit_and bit_or bit_xor cond ltb leb length take drop suc".split())


def is_plain(names, term, ctors=()):
    """Whether a guess is made only of numbers, these names, the cases of the types here and the words above. The text comes
    from a stranger's contract, so anything else is dropped: it could be out of scope, or say more than a value."""
    inside = "|".join(map(re.escape, names)) or "$^"
    return "\n" not in term and all(word in GUESS_WORDS or word in ctors or re.fullmatch(rf"[0-9]+|({inside})(\.[\w-]+)*", word)
                                    for word in re.findall(r"[^\s(),]+", term))


def number_terms(name, rust, kinds=()):
    ty = Ty(rust)
    if ty.fields is not None:
        return [term for fl, t in ty.fields for term in number_terms(f"{name}.{fl}", t, kinds)]
    return [name] if ty.bound and (not kinds or rust in kinds) else []


def answers_to_suggest(f, case, limit=16):
    """Results that may pass at this case of the inputs, written with their names: what the contract compares the result
    with, then the inputs, then the numbers in the contract. Only guesses. If they aren't enough, AnTT refuses the lemma."""
    _, names, _, results = case
    ctors = {}   # each case's name as a lemma writes it. None if two enums here share it.
    for ty in map(Ty, {p: True for t in [f.ret, *names.values()] for p in parts_of(t)}):
        for ctor, _, _ in ty.variants or ():
            ctors[ctor] = ty.before + ctor if ctors.get(ctor, ty.before + ctor) == ty.before + ctor else None
    numbers = [n for name, t in names.items() for n in number_terms(name, t)]
    numbers += sorted({n for _, _, ens in results for n in re.findall(r"(?<![\w.-])[0-9]+(?![\w-])", ens)}, key=int) + ["0"]

    def values(rust, part, terms, ens):
        """Terms of this type. What the contract says goes first, then an input of the same type."""
        ty, own = Ty(rust), terms.get(part, [])
        if rust == "bool":
            return ["true", "false"]
        if ty.bound:
            return own + [f"({a} - {a} % {b})" for a in own[:2] for b in re.findall(r"res_r[\w.-]* % ([0-9]+)", ens)[:1]] + numbers
        own = own + [name for name, t in names.items() if t == rust]
        if ty.item:
            now = ".now" if ty.wrapped else ""
            lists = terms.get(part + now, []) + [name + (".now" if Ty(t).wrapped else "") for name, t in names.items()
                                                 if Ty(t).item == ty.item] + [Ty(f"Vec<{ty.item}>").literal([value_of({}, "", ty.item)] * (ty.length or 0))]
            return own + [f"(record {{now = {v}}})" for v in lists] if ty.wrapped else own + [v if re.fullmatch(r"[\w.-]+", v) else f"({v})" for v in lists]
        if ty.variants:
            rows = [[f"({' '.join([ty.before + ctor, *c])})" for c in itertools.islice(itertools.product(
                    *[values(t, f"{part}-{i}", terms, ens)[:6] for i, (_, t) in enumerate(fields)]), 6)] for ctor, _, fields in ty.variants]
            return own + [v for group in itertools.zip_longest(*rows) for v in group if v]
        if rust == "()":
            return ["tt"]
        parts = [list(dict.fromkeys(values(t, f"{part}.{fl}", terms, ens)))[:6] for fl, t in ty.fields]
        rows = itertools.islice(itertools.product(*parts), limit)
        if ty.is_tuple:
            return own + ["(" + ", ".join(c) + ")" for c in rows]
        return own + ["(record {" + "; ".join(f"{fl} = {v}" for (fl, _), v in zip(ty.fields, c)) + "})" for c in rows]

    found = []
    for text, inside, ens in results:
        if ens == "⊥":
            continue
        terms = {}
        # Which input AnTT's refusal names, if any, depends on the order of the guesses. So the first types still get none from
        # clauses with names.
        for part, term in suggested(ens, named=not has_old_hash(f)):
            term = re.sub(r"[^\s(),]+", lambda m: ctors.get(m[0].rpartition(".")[2]) or m[0], readable(term))
            if is_plain(names, term, ctors.values()):
                terms.setdefault(part, []).append(term)
        choices = [list(dict.fromkeys(values(t, name.removeprefix("res_r"), terms, ens)))[:limit] for name, t in inside.items()]
        rows = [dict(zip(inside, c)) for c in itertools.islice(itertools.product(*choices), limit)]
        found.append([re.sub(r"res_r[\w-]*", lambda m: row[m[0]], text) for row in rows])
    return list(dict.fromkeys(v for group in itertools.zip_longest(*found) for v in group if v))[:limit]


def ensures_in_source(f):
    """What ensures says in the source, in the shape in which AnTT prints a contract, for when AnTT cuts its own text short. Its first
    clause is `value` if it has no name, and the third is `unnamed-3`. What a `&mut` parameter holds after the call is part of the
    answer, so it's `res_r` here too."""
    names = [name or ("value" if i == 0 else f"unnamed-{i + 1}") for i, (name, _) in enumerate(f.promises)]
    texts = [text for _, text in f.promises]
    for p, _ in late_params(f):
        texts = [re.sub(rf"(?<![\w.-]){p}(?:\.new\b|(?![\w-]|\.old\b))", "res_r", text) for text in texts]
    if len(f.promises) == 1 and not f.promises[0][0]:
        return texts[0]
    return "record {" + "; ".join(f"{name} : ({text})" for name, text in zip(names, texts)) + "}"


def said_by(text, way=""):
    """What a contract says, part by part, each with the way to it from a proof of the whole: `.lower.gap`, or `.lower.value.1`
    for the second part of a clause."""
    text = bare(text)
    if m := re.match(r"Lift \{[^}]*\} ", text):
        return said_by(text[m.end():], way + ".lower")
    if m := re.fullmatch(r"record \{(.*)\}", text, re.S):   # clauses with names
        fields = [part.partition(" : ") for part in split_top(m[1], ";")]
        return [found for name, _, said in fields for found in said_by(said, f"{way}.{name.strip()}")]
    parts = []
    while not cut_at(text, ("→", "⊎", "↔")) and (cut := cut_at(text, ("×",))):
        parts.append(cut[0])
        text = cut[2]
    return [found for i, part in enumerate(parts + [text]) for found in said_by(part, f"{way}.{i}")] if parts else [(way, text)]


def read_off(text, rest):
    """A proof of the printed contract that leaves the result blank, because one part says `result ≡ …` and AnTT reads it off
    there. So the formula may be too long to print, or use names that only the crate knows. `rest` proves the other parts.
    None if no part is an equation like that. A guess: AnTT decides."""
    text = bare(text)
    if m := re.match(r"Lift \{[^}]*\} ", text):
        inner = read_off(text[m.end():], rest)
        return inner and f"record {{ lower = {inner} }}"
    if m := re.fullmatch(r"record \{(.*)\}", text, re.S):   # clauses with names
        parts = [(name.strip(), read_off(said, rest)) for name, _, said in (part.partition(" : ") for part in split_top(m[1], ";"))]
        if not any(p for _, p in parts) or not all(re.fullmatch(NAME, name) for name, _ in parts):   # AnTT can cut a name in two
            return None
        return "record { " + "; ".join(f"{name} = {p or rest}" for name, p in parts) + " }"
    if cut_at(text, ("→", "⊎", "↔")):
        return None
    parts = []
    while cut := cut_at(text, ("×",)):   # `a × b × c` is one flat triple
        parts.append(cut[0])
        text = cut[2]
    if parts:
        proofs = [read_off(part, rest) for part in parts + [text]]
        return f"({', '.join(proof or rest for proof in proofs)})" if any(proofs) else None
    sides = words_of(text)[2:] if text.startswith("Path ") else (cut_at(text, ("≡",)) or [])[::2]
    return "refl" if len(sides) == 2 and any(re.fullmatch(r"([\w.]*\b[A-Z]\w* )?(res_r|result)[\w.-]*", bare(side)) for side in sides) else None


def whole_ensures(f, ens):
    """The contract as AnTT printed it, or as the source has it: AnTT cuts a long one in the middle."""
    return f"Lift {{0, 𝓁}} ({ensures_in_source(f)})" if (ens == "?" or "…" in ens) and f.promises else ens


def by_formula(says, ens, rest):
    """A proof with the result that the contract spells out, if it does. `says` has the contract at each kind of result. One
    with a bracket too many is no lead: AnTT cut it in the middle."""
    return next(filter(None, (read_off(text, rest) for text in says + [ens] if balanced_parens(text))),
                "record { lower = refl }" if any(text == "?" or "…" in text for text in says) else None)


def spelled_lemma(f, at, proof, tag, unfolding=""):
    """If requires allows this input, the result that the contract spells out fits its type. AnTT works it out by itself, so it
    never has to be printed, and it can be a long list. `proof` is one of by_formula's."""
    args, rt = literal_args(f, at), Ty(f.ret)
    facts = real_facts(f, f.ret, "res_r") + kept_lengths(f, args, "res_r")
    return (f"pub couplet-spelled{tag}-{f.cname} {{𝓁}} : {ctx(f)} → {requires_at(f, args)} → "
            f"(res_r : {rt.antt}) × ({ensures_at(f, args, 'res_r')}){''.join(f' × ({fact})' for fact in facts)}\n"
            f"{unfold_line(f, unfolding)}"
            f"couplet-spelled{tag}-{f.cname} ct cc hq = ({', '.join(['_', proof] + [COMPUTE] * len(facts))})")


def every_lemmas(f, cases, tag, unfolding="", short=False, ens="?", roomy=False):
    """For every input that requires allows, a result passes. First the other way round: it can't be that no result passes,
    since these ones can't all fail. Then straight: grind looks for a result by itself. Last with the result that the contract
    spells out, if it does. One of them is enough. The proof has a line for each case of the inputs, and AnTT checks that none
    is missing.
    The statements don't depend on the guesses, so a wrong guess can only make AnTT refuse.

    A function that makes a list longer has no real result at the longest list of all, which no computer can hold. `short` asks
    the same about lists of up to a million items. That alone would hide a longer list where nothing passes for another reason.
    So `roomy` asks about every list again, and there the result may be as long as it likes.

    A part of ensures that doesn't mention the result has to follow from requires alone, so ask for each of those by itself too.
    That proves nothing about the result, but where the big question is too hard for AnTT, its answer here still names an input at
    which nothing passes."""
    places, _, binds, _ = inputs(f)
    top, most = usize_top(f), {}

    def room(item, length):
        """How long a real list can be. If Rust doesn't promise the size of an item, that number is one more variable."""
        fewest_bytes, most_bytes = bytes_of(item, f.usize_bits)
        if fewest_bytes == most_bytes:   # both are 0 for `[u8; 0]`: as many of those as a usize can count
            return [f"{max(2 * fewest_bytes, 1)} * {length} < {top}"]
        return [f"{length} ≤ {most.setdefault(item, f'most-{len(most)}')}"]

    def room_at_first(item, length):
        return room(item, length) + [f"{length} ≤ {MILLION}"] * short

    facts = [fact for p, t in f.params for fact in Ty(t).ranges(f"in_{p}", top, room=room_at_first, given=True)]
    rt, fits = Ty(f.ret), Ty(f.ret).ranges("res_r", top, room=(lambda item, length: []) if roomy else room) + kept_lengths(f, places, "res_r")
    hyps = []
    for item, name in most.items():
        fewest_bytes, most_bytes = bytes_of(item, f.usize_bits)
        hyps += [(name, f"({name} : ℕ)"), (f"{name}-fits", f"{max(2 * fewest_bytes, 1)} * {name} < {top}"),
                 (f"{name}-ends", f"{top} ≤ {2 * most_bytes} * {name} + {2 * most_bytes}")]
    hyps += [(f"rg{i}", fact) for i, fact in enumerate(facts)] + [("hq", requires_at(f, places))]
    ends = ensures_at(f, places, "res_r")
    given = f"{{𝓁}} : {ctx(f)} {binds}→ " + "".join(f"{h} → " for _, h in hyps)
    none = f"((res_r : {rt.antt}) → {''.join(h + ' → ' for h in fits)}{ends} → ⊥)"
    some = f"(res_r : {rt.antt}) × {''.join(f'({h}) × ' for h in fits)}({ends})"
    every, direct, formula = [], [], []
    ens = whole_ensures(f, ens)
    alone = {way: [] for way, says in said_by(ens) * (not short and not roomy) if re.fullmatch(rf"(\.({NAME}|\d+))*", way)
             and not re.search(r"\bres_r|\bresult\b|\?", says) and not is_unit(says)}
    bits = {(64 if f.usize_bits == 64 else "usize_bits") if t == "usize" else WIDTHS[t] for t in parts_of(f.ret) if t in WIDTHS}
    for case in cases:
        texts, _, req, results = case
        names = [n for n, _ in hyps if n not in most.values() and not (n == "hq" and is_unit(req))]
        if any("usize_bits" in fact for fact in [h for _, h in hyps] + fits):
            names.append("usize_bits_cases")
        left = f"ct cc {' '.join([*texts, *(n for n, _ in hyps)])}"
        tries = ", ".join(names + [f"hno {c}" for c in answers_to_suggest(f, case)])
        every.append(f"couplet-every{tag}-{f.cname} {left} hno = grind" + (f" ({tries})" if tries else ""))
        direct.append(f"couplet-direct{tag}-{f.cname} {left} = grind" + (f" ({', '.join(names)})" if names else ""))
        # The bits of `a ^ b` stay below a power of two that a and b stay below. grind needs to be told which power.
        rest = f"grind ({', '.join(names + BIT_FACTS + [f'{fact} {n}' for n in sorted(bits, key=str) for fact in BIT_BOUNDS])})"
        proof = by_formula([says for _, _, says in results], ens, rest)
        formula += [f"couplet-formula{tag}-{f.cname} {left} = ({', '.join(['_', *[rest] * len(fits), proof])})"] if proof else []
        # omega reads what is bound here by itself, and refuses a list with an entry that it can't read, such as a bool.
        both = ["omega" + " (usize_bits_cases)" * ("usize_bits_cases" in names), "grind" + f" ({', '.join(names)})" * bool(names)]
        for i, way in enumerate(alone):
            alone[way].append(f"couplet-alone{i}{tag}-{f.cname} {left} res_r = first_of ({', '.join(both)})")
    found = {"every": (none + " → ⊥", every), "every-direct": (some, direct), "every-formula": (some, formula)}
    found.update({f"every-alone{i}": (f"(res_r : {rt.antt}) → couplet-says (λ (h : {ends}). h{way})", lines)
                  for i, (way, lines) in enumerate(alone.items())})
    return {kind: f"pub couplet-{kind.partition('-')[2] or kind}{tag}-{f.cname} {given}{says}\n{unfold_line(f, unfolding)}" + "\n".join(lines)
            for kind, (says, lines) in found.items() if len(lines) == len(cases)}


def settle_inputs(places, names, refusals, shapes, new_file, run_all, limit=60, cases=None):
    """At each place, a function and an input, AnTT has to find a result that passes, unless requires rules that input
    out. `places` maps (function name, number) to (function, input, whether to show the result). `names` lists the specs
    that a function's proofs may look inside. Gives AnTT's answer for each place: its key, lemma and result.

    The first builds also ask about every input at once. If AnTT says yes, only the input to show is left. If it refuses, the
    input it names and the numbers in the contract become places too. Gives those answers, and the refusals, as well."""
    found, asked_before, broken = {}, set(), None
    every, doubts, functions = {}, {name: [] for name in names}, {name: f for (name, _), (f, _, _) in places.items()}
    cases = cases or {name: contract_cases(f, {("probe-req", name): shapes[name][0], ("probe-ens", name): shapes[name][1]})
                      for name, f in functions.items()}
    formulas = {name: [by_formula([says for _, _, says in results], whole_ensures(f, shapes[name][1]), COMPUTE) for *_, results in cases[name]]
                for name, f in functions.items()}

    def is_open(place):
        """No answer yet, or a result to show and none known. If nothing passes at one input, the others don't matter."""
        if any(p[0] == place[0] and a["key"][0] == "impossible-grind" for p, a in found.items()):
            return False
        if place[0] in every and not places[place][2]:
            return False
        return place not in found or places[place][2] and found[place]["result"] is None

    def questions(step, place):
        """What to ask next. In step a, grind finds most results by itself. A list would be too much for it, so there AnTT works
        out what the contract spells out. Step b asks again if there's more to unfold, and so do the second c and d: a spec can
        call another one.
        In step c, its refusal to call the place impossible names a result that passes, and another one prints the answer that
        the contract spells out. The rest are guesses, and at last the small numbers: a spec that counts bits has a small
        answer, but grind can't work out which one."""
        f, at, show = places[place]
        lists = any(Ty(p).item for p in parts_of(f.ret))   # nothing would keep its bytes below 256
        some = [("spelled", proof) for proof in dict.fromkeys(formulas[f.name]) if proof and (lists or step in "cd")]
        some += [] if lists else [("some", None)]
        ruled_out = [] if is_unit(shapes[f.name][0]) else [("ruled-out", None)]
        results = [("answer", result) for result in results_to_try(f, at, refusals[place])]
        if step in "ab":
            return (some or ruled_out) + (results[:1] if show else [])
        small = [("answer", n) for n in range(2, 17)] if Ty(f.ret).bound else []
        worked = [("worked-out", result) for result in worked_out(f, refusals[place])[:2]]
        return some + ruled_out + {"c": [("impossible-grind", None), ("value", None)], "d": worked + results[:1], "e": results + small}[step]

    def lemma(f, at, kind, result, tag):
        if kind == "spelled":
            return spelled_lemma(f, at, result, tag, names[f.name])
        if kind == "some":
            return some_lemma(f, at, tag, names[f.name])
        if kind == "ruled-out":
            return some_lemma(f, at, tag, names[f.name], "absurd (grind (hq))")
        if kind == "impossible-grind":
            return impossible_lemma(f, at, shapes[f.name][0], tag, True, names[f.name])
        if kind == "value":
            return value_lemma(f, at, tag, names[f.name])
        # AnTT computes with big numbers where grind stops at a limit of its own. `search` compares what both sides compute to.
        return answer_lemma(f, at, result, *shapes[f.name][:2], tag, names[f.name], "search (arith)" if kind == "worked-out" else "grind")

    for step, like in zip("abcdfge", "abcdcde"):   # the first letter goes into the lemmas' names, so it never comes twice
        lemmas, asked = new_file(), {}
        for name in names:
            todo = [(place, *q) for place in places if place[0] == name and is_open(place) for q in questions(like, place)]
            todo = [q for q in todo if str((q, names[name])) not in asked_before]
            for place, kind, result in todo[:limit] if step == "e" else todo:
                asked_before.add(str(((place, kind, result), names[name])))
                key = (kind, name, f"{step}{len(asked)}")
                asked[key] = (place, None if kind == "spelled" else result)
                lemmas.add(key, lemma(*places[place][:2], kind, result, key[2]))
        wide = {}
        for name, f in functions.items() if step in "ab" else ():   # b, only if there is something new to unfold
            # Only a list that gets too long is a reason to leave long lists out. A `#[total]` function has Rattle's proof, too.
            too_long = any(n > MILLION for n in named_lengths(doubts[name])) and (f.gives_result or may_grow(f))
            for size in [""] + ["-short"] * too_long + ["-roomy"] * (too_long and not f.gives_result):
                question = str((name, names[name], size))
                if name in every or question in asked_before:
                    continue
                asked_before.add(question)
                for kind, text in every_lemmas(f, cases[name], step + size, names[name], size == "-short", shapes[name][1], size == "-roomy").items():
                    wide[(kind, name, step, size)] = name
                    lemmas.add((kind, name, step, size), text)
        if not asked and not wide:
            continue
        refused, broken = run_all(lemmas, f"answer-{step}")
        if broken:
            break
        for name in dict.fromkeys(wide.values()):
            yes = {}   # the first proof that AnTT accepts, for each size
            for key in wide:
                if key[1] == name and key not in refused and "alone" not in key[0]:
                    yes.setdefault(key[3], key)
            for sizes in [[""], ["-short", "-roomy"]] + [["-short"]] * functions[name].gives_result:
                if name not in every and all(size in yes for size in sizes):
                    every[name] = {"proofs": {yes[size]: lemmas.texts[yes[size]] for size in sizes}, "short": sizes != [""]}
        for name in dict.fromkeys(wide.values()):
            blocks = [block for key in wide if wide[key] == name for block in refused.get(key, [])]
            if name in every:
                continue
            names[name] = names_to_unfold(blocks, names[name])
            # The formula is only one answer, so what AnTT says about it is no reason to doubt that there's another. What it says
            # about a part of ensures alone goes first, unless a value of the result has a share in it.
            said = {key[0]: refused.get(key, []) for key in wide if wide[key] == name}
            blocks = [block for kind in said if "alone" in kind for block in said[kind] if not any("res_r" in place for place in printed_values(block))]
            blocks += [block for kind in ("every", "every-direct") for block in said.get(kind, [])]
            doubts[name][:0] = blocks
            f, known = functions[name], [at for (g, _), (_, at, _) in places.items() if g == name]
            new = [at for at in allowed_inputs(f, all_said(cases[name]), blocks, small=(), cases=cases[name]) if at not in known]
            for at in new:
                place = (name, 1 + max(k for g, k in places if g == name))
                places[place], refusals[place] = (f, at, False), []
        for key, (place, result) in asked.items():
            if key in refused:
                refusals[place][:0] = refused[key]   # the newest first
                names[place[0]] = names_to_unfold(refused[key], names[place[0]])
            elif key[0] != "value" and (place not in found or key[0] not in ("ruled-out", "some", "spelled")):
                found[place] = {"key": key, "lemma": lemmas.texts[key], "result": result}
    return found, broken, every, doubts


# ---------------------------------------------------------------- trying one more ensures

NO_REFS = "strengthen and --keep can't take a function with a & or &mut in its signature yet, other than a &str or a shared slice like &[u8]"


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
    actual = " ".join(literal_args(f, at))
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
            if type(n) is int and fits(f.ret, n) and n not in values:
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
    if f.refs or f.returns_ref:
        return dict(result, why=NO_REFS)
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
        result["survivor"] = shown(f.ret, values[live[0]])
    return result


# ---------------------------------------------------------------- what a contract allows, by example

def everyday(rust, numbers):
    """A small value of this type. It takes the next of these numbers wherever it needs one."""
    ty = Ty(rust)
    if ty.fields is not None:
        return {name: everyday(t, numbers) for name, t in ty.fields}
    if ty.variants:
        ctor, _, fields = max(ty.variants, key=lambda v: len(v[2]))   # `Some` rather than `None`
        return [ctor] + [everyday(t, numbers) for _, t in fields]
    if ty.item:
        return [97, 98] if rust in TEXTS else [everyday(ty.item, numbers) for _ in range(2 if ty.length is None else ty.length)]
    return 97 if rust == "char" else next(numbers) if ty.bound else "true"


def other_cases(rust, value):
    """This value with another case in one place: the other bool, `None` for `Some(3)`, or an empty list."""
    ty = Ty(rust)
    if ty.fields is not None:
        return [dict(value, **{name: v}) for name, t in ty.fields for v in other_cases(t, value[name])]
    if ty.variants:
        return [[ctor] + [everyday(t, itertools.cycle([3, 9])) for _, t in fields] for ctor, _, fields in ty.variants if ctor != value[0]]
    if ty.item:
        return [[]] if ty.length is None else []
    return [v for v in ("true", "false") if v != value] if rust == "bool" else []


# One character between quotes, the way Rust writes it.
QUOTED_CHAR = r"\\u\{([0-9a-fA-F]{1,6})\}|\\x([0-7][0-9a-fA-F])|\\([ntr0\\'\"])|([^\\])"
QUOTED = re.compile(rf'"(?:(?!")(?:{QUOTED_CHAR}))*"|\'(?:{QUOTED_CHAR})\'', re.S)


def typed_codes(text, mark):
    """The number of each character between these two quotes. None if Rust doesn't write a text like that."""
    if not re.fullmatch(f"{mark}(?:(?!{mark})(?:{QUOTED_CHAR}))*{mark}", text, re.S):
        return None
    return [int(u or x, 16) if u or x else ord({"n": "\n", "t": "\t", "r": "\r", "0": "\0"}.get(short, short) or plain)
            for u, x, short, plain in re.findall(QUOTED_CHAR, text[1:-1], re.S)]


def typed_parts(text):
    """The parts between its commas. A comma inside brackets or quotes doesn't count, nor does a bracket inside quotes."""
    parts, depth, start = [], 0, 0
    for i, c in enumerate(QUOTED.sub(lambda m: "_" * len(m[0]), text) + ","):
        depth += (c in "([{") - (c in ")]}")
        if c == "," and depth == 0:
            parts.append(text[start:i].strip())
            start = i + 1
    if depth:
        return [""]   # a bracket without its partner. No type reads an empty part
    return parts if parts[-1] else parts[:-1]   # a comma at the end is fine, an empty place isn't


def typed_value(text, rust):
    """A value as the card shows it, like 3, true, Some(3), {lo: 2, hi: 3} or [1, 2]. None if it isn't one of this type."""
    ty, text = Ty(rust), text.strip()
    if rust == "char" or rust in TEXTS:
        codes = typed_codes(text, "'" if rust == "char" else '"')
        return codes if codes is None or rust in TEXTS else codes[0] if len(codes) == 1 else None
    if rust in SIGNED:
        n = int(text) if re.fullmatch(r"-?[0-9]{1,40}", text) else None
        return n if n is None else ["pos", n] if n >= 0 else ["negsuc", -n - 1]
    if ty.bound:
        return int(text) if re.fullmatch(r"[0-9]{1,40}", text) else None
    if rust == "bool":
        return text if text in ("true", "false") else None
    if ty.variants:
        m = re.fullmatch(r"(\w+)\s*(?:\((.*)\))?", text, re.S)
        fields = next((fields for ctor, _, fields in ty.variants if m and ctor == m[1]), None)
        shown = typed_parts(m[2] or "") if m else []
        values = [typed_value(part, t) for part, (_, t) in zip(shown, fields or [])]
        return [m[1], *values] if fields is not None and len(shown) == len(fields) and None not in values else None
    around = "[]" if ty.item else "()" if is_tuple(dict(ty.fields)) else "{}"
    if not (text.startswith(around[0]) and text.endswith(around[1])):
        return None
    shown = typed_parts(text[1:-1])
    if ty.item:
        values = [typed_value(part, ty.item) for part in shown]
        return values if None not in values and ty.length in (None, len(values)) else None
    if around == "{}":
        names = [part.split(":", 1)[0].strip() for part in shown if ":" in part]
        if sorted(names) != sorted(name for name, _ in ty.fields) or len(names) != len(shown):
            return None
        shown = [next(part.split(":", 1)[1] for part in shown if part.split(":", 1)[0].strip() == name) for name, _ in ty.fields]
    values = [typed_value(part, t) for part, (_, t) in zip(shown, ty.fields)]
    return dict(zip([name for name, _ in ty.fields], values)) if len(shown) == len(ty.fields) and None not in values else None


def wanted_values(f, wanted):
    """The input and the result that a person typed, as values of the function's types."""
    def typed(pairs, places, what):
        given = dict(pair.split("=", 1) for pair in pairs if "=" in pair)
        if len(given) != len(pairs) or given.keys() != {name for name, _ in places}:
            raise CoupletError(f"couplet: give {what} like {' '.join(f'{name}=...' for name, _ in places)}")
        found = {name: typed_value(given[name], t) for name, t in places}
        for name, t in places:
            if found[name] is None or not fits(t, found[name], f.usize_bits):
                raise CoupletError(f"couplet: {name} is a {t}, and {given[name]} isn't one that Couplet can use. Write it as the card does.")
        return found

    values = {}
    if wanted.get("at"):
        values["at"] = typed(wanted["at"], f.params, "--at each parameter")
    if wanted.get("result"):
        if len(f.answer) == 1:
            name, given = f.answer[0], " ".join(wanted["result"])
            values["result"] = typed([given if given.startswith(name + "=") else f"{name}={given}"], [(name, f.ret)], "--result")[name]
        else:
            places = [(name, t) for name, (_, t) in zip(f.answer, Ty(f.ret).fields)]
            values["result"] = {str(i): v for i, v in enumerate(typed(wanted["result"], places, "--result each part").values())}
    return values


def as_written(crate_dir, f):
    """The function's doc comment, and its head with the contract, as they stand in the file."""
    text = (crate_dir / "src" / f.file).read_text()
    doc, above = [], text[:f.start].split("\n")
    indent = above.pop()
    marks = r"(#\[([^\[\]]|\[[^\]]*\])*\]\s*)+(//.*)?"   # `#[inline] fn g() {}` is another function's line
    while above and re.fullmatch(rf"\s*(///.*|{marks})", above[-1]):
        line = above.pop().strip()
        doc[:0] = [line] if line.startswith("///") else []
    head = text[f.start:f.body_open].rstrip().split("\n")
    return doc + [line.removeprefix(indent).rstrip() for line in head]


def without_block_comments(text):
    """AnTT text with its `{- -}` comments blank, and every line in its place."""
    i = 0
    while m := re.compile(r"--.*|\{-").search(text, i):
        i = m.end()
        if m[0] == "{-":
            i = antt_comment_end(text, m.start()) or len(text)
            text = text[:m.start()] + re.sub(r"[^\n]", " ", text[m.start():i]) + text[i:]
    return text


def specs_named(crate_dir, lines):
    """The specs that a contract names, as they stand in specs/. `specs.is_max` is `is_max` in specs/Lib.antt, and
    `specs.order.is_max` is `is_max` in specs/order.antt, or in the file that Lib.antt calls `order`."""
    found, lib = [], crate_dir / "specs" / "Lib.antt"
    renamed = {m[2]: m[1].split(".") for m in re.finditer(r"\buse\s+Rattle\.\w+\.specs\.([\w.]+)\s+as\s+(\w+)", lib.read_text() if lib.is_file() else "")}
    for path in dict.fromkeys(re.findall(r"\bspecs\.((?:[A-Za-z][\w-]*\.)*[A-Za-z][\w-]*)", "\n".join(lines))):
        *folders, name = path.split(".")
        folders = renamed.get(folders[0], folders[:1]) + folders[1:] if folders else ["Lib"]
        file = crate_dir.joinpath("specs", *folders).with_suffix(".antt")
        written = file.read_text() if file.is_file() else ""
        text = without_block_comments(written).split("\n")
        # `abbrev pub step : ℕ → ...` opens the definition. `step (suc n) r = ...` is one of its cases.
        own = re.compile(rf"(?:[a-z]+\s+)*{re.escape(name)}(?![\w-])")
        starts = [i for i, line in enumerate(text) if (m := own.match(line)) and (line[:m.end()] != name or re.match(r"\s*:|\s*[({][^=]*$", line[m.end():]))]
        if len(starts) != 1:
            found.append((f"specs.{path}", ["-- Couplet didn't find its definition"]))
            continue
        first = last = starts[0]
        while first and text[first - 1].startswith("--"):
            first -= 1
        for i in range(last + 1, len(text)):
            if text[i].strip():
                if not (text[i][0].isspace() or own.match(text[i])):
                    break
                last = i
        found.append((f"specs.{path}", [line.rstrip() for line in written.split("\n")[first:last + 1]]))
    return found


def inputs_to_read(f, known, asks, refusals, limit=16):
    """Inputs for the card, easy ones first: 3 and 9, each other case, 9 and 3, the same number twice, then the input that the
    verdict rests on and the ones that requires is likely to allow."""
    first, *more = [{p: everyday(t, numbers) for p, t in f.params} for numbers in map(itertools.cycle, ([3, 9, 5, 7], [9, 3, 7, 5], [4]))]
    rows = [first] + [dict(first, **{p: v}) for p, t in f.params for v in other_cases(t, first[p])][:limit // 2] + more
    rows += known + allowed_inputs(f, asks, refusals)
    return [at for k, at in enumerate(rows) if at not in rows[:k] and all(at[p] is not None and fits(t, at[p], f.usize_bits) for p, t in f.params)][:limit]


def numbers_in(value):
    """Every number inside a value, in order, and the length of each list of them."""
    if isinstance(value, dict):
        return [n for v in value.values() for n in numbers_in(v)]
    if isinstance(value, list):
        inside = [n for v in value for n in numbers_in(v)]
        return inside if is_case(value) else inside + [len(value)]
    return [value] if type(value) is int else []


def results_to_read(f, at, known, named, said, limit=9):
    """Results to ask about at this input: the known ones, the input's own values, the one a refusal named, the ones next to
    those, then the numbers in the contract and the usual samples."""
    ret, numbers = Ty(f.ret), numbers_in(at) or [3]
    if late_params(f):
        found = known + named + answers_near(f, at, limit)
    elif ret.bound:
        first = known + numbers[:3] + named
        written = sorted({int(n) for n in re.findall(r"(?<![\w.-])\d+(?![\w-])", said)})
        found = first + [v for r in first[:3] for v in changes(f.ret, r)] + written[:3] + ret.samples()
    else:
        mine = [at[p] for p, t in f.params if t == f.ret] + [everyday(f.ret, itertools.cycle(row)) for row in (numbers, numbers[::-1])]
        if ret.item and ret.length is None:
            mine[1:1] = [mine[0] + mine[0][:1], mine[0][:-1]]   # one longer and one shorter
        first = known + mine + named
        found = first + [v for r in first[:3] for v in changes(f.ret, r)[:3]] + ret.samples()
    return [r for k, r in enumerate(found) if r not in found[:k] and fits_input(f, at, r)][:limit]


def results_nearby(f, at, result):
    """Results next to one that passes. For a `&mut` parameter, first the value it had, whole or with one field changed."""
    found, whole = [], len(f.answer) == 1
    for i, p in enumerate(f.answer):
        if p in at:
            old, new = at[p], result if whole else result[str(i)]
            olds = [old] + ([dict(old, **{name: new[name]}) for name in old if old[name] != new[name]] if isinstance(old, dict) else [])
            found += olds if whole else [dict(result, **{str(i): v}) for v in olds]
    return [r for r in found + changes(f.ret, result)[:5] if r != result and fits_input(f, at, r)]


def read_contract(f, entry, wanted, shape, asks, names, new_file, run_all, run):
    """What this contract lets a body return, by example. "Allowed" and "refused" each need a proof of their own: a result isn't
    refused because AnTT didn't accept it. Gives the inputs with their results, and why there are none if so."""
    req, ens, _ = shape
    pair, answer = entry.get("counterexample"), entry.get("answer")
    known = [(pair["inputs"], [pair["r"], pair["s"]])] if pair else [(answer["inputs"], [answer["result"]])] if answer else \
        [(entry["example"], [])] if entry.get("example") else []
    at_known = lambda at: [r for where, results in known for r in results if where == at and r is not None]
    if wanted.get("at"):
        tries = [wanted["at"]]
    else:
        tries = inputs_to_read(f, [at for at, _ in known], asks, [])

    # Which of these inputs does requires allow? And what does grind name as a result that passes there?
    file = new_file()
    for k, at in enumerate(tries):
        file.add(("allowed", f.name, k), allowed_lemma(f, at, req, k, names))
        file.add(("ruled-out", f.name, k), ruled_out_lemma(f, at, k, names))
        file.add(("nothing", f.name, k), impossible_lemma(f, at, req, f"-read{k}", True, names))
    nothing = lambda why: {"inputs": [], "why": why}
    broke = "the build that asks AnTT about examples failed"
    refused, broken = run_all(file, "read-inputs")
    if broken:
        return nothing(broke)
    proofs = {key: file.texts[key] for key in file.texts if key not in refused}

    def stand(kinds):
        """Once more, with only the proofs that the card rests on."""
        final = new_file()
        for key, text in proofs.items():
            if key[0] in kinds:
                final.add(key, text)
        return bool(final.ranges) and run(final, "read-final")[0]

    places = [k for k in range(len(tries)) if ("allowed", f.name, k) in proofs]
    if not places:
        if not wanted.get("at"):
            return nothing("Couplet found no input that requires allows")
        return nothing("requires doesn't allow this input, so the contract says nothing about it" if stand(["ruled-out"]) else
                       "AnTT can't tell whether requires allows this input")
    told = [k for k in places if tries[k] in [at for at, _ in known]]
    places = sorted(places[:4] + [k for k in told if k not in places[:4]])

    # Ask about each result both ways. Then once more: about the open ones if a spec has to be unfolded, and next to a result
    # that passes where the card would still say little.
    lines = {k: [] for k in places}   # input -> [[result, "allowed" or "refused" or None]]
    unfolded, enough = names, 1 if entry["verdict"] == "tight" else 2
    for step in (1, 2):
        file, asked = new_file(), {}
        for k in places:
            passing = [r for r, said in lines[k] if said == "allowed"]
            if step == 1:
                named = results_to_try(f, tries[k], refused.get(("nothing", f.name, k), []))[:1]
                more = results_to_read(f, tries[k], at_known(tries[k]), named, ens)
                if "result" in wanted:   # first, so that the card shows it
                    more = [wanted["result"]] + [r for r in more if r != wanted["result"]]
            else:
                little = len(passing) < enough or all(said != "refused" for _, said in lines[k])
                more = [r for p in passing[:1] * little for r in results_nearby(f, tries[k], p) if r not in [r for r, _ in lines[k]]]
            lines[k] += [[r, None] for r in more]
            for n, line in enumerate(lines[k]):
                if line[1] is None and (line[0] in more or names != unfolded):
                    for kind, lemma in (("yes", answer_lemma), ("no", refused_lemma)):
                        asked[(kind, f.name, (k, n))] = line
                        file.add((kind, f.name, (k, n)), lemma(f, tries[k], line[0], req, ens, f"-read{step}-{k}-{n}", names))
        if not asked:
            break
        failed, broken = run_all(file, f"read-{step}")
        if broken:
            return nothing(broke)
        for key, line in asked.items():
            if key not in failed:
                said = "allowed" if key[0] == "yes" else "refused"
                if line[1] not in (None, said):
                    raise CoupletError(f"couplet: something is wrong in Couplet or AnTT. {f.name} both allows and refuses {show_value(shown(f.ret, line[0]))}.")
                line[1], proofs[key] = said, file.texts[key]
        names = names_to_unfold([block for key in failed for block in failed[key]], names)

    found = [{"inputs": tries[k], **{word: [r for r, said in lines[k] if (said or "unsettled") == word] for word in ("allowed", "refused", "unsettled")}}
             for k in places]
    # A free alarm: these can't happen if the verdict is right.
    most = {"tight": 1, "impossible": 0}.get(entry["verdict"])
    if most is not None and any(len(place["allowed"]) > most for place in found if most or place["inputs"] == entry.get("example")):
        raise CoupletError(f"couplet: something is wrong in Couplet. {f.name} is a {VERDICTS[entry['verdict']][0]}, but more results pass than it can allow.")
    if any(place["allowed"] or place["refused"] for place in found) and not stand(["yes", "no"]):
        return nothing(broke)
    return {"inputs": found}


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
    args = " ".join(literal_args(f, at))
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
    if err := keep_text_error(text) or (NO_REFS if f.refs or f.returns_ref else None):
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

def asker(copy, target, log):
    """(run, collect_errors) for one copy. Each puts a file of lemmas in it and builds it."""
    couplet_file = copy / "proofs" / "Couplet.antt"
    deadline = time.time() + CRATE_LIMIT

    def run(lemmas, label):
        couplet_file.write_text(lemmas.text)
        ok, output, secs = build(copy, target, deadline - time.time())
        log(f"  {label}: {'ok' if ok else 'refused'} in {secs:.0f} s")
        (copy / f"couplet-{label}.log").write_text(output)
        (copy / f"couplet-{label}.antt").write_text(lemmas.text)
        errors = errors_by_line(output, "Couplet.antt")
        outside = [e for e in errors if not e[0].endswith("Couplet.antt")]
        return ok, output, errors, outside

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

    return run, collect_errors


def check_crate(crate_dir, **options):
    """Check one crate, with its folder under work/ to itself. The options are those of check_held_crate."""
    crate_dir = (ROOT / crate_dir).resolve() if not Path(crate_dir).is_absolute() else Path(crate_dir)
    with only_run_in(work_name(crate_dir)):
        return check_held_crate(crate_dir, **options)


def check_held_crate(crate_dir, witness=True, log=lambda text: print(text, file=sys.stderr), private=False,
                     only=None, clause=None, ledger=None, wanted=None, among=None):
    """One crate, start to finish: read it, ask AnTT, decide, then build the winning proofs once more.
    What Couplet can't settle is DRAFT, never a pass. With `among`, it only reads: those functions for `compare`, or all of them,
    if that's True, for `hunt`."""
    target, root = crate_target(crate_dir), root_file(crate_dir)
    BUILT_IN["Vec"] = library_of(crate_dir) + "::vec::Vec"
    if root is None:
        return {"crate": str(module_path(crate_dir)), "error": "no src/lib.rt or src/main.rt", "functions": []}
    try:
        if why := unfollowed(crate_dir):
            raise ValueError(why)
        functions = read_crate(crate_dir, root, private, bare=among is not None)
    except (ValueError, IndexError) as error:
        return {"crate": str(module_path(crate_dir)), "target": target, "functions": [],
                "error": f"couldn't read the source ({error})"}
    copy_differs, gives_up = asks_where(crate_dir), asks_where(crate_dir, GIVES_UP, GIVES_UP)
    for f in functions:
        f.skip = f.skip or copy_differs
        f.gives_result = f.total and not gives_up
    if only is not None:
        named = [f for f in functions if f.name == only]
        if len(named) != 1:
            raise CoupletError(f"couplet: can't select {only}. Use its module path and --private for private functions."
                               + f" Here Couplet reads: {', '.join(f.name for f in functions) or 'none'}." * (wanted is not None))
        functions = named
    if among is not None:
        functions = [f for f in functions if among is True or f.name in among]
    checked = [f for f in functions if not f.skip]
    results = {f.name: {"function": f.name, "verdict": "unknown", "reason": "unsupported",
                        "why": "not checked: " + f.skip} for f in functions if f.skip}
    crate_name = target
    report = {"crate": str(module_path(crate_dir)), "target": target, "functions": []}
    if wanted is not None:
        report["written"] = as_written(crate_dir, functions[0])
        report["specs"] = dict(specs_named(crate_dir, report["written"]))
        wanted = {} if functions[0].skip else wanted_values(functions[0], wanted)
    if only is None:
        report["unread_public"] = unread_public(crate_dir, functions)
    if not checked:
        report["functions"] = list(results.values())
        return report

    copy = make_copy(crate_dir)
    files = contract_files(copy)   # before Couplet adds its own lines to src/
    run, collect_errors = asker(copy, target, log)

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

    # 1. Probe: verify the types in Rattle, then ask what each contract computes to.
    orig_texts = {}
    probe_round = 0
    while True:
        type_info = write_type_checks(copy, checked, orig_texts)
        type_imports = [data["import"] for data in type_info.values() if not SKIM]   # private, so not to be seen from next door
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
                       else f"Rattle says {ty} isn't the {'struct' if ty in STRUCTS else 'type'} Couplet read")
                for f in checked:
                    if f is ty or not whole and (rel, ty) in type_places(f):
                        if f.name not in dropped:
                            results[f.name] = {"function": f.name, "verdict": "unknown", "reason": "unsupported",
                                               "why": "not checked: " + why}
                        dropped.add(f.name)
            for rel in sorted(bad_files):
                for f in checked:
                    if (f.file == rel or rel in {file for file, _ in type_places(f)}) and f.name not in dropped:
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
        try_it = (f"tail {copy / f'couplet-{label}.log'}" if crate_dir in WORK_NAMES else   # from git, and gone when this ends
                  f"bazel build //{module_path(crate_dir)}:{target}" if in_checkout(crate_dir) else
                  "cargo-rattle prove" if read_manifest(crate_dir) else f"tail {copy / f'couplet-{label}.log'}")
        why = (f"the crate doesn't build; see why with: {try_it}" if outside else
               "over the 10 minute limit for one crate" if not ok else
               "its proofs aren't checked (the deliberately wrong probes passed)")
        for f in checked:
            results[f.name] = {"function": f.name, "verdict": "unknown", "why": why,
                               "reason": "timeout" if output.startswith("TIMEOUT") else "build"}
        report["functions"] = [results[f.name] for f in functions]
        report["log"] = str(copy / f"couplet-{label}.log")
        return report
    types = computed_types(output, lemmas, "Couplet.antt")
    while not output.startswith("TIMEOUT") and len(errors) < sum(map(int, re.findall(r"found (\d+) errors?", output))):
        # AnTT only prints so many errors. Ask again about the probes it didn't mention.
        lemmas, known, probe_round = lemmas.without(types), len(types), probe_round + 1
        ok, output, errors, outside = run(lemmas, f"probe{probe_round + 1}")
        types.update(computed_types(output, lemmas, "Couplet.antt"))
        if len(types) == known:
            break
    unread = [f for f in checked if ("probe-ens", f.name) not in types or ("probe-req", f.name) not in types]
    if unread:
        # Every probe is wrong on purpose. One that AnTT never answered means the copy didn't get that far.
        antt = [b.split("\n")[0] for path, line, b in errors_by_line(output, "Couplet.antt") if path.endswith("Couplet.antt")
                and lemmas.key_at(line) and "computed as far as they go" not in b]
        # Bazel's own words, or cargo-rattle's: a line about no place in a file, like the one about a compiler that's older than itself.
        said = re.search(r"^ERROR.*", output, re.M) or re.search(r"^(?:error|cargo rattle): (?!.* so nothing is proved$).*$(?!\n +-->)", output, re.M)
        for f in checked:
            results[f.name] = {"function": f.name, "verdict": "unknown", "reason": "build",
                               "why": ("AnTT couldn't state the lemma: " + antt[0][:150]) if antt
                               else "the copy doesn't build: " + (said[0][:160] if said else "no AnTT answer")}
        report["functions"] = [results[f.name] for f in functions]
        report["log"] = str(copy / f"couplet-{label}.log")
        return report
    shapes, contract_text, cases = {}, {}, {}
    for f in checked:
        # No refusal at all means the type is ⊥ already. A refusal we can't read leaves it unknown.
        ens = types.get(("probe-ens", f.name), "⊥")
        req = types.get(("probe-req", f.name), "⊥")
        shapes[f.name] = (req or "?", ens or "?", read_shape(ens))
        contract_text[f.name] = f"requires: {req}\nensures: {ens}"
        cases[f.name] = contract_cases(f, types)
        if len(cases[f.name]) * len(cases[f.name][0][3]) > 1:
            contract_text[f.name] += "".join(
                f"\nat {' '.join(texts)}, requires: {needs}" + "".join(f"\nat {' '.join(texts)}, for {text}, ensures: {says}" for text, _, says in answers)
                for texts, _, needs, answers in cases[f.name])

    if among is not None:
        late, failed, broken = [f for f in checked if late_params(f) and f.has_requires], {}, None
        if late:
            lemmas = Lemmas(crate_name, checked)
            for f in late:
                lemmas.add(("steady", f.name), steady_lemma(f))
                lemmas.add(("steady-grind", f.name), steady_lemma(f, grind=True))
            failed, broken = collect_errors(lemmas, "steady")
        for f in late:
            if broken or ("steady", f.name) in failed and ("steady-grind", f.name) in failed:
                results[f.name] = {"function": f.name, "verdict": "unknown", "reason": "unsupported",
                                   "why": "requires may depend on a value after the call, so Couplet can't tell which inputs are allowed"}
        report["functions"] = list(results.values())
        report["read"] = {f.name: (f, shapes[f.name], cases[f.name]) for f in checked if f.name not in results}
        return report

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
        if late_params(f) and f.has_requires:
            lemmas.add(("steady", f.name), steady_lemma(f))
            lemmas.add(("steady-grind", f.name), steady_lemma(f, grind=True))
        lemmas.add(("unique", f.name), unique_omega(f, req))
        split = unique_split(f, shape, req)
        if split:
            lemmas.add(("unique-split", f.name), split)
        lemmas.add(("unique-grind", f.name), unique_grind(f, req))
        leibniz = unique_leibniz(f, ens, req)
        if leibniz:
            lemmas.add(("unique-leibniz", f.name), leibniz)
    failed, broken = run_all(lemmas, "check")
    proved = set() if broken else {r[2] for r in lemmas.ranges if r[2] not in failed}
    bad_structs = {name for name in check_structs if ("fields", name) not in proved}
    bad_fields = lambda f: [s for s in f.used_structs if s in bad_structs]
    steady = {f.name: [k for k in (("steady", f.name), ("steady-grind", f.name)) if k in proved][:1] for f in checked
              if late_params(f) and f.has_requires}

    # 3. Calling a contract loose takes proof too. A counterexample is only a rumor until AnTT confirms it.
    candidates, sources = {}, {}   # the pairs to try, and where each one comes from
    for f in checked:
        if bad_fields(f):
            continue
        req, found = shapes[f.name][0], []
        for key in [("unique", f.name), ("unique-split", f.name)]:
            for block in failed.get(key, []):
                cex = counterexample(block, f)
                if cex and cex["r"] != cex["s"] and cex not in found:
                    found.append(cex)
        leads = [(cex, "omega counterexample") for cex in found[:3]]
        if not found or not Ty(f.ret).flat():
            refusals = failed.get(("vacuous", f.name), []) + failed.get(("vacuous-grind", f.name), [])
            asks = all_said(cases[f.name], results=False)
            leads += [(cex, "sample inputs") for cex in searched_counterexamples(f, req=asks) + plain_pairs(f, asks, refusals)]
        if any(p in TEXTS or p == "char" for t in f.types for p in parts_of(t)):   # first the ones that a person can read
            leads.sort(key=lambda lead: "u{" in str([shown_at(f, lead[0]["inputs"]), shown_answer(f, lead[0]["r"]), shown_answer(f, lead[0]["s"])]))
        candidates[f.name] = [cex for k, (cex, _) in enumerate(leads) if cex not in [c for c, _ in leads[:k]]]
        sources[f.name] = [next(how for c, how in leads if c == cex) for cex in candidates[f.name]]
        # grind's pairs come last. The usual ones are easier to read, and `strengthen` finds more to say about them.
        for cex in [cex for block in failed.get(("unique-grind", f.name), []) for cex in printed_pairs(block, f)[:12]]:
            if cex not in candidates[f.name]:
                candidates[f.name].append(cex)
                sources[f.name].append("grind counterexample")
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
                 if not SKIM and not bad_fields(f)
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
    first, inside = {}, {}   # where each function's new inputs start, and the specs that a proof about them may look inside
    for f in found_tight:
        if is_unit(shapes[f.name][0]) and not f.has_requires:
            continue
        refusals = failed.get(("vacuous", f.name), []) + failed.get(("vacuous-grind", f.name), [])
        first[f.name], inside[f.name] = len(tried_inputs[f.name]), ""
        tried_inputs[f.name] = tried_inputs[f.name] + allowed_inputs(f, all_said(cases[f.name], results=False), refusals)
    needs_input, asking = set(first), set(first)
    for label in ("allowed", "allowed-inside", "allowed-deeper"):
        trial = Lemmas(crate_name, checked)
        for f in found_tight:
            for k, at in list(enumerate(tried_inputs[f.name]))[first[f.name]:] if f.name in asking else ():
                trial.add(("allowed", f.name, k), allowed_lemma(f, at, shapes[f.name][0], k, inside[f.name]))
                if label == "allowed":
                    trial.add(("impossible", f.name, k), impossible_lemma(f, at, shapes[f.name][0], k))
        if allowed_broken or not trial.ranges:
            break
        bad, allowed_broken = run_all(trial, label)
        failed.update(bad)
        if not allowed_broken:
            for _, _, key in trial.ranges:
                if key not in bad and key[0] == "allowed":
                    allowed.setdefault(key[1], []).append(key)
                elif key not in bad:
                    proved.add(key)
        # AnTT doesn't look inside a recursive spec by itself. If its refusal names one, ask again with it.
        said = {name: [block for key, blocks in bad.items() if key[:2] == ("allowed", name) for block in blocks] for name in asking}
        wider = {name: names_to_unfold(said[name], inside[name]) for name in asking if name not in allowed}
        asking = {name for name in wider if wider[name] != inside[name]}
        inside.update({name: wider[name] for name in asking})

    # 3d. "At most one result" is true of a contract that no result meets, too. And a result at one input says nothing about
    # the others. So AnTT has to find a result at every input tried, unless requires rules that input out. `#[total]`
    # isn't enough: Rattle accepts any contract for a body that always runs out of memory.
    places, names = {}, {}
    for f in found_tight:
        nothing_passes = any(k[0] in ("vacuous", "vacuous-grind", "impossible") and k[1] == f.name for k in proved)
        if nothing_passes or (f.name in needs_input and f.name not in allowed):
            continue
        attempt = next((a for (g, n), a in attempts.items() if g is f and ("attempt", f.name, n) in accepted), {})
        names[f.name] = " ".join(dict.fromkeys(f"{attempt.get('unfolding', '')} {inside.get(f.name, '')}".split()))
        shown = allowed[f.name][0][2] if f.name in needs_input else 0
        inputs = tried_inputs[f.name]
        places.update({(f.name, k): (f, at, k == shown) for k, at in enumerate(inputs) if at not in inputs[k + 1:]})
    refusals = {(name, k): list(failed.get(("impossible", name, k), [])) for name, k in places}
    imports += USIZE_IMPORTS + EVERY_IMPORTS
    settled, settle_broken, every, doubts = ({}, None, {}, {}) if SKIM else settle_inputs(
        places, names, refusals, shapes, lambda: Lemmas(crate_name, checked, imports), run_all, cases=cases)

    # 4. Decide. A contract nobody can meet is caught before ONE-LINER, because "at most one result" is true of it too.
    # Then build once more with only the winning proofs. If that fails, every verdict here becomes DRAFT.
    final = Lemmas(crate_name, checked, imports, type_imports=type_imports)
    keep = {}
    for f in checked:
        req, ens, shape = shapes[f.name]
        both_full = probe_is_full(types.get(("probe-req", f.name))) and probe_is_full(types.get(("probe-ens", f.name)))
        if both_full:
            contract_text[f.name] = as_accepted(saved_text(f, contract_text[f.name], checked), (ledger or {}).get(f"{report['crate']}:{f.name}"))
        entry = {"function": f.name, "contract": contract_text[f.name],
                 "hash": contract_hash(contract_text[f.name], f, files) if both_full else None}
        bools = any("bool" in parts_of(t) for t in f.types)
        grind_name = "grind (for bool)" if bools and not has_slice(f) else "grind"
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
        elif steady.get(f.name) == []:
            entry.update(verdict="unknown", reason=interrupted.get(f.name, "unsupported"), why=(
                "a proof build failed without a complete answer" if f.name in interrupted else
                "requires may depend on a value after the call, so Couplet can't tell which inputs are allowed"))
            keep[f.name] = []
        elif ("vacuous", f.name) in proved or ("vacuous-grind", f.name) in proved:
            kind, tactic = ("vacuous", "omega") if ("vacuous", f.name) in proved else ("vacuous-grind", "grind")
            entry.update(verdict="impossible", strategy=tactic, why="requires is contradictory: no input is allowed")
            keep[f.name] = [(kind, f.name)]
        elif impossible:
            k = sorted(impossible)[0]
            entry.update(verdict="impossible", strategy="grind" if has_bool(f.ret) else "omega",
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
                how = sources[f.name][done[0][2]]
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
        if entry["verdict"] == "tight" and not SKIM:
            mine = [place for place in places if place[0] == f.name and (places[place][2] or f.name not in every)]
            missing = [place for place in mine if place not in settled]
            if missing and settle_broken:
                entry.update(verdict="unknown", reason=settle_broken,
                             why="over the 10 minute limit for one crate" if settle_broken == "timeout"
                             else "the build that looks for a result that passes failed")
            elif f.name not in every and (far := out_of_reach(f, doubts[f.name], cases[f.name])):
                entry.update(verdict="unknown", reason="no_answer",
                             why=f"at most one result passes, but maybe none does at {far}, and Couplet can't try that input")
            elif missing:
                at = places[missing[0]][1]
                entry.update(verdict="unknown", reason="no_answer", example=at,
                             why="at most one result passes, but Couplet found no result that does at " + shown_inputs(shown_at(f, at)))
            elif f.name not in every and not f.gives_result and not has_first_types(f):
                # A few inputs say little about an enum or a list of anything. So for those, someone has to prove it for all.
                entry.update(verdict="unknown", reason="no_answer",
                             why="at most one result passes, but AnTT couldn't prove that one does at every allowed input. " + (
                                 "Rattle's proof of #[total] doesn't count here: this crate, or one it needs, has a word like "
                                 "out_of_memory in its code, and a body that runs out of memory gives no result" if gives_up else
                                 "Mark the function #[total] if you can: then Rattle's own proof counts"))
            else:
                entry["answer"], = [{"inputs": places[place][1], "result": settled[place]["result"]}
                                    for place in mine if places[place][2]]
                keep[f.name] += [settled[place]["key"] for place in mine] + [*every.get(f.name, {}).get("proofs", {})]
        if entry["verdict"] != "unknown":
            keep[f.name] += steady.get(f.name, [])
        if entry["verdict"] in ("tight", "loose"):
            entry["existence"] = ("total and verified; " if f.total else "") + (
                "a result exists for every allowed input" + SHORT_LISTS * every[f.name]["short"] if f.name in every and entry["verdict"] == "tight" else
                "a result confirmed at every allowed input tried, other inputs weren't checked" if entry["verdict"] == "tight"
                else "not refuted at sample inputs")
        entry["strategies"] = {
            "omega": "proved" if ("unique", f.name) in proved else "not proved",
            "split ⊎ + omega": ("proved" if ("unique-split", f.name) in proved else "not proved")
            if has_or(shape) else "no ⊎ to split"}
        tried = [n for (g, n) in attempts if g is f]
        if tried:
            entry["strategies"]["proof attempts"] = f"{sum(('attempt', f.name, n) in accepted for n in tried)} of {len(tried)} accepted"
        entry["strategies"][grind_name] = "proved" if ("unique-grind", f.name) in proved else "not proved"
        results[f.name] = entry

    if SKIM:   # what it found is likely, and nothing here says more
        for f in checked:
            for_report(f, results[f.name])
        report["functions"] = [results[f.name] for f in functions]
        return report

    settled_texts = {a["key"]: a["lemma"] for a in settled.values()}
    settled_texts.update(proof for a in every.values() for proof in a["proofs"].items())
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
            elif kind.startswith("steady"):
                final.add(key, steady_lemma(f, grind=kind == "steady-grind"))
            elif kind == "allowed":
                final.add(key, allowed_lemma(f, tried_inputs[f.name][key[2]], req, key[2], inside[f.name]))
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
                    entry["contract"] = text = as_accepted(saved_text(f, text, need_full), (ledger or {}).get(f"{report['crate']}:{f.name}"))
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
        if wanted is not None:   # last, so that no question for the card takes time from a verdict
            f, = checked
            unfold = names.get(f.name) or next((a.get("unfolding", "") for (g, n), a in attempts.items() if ("attempt", f.name, n) in accepted), "")
            results[f.name]["reading"] = {"inputs": [], "why": "Couplet can't tell which inputs requires allows"} if f.name in steady and not steady[f.name] else \
                read_contract(f, results[f.name], wanted, shapes[f.name], all_said(cases[f.name], results=False), unfold,
                              lambda: Lemmas(crate_name, checked, imports), run_all, run)

    for f in checked:
        for_report(f, results[f.name])
    report["functions"] = [results[f.name] for f in functions]
    return report


def shown(rust, value):
    """A value as the report has it: a signed number is a number, and a char or a text stands there as in Rust, quotes and all."""
    ty = Ty(rust)
    if value is None or rust in SIGNED or rust in TEXTS or rust == "char":
        return None if value is None else int(ty.show(value)) if rust in SIGNED else ty.show(value)
    if ty.fields is not None:
        return {name: shown(t, value[name]) for name, t in ty.fields}
    if ty.variants:
        return [value[0]] + [shown(t, v) for (_, t), v in zip(ty.payload(value), value[1:])]
    return [shown(ty.item, v) for v in value] if ty.item else value


def shown_at(f, at):
    return {p: shown(t, at[p]) for p, t in f.params}


def shown_answer(f, answer):
    """An answer that changes a `&mut` parameter is {its name: the value after, "result": the result} in the report."""
    if not late_params(f) or answer is None:
        return shown(f.ret, answer)
    types = {**dict(late_params(f)), "result": f.returns}
    return {name: shown(types[name], value) for name, value in answer_values(f, answer).items()}


def for_report(f, entry):
    """From here on, the values in a function's entry are for the report. Nothing asks AnTT about them again."""
    if late_params(f):
        entry["changes"] = [p for p, _ in late_params(f)]
    for part in [entry.get("counterexample"), entry.get("answer"), *(entry.get("reading") or {}).get("inputs", [])]:
        for key, value in (part or {}).items():
            part[key] = shown_at(f, value) if key == "inputs" else shown_answer(f, value) if key in ("r", "s", "result") else [
                shown_answer(f, r) for r in value]
    for key in ("example", "allowed_input"):
        if entry.get(key):
            entry[key] = shown_at(f, entry[key])


def unknown_reason(failed, f):
    blocks = failed.get(("unique", f.name), []) + failed.get(("unique-split", f.name), [])
    text = " ".join(blocks)
    if "limit" in text:
        return "a tactic hit its step limit"
    if "does not follow" in text:
        return "omega and grind found no proof, and no counterexample they printed held up"
    if blocks:
        return "AnTT refused the lemma: " + blocks[0].split("\n")[0][:120]
    return "no strategy applied"


# ---------------------------------------------------------------- the same crate, before and after a change

# A function's callers rely on its contract. A new one keeps them safe if it asks for no more and promises no less:
#   asks       every input that the old requires allows, the new one allows too
#   promises   every result that the new ensures allows, the old one allows too
# The other two are the same questions the other way round. With all four, the two contracts say the same.
CHANGES = ("asks", "promises", "asked", "promised")
MOST_CASES = 64   # of the inputs and the result together, for one function
CANARY = "couplet-canary : ◌≡◌ {A = ℕ} 0 1\ncouplet-canary = refl"   # wrong on purpose


def attributes_above(text, i):
    """The attributes of the item at `i`, in a text whose comments are hidden, and where the first one starts."""
    found, text = [], text[:i].rstrip()
    while text.endswith("]"):
        depth, j = 1, len(text) - 1
        while depth and j:
            j -= 1
            depth += (text[j] == "]") - (text[j] == "[")
        if depth or not text[:j].rstrip().endswith("#"):   # `#![...]` is the file's
            break
        found.insert(0, " ".join(text[j + 1:-1].split()))
        i = text.rindex("#", 0, j)
        text = text[:i].rstrip()
    return found, i


def has_other_clauses(f):
    """Whether a contract says more than its requires and ensures, like `panics_only_if { ... }`."""
    text, i = f.clauses_text, 0
    while (start := text.find("{", i)) >= 0:
        word = CLAUSE_HEAD.search(text[i:start])
        if not word or word[1] not in ("requires", "ensures"):
            return True
        i = matching_close(text, start, "{", "}") + 1
    return False


def files_of(crate_dir):
    """(path, SHA-256) of every file that can change what the crate's contracts mean, also behind a link to a folder."""
    found = dict(contract_files(crate_dir))
    for path in [Path(folder) / name for part in CRATE_PARTS for folder, _, names in os.walk(crate_dir / part, followlinks=True) for name in names]:
        name = path.relative_to(crate_dir).as_posix()
        if path.is_file() and (not name.startswith("proofs/") or name.startswith("proofs/Impls")):
            found[name] = hashlib.sha256(path.read_bytes()).hexdigest()
    return sorted(found.items())


def signature_parts(f):
    """A function's head without the clauses: what stands in front of its parameters, the type of each, and what stands behind them."""
    text = f.signature
    i = re.search(r"\bfn\s+\w+\s*", text).end()
    start = text.index("(", matching_close(text, i, "<", ">") if text[i] == "<" else i)
    close = matching_close(text, start, "(", ")")
    return text[:start], [p.partition(":")[2] or p for p in split_types(text[start + 1:close])], text[close + 1:]


def hides_a_type(f):
    """Whether the text of a signature doesn't say what it means: `-> impl Fn(u8) -> u8` stands for a type from the body, and that
    one's contract counts for callers. A macro can stand for anything."""
    return bool(re.search(r"\bimpl\b", signature_parts(f)[2]) or re.search(r"\w\s*!\s*[(\[{]", f.signature))


def seen_by_callers(f, whole):
    """The types in a function's signature and the lifetimes at each place, without the names that they and its parameters have. `whole`
    adds the text as it's written, for a signature that Couplet can't read, or that nobody asks Rattle about."""
    places = {"'static": "'static"}
    placed = lambda text: re.sub(r"'\w+", lambda m: places.setdefault(m[0], f"'{len(places)}"), " ".join(text.split()))
    front, inside, back = signature_parts(f)
    texts = [placed(front), *map(placed, inside), placed(back)]
    types = [[p == "self", f.refs.get(p), placed(ty)] for p, ty in f.params] + [f.returns_ref, placed(f.returns), f.levels]
    return types, [re.findall(r"'\w+", text) for text in texts], texts if whole else None


ITEM = re.compile(r"\s*(?:#\s*\[[^\]]*\]\s*)*(?:pub(?:\s*\([^)]*\))?\s+)?(?:struct|enum|union|type|trait|"
                  r"static(?:\s+mut)?|const(?:(?:\s+unsafe)?\s+fn)?)\s+(\w+)")
IS_PUBLIC = re.compile(r"\s*(?:#\s*\[[^\]]*\]\s*)*pub\b(?!\s*\()")
UNIT_TESTS = re.compile(r"\s*#\s*\[\s*cfg\s*\(\s*test\s*\)\s*\]\s*(?:#\s*\[[^\]]*\]\s*)*mod\b")
COMMON = set(WIDTHS) | set("""pub fn const mut self Self impl where for dyn ref as in crate super use mod bool char str core std alloc
                               Copy Clone derive ghost from use specs Rattle""".split())

# Marks at the top of a file that promise nothing about the functions written in it.
SAYS_NOTHING = re.compile(r"(?:allow|warn|deny|forbid|expect|doc)\b|total\s*\(\s*derives\s*\)$")


def items_of(text):
    """The items of a file that has no functions left: [(the names that each may define, its text, however it's laid out)]. Its comments
    and strings are blank."""
    found, start, depth = [], 0, 0
    for i, c in enumerate(text):
        depth += bracket_delta(c)
        if depth == 0 and c in ";}":
            m = ITEM.match(text, start, i)
            if c == "}" and m and re.search(r"\b(?:const|static|type)\s+(?:mut\s+)?$", text[start:m.start(1)]):
                continue   # `const N: u8 = if WIDE { 2 } else { 1 };` ends at its `;`
            if not UNIT_TESTS.match(text, start):   # a module of tests isn't in the real build
                found.append(({m[1]} if m else set(re.findall(r"\w+", text[start:i])) - COMMON,
                              " ".join(re.findall(r"\w+|[^\w\s]", text[start:i + 1])).replace(" , }", " }")))
            start = i + 1
    return found


def uses_in(text, file="", module=()):
    """The `use` lines of a file, name by name: `pub use a::{b, c as d};` gives `a::b` and `a::c as d`. For each one: the file, the text,
    whether it's public, the module where it stands, its path from the crate's root, and its attributes and the `mod` blocks around it,
    with "in a macro" for a line in one."""
    def each(tree, before=""):
        for part in split_top(tree, ","):
            if "{" in part:
                yield from each(part[part.index("{") + 1:part.rfind("}")], before + part[:part.index("{")])
            elif part:
                yield re.sub(r"\s*::\s*", "::", " ".join((before + part).split()))

    blocks = [(m.start(), matching_close(text, m.end() - 1, "{", "}"), m) for m in re.finditer(r"(?:\bpub\s+)?\bmod\s+(\w+)\s*\{", text)]
    for m in re.finditer(r"(\bpub\s+)?\buse\b(?!\s*<)([^;]*)", text):   # `-> impl Copy + use<'a>` is no such line
        around = [block for start, end, block in blocks if start < m.start() < end]
        place = (*module, *(block[1] for block in around))
        about = [" ".join(attributes_above(text, one.start())[0]) for one in (m, *around)] + [block[0] for block in around]
        about += ["in a macro"] * (sum(map(bracket_delta, text[:m.start()])) > len(around))
        for name in each(m[2]):
            here, path = place, [word for word in name.split(" as ")[0].split("::") if word != "self"]
            while path[:1] in (["crate"], ["super"]):
                here, path = here[:-1] if path[0] == "super" else (), path[1:]
            yield file, name, bool(m[1]), place, (*here, *path), tuple(about)


def private_steps(path, private, modules):
    """The private `use` lines that a path goes through: after `use a as m;`, `m::f` is `a::f`. None of them can give a name that a
    module has there."""
    found, todo = set(), [path]
    while todo:
        path = todo.pop()
        for one in private - found:
            _, name, _, place, leads, _ = one
            n, given = len(place), name.split(" as ")[1] if " as " in name else (leads or "_")[-1]
            if len(path) > n and path[:n] == place and path[:n + 1] not in modules and given in (path[n], "*"):
                found.add(one)
                todo.append((*leads[:-1], *path[n:]) if given == "*" else (*leads, *path[n + 1:]))
    return found


def leads_elsewhere(before, after):
    """Whether a name from the `pub use` lines `before` can be something else `after`: its line is gone or stands for something else,
    or a new one may stand in front of a `*`. Both are sets of (file, name, ...)."""
    return bool(before - after) or before != after and any(one[1].endswith("*") for one in after)


def leads_out(value):
    """Whether an attribute in a build file may name another target, or something from a file that Couplet didn't read."""
    return any(isinstance(n, ast.Name) or isinstance(n, ast.Constant) and re.match(r"[@:]|//", str(n.value)) for n in ast.walk(value))


def crates_below(crate_dir):
    """The crates that one in the checkout needs, but for Rattle's own library: (label, folder) of each."""
    queue, seen = [(crate_dir, crate_target(crate_dir), "this crate")], set()
    while queue:
        folder, name, label = queue.pop()
        if (folder, name) in seen:
            continue
        seen.add((folder, name))
        rule, args = build_target(folder, name) or (None, {})
        labels = labels_in(args.get("actual" if rule == "alias" else "deps", ast.List([]))) if rule else None
        if labels is None or any(leads_out(value) for key, value in args.items() if key not in ("name", "deps", "actual", "test_deps", "visibility")):
            raise CoupletError(f"couplet: Couplet can't tell what {label} is made of, so it can't tell what changed. Give two folders instead of --since.")
        if folder != crate_dir and rule != "alias":
            yield label, folder
        for below in labels:
            package, _, target = below.removeprefix("@rattle").partition(":")
            if package.startswith("//library/"):
                continue
            if package and not package.startswith("//"):
                raise CoupletError(f"couplet: Couplet can't follow {below}, so it can't tell what changed.")
            place = ROOT / package[2:] if package else folder
            queue.append((place, target or place.name, below))


def changed_below(old_dir, new_dir, since=None):
    """A crate that both versions need and that isn't the same in both, or None. The contracts here may rest on anything in it, and
    only the new one is there when AnTT compares them."""
    if in_checkout(new_dir) or in_checkout(old_dir):
        if not since:   # there each version names its needs by label, and gets them
            return None
        # `--since` takes only the crate itself from git. The crates below the old version are the ones that are here now.
        commit = subprocess.run(["git", "rev-parse", since + "^{commit}"], cwd=new_dir, capture_output=True, text=True).stdout.strip()
        for label, folder in crates_below(old_dir):
            with version_at(folder, commit) as before:
                if before is None or files_of(before) != files_of(folder):
                    return label
        return None
    old, new = ({name: (files_of(folder), needs) for name, folder, *needs in read_graph(crate_dir)[1:]} for crate_dir in (old_dir, new_dir))
    return next((name for name in new if name in old and old[name] != new[name]), None)


class Version:
    """One of the two versions of a crate."""

    def __init__(self, word, crate_dir):
        self.word, self.dir, self.target = word, crate_dir, crate_target(crate_dir)
        root = root_file(crate_dir)
        if root is None or root.stem != "lib" or in_checkout(crate_dir) and crate_rule(crate_dir)[0] != "rattle_library":
            raise CoupletError("couplet: compare takes a library crate, with src/lib.rt. Nothing outside a program calls its functions.")
        try:
            if why := unfollowed(crate_dir):
                raise ValueError(why)
            found = read_crate(crate_dir, root, private=True, bare=True)
        except (ValueError, IndexError) as error:
            raise CoupletError(f"couplet: Couplet can't read the {word} version ({error}).") from None
        self.unread = unread_public(crate_dir, [f for f in found if not f.private])
        for path, module in module_files(crate_dir, root):
            folder = path.with_suffix("") if module else path.parent
            if lost := [m for m in declared_mods(path.read_text()) if m not in ("lib", "main", "mod") and not (folder / f"{m}.rt").exists()]:
                raise CoupletError(f"couplet: Couplet can't read the {word} version (there's no file for `mod {lost[0]};` in {path.relative_to(crate_dir)}).")
        self.files = files_of(crate_dir)
        if not in_checkout(crate_dir):
            name, _, *needs = read_graph(crate_dir)[0]
            self.files.append(("Rattle.json", name, needs))
        self.moves = asks_where(crate_dir)   # the same files can mean something else in another folder
        self.says_its_name = asks_where(crate_dir, SAYS_ITS_NAME, SAYS_ITS_NAME)
        self.plain = {file: strip_comments((crate_dir / "src" / file).read_text()) for file in {Path(root.name), *(f.file for f in found)}}
        sources = {}
        for path, text in source_files(crate_dir).items():
            with contextlib.suppress(ValueError):   # then it's no module of the crate, or read_crate had stopped
                sources[path] = re.sub(r"\br#(\w+)", r"\1  ", strip_comments(text))   # `r#go` is the name `go`, and each place stays
        # The types and constants, for functions without a contract. The body of a const fn can be a part of a type.
        self.items, self.own_names, self.modules, self.on_top, uses = [], {}, {}, [], set()
        for path, text in sources.items():
            here, file = [f for f in found if crate_dir / "src" / f.file == path], path.relative_to(crate_dir)
            with contextlib.suppress(ValueError):   # the same goes for a `mod` block without an end
                uses |= set(uses_in(text, file.as_posix(), () if path == root else file.with_suffix("").parts[1:]))
            for m in re.finditer(r"#\s*!\s*\[([^\]]*)\]", text):   # inside a macro, it isn't the crate's
                self.on_top.append((file.as_posix() + ", inside" * (sum(map(bracket_delta, text[:m.start()])) > 0), " ".join(m[1].split())))
                text = text[:m.start()] + " " * len(m[0]) + text[m.end():]   # it's no part of the type below it
            for f in sorted((f for f in here if not f.is_const), key=lambda f: -f.start):
                text = text[:attributes_above(text, f.start)[1]] + text[f.end:]
            self.items += (items := items_of(text))
            self.own_names[file.as_posix()] = {(f.name.split("::")[-1], not f.private) for f in here if not f.method} | {
                (name, bool(IS_PUBLIC.match(text))) for names, text in items for name in names}
            self.modules[file.as_posix()] = {*file.with_suffix("").parts[1:], *re.findall(r"\bmod\s+(\w+)\s*\{", text)}
        self.read, self.whys, self.tables = {}, {}, []
        self.functions = {f.name: f for f in found if not f.private and "test" not in attributes_above(self.plain[f.file], f.start)[0]}
        # A plain function in a private module has no callers outside, unless a `pub use` may bring it out.
        files = module_files(crate_dir, root)
        mods = [(bool(m[1]), f"{module}::{m[2]}::".removeprefix("::")) for path, module in files
                for m in re.finditer(r"(\bpub\s+)?\bmod\s+(\w+)\s*;", sources.get(path, ""))]
        shut = tuple({mod for public, mod in mods if not public} - {mod for public, mod in mods if public})
        self.inside = {name for name in self.functions if name.startswith(shut)}
        # Each `pub use` line, with what else decides who gets what through it: whether its file is in the crate, whether its module is
        # private, and the private lines it goes through. If one of these stands in a macro, that's every file, since the macro can be
        # used in any. What it takes is `b` for `a::b as c`, and `a` for `a::*`. For `super::*`, in a macro, or after `use a as b;`, it
        # can be anything.
        self.exports, self.taken = set(), {}
        private, modules = {use for use in uses if not use[2]}, {tuple(module.split("::")) for _, module in files}
        built = {path.relative_to(crate_dir).as_posix() for path, _ in files}
        for file, name, _, place, path, about in uses - private:
            steps = private_steps(path, private, modules)
            in_macro = any("in a macro" in line for line in (about, *(step[-1] for step in steps)))
            one = file, name, (about, file in built, "::".join((*place, "")).startswith(shut), frozenset(steps), str(self.files) * in_macro)
            words = re.findall(r"\b(?!(?:self|super|crate)\b)\w+", name.split(" as ")[0])
            self.exports.add(one)
            self.taken[one] = words[-1] if words and "$" not in name and all(step[1].endswith("*") for step in steps) else "*"
        self.functions = {name: f for name, f in self.functions.items() if f.method or name not in self.inside or {"*", *name.split("::")} & set(self.taken.values())}
        self.ways = {name: self.ways_to({"*", *name.split("::")}, (Path("src") / f.file).as_posix()) for name, f in self.functions.items()}
        self.has_cfg = any(differs_in_tests(path.read_text()) for path, _ in files)

    def ways_to(self, words, home):
        """The `pub use` lines that can lead to one of these words, also through a name that another line gives it, or through the module
        that the line stands in. And for each `*`, those of the words that its file has a name of its own for, since that one wins. Two
        of them can bring out one name, and then it leads nowhere. So with a second `*`, the public names of any file but `home` count."""
        found, names = set(), lambda one: {self.taken[one], one[1].split(" as ")[-1]}
        while more := {one for one in self.exports - found if names(one) & words}:
            found |= more
            words = words.union(*(names(one) | self.modules[one[0]] for one in more))
        stars, second = {file for file, name, _ in found if name.endswith("*")}, sum(one[1].endswith("*") for one in self.exports) > 1
        return found | {(file, word) for file, names in self.own_names.items() for word, public in names
                        if word in words and (file in stars or stars and second and public and file != home)}

    def rests_on(self, f):
        """The text of the types and constants that a function's signature leads to."""
        words = set(re.findall(r"\w+", f.signature * bool(f.skip))) - {p for p, _ in f.params} - {f.name.split("::")[-1]}
        words |= set(re.findall(r"\w+", " ".join([*f.name.split("::")[-2:-1] * f.method, *[ty for _, ty in f.params], f.returns])))
        found, rest = [], self.items
        while more := [item for item in rest if item[0] & words]:
            rest = [item for item in rest if item not in more]
            found += [text for _, text in more]
            words |= {word for _, text in more for word in re.findall(r"\w+", text)}
        return sorted(found)

    def rules_of(self, f):
        """The specs, if a type that the signature leads to has a rule of its own, like a ghost field. The rule may name one."""
        ruled = any(re.search(r"\b(?:ghost|specs|Model)\b", text) for text in self.rests_on(f))
        return [part for part in self.files if part[0].endswith(".antt")] if ruled else []

    def marks(self, f):
        """What a function promises outside its clauses: 2 if it always returns, 1 if it never panics, else 0. Whether it may do any
        input and output. And whatever else could change that."""
        own, crate = attributes_above(self.plain[f.file], f.start)[0], [a for file, a in self.on_top if file == "src/lib.rt"]
        level = 2 if "total" in own or "total" in crate and "partial" not in own else 1 if "never_panics" in own + crate else 0
        if has_other_clauses(f):   # a name or a symbol in one can come from anywhere, and a mark doesn't stand for itself there
            return 0, "unconfined" in own, self.files
        rest = [a for a in own if re.search(r"\b(?:total|never_panics|partial|unconfined)\b", a) and not a.isidentifier()]
        rest += [(file, a) for file, a in self.on_top if not SAYS_NOTHING.match(a) and (file != "src/lib.rt" or a not in ("total", "never_panics"))]
        table = self.dir / "specs" / "Allows.antt"   # what the functions of a module may do, for all of them at once
        if table.is_file():
            text = table.read_text(errors="replace")
            rest += self.files if "Rattle." in text else [text]
        return level, "unconfined" in own, rest

    def look(self, names, log):
        """Have Rattle confirm the types of these functions, and AnTT print their contracts."""
        report = check_crate(self.dir, log=log, among=names)
        self.read = report.get("read", {})
        self.whys = {e["function"]: e["why"] for e in report["functions"]} | ({name: report["error"] for name in names} if "error" in report else {})
        called = {rust: f"{self.word}-{name}" for rust, name in STRUCT_NAMES.items()}
        self.tables = [(STRUCTS, dict(STRUCTS)), (ENUMS, dict(ENUMS)), (STRUCT_NAMES, called), (HOMES, dict(HOMES))]

    def use(self):
        """STRUCTS and the tables beside it hold one crate at a time. Put this one's back, with `old-` or `new-` before each type."""
        for table, mine in self.tables:
            table.clear()
            table.update(mine)


def names_in(f):
    """Every type that a function's signature leads to, with the names of its fields and cases. AnTT writes `Pane { w: 3, h: 9 }` as
    `Pane 3 9`, so two fields that swapped places look like no change there."""
    return [(p, STRUCTS.get(p), ENUMS.get(p)) for ty in f.types for p in parts_of(ty)]


def homes_in(f):
    """The module of each of the crate's own types that a function's signature leads to."""
    return [(p, HOMES[p][1]) for ty in f.types for p in parts_of(ty) if p in HOMES]


class Pair:
    """The two versions of one function, taken apart into the same cases."""

    def __init__(self, name, old, new):
        self.old, self.new, self.name, self.why = old, new, name, None
        (f, self.old_says, before), (g, self.new_says, after) = old.read[name], new.read[name]
        self.f, self.g, self.said = f, g, (all_said(before + after, results=False), all_said(before + after))
        f.side, g.side = "old-", "new-"
        f.usize_bits = g.usize_bits = min(f.usize_bits, g.usize_bits)
        again = {p: q for (p, _), (q, _) in zip(f.params, g.params)}   # a parameter may have a new name
        f.refs = {again[p]: ref for p, ref in f.refs.items()}
        f.answer = [again.get(p, p) for p in f.answer]
        f.params = [(again[p], ty) for p, ty in f.params]
        old.use()
        rows, results = split_function(f, MOST_CASES, is_made_of_parts)
        names, homes = names_in(f), homes_in(f)
        new.use()
        new_rows, new_results = split_function(g, MOST_CASES, is_made_of_parts)
        # A new enum case can give a type of the root another name in AnTT, with `-Type` behind it. In Rust it's the same type.
        # The side goes only where a name starts: a part of a parameter called `is_new` is `in_is_new-0`.
        plain = lambda side, texts: [re.sub(rf"(?<![\w-]){side}", "", text).replace("-Type", "") for text in texts]
        if names != names_in(g):
            self.why = "retyped"
        elif any(is_made_of_parts(ty) for _, inside in new_rows + new_results for ty in inside.values()):
            self.why = f"it has more than {MOST_CASES} cases, and Couplet compares them one by one"
        elif [(plain("old-", texts), inside) for texts, inside in rows + [([text], inside) for text, inside in results]] != \
                [(plain("new-", texts), inside) for texts, inside in new_rows + [([text], inside) for text, inside in new_results]]:
            self.why = "retyped"
        elif homes != homes_in(g):
            self.why = "a type in its signature moved to another module, and Couplet doesn't follow a `pub use`"
        self.rows = [(inside, texts, new_texts) for (texts, inside), (new_texts, _) in zip(rows, new_rows)]
        self.results = [(inside, text, new_text) for (text, inside), (new_text, _) in zip(results, new_results)]

    def cases(self, kind):
        return [(row, None) for row in self.rows] if kind.startswith("ask") else list(itertools.product(self.rows, self.results))

    def plain_cases(self, kind):
        """The same question at two inputs that a reader takes in at a glance. If AnTT refuses, it names a result there."""
        if kind.startswith("ask"):
            return []
        self.new.use()
        rows = []
        for at in inputs_to_read(self.g, [], self.said[0], [])[:2]:
            texts = []
            for version, f in ((self.old, self.f), (self.new, self.g)):
                version.use()
                texts.append(literal_args(f, at))
            rows.append(({}, *texts))
        return list(itertools.product(rows, self.results))

    def lemma(self, kind, case, tag, tactic, unfolding):
        """One of the four questions, at one case of the inputs and of the result."""
        (inside, olds, news), answer = case
        inside = {**inside, **(answer[0] if answer else {})}
        facts = [fact for name, ty in inside.items() for fact in Ty(ty).ranges(name)]
        facts += kept_lengths(self.g, news, answer[2]) if answer else []
        asks = {"old": (requires_at(self.f, olds), self.old_says[0]), "new": (requires_at(self.g, news), self.new_says[0])}
        if answer:
            gives = {"old": ensures_at(self.f, olds, answer[1]), "new": ensures_at(self.g, news, answer[2])}
            given, goal = ("new", "old") if kind == "promises" else ("old", "new")
            hyps, goal = [asks["old"], asks["new"], (gives[given], "")], gives[goal]
        else:
            given, goal = ("old", "new") if kind == "asks" else ("new", "old")
            hyps, goal = [asks[given]], asks[goal][0]
        hyps = [(fact, "") for fact in facts] + hyps
        names = [f"h{i}" for i in range(len(hyps))]
        used = ", ".join(name for name, (_, said) in zip(names, hyps) if not is_unit(said))   # omega refuses a Unit
        proof = names[-1] if tactic == "as it is" else f"{tactic} ({used})" if used else tactic
        name = f"couplet-{kind}{tag}-{self.g.cname}"
        return (f"pub {name} {{𝓁}} : {ctx(self.g)} {''.join(f'({n} : {Ty(ty).antt}) ' for n, ty in inside.items())}→ "
                f"{' → '.join(text for text, _ in hyps)} → {goal}\n{unfold_line(self.g, unfolding)}"
                f"{name} ct cc {' '.join([*inside, *names])} = {proof}")

    def example_lemma(self, kind, at, result, tag, unfolding):
        """AnTT checks that one version allows this input, or this result at an input that both allow, and that the other one doesn't."""
        parts, asks, gives = [], {}, {}
        for version, f, said in ((self.old, self.f, self.old_says), (self.new, self.g, self.new_says)):
            version.use()
            args, literal = literal_args(f, at), None if result is None else f"({Ty(f.ret).literal(result)})"
            asks[version.word] = requires_at(f, args), proof_of(said[0])
            gives[version.word] = result is not None and (ensures_at(f, args, literal), proof_of(said[1]))
        parts += [(fact, "omega") for p, ty in f.params for fact in Ty(ty).real_ranges(at[p], f.usize_bits)]
        if result is not None:
            parts += [(fact, "omega") for fact in Ty(f.ret).real_ranges(result, f.usize_bits)] + [(fact, "refl") for fact in kept_lengths(f, args, literal)]
        yes, no = ("old", "new") if kind in ("asks", "promised") else ("new", "old")
        says = asks if result is None else gives
        parts += [*(asks.values() if result is not None else ()), says[yes], (f"{says[no][0]} → ⊥", "λ h. grind (h)")]
        name = f"couplet-{kind}-example{tag}-{self.g.cname}"
        return (f"pub {name} {{𝓁}} : {ctx(self.g)} → {' × '.join(f'({text})' for text, _ in parts)}\n{unfold_line(self.g, unfolding)}"
                f"{name} ct cc = ({', '.join(proof for _, proof in parts)})")

    def named(self, case, block):
        """The input and the result that a refusal names, or None."""
        (inside, _, news), answer = case
        printed = printed_values(block)
        if m := re.search(r"possible counterexample: (.*)", block):
            printed.update(re.findall(r"([\w.-]+) = (\d+)", m[1]))
        inside = {**inside, **(answer[0] if answer else {})}
        if not any(name in key for name in inside for key in printed):
            return None
        self.new.use()
        filled = lambda text: re.sub(r"\b(?:in|res)_[\w-]*", lambda m: f"({Ty(inside[m[0]]).literal(value_of(printed, m[0], inside[m[0]]))})", text)
        at = {p: read_value(filled(text), ty) for (p, ty), text in zip(self.g.params, news)}
        return at, read_value(filled(answer[2]), self.g.ret) if answer else None

    def examples(self, kind, named, wide):
        """Inputs, each with a result to try there: the ones that AnTT named. If that wasn't enough, a few more."""
        self.new.use()
        g, (asks, said), rows = self.g, self.said, list(named)
        if wide:
            inputs = inputs_to_read(g, [at for at, _ in named], asks, [])[:12 if kind.startswith("ask") else 4]
            rows += [(at, None) for at in inputs] if kind.startswith("ask") else [
                (at, r) for at in inputs for r in results_to_read(g, at, [], [], said)[:6]]
        return [(at, r) for k, (at, r) in enumerate(rows) if (at, r) not in rows[:k] and None not in at.values()
                and all(fits(ty, at[p], g.usize_bits) for p, ty in g.params)
                and (kind.startswith("ask") or r is not None and fits_input(g, at, r))]


def pair_copy(old, new):
    """Both versions under work/, below an empty crate that needs them. The old one gets another name there. Both use the
    new version's needs, so only this crate's own change counts."""
    copy, called = WORK / (work_name(new.dir) + "__compare"), f"couplet_old_{old.target}"
    if copy.exists():
        shutil.rmtree(copy)
    for part in ("src", "proofs"):
        (copy / part).mkdir(parents=True)
    only = re.search(r"(?m)^#!\[targets\([^)\n]*\)\]", root_file(new.dir).read_text())
    (copy / "src" / "lib.rt").write_text((only[0] if only else "") + "\n")
    (copy / "proofs" / "Lib.antt").write_text("pub mod Couplet\nfrom RattleGenerated.Prelude use ThisTarget\nmod proofs ⦃this_target : ThisTarget⦄ where\n")
    if in_checkout(new.dir) != in_checkout(old.dir):
        raise CoupletError("couplet: one of the two versions is in the Rattle checkout around Couplet and the other isn't. Put both on the same side.")
    here, needs = module_path(copy), [new.target, called]   # Rattle also wants the crates that their public items use
    if in_checkout(new.dir):
        needs = [f"//{here}/new:{new.target}", f"//{here}/old:{called}"]
        for version in (old, new):
            shutil.copytree(version.dir, copy / version.word)
            for label in labels_in((build_target(version.dir, version.target) or (0, {}))[1].get("deps", ast.List([]))) or ():
                needs.append(label if label.startswith(("//", "@")) else f"//{here}/{version.word}:{label.lstrip(':')}")
        build_file = copy / "old" / "BUILD.bazel"
        lines = build_file.read_bytes().split(b"\n")
        where = next(k.value for call in ast.walk(ast.parse(build_file.read_text())) if isinstance(call, ast.Call)
                     and getattr(call.func, "id", "") == "rattle_library" for k in call.keywords if k.arg == "name")
        line = lines[where.lineno - 1]
        lines[where.lineno - 1] = line[:where.col_offset] + f'"{called}"'.encode() + line[where.end_col_offset:]
        build_file.write_bytes(b"\n".join(lines))
        (copy / "BUILD.bazel").write_text('load("//bazel:rules.bzl", "rattle_library")\n\n'
                                          f'rattle_library(name = "couplet_both", deps = {json.dumps(list(dict.fromkeys(needs)))})\n')
        old_copy = copy / "old"
    else:
        crates, old_copy = {"couplet_both": {"path": "."}}, copy / "needs" / called
        for version in (new, old):
            for k, (name, folder, deps, settings) in enumerate(read_graph(version.dir)):
                name = called if version is old and k == 0 else name
                needs += deps if k == 0 else []
                if name not in crates:
                    copy_parts(folder, copy / "needs" / name)
                    crates[name] = {**settings, "path": f"needs/{name}", "deps": deps}
        crates["couplet_both"]["deps"] = list(dict.fromkeys(needs))
        write_manifest(copy, crates)
    # The old version's proofs name their own crate.
    for path in [p for p in old_copy.rglob("*") if p.suffix in (".antt", ".rt") and p.is_file()]:
        text = path.read_text()
        if (again := re.sub(rf"(?<![\w.])Rattle\.{old.target}(?=\.)", f"Rattle.{called}", text)) != text:
            path.write_text(again)
    return copy, called


def pair_imports(pairs, called):
    """The names the lemmas use: each contract and each type twice, once with `old-` and once with `new-` in front."""
    lines = []
    for word, get in (("new", lambda p: (p.new, p.g)), ("old", lambda p: (p.old, p.f))):
        names, types = [], set()
        for version, f in map(get, pairs):
            version.use()
            names += [f"{f.cname}-{part} as {f.side}{f.cname}-{part}" for part in ("ensures", "requires")]
            types |= {Ty(p).antt for ty in f.types for p in parts_of(ty) if p in STRUCTS or p in ENUMS}
        crate = called if word == "old" else pairs[0].new.target
        lines.append(f"from Rattle.{crate}.contracts use {', '.join(names)}")
        if types:
            lines.append(f"from Rattle.{crate}.types use {', '.join(f'{name[4:]} as {name}' for name in sorted(types))}")
    return lines + part_imports({p for pair in pairs for ty in pair.g.types for p in parts_of(ty)})


def compare_pairs(pairs, old, new, log):
    """Ask AnTT the four questions about each function. "Yes" needs a proof at every case, and "no" an example that AnTT confirmed.
    Gives {(name, question): True or the example}, and why there are none if so."""
    copy, called = pair_copy(old, new)
    run, collect_errors = asker(copy, "couplet_both", log)
    new_file = lambda: Lemmas("couplet_both", (), imports)
    imports = pair_imports(pairs, called)
    found, proofs, tried, unfolding = {}, {}, set(), {p.name: "" for p in pairs}
    named = {(p.name, kind): [] for p in pairs for kind in CHANGES}
    for step in range(4):
        file, asked = new_file(), {}
        if step == 0:
            file.add(("canary",), CANARY)
        for pair in pairs:
            names = unfolding[pair.name]
            for kind in CHANGES:
                if (pair.name, kind) in found:
                    continue
                whole = [(n, case, ("as it is", "omega", "grind") if step else ("as it is",)) for n, case in enumerate(pair.cases(kind))]
                plain = [(f"at{n}", case, ("grind",)) for n, case in enumerate(pair.plain_cases(kind))] if step == 1 else []
                for n, case, tactics in plain + whole:
                    for tactic in tactics:
                        mark = (pair.name, kind, n, tactic, names)
                        if mark in tried or (pair.name, kind, n) in proofs:
                            continue
                        tried.add(mark)
                        key = (kind, pair.name, f"{step}-{n}-{tactic.split()[0]}")
                        asked[key] = (pair, kind, n, case)
                        file.add(key, pair.lemma(kind, case, key[2], tactic, names))
                for at, result in pair.examples(kind, named[(pair.name, kind)], step == 3) if step > 1 else ():
                    mark = (pair.name, kind, str((at, result)), names)
                    if mark in tried:
                        continue
                    tried.add(mark)
                    key = (kind + "-example", pair.name, f"{step}-{len(asked)}")
                    asked[key] = (pair, kind, None, {"inputs": at, **({} if result is None else {"result": result})})
                    file.add(key, pair.example_lemma(kind, at, result, key[2], names))
        if not asked:
            continue
        failed, broken = collect_errors(file, f"compare-{step + 1}")
        if broken:
            return {}, "over the 10 minute limit for one crate" if broken == "timeout" else "the two versions don't build together"
        if step == 0 and ("canary",) not in failed:
            return {}, "the crate's proofs aren't checked (a deliberately wrong one passed)"
        for key, (pair, kind, n, what) in asked.items():
            if key in failed:
                if n is not None:
                    named[(pair.name, kind)] += [one for block in failed[key] if (one := pair.named(what, block))]
                    unfolding[pair.name] = names_to_unfold(failed[key], unfolding[pair.name])
            elif n is not None:
                proofs.setdefault((pair.name, kind, n), (key, file.texts[key]))
            elif (pair.name, kind) not in found:
                found[(pair.name, kind)] = what
                proofs[(pair.name, kind, "example")] = (key, file.texts[key])
        for pair in pairs:
            for kind in CHANGES:
                if all((pair.name, kind, n) in proofs for n in range(len(pair.cases(kind)))):
                    if isinstance(found.get((pair.name, kind)), dict):
                        raise CoupletError(f"couplet: something is wrong in Couplet or AnTT. {pair.name} has a proof and an example against it.")
                    found[(pair.name, kind)] = True
    # Once more, with only the proofs that count.
    final = new_file()
    for (name, kind, n), (key, text) in proofs.items():
        if (name, kind) in found and type(n) is (int if found[(name, kind)] is True else str) and not str(n).startswith("at"):
            final.add(key, text)
    ok, output, *_ = run(final, "compare-final") if final.ranges else (True, "")
    if not ok:
        return {}, "over the 10 minute limit for one crate" if output.startswith("TIMEOUT") else "the final build of the proofs failed"
    return found, None


def compare_crates(old_dir, new_dir, since=None, log=lambda text: print(text, file=sys.stderr)):
    """What a change did to the contract of each public function, as its callers see it."""
    if name := changed_below(old_dir, new_dir, since):
        raise CoupletError(f"couplet: {name}, which this crate needs, changed too, and the contracts here may rest on it. "
                           "compare takes one crate's change at a time.")
    old, new = Version("old", old_dir), Version("new", new_dir)
    report, results, pairs = {"crate": str(module_path(new_dir))}, {}, []
    untouched = old.files == new.files and not old.moves and not new.moves
    if leads_elsewhere(old.exports, new.exports):
        report["exports_changed"] = True
    has_contract = lambda f: bool(f.clauses_text.strip() or f.half_read)
    for name in dict.fromkeys([*new.functions, *old.functions]):
        f, g = old.functions.get(name), new.functions.get(name)
        if not f or not g:
            hidden, word = (new.unread, "new") if f else (old.unread, "old")
            results[name] = {"change": "gone" if f else "new"} if not hidden else {
                "change": "unknown", "why": f"it isn't among the functions that Couplet can read in the {word} version, and {hidden} more there it can't read"}
        elif name in new.inside - old.inside and not g.method:   # a `pub use` may still bring it out
            results[name] = {"change": "gone", "why": "its module is private now, so its callers can't get to it by that path"}
        elif untouched:
            results[name] = {"change": "same", "how": "no file outside proofs/ changed"} if has_contract(f) else {"change": "bare"}
        elif f.half_read or g.half_read:
            results[name] = {"change": "unknown", "why": "Couplet can't read one of its clauses"}
        elif seen_by_callers(f, whole := f.skip or g.skip or not (has_contract(f) or has_contract(g))) != seen_by_callers(g, whole) or \
                not (has_contract(f) or has_contract(g)) and old.rests_on(f) != new.rests_on(g):
            results[name] = {"change": "retyped"}
        elif not (has_contract(f) or has_contract(g)) and (old.has_cfg or new.has_cfg):
            results[name] = {"change": "unknown", "why": "the crate uses cfg on more than a module, so its real build may have other functions"}
        elif not (has_contract(f) or has_contract(g)) and hides_a_type(g):
            results[name] = {"change": "unknown", "why": "its signature has an `impl` type or a macro, and what stands behind that may have changed"}
        elif not (has_contract(f) or has_contract(g)) and old.rules_of(f) != new.rules_of(g):
            results[name] = {"change": "unknown", "why": "a type in its signature has a rule of its own, and the specs that the rule may rest on changed"}
        else:
            results[name] = {"change": None}
    asked = {name for name, e in results.items() if e["change"] is None}
    with_contract = {name for name in asked if has_contract(old.functions[name]) or has_contract(new.functions[name])}
    found, why = {}, None
    if old.says_its_name and not old.moves:
        for name in with_contract:
            results[name] = {"change": "unknown", "why": "the old version may use `module_path!`, and Couplet's copy of it would get another answer"}
    elif with_contract:
        for version in (old, new):
            version.look(with_contract, log)
        for name in sorted(with_contract):
            missing = next((version for version in (new, old) if name not in version.read), None)
            pair = None if missing else Pair(name, old, new)
            if missing or pair.why:
                results[name] = {"change": "retyped"} if pair and pair.why == "retyped" else {"change": "unknown", "why": pair.why if pair else (
                    "in the old version, " * (missing is old) + missing.whys.get(name, "Couplet couldn't read it").removeprefix("not checked: "))}
            else:
                pairs.append(pair)
        if pairs:
            with only_run_in(work_name(new_dir) + "__compare"):
                found, why = compare_pairs(pairs, old, new, log)
    compared = {pair.name: pair for pair in pairs}
    for name in asked:
        if results[name]["change"] is None:
            results[name] = change_of(name, compared.get(name), found, why, old.marks(old.functions[name]), new.marks(new.functions[name]))
    for name, e in results.items():   # it's the same function here, but its callers may get another one by the name they use
        if e["change"] not in ("same", "safe", "stronger", "bare"):
            continue
        if leads_elsewhere(old.ways[name], new.ways[name]):
            report["exports_changed"] = True
            if e["change"] != "bare":
                results[name] = {"change": "unknown", "why": "its callers may get another function through a `pub use` now, or none, and Couplet doesn't follow those"}
        if name in new.inside - old.inside:
            results[name] = {"change": "unknown", "why": "its module is private now, and Couplet can't tell whether callers still get to its type"}
    report["functions"] = [{"function": name, **e} for name, e in results.items()]
    if not untouched and (old.unread or new.unread):
        report["unread_public"] = max(old.unread, new.unread)
    return report


def change_of(name, pair, found, why, old_marks, new_marks):
    """One word for what the change means to callers, and the parts it is made of."""
    if pair is None:   # neither version has a contract, so there's nothing to compare but the marks
        e = {}
    elif why:
        return {"change": "unknown", "why": why}
    else:
        asks, promises, asked, promised = (found.get((name, kind)) for kind in CHANGES)
        e = {"asks": "same" if asks is asked is True else "less" if asks is True and asked else "no more" if asks is True else "more" if asks else "unknown",
             "promises": "same" if promises is promised is True else "more" if promises is True and promised else "no less" if promises is True else
             "less" if promises else "unknown"}
        if late_params(pair.g):
            e["changes"] = [p for p, _ in late_params(pair.g)]
        for word, example in (("asks", asked if asks is True else asks), ("promises", promised if promises is True else promises)):
            if isinstance(example, dict):
                e[f"{word}_example"] = {key: shown_at(pair.g, v) if key == "inputs" else shown_answer(pair.g, v) for key, v in example.items()}
    (level, loud, rest), (new_level, new_loud, new_rest) = old_marks, new_marks
    lost = {(2, 1): "it always returned before, and now it may not", (2, 0): "it always returned before, and now it may panic or never return",
            (1, 0): "it never panicked before, and now it may"}
    e["marks"] = "unknown" if rest != new_rest else "less" if new_level < level or new_loud > loud else "more" if new_level > level or new_loud < loud else "same"
    if e["marks"] in ("less", "more"):
        e["marks_why"] = lost[level, new_level] if new_level < level else "it may do any input and output now" if new_loud > loud else \
            ("it always returns now" if new_level == 2 else "it never panics now") if new_level > level else "it can't do just any input and output anymore"
    whole = e.get("asks", "same"), e.get("promises", "same"), e["marks"]
    e["change"] = "weaker" if whole[0] == "more" or "less" in whole[1:] else "unknown" if "unknown" in whole else \
        ("same" if pair else "bare") if set(whole) == {"same"} else "stronger" if whole[0] == "less" or "more" in whole[1:] else "safe"
    if e["change"] == "unknown":
        e["why"] = ("one of its marks or other clauses changed, or something that those can rest on, like specs/Allows.antt, and Couplet doesn't compare them"
                    if e["marks"] == "unknown" else
                    "Couplet found no proof that " + " and ".join(says for said, says in zip(whole, (
                        "it asks for no more", "it promises no less")) if said == "unknown") + ", and no example against it")
    return e


@contextlib.contextmanager
def version_at(crate_dir, ref):
    """The crate as it was at a git commit or branch, in a folder of its own while Couplet needs it. None if it wasn't there yet."""
    top = crate_dir if in_checkout(crate_dir) else project_of(crate_dir)
    if ref.startswith("-"):
        raise CoupletError(f"couplet: {ref} isn't a commit or a branch.")
    git = lambda *words, said=None: subprocess.run(["git", *words], cwd=top, input=said, capture_output=True).stdout
    commit = git("rev-parse", "--verify", "--quiet", ref + "^{commit}").strip()
    if not commit:
        raise CoupletError(f"couplet: git doesn't know {ref} in {top}.")
    # Each file as git holds it, or what a link leads to. `git archive` would leave out what a .gitattributes tells it to.
    listed = [line.partition(b"\t") for line in git("ls-tree", "-r", "-z", commit).split(b"\0")]
    paths = [path for about, _, path in listed if b" blob " in about]
    if b"\n" in b"".join(paths):   # git takes one name per line
        raise CoupletError(f"couplet: a file in {ref} has a line break in its name. Give two folders instead of --since.")
    held = io.BytesIO(git("cat-file", "--batch", "--follow-symlinks", said=b"".join(b"%s:./%s\n" % (commit, path) for path in paths)))
    with tempfile.TemporaryDirectory(prefix="was-", dir=WORK if in_checkout(crate_dir) else None) as folder:
        folder = Path(folder).resolve() / top.resolve().name   # a crate with no Rattle.json goes by its folder's name
        folder.mkdir(exist_ok=True)
        was = folder / crate_dir.resolve().relative_to(top.resolve())
        for path in paths:
            place, about = folder / os.fsdecode(path), held.readline().split()
            size = int(about[-1]) if about and about[-1].isdigit() else -1
            text = held.read(size + 1)[:-1]
            if about[1:2] == [b"blob"] and len(text) == size and ".." not in place.parts:
                place.parent.mkdir(parents=True, exist_ok=True)
                place.write_bytes(text)
            elif place.is_relative_to(was):   # a link that leads out of the repository, or to a folder, or a file that isn't here
                raise CoupletError(f"couplet: Couplet can't take {os.fsdecode(path)} from {ref}. Give two folders instead of --since.")
        (folder / ".git").mkdir(exist_ok=True)   # a project of its own
        WORK_NAMES[was] = work_name(crate_dir) + "__was"
        there = (was / "src").is_dir() and (not in_checkout(was) or (was / "BUILD.bazel").exists())
        yield was if there and root_file(was) else None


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
    return valid_bytes(value) if rust == SLICE else not (ty.variants or ty.item) and type(value) is (bool if rust == "bool" else int)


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


def can_drop(rust):
    """Whether a body can leave a value of this type behind. Rattle refuses that for a type without Copy or Drop."""
    ty = Ty(rust)
    if rust in STRUCTS or rust in ENUMS:
        return rust in CAN_DROP
    return all(can_drop(t) for _, t in ty.fields or ()) and all(can_drop(t) for _, _, ts in ty.variants or () for _, t in ts) \
        and (not ty.item or can_drop(ty.item))


def used_up(expr, rust, depth=0):
    """Statements that take a value apart until nothing is left that can't be dropped."""
    ty = Ty(rust)
    if can_drop(rust) or not (ty.variants or ty.fields):
        return ""
    arms = []
    for name, fields in [(r, fields) for _, r, fields in ty.variants] if ty.variants else [("" if ty.is_tuple else rust, ty.fields)]:
        names = ["_" if can_drop(t) else f"q{depth}_{i}" for i, (_, t) in enumerate(fields)]
        if not fields:
            pattern = name
        elif ty.is_tuple or fields[0][0].startswith("field-"):
            pattern = name + "(" + ", ".join(names) + "," * (len(names) == 1 and ty.is_tuple) + ")"
        else:
            pattern = name + " { " + ", ".join(f"{fl}: {n}" for (fl, _), n in zip(fields, names)) + " }"
        arms.append(f"{pattern} => {{ {' '.join(used_up(n, t, depth + 1) for n, (_, t) in zip(names, fields) if n != '_')} }}")
    return f"match {expr} {{ {', '.join(arms)} }}"


def leave_behind(p, rust, old, new):
    """Statements that make a `&mut` parameter hold this value when the function returns."""
    if new == old:
        return ""
    if is_open_list(rust):
        return " ".join(f"{p}[{i}] = {Ty(Ty(rust).item).rust_literal(b)};" for i, (a, b) in enumerate(zip(old, new)) if a != b)
    literal = Ty(rust).rust_literal(new)
    return f"*{p} = {literal};" if can_drop(rust) else used_up(f"core::mem::replace({p}, {literal})", rust)


def build_witness(crate_dir, target, root, f, cex, log):
    """Two bodies that differ only at the counterexample input: one returns r, one s.
    If Rattle verifies both, the contract really allows two results there."""
    EVIDENCE.mkdir(parents=True, exist_ok=True)
    def equal(name, rust, value):
        ty = Ty(rust)
        if ty.fields:
            return [c for fl, t in ty.fields for c in equal(f"{name}.{fl}", t, value[fl])]
        return [f"{name} == {ty.rust_literal(value)}"]
    def plain(rust):
        """Whether `==` on each number and bool can compare a value of this type."""
        ty = Ty(rust)
        return bool(ty.bound) or rust == "bool" or rust in SIGNED or rust in STRUCTS and all(
            plain(t) and not name.startswith("field-") for name, t in ty.fields)
    place = lambda p, t: f"*{p}" if p in f.refs and not Ty(t).fields else p   # `x.lo` looks through a reference by itself
    named = [(p, t) for p, t in f.params if p not in f.unnamed]
    test = " && ".join(c for p, t in named if plain(t) for c in equal(place(p, t), t, cex["inputs"][p]))
    rt = Ty(f.ret)
    outcome = {}
    for which in ["r", "s"]:
        copy = make_copy(crate_dir, f"__witness_{f.cname}_{which}")
        source = (copy / "src" / f.file).read_text()
        values = answer_values(f, cex[which])
        value = values.get("result")
        literal = "" if f.returns == "()" else "&" * f.returns_ref + Ty(f.returns).rust_literal(value)
        if f.returns == SLICE:
            # A returned slice has to be borrowed from somewhere. If an input starts with these bytes, borrow it there.
            source_name = next((p for p, t in named if t == SLICE and f.refs.get(p) != "&mut" and cex["inputs"][p][:len(value)] == value), None)
            literal = f"{source_name}.split_at({len(value)}).0" if source_name else literal
        leave = [leave_behind(p, t, cex["inputs"][p], values[p]) for p, t in late_params(f)]
        leave += [used_up(p, t) for p, t in named if p not in f.refs]
        patch = " ".join(["", *filter(None, leave), f"return {literal};".replace(" ;", ";")])
        if test or not named:
            patch = f" if {test or 'true'} {{{patch} }}"
        # Match a slice with a pattern: it checks length and bytes at once, and keeps `len` out of the proof. The same for an
        # Option, a tuple or an enum.
        for p, t in named:
            if not plain(t):
                pattern = Ty(t).rust_literal(cex["inputs"][p], "{}").removeprefix("&")
                # Behind a `&`, so that looking at a value that can't be dropped doesn't count as moving it.
                seen = p + ".as_slice()" if t.startswith("Vec<") else ("" if can_drop(t) else "&") + p \
                    if p not in f.refs or is_open_list(t) else "*" + p
                if t in TEXTS:
                    pattern, seen = str(cex["inputs"][p]), p + ".as_bytes()"
                patch = f" if let {pattern} = {seen} {{{patch} }}"
        patched = source[:f.body_open + 1] + seen_from(f.file, patch) + source[f.body_open + 1:]
        (copy / "src" / f.file).write_text(patched)
        proof_file = copy / "proofs" / "Couplet.antt"
        header = "from RattleGenerated.Prelude use ThisTarget\nmod Couplet ⦃this_target : ThisTarget⦄ where\n"
        proof_file.write_text(header)
        ok, output, secs = build(copy, target)
        proof = "" if ok else witness_proof(output, target, f)
        if proof:
            proof_file.write_text(header + proof)
            ok, output, retry = build(copy, target)
            secs += retry
        shown = shown_inputs(shown_answer(f, cex[which])) if late_params(f) else rt.show(cex[which])
        log(f"  witness {f.name} returning {shown}: {'accepted' if ok else 'refused'} in {secs:.0f} s")
        name = f"{work_name(crate_dir)}__{f.cname}__returns_{which}"
        (EVIDENCE / f"{name}.rt").write_text(patched)
        if proof:
            (EVIDENCE / f"{name}.antt").write_text(header + proof)
        tail = "\n".join(output.strip().splitlines()[-15:])
        (EVIDENCE / f"{name}.log").write_text(tail + "\n")
        outcome[shown] = "accepted" if ok else "refused"
        shutil.rmtree(copy)   # the real crate was never touched; drop the patched copy
    return outcome


# ---------------------------------------------------------------- ledger

def ledger_of(crate_dir):
    """The file with this crate's accepted contracts, and how it names the crate. A crate outside the checkout has them at the root
    of its own project, where they can be committed with it."""
    if in_checkout(crate_dir) or "COUPLET_LEDGER" in os.environ:
        return LEDGER, str(module_path(crate_dir))
    project = project_of(crate_dir)
    return project / LEDGER.name, str(crate_dir.resolve().relative_to(project))


def read_ledger(file):
    ledger = json.loads(file.read_text()) if file.exists() else {}
    if not isinstance(ledger, dict):
        raise CoupletError(f"couplet: {file} isn't a list of accepted functions")
    for key, item in ledger.items():
        if not isinstance(item, dict) or not isinstance(item.get("reason"), str):
            raise CoupletError(f"couplet: in {file}, {key} has no reason. Accept it again with --reason.")
    return ledger


def load_ledger(crate_dir):
    """This crate's accepted functions, by the name that reports use for the crate."""
    file, name = ledger_of(crate_dir)
    return {f"{module_path(crate_dir)}:{key[len(name) + 1:]}": item for key, item in read_ledger(file).items() if key.startswith(name + ":")}


def apply_ledger(report, ledger):
    """Turn an accepted COUPLET into FREE VERSE, but only while its contract is the one that was accepted.
    If it changed, or can't be read in full, or an older Couplet saved it, it shows REVISED. If its kept part
    no longer proves, it stays a COUPLET."""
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
    matches = [(r, e) for r in last for e in r["functions"]
               if e["function"] == name and any(place.endswith(crate_hint) for place in (r["crate"], r.get("folder") or ""))]
    if not matches:
        raise CoupletError(f"{fn} wasn't in the last check")
    if len(matches) > 1:
        places = [r["crate"] for r, _ in matches]
        places = places if len(set(places)) == len(places) else [r.get("folder") or r["crate"] for r, _ in matches]
        raise CoupletError(f"{fn} is in several crates; write CRATE:{name}, e.g. " + ", ".join(f"{c}:{name}" for c in places))
    found, entry = matches[0]
    crate, crate_dir = found["crate"], Path(found.get("folder") or ROOT / found["crate"])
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
        find_crate(crate_dir)
        require_builder(crate_dir)
        keep_text = keep.strip()
        # Check it again now. The last check may be old, and the kept part has to be proved before it's saved.
        report = check_crate(crate_dir, witness=False, log=lambda _: None, private=True, only=name,
                             ledger={f"{crate}:{name}": {"hash": entry["hash"], "contract": entry["contract"], "keep": keep_text}})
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
    file, shown = ledger_of(crate_dir)
    if file != LEDGER and file.is_symlink():   # a stranger's project could point it at any file of yours
        raise CoupletError(f"couplet: {file} is a symbolic link, and Couplet writes only to a plain file.")
    ledger = read_ledger(file)
    item = {"hash": entry["hash"], "contract": entry["contract"],
            "counterexample": entry.get("counterexample"), "reason": reason,
            "accepted": time.strftime("%Y-%m-%d %H:%M")}
    if keep_text is not None:
        item["keep"] = keep_text
    ledger[f"{shown}:{name}"] = item
    file.write_text(json.dumps(ledger, indent=2, ensure_ascii=False) + "\n")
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


def is_case(v):
    """Inside Couplet, `Some 3` is ["Some", 3] and `None` is ["None"]. A list can start with a string too: a bool, a char or a text."""
    return isinstance(v, list) and bool(v) and isinstance(v[0], str) and v[0] not in ("true", "false") and v[0][0] not in "'\""


def is_tuple(v):
    return isinstance(v, dict) and all(k.isdigit() or k.startswith("field-") for k in v)


def show_value(v):
    """A value for a person: Some(3), (1, true), {lo: 2, hi: 3} or [1, 2]."""
    if is_case(v):
        return v[0] + (f"({', '.join(map(show_value, v[1:]))})" if len(v) > 1 else "")
    if is_tuple(v):
        return "(" + ", ".join(map(show_value, v.values())) + ")"
    if isinstance(v, dict):
        return "{" + ", ".join(f"{k}: {show_value(x)}" for k, x in v.items()) + "}"
    return "[" + ", ".join(map(show_value, v)) + "]" if isinstance(v, list) else str(v)


def json_value(v):
    """A value for a program: a case is {"Some": [3]}, a tuple is an array and a struct is an object."""
    if is_case(v):
        return {v[0]: [json_value(x) for x in v[1:]]}
    if isinstance(v, dict) and not is_tuple(v):
        return {k: json_value(x) for k, x in v.items()}
    return [json_value(x) for x in (v.values() if isinstance(v, dict) else v)] if isinstance(v, (dict, list)) else v


def as_json(data, indent=2):
    """The reports as JSON. Only the values in them need a second look."""
    def tidy(key, part):
        if key in ("example", "allowed_input", "inputs", "at") and isinstance(part, dict):
            return {name: json_value(v) for name, v in part.items()}
        if key in ("r", "s", "result", "survivor"):
            return json_value(part)
        if key == "hole":
            return {k: json_value(v) if k in ("answer", "other") else tidy(k, v) for k, v in part.items()}
        if key in ("allowed", "refused", "unsettled"):
            return [json_value(v) for v in part]
        if isinstance(part, dict):
            return {k: tidy(k, v) for k, v in part.items()}
        return [tidy(None, v) for v in part] if isinstance(part, list) else part
    return json.dumps(tidy(None, data), indent=indent, ensure_ascii=False)


def shown_inputs(at):
    return " ".join(f"{name}={show_value(value)}" for name, value in at.items()) or "(no inputs)"


def detail_of(e):
    if e["verdict"] == "unknown":
        return f"{e['reason']}: {e['why']}"
    if "counterexample" in e:
        c = e["counterexample"]
        after = shown_inputs if "changes" in e else show_value
        text = f"{shown_inputs(c['inputs'])} → {'after the call ' if 'changes' in e else ''}both {after(c['r'])} and {after(c['s'])} pass"
        if "witness" in e:
            accepted = [v for v, ok in e["witness"].items() if ok == "accepted"]
            text += f"; Rattle verified bodies {'leaving' if 'changes' in e else 'returning'} {' and '.join(accepted)}" if len(accepted) == 2 \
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
        exists = e.get("existence", "")
        where = SHORT_LISTS if SHORT_LISTS in exists else " at the inputs tried, others weren't checked" * ("weren't checked" in exists)
        return f"proved by {e['strategy']}" + f"; a result exists{where}" * bool(where)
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
    name_checker(reports)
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


def alike(a, b):
    """How much of one value is still there in another."""
    if isinstance(a, dict) and isinstance(b, dict):
        return sum(alike(v, b[name]) for name, v in a.items() if name in b)
    return sum(map(alike, a, b)) if isinstance(a, list) and isinstance(b, list) and len(a) == len(b) else int(a == b)


def results_to_show(place, changed, most, wanted=False):
    """A few of the results: of a function that changes its input, first the ones that change it least. Of refused numbers, the
    first one and the ones nearest to a number that passes. If someone asked about a result, that one comes first already."""
    allowed, refused = place["allowed"], place["refused"]
    if changed:
        allowed, refused = (rows[:wanted] + sorted(rows[wanted:], key=lambda r: -alike(r, place["inputs"])) for rows in (allowed, refused))
    elif allowed and all(type(r) is int for r in allowed + refused):
        refused = refused[:1] + sorted(refused[1:], key=lambda r: min(abs(r - a) for a in allowed))
    rows = {"allowed": allowed[:most], "refused": refused[:most], "unsettled": place["unsettled"][:most]}
    return {word: sorted(some) if all(type(r) is int for r in some) else some for word, some in rows.items()}


def show_card(report, settings, wanted=False, most=3, longest=24):
    """One function's contract as written, then what it allows and refuses at a few inputs, then the verdict."""
    entry, = report["functions"]
    reading, changed = entry["reading"], "changes" in entry
    use_color = sys.stdout.isatty() and not os.environ.get("NO_COLOR")
    print(f"Margin Notes on {visible(report['crate'].rsplit('/', 1)[-1] + '::' + entry['function'])}")
    for title, lines in [("", reading["written"]), *reading["specs"].items()]:
        lines = lines[:longest] + [f"-- and {len(lines) - longest} more lines"] * (len(lines) > longest)
        print("\n".join(["", *[f"  {visible(title)} says"] * bool(title), *["    " + visible(line) for line in lines]]))

    def shown(value, at):
        """`x stays 3 and returns true` for a function that can change its input, else just the result."""
        said = lambda name, v: "returns" if name == "result" else f"{name} {'stays' if v == at[name] else 'becomes'}"
        return " and ".join(f"{said(name, v)} {show_value(v)}" for name, v in value.items()) if changed else show_value(value)

    # The input that the verdict names, then the ones that say the most: where two results pass, or where one does and another doesn't.
    named = entry["counterexample"]["inputs"] if "counterexample" in entry else entry.get("example")
    two = entry["verdict"] in ("loose", "accepted", "changed")
    best = sorted(reading["inputs"], key=lambda place: (place["inputs"] != named, len(place["allowed"]) < 1 + two, not place["refused"]))
    for place in [place for place in reading["inputs"] if place in best[:most]]:
        asked = sum(len(place[word]) for word in ("allowed", "refused", "unsettled"))
        print(f"\n  At {visible(', '.join(f'{name} = {show_value(v)}' for name, v in place['inputs'].items())) or 'any call'}")
        for word, some in results_to_show(place, changed, most, wanted).items():
            some = [visible(shown(v, place["inputs"])) for v in some] or [f"none found in {asked} tries"] * (word != "unsettled" and asked > 1)
            long = changed or sum(map(len, some)) > 60
            for i, text in enumerate(some if long else [", ".join(some)] * bool(some)):
                print(f"    {word.ljust(9) if i == 0 else ' ' * 9}  {text}")
    word = VERDICTS[entry["verdict"]][1 if settings["plain"] else 0]
    said = detail_of(entry)
    if entry["verdict"] == "tight":
        where = "every input that requires allows" if re.search(r"(?<![\w.-])requires(?:\s+[\w-]+)?\s*\{", strip_comments("\n".join(reading["written"]))) else "every input"
        said = f"at {where}, at most one result passes"
        if SHORT_LISTS in entry["existence"]:
            said += ", and exactly one with lists of up to a million items"
        elif "every allowed input" in entry["existence"] and "tried" not in entry["existence"]:
            said = f"at {where}, exactly one result passes"
    print(f"\n  {paint(word, color_for(entry['verdict'], settings), use_color)}  {visible(said)}")
    if any(place["allowed"] or place["refused"] for place in reading["inputs"]):
        some = "allowed and refused " * any(place["unsettled"] for place in reading["inputs"])
        print(f"  AnTT checked each {some}result. They are examples, not a full list.\n  They show what the contract says, not whether that is right.")
    elif "why" in reading:
        print(f"  No examples: {reading['why']}.")
    name_checker([report], "  ")


def read(args):
    crate_dir = find_crate(args.crate)
    require_builder(crate_dir)
    settings, ledger = load_settings(args.plain), load_ledger(crate_dir)
    report = check_crate(crate_dir, private=args.private, only=args.fn, ledger=ledger, wanted={"at": args.at, "result": args.result})
    if "error" in report:
        raise CoupletError(f"couplet: {report['error']}")
    report["checker"] = checker_of(crate_dir)
    apply_ledger(report, ledger)
    entry, = report["functions"]
    entry["name"], entry["detail"] = VERDICTS[entry["verdict"]][0], detail_of(entry)
    entry["reading"] = {"written": report.pop("written"), "specs": report.pop("specs"), **(entry.get("reading") or {"inputs": []})}
    settled = any(place["allowed"] or place["refused"] for place in entry["reading"]["inputs"])
    code = 0 if settled or entry["verdict"] == "impossible" else 2
    if args.json:
        print_json([report], code)
    else:
        show_card(report, settings, wanted=bool(args.result))
    return code


NEWS = {
    "weaker":  ("WEAKER", "#e5534b"),
    "gone":    ("GONE", "#e5534b"),
    "retyped": ("RETYPED", "#e8d44d"),
    "unknown": ("DRAFT", "#8b8b8b"),
    "stronger": ("STRONGER", "#57ab5a"),
    "safe":    ("SAFE", "#57ab5a"),
    "new":     ("NEW", "#57ab5a"),
    "same":    ("SAME", "#8b8b8b"),
    "bare":    ("BARE", "#8b8b8b"),
}


def news_of(e):
    """One line on what changed for the callers."""
    def at(word):
        return ", ".join(f"{name} = {show_value(v)}" for name, v in e[f"{word}_example"]["inputs"].items()) or "any call"

    def does(word):
        result = e[f"{word}_example"]["result"]
        if not isinstance(result, dict) or "changes" not in e:
            return f"return {show_value(result)}"
        return " and ".join(f"return {show_value(v)}" if name == "result" else f"leave {show_value(v)} in {name}" for name, v in result.items())

    said = {"gone": e.get("why", "its callers have nothing to call"), "retyped": "its signature or one of its types changed, so its callers change too",
            "new": "", "same": e.get("how", ""), "bare": "neither version has a contract, so there was nothing to compare"}
    if e["change"] in said:
        return said[e["change"]]
    asks, gives, parts = "asks_example" in e, "promises_example" in e, []
    if e.get("asks") == "more":
        parts.append(f"asks for more: {at('asks')} was allowed, and now it isn't")
    if e.get("promises") == "less":
        parts.append(f"promises less: at {at('promises')} it may now {does('promises')}, and before it couldn't")
    if e.get("marks") == "less":
        parts.append("promises less: " + e["marks_why"])
    if e.get("asks") == "less" and asks:
        parts.append(f"asks for less: {at('asks')} is allowed now, and before it wasn't")
    if e.get("promises") == "more" and gives:
        parts.append(f"promises more: at {at('promises')} it could {does('promises')} before, and now it can't")
    if e.get("marks") == "more":
        parts.append("promises more: " + e["marks_why"])
    return "; ".join(parts + [e["why"]] if "why" in e else parts) or "asks for no more than before, and promises no less"


def show_news(report, against):
    use_color = sys.stdout.isatty() and not os.environ.get("NO_COLOR")
    print(f"Second Edition of {visible(report['crate'].rsplit('/', 1)[-1])}, compared with {visible(against)}\n")
    order = list(NEWS)
    rows = sorted((e for e in report["functions"] if e["change"] not in ("same", "bare")), key=lambda e: order.index(e["change"]))
    width = max((len(visible(e["function"])) for e in rows), default=0)
    for e in rows:
        word, color = NEWS[e["change"]]
        print(f"  {visible(e['function']).ljust(width)}  {paint(word.ljust(8), color, use_color)}  {visible(news_of(e))}".rstrip())
    same = [e for e in report["functions"] if e["change"] == "same"]
    bare = len([e for e in report["functions"] if e["change"] == "bare"])
    if kept := len(same):
        print("\n" * bool(rows) + f"  {kept} function{'s keep their contracts' if kept != 1 else ' keeps its contract'}: {same[0].get('how', 'AnTT proved it')}")
    if bare:
        print("\n" * bool(rows and not kept) + f"  {bare} function{'s have' if bare != 1 else ' has'} no contract in either version, so there was nothing to compare")
    counts = [(NEWS[k][0].lower(), sum(e["change"] == k for e in report["functions"]), NEWS[k][1]) for k in order]
    print("\n" + ", ".join(paint(f"{n} {word}", color, use_color) for word, n, color in counts if n))
    if n := report.get("unread_public"):
        print(f"{n} public function{'s' * (n != 1)} not read, so not compared.")
    if report.get("exports_changed"):
        print("What a `pub use` brings out may have changed, so a name can lead to another function now, or to none. Couplet doesn't follow those.")
    name_checker([report])


def compare(args):
    if len(args.crates) != (1 if args.since else 2):
        raise CoupletError("couplet: give two folders, the old version and the new one. Or one crate and --since a commit or a branch.")
    new_dir = find_crate(args.crates[-1])
    require_builder(new_dir)
    WORK.mkdir(exist_ok=True)
    with version_at(new_dir, args.since) if args.since else contextlib.nullcontext(find_crate(args.crates[0])) as old_dir:
        if old_dir is None:
            raise CoupletError(f"couplet: {args.crates[-1]} isn't in {args.since} yet, so there is no old version to compare it with.")
        report = compare_crates(old_dir, new_dir, args.since)
    report.update(compared_with=args.since or str(module_path(old_dir)), checker=checker_of(new_dir))
    changes = {e["change"] for e in report["functions"]}
    code = 1 if changes & {"weaker", "gone"} else 2 if changes & {"unknown", "retyped"} or report.get("unread_public") or report.get("exports_changed") else 0
    for e in report["functions"]:
        e["detail"] = news_of(e)
    if args.json:
        print_json([report], code)
    else:
        show_news(report, args.since or args.crates[0])
    return code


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
    text = as_json(data)
    # The same data to a program, but a terminal code in it shows as \\u001b.
    print("".join(c if c.isprintable() or c == "\n" else json.dumps(c)[1:-1] for c in text))


def strengthen(args):
    clause = args.ensures.strip()
    if not clause or not re.fullmatch(f"[{EXPR_CHARS}{PROP_CHARS}]+", clause) or "--" in clause or BANNED.search(clause):
        raise CoupletError("couplet: give --ensures one plain AnTT expression on one line")
    crate_dir = find_crate(args.crate)
    require_builder(crate_dir)
    report = check_crate(crate_dir, private=args.private, only=args.fn, clause=clause)
    report["checker"] = checker_of(crate_dir)
    for entry in report["functions"]:
        entry["name"], entry["detail"] = VERDICTS[entry["verdict"]][0], detail_of(entry)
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
    card = sub.add_parser("read", help="show what one contract allows and refuses, by example")
    card.add_argument("crate")
    card.add_argument("fn", help="function name, including any module path")
    card.add_argument("--at", nargs="+", metavar="NAME=VALUE", help="ask about this input, like x=3 y=9")
    card.add_argument("--result", nargs="+", metavar="VALUE", help="ask about this result, like 9 or Some(9)")
    card.add_argument("--private", action="store_true", help="include private functions and methods")
    card.add_argument("--plain", action="store_true", help="use plain verdict names")
    card.add_argument("--json", action="store_true", help="print machine-readable JSON instead of the card")
    news = sub.add_parser("compare", help="tell whether a new version still promises its callers what the old one did")
    news.add_argument("crates", nargs="+", metavar="CRATE", help="the old version's folder, then the new one's. With --since, only the crate")
    news.add_argument("--since", metavar="REF", help="compare with this commit or branch, like main")
    news.add_argument("--json", action="store_true", help="print machine-readable JSON instead of the report")
    strong = sub.add_parser("strengthen", help="test one more ensures clause against a loose contract")
    strong.add_argument("crate")
    strong.add_argument("fn", help="function name, including any module path")
    strong.add_argument("--ensures", required=True, help="one extra AnTT condition using the parameters and result")
    strong.add_argument("--private", action="store_true", help="include private functions and methods")
    strong.add_argument("--plain", action="store_true", help="use plain verdict names")
    strong.add_argument("--json", action="store_true", help="include the proposal in a JSON report")
    skim = sub.add_parser("skim", help="take a quick look: likely answers, no verdicts")
    skim.add_argument("crates", nargs="+", help="crate folders, as for check")
    skim.add_argument("--prove", action="store_true", help="then run the full check on each crate with a likely loose or impossible contract")
    skim.add_argument("--json", action="store_true", help="print machine-readable JSON instead of the table")
    hunt = sub.add_parser("hunt", help="run the functions on small inputs, and look for one that breaks them")
    hunt.add_argument("crate")
    hunt.add_argument("fn", nargs="?", help="only this function, with any module path")
    hunt.add_argument("--json", action="store_true", help="print machine-readable JSON instead of the table")
    acc = sub.add_parser("accept", help="mark a loose function as loose on purpose")
    acc.add_argument("fn", help="the function's name, or CRATE:NAME")
    acc.add_argument("--reason", required=True)
    acc.add_argument("--keep", help="one line of AnTT naming the part of the answer that must stay fixed")
    args = parser.parse_args()

    if args.command == "accept":
        accept(args.fn, args.reason, args.keep)
        return
    try:
        if args.command == "skim":
            sys.modules.setdefault("couplet", sys.modules[__name__])   # skim.py asks for couplet, and this is it
            from skim import run_skim
            return run_skim(args)
        if args.command == "hunt":
            sys.modules.setdefault("couplet", sys.modules[__name__])
            from hunt import run_hunt
            return run_hunt(args)
        return run_check(args)
    except (CoupletError, OSError, UnicodeError, json.JSONDecodeError) as error:
        if args.json:
            print_json([], 2, error=str(error))
        raise


def require_builder(crate_dir):
    """find_crate has already asked for cargo-rattle."""
    if in_checkout(crate_dir) and not shutil.which("bazel"):
        raise CoupletError("couplet: bazel isn't on your PATH. Install bazelisk (it runs as `bazel`), then try again.")


def run_check(args):
    if args.command != "check":
        return {"strengthen": strengthen, "read": read, "compare": compare}[args.command](args)
    crates = [(arg, find_crate(arg)) for arg in args.crates]
    for _, crate_dir in crates:
        require_builder(crate_dir)
    settings = load_settings(args.plain)
    ledgers = [load_ledger(crate_dir) for _, crate_dir in crates]
    WORK.mkdir(exist_ok=True)
    REPORTS.mkdir(parents=True, exist_ok=True)
    log = lambda text: print(visible(text), file=sys.stderr)   # progress goes to stderr, results to stdout
    reports = []
    batch_start = time.time()
    for (crate, crate_dir), ledger in zip(crates, ledgers):
        if time.time() - batch_start > BATCH_LIMIT:
            log(f"{crate}: not started, the run is near 30 minutes")
            reports.append({"crate": crate, "functions": [], "skipped": "not started: the run was near 30 minutes"})
            continue
        log(f"{crate}:")
        start = time.time()
        report = check_crate(crate_dir, witness=not args.no_witness, log=log, private=args.private, ledger=ledger)
        report["seconds"] = round(time.time() - start)
        report["checker"] = checker_of(crate_dir)
        apply_ledger(report, ledger)
        for entry in report["functions"]:
            entry["name"], entry["detail"] = VERDICTS[entry["verdict"]][0], detail_of(entry)
        reports.append(report)
        (REPORTS / f"{work_name(crate_dir)}.json").write_text(as_json(report) + "\n")
    # Outside the checkout with its folder, so that accept finds the crate again. Two of them can have the same name.
    LAST_RUN.write_text(as_json([r if in_checkout(d) else {**r, "folder": str(d)} for r, (_, d) in zip(reports, crates)]) + "\n")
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
    except Exception:   # a fault in Couplet itself. Python would exit with 1, and here that says something about the crate
        traceback.print_exc()
        sys.exit(2)
