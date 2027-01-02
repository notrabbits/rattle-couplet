"""`couplet suggest`: write a clause that leaves one answer, and have it proved.

An idea comes from the contract, if it compares the result with something, or from the body, if that is one plain expression.
Ideas are only guesses. Couplet shows one when AnTT proves that it leaves exactly one answer, and Rattle proves the function's own
code with it, in a copy. A clause made from the code says what the code does. Only a person can say if that is right."""

import itertools
import re
import shutil
import time

import couplet
from couplet import SIGNED, WIDTHS, CoupletError, Ty

IDEAS = 8           # for one function
LINES = 16          # in one clause. A body with more ways through it gives no idea
TOKENS = 400        # in a body
SAYS = "This says what the code does. Check that it's what you want."


# ---------------------------------------------------------------- reading a body

class NoIdea(Exception):
    """The body isn't one plain expression."""


WORD = re.compile(r"\s*(?:([0-9][0-9_]*)((?:[iu](?:8|16|32|64|128|size))?)(?![\w.])|([A-Za-z_]\w*(?:\.\w+)*)|(==|!=|<=|>=|[-+*/%<>(){},:]))")
TURNED = {"<": ("≤", True), "≤": ("<", True), "≡": ("≢", False), "≢": ("≡", False)}   # what holds if this doesn't, and whether the sides swap


class Body:
    """Reads one plain Rust expression: parameters and their fields, numbers, + - * / %, comparisons, true, false, if/else, and a struct
    or a tuple of those. Everything else is refused, so nothing from the source gets into a clause but parameter names and numbers."""

    def __init__(self, text, f):
        self.f, self.words, self.at = f, [], 0
        self.types = {p: t for p, t in f.params if p not in f.unnamed}
        text, i = text.rstrip(), 0
        while i < len(text):
            m = WORD.match(text, i)
            if not m or len(self.words) == TOKENS:
                raise NoIdea
            self.words.append(m[1] or m[3] or m[4])
            i = m.end()

    def peek(self):
        return self.words[self.at] if self.at < len(self.words) else ""

    def take(self, *wanted):
        """The next word if it's one of these, else None."""
        if self.peek() in wanted and self.peek():
            self.at += 1
            return self.words[self.at - 1]
        return None

    def need(self, word):
        if not self.take(word):
            raise NoIdea

    def whole(self):
        found = self.value()
        if self.at < len(self.words):
            raise NoIdea
        return found

    def value(self, plain=False):
        """A comparison or less. With `plain`, a `{` behind a name opens a block: Rust reads the condition of an `if` like that."""
        left = self.sum(plain)
        if sign := self.take("==", "!=", "<=", ">=", "<", ">"):
            right = self.sum(plain)
            if sign in (">", ">="):
                left, right = right, left
            return ("compare", {"==": "≡", "!=": "≢", "<=": "≤", ">=": "≤"}.get(sign, "<"), left, right)
        return left

    def sum(self, plain):
        left = self.product(plain)
        while sign := self.take("+", "-"):
            left = ("math", sign, left, self.product(plain))
        return left

    def product(self, plain):
        left = self.atom(plain)
        while sign := self.take("*", "/", "%"):
            left = ("math", sign, left, self.atom(plain))
        return left

    def block(self):
        self.need("{")
        found = self.value()
        self.need("}")
        return found

    def atom(self, plain):
        word = self.peek()
        self.at += 1
        if word == "(":
            parts = [self.value()]
            comma = False
            while self.take(","):
                comma = True
                if self.peek() == ")":
                    break
                parts.append(self.value())
            self.need(")")
            return ("make", {str(i): part for i, part in enumerate(parts)}) if comma else parts[0]
        if word == "if":
            condition, then = self.value(plain=True), self.block()
            self.need("else")
            return ("if", condition, then, self.value() if self.peek() == "if" else self.block())
        if word[:1].isdigit():
            return ("number", int(word.replace("_", "")))
        if word in ("true", "false"):
            return ("bool", word)
        if word and word in (self.f.ret, "Self" if self.f.method and self.f.ret == self.f.name.split("::")[-2] else None) and not plain and self.take("{"):
            fields = {}
            while not self.take("}"):
                name = self.peek()
                self.at += 1
                if name in fields or not name.isidentifier():
                    raise NoIdea
                fields[name] = self.value() if self.take(":") else ("name", name)   # `Pair { lo, hi }`
                if not self.take(","):
                    self.need("}")
                    break
            return ("make", fields)
        if word[:1].isalpha() or word[:1] == "_":
            return ("name", word)
        raise NoIdea


def type_of(path, types):
    """The type of `p` or `p.lo`, or None."""
    name, *fields = path.split(".")
    rust = types.get(name)
    for field in fields:
        rust = dict(Ty(rust).fields or ()).get(field) if rust else None
    return rust


def is_number(rust):
    return rust in WIDTHS or rust in SIGNED


def number_type(node, types):
    """The type of a number, "" if only its neighbour can say it. Anything but a number is no idea."""
    if node[0] == "number":
        return ""
    if node[0] == "name" and is_number(type_of(node[1], types)):
        return type_of(node[1], types)
    if node[0] == "math":
        found = {number_type(side, types) for side in node[2:]} - {""}
        if len(found) < 2:
            return next(iter(found), "")
    raise NoIdea


def ways(node, types):
    """Every way through an expression: [(what is true there, the value without any `if`)]. A condition is (sign, left, right)."""
    found = []
    if node[0] == "compare":
        for (when, a), (also, b) in itertools.product(ways(node[2], types), ways(node[3], types)):
            number_type(("math", "", a, b), types)   # only numbers
            other, swap = TURNED[node[1]]
            found += [(when + also + [(node[1], a, b)], ("bool", "true")), (when + also + [(other, *((b, a) if swap else (a, b)))], ("bool", "false"))]
    elif node[0] == "math":
        for (when, a), (also, b) in itertools.product(ways(node[2], types), ways(node[3], types)):
            found.append((when + also, ("math", node[1], a, b)))
    elif node[0] == "if":
        arms = {"true": ways(node[2], types), "false": ways(node[3], types)}
        for when, test in ways(node[1], types):
            if test[0] == "name" and type_of(test[1], types) == "bool":
                tests = [(when + [("≡", test, ("bool", word))], word) for word in arms]
            elif test[0] == "bool":
                tests = [(when, test[1])]
            else:
                raise NoIdea
            found += [(when + more, value) for when, word in tests for more, value in arms[word]]
    else:
        found = [([], node)]
    if len(found) > LINES:
        raise NoIdea
    return found


def lines_for(node, rust, types, part=""):
    """The lines of a clause: (what is true there, the part of the result, its value, its type)."""
    found = []
    for when, value in ways(node, types):
        fields = Ty(rust).fields
        if not fields:
            if rust != "bool" and is_number(rust):
                if number_type(value, types) not in ("", rust):
                    raise NoIdea
            elif rust != "bool" or not (value[0] == "bool" or value[0] == "name" and type_of(value[1], types) == "bool"):
                raise NoIdea
            found.append((when, part, value, rust))
            continue
        if value[0] == "name" and type_of(value[1], types) == rust:
            value = ("make", {field: ("name", f"{value[1]}.{field}") for field, _ in fields})
        if value[0] != "make" or value[1].keys() != {field for field, _ in fields}:
            raise NoIdea
        for field, t in fields:
            found += [(when + more, *rest) for more, *rest in lines_for(value[1][field], t, types, f"{part}.{field}")]
    if len(found) > LINES:
        raise NoIdea
    return found


def antt(node, types, rust="", inside=False):
    """A value as AnTT text. The signs and numbers of a signed type are others: ≤ℤ, and `pos 3`."""
    if node[0] in ("name", "bool"):
        return node[1]
    rust = number_type(node, types) or rust
    if node[0] == "number":
        return str(node[1]) if rust not in SIGNED else f"(pos {node[1]})" if inside else f"pos {node[1]}"
    if rust in SIGNED and node[1] in "/%":   # Rattle doesn't bring these two along, and Rust's round toward zero
        raise NoIdea
    text = f"{antt(node[2], types, rust, True)} {node[1]}{'ℤ' * (rust in SIGNED)} {antt(node[3], types, rust, True)}"
    return f"({text})" if inside else text


def conditions(when, types):
    """What is true on one way, as AnTT text."""
    said = []
    for sign, a, b in when:
        if a[0] == "name" and type_of(a[1], types) == "bool":
            said.append(f"{a[1]} ≡ {b[1]}")
            continue
        kind = number_type(("math", "", a, b), types)
        sides = [antt(side, types, kind) for side in (a, b)]
        said.append(f"{sides[0]} {sign}{'ℤ' * (kind in SIGNED and sign in '<≤')} {sides[1]}")
    return said


def clause_of(lines, types):
    """`(x < y → result ≡ y) × (y ≤ x → result ≡ x)`"""
    shown = [" → ".join([*conditions(when, types), f"result{part} ≡ {antt(value, types, rust)}"]) for when, part, value, rust in lines]
    return shown[0] if len(shown) == 1 else " × ".join(f"({line})" for line in shown)


def answers_of(f, lines):
    """The whole answer that a clause asks for, way by way, as AnTT text: [(what is true there, the answer, its plain parts with
    their types)]. A lemma calls `x` `in_x`."""
    def inner(node):
        if node[0] == "name":
            return ("name", "in_" + node[1])
        return (*node[:2], *map(inner, node[2:])) if node[0] == "math" else node

    def whole(rust, values, part=""):
        fields = Ty(rust).fields
        if not fields:
            if part not in values:   # it says nothing about this field, so Couplet has no whole answer to try
                raise NoIdea
            plain.append((antt(values[part], types, rust), rust))
            return plain[-1][0]
        found = [(field, whole(t, values, f"{part}.{field}")) for field, t in fields]
        return f"({', '.join(text for _, text in found)})" if Ty(rust).is_tuple else f"record {{ {'; '.join(f'{field} = {text}' for field, text in found)} }}"

    types, parts = {f"in_{p}": t for p, t in f.params}, {}
    for when, part, value, _ in lines:
        parts.setdefault(part, []).append(([(sign, inner(a), inner(b)) for sign, a, b in when], part, inner(value)))
    found = []
    for rows in itertools.islice(itertools.product(*parts.values()), LINES + 1):
        when = [said for row in rows for said in conditions(row[0], types)]
        plain = []
        found.append((list(dict.fromkeys(when)), whole(f.ret, {part: value for _, part, value in rows}), plain))
    if len(found) > LINES:
        raise NoIdea
    return found


def exists_lemmas(f, lines, req, ens, tag, extra=""):
    """An answer is left at every allowed input. "At most one" is true of a clause that asks for the impossible, and code that never
    returns keeps any contract, so neither proof sees that. One lemma for each way: there, the answer fits its type and passes. One more
    says that there is no other way. With `extra`, the answer has to pass that too."""
    places, args, binds, _ = couplet.inputs(f)
    sized = any(Ty(part).sized for t in [f.ret, *f.types] for part in couplet.parts_of(t))
    tactic = lambda names: f"first_of (grind ({', '.join(names)}), omega ({', '.join(names)}))" if names else "first_of (grind, omega)"
    found, answers = [], answers_of(f, lines)
    for bits in {64, f.usize_bits} if sized else {64}:
        facts = [(f"rg_{p}_{i}", r) for p, t in f.params for i, r in enumerate(Ty(t).ranges(f"in_{p}", 2 ** bits))]
        facts += [("hq", couplet.requires_at(f, places))]
        usable = [name for name, _ in facts if not (name == "hq" and couplet.is_unit(req))]

        def lemma(name, more, goals):
            hyps = facts + [(f"w{i}", said) for i, said in enumerate(more)]
            names = usable + [f"w{i}" for i in range(len(more))]
            name = f"couplet-{name}{tag}-{bits}-{f.cname}"
            proofs = [couplet.proof_of(shape, tactic(names)) for _, shape in goals]
            return (f"pub {name} {{𝓁}} : {couplet.ctx(f)} {binds}→ {' → '.join(f'({h})' for _, h in hyps)} → {' × '.join(f'({goal})' for goal, _ in goals)}\n"
                    f"{name} ct cc {args} {' '.join(n for n, _ in hyps)} = {proofs[0] if len(proofs) == 1 else '(' + ', '.join(proofs) + ')'}")

        for k, (when, answer, plain) in enumerate(answers):
            goals = [(fact, None) for text, rust in plain for fact in Ty(rust).ranges(f"({text})", 2 ** bits)] + [(couplet.ensures_at(f, places, f"({answer})"), ens)]
            goals += [(f"{extra} {args} ({answer})", None)] if extra else []
            found.append(lemma(f"some{k}", when, goals))
        if len(answers) > 1:
            found.append(lemma("noother", [f"{' × '.join(f'({said})' for said in when)} → ⊥" for when, *_ in answers], [("⊥", None)]))
    return found


def worked_out(node, at):
    """The value of an expression at this input, as a plain number or "true". None if there is none. AnTT has the last word on it."""
    if node[0] in ("number", "bool"):
        return node[1]
    if node[0] == "name":
        name, *fields = node[1].split(".")
        value = at[name]
        for field in fields:
            value = value[field]
        return value if not isinstance(value, list) else value[1] if value[0] == "pos" else -value[1] - 1
    a, b = (worked_out(side, at) for side in node[2:])
    if a is None or b is None or node[1] in "/%" and b == 0:
        return None
    return {"+": a + b, "-": a - b, "*": a * b, "/": a // b if b else None, "%": a % b if b else None}[node[1]]


def answer_of(lines, rust, at, part=""):
    """What a clause asks for at this input, as a value of the result's type, or None."""
    if fields := Ty(rust).fields:
        found = {field: answer_of(lines, t, at, f"{part}.{field}") for field, t in fields}
        return None if None in found.values() else found
    holds = {"<": lambda a, b: a < b, "≤": lambda a, b: a <= b, "≡": lambda a, b: a == b, "≢": lambda a, b: a != b}
    for when, where, value, _ in lines:
        sides = [(sign, worked_out(a, at), worked_out(b, at)) for sign, a, b in when]
        if where == part and all(a is not None and b is not None and holds[sign](a, b) for sign, a, b in sides):
            n = worked_out(value, at)
            if rust in SIGNED and n is not None:
                n = ["pos", n] if n >= 0 else ["negsuc", -n - 1]
            return n if n is not None and (rust not in WIDTHS or n >= 0) and couplet.fits(rust, n) else None
    return None


# ---------------------------------------------------------------- ideas

def clause_error(text):
    """Why this clause can't go into a lemma or a copy, or None. The same test as for a clause that a person gives to `strengthen`,
    and a body can divide, too."""
    if not re.fullmatch(f"[{couplet.EXPR_CHARS}{couplet.PROP_CHARS}/%]+", text) or "\n" in text or "--" in text:
        return "it has a character that a clause can't have"
    if bad := couplet.BANNED.search(text):
        return f"it has {bad[0]} in it"
    return None if couplet.balanced_parens(text) else "its brackets don't match"


def from_contract(f, ens):
    """If the contract compares the result with something, maybe it's equal to that."""
    types = dict(f.params)
    terms = {}
    for part, term in couplet.suggested(ens):
        term = couplet.readable(term)
        if not couplet.is_plain([f"in_{p}" for p in types], term):
            continue
        try:
            node = Body(re.sub(r"(?<![\w.-])in_", "", term), f).whole()
            part = "." + part.strip(".") if part.strip(".") else ""
            rust = type_of(f"result{part}", {"result": f.ret})
            lines = rust and lines_for(node, rust, types, part)
        except (NoIdea, RecursionError):
            continue
        if lines and lines[0][2][0] != "bool" and lines not in terms.setdefault(part, []):
            terms[part].append(lines)
    most = max(map(len, terms.values()), default=0)
    return [[line for rows in terms.values() for line in rows[min(i, len(rows) - 1)]] for i in range(most)]


def from_body(f, source):
    """What the body gives, way by way, if it's one plain expression."""
    try:
        text = couplet.strip_comments(source)[f.body_open + 1:f.end - 1]
        return [lines_for(Body(text, f).whole(), f.ret, dict(f.params))]
    except (NoIdea, RecursionError):
        return []


def ideas_for(f, ens, source):
    """[{ensures, from, lines}], at most 8. The body gives one, and it always gets its turn."""
    body = from_body(f, source)
    found = []
    for where, rows in [("contract", from_contract(f, ens)[:IDEAS - len(body)]), ("body", body)]:
        for lines in rows:
            try:
                clause = clause_of(lines, dict(f.params))
                answers_of(f, lines)   # no idea if it has none, or too many
            except (NoIdea, RecursionError):
                continue
            if clause_error(clause) is None and clause not in [idea["ensures"] for idea in found]:
                found.append({"ensures": clause, "from": where, "lines": lines})
    return found


# ---------------------------------------------------------------- proving one

class Suggest:
    """One run for one function. `prepare` comes before any build, `run` once AnTT has confirmed that the contract is loose."""

    def __init__(self, examples):
        self.texts, self.examples = examples or [], []
        self.deadline = time.time() + 2 * couplet.CRATE_LIMIT   # for the check, and then for the builds with a clause added

    def prepare(self, f):
        if f.skip or (why := couplet.cant_suggest(f)):
            raise CoupletError(f"couplet: suggest doesn't cover {f.name} yet: {f.skip or why}.")
        names = [p for p, _ in f.params] + ["result"]
        for text in self.texts:
            starts = [m for m in re.finditer(r"(?<!\S)([A-Za-z_]\w*)=", text) if m[1] in names]
            pairs = [text[m.start():after].strip() for m, after in zip(starts, [m.start() for m in starts[1:]] + [len(text)])]
            given = {"at": [pair for pair in pairs if not pair.startswith("result=")], "result": [pair for pair in pairs if pair.startswith("result=")]}
            if sorted(m[1] for m in starts) != sorted(names) or text[:starts[0].start()].strip():
                raise CoupletError(f"couplet: give --example like \"{' '.join(f'{name}=...' for name in names)}\"")
            found = couplet.wanted_values(f, given)
            self.examples.append({"inputs": found.get("at", {}), "result": found["result"]})

    def run(self, crate_dir, target, f, entry, req, ens, new_file, run_all, log):
        """What goes into the report: the clause, or why there is none, and what was tried."""
        def nothing(why, tried=()):
            return {"ensures": None, "why": why, "written": written, "tried": [{name: idea[name] for name in ("ensures", "from", "found")} for idea in tried]}

        written = couplet.as_written(crate_dir, f)
        if entry["verdict"] == "tight":
            return nothing("The contract leaves one answer already, so there is nothing to add.")
        if entry["verdict"] != "loose":
            return nothing(f"Couplet found no confirmed loose case here, so there is nothing to start from. {couplet.detail_of(entry)}")
        ideas = ideas_for(f, ens, (crate_dir / "src" / f.file).read_text())
        if not ideas:
            return nothing("No idea: the contract doesn't compare the result with anything that helps, and the body isn't one plain expression.")
        at = entry["counterexample"]["inputs"]
        trial = new_file()
        for k, example in enumerate(self.examples):
            trial.add(("example", f.name, k), couplet.answer_lemma(f, example["inputs"], example["result"], req, ens, f"-example{k}"))
        for i, idea in enumerate(ideas):
            idea["found"] = ""
            self.add_idea(trial, f, i, idea, at, entry["counterexample"], req, ens)
        failed, broken = run_all(trial, "suggest")
        if broken:
            return nothing(couplet.out_of_time() if broken == "timeout" else "Couplet couldn't check its ideas, see couplet-suggest.log.")
        for k, example in enumerate(self.examples):
            if ("example", f.name, k) in failed:
                return nothing(f"AnTT didn't confirm that the contract as it is allows the example {self.shown(example)}.")
        for i, idea in enumerate(ideas):
            passes = lambda *key: key in trial.texts and key not in failed
            idea["lives"] = [v for k, v in enumerate(idea["answers"]) if passes("live", f.name, i, k)]
            if not passes("idea", f.name, i):
                idea["found"] = "AnTT can't read it here"
            elif wrong := [example for k, example in enumerate(self.examples) if not passes("fits", f.name, i, k)]:
                idea["found"] = f"the example {self.shown(wrong[0])} doesn't fit it, as far as AnTT can tell"
            elif not passes("one", f.name, i) and not passes("one-omega", f.name, i):
                idea["found"] = "AnTT didn't prove that it leaves one answer"
            elif not idea["lives"]:
                idea["found"] = "AnTT found no answer that still passes at the loose case"
        for i, idea in enumerate(ideas):
            if idea["found"]:
                continue
            idea["found"] = self.prove_body(crate_dir, target, f, idea, at, new_file, log)
            if idea["found"] != REFUSED and any(("some", f.name, i, k) in failed for k in range(idea["some"])):
                idea["found"] = "AnTT didn't prove that it leaves an answer at every allowed input"
            if idea["found"] == "proved":
                return {"ensures": idea["ensures"], "from": idea["from"], "written": written, "proved": {
                    "one_answer": "AnTT", "still_passes": {"inputs": at, "result": idea["lives"][0]}, "body": "Rattle", "examples": len(self.examples)},
                    "tried": nothing("", [idea for idea in ideas if idea["found"]])["tried"]}
        refused = [idea["ensures"] for idea in ideas if idea["found"] == REFUSED]
        why = "None of the ideas could be proved." if not refused else (
            f"With {' or '.join(refused)}, at most one answer is left, but the function's code isn't proved to give it. So the code or the idea may be wrong.")
        return nothing(why, ideas)

    @staticmethod
    def shown(example):
        return f"{couplet.shown_inputs(example['inputs'])} result={couplet.show_value(example['result'])}"

    def add_idea(self, trial, f, i, idea, at, pair, req, ens):
        """What AnTT has to prove about one idea, beside the contract as it is."""
        name, rt, args = f"couplet-idea{i}", Ty(f.ret), " ".join(p for p, _ in f.params)
        binds = "".join(f"({p} : {Ty(t).antt}) " for p, t in f.params)
        trial.add(("idea", f.name, i), f"abbrev {name} : {binds}(result : {rt.antt}) → Type 0\n{' '.join([name, args]).strip()} result = {idea['ensures']}")
        for kind, tactic in [("one", "grind"), ("one-omega", "omega")]:
            if kind == "one" or rt.flat():
                head, names, parts = couplet.unique_head(f, f"{kind}{i}", req, extra=True)
                trial.add((kind, f.name, i), head.replace("couplet-extra ", name + " ") + couplet.each_part(parts, f"{tactic} ({', '.join(names)})"))

        def passing(at, value, tag):
            says = (f"{' '.join([name, *couplet.literal_args(f, at)])} ({rt.literal(value)})", couplet.grind_with(at))
            return couplet.passing_lemma(f, tag, at, [value], [says], req, ens, "")

        some = exists_lemmas(f, idea["lines"], req, ens, str(i), name)
        idea["some"] = len(some)
        for k, lemma in enumerate(some):
            trial.add(("some", f.name, i, k), lemma)

        own = answer_of(idea["lines"], f.ret, at)
        some = [v for v in (own, pair["r"], pair["s"]) if v is not None]
        idea["answers"] = [v for k, v in enumerate(some) if v not in some[:k]]
        for k, value in enumerate(idea["answers"]):
            trial.add(("live", f.name, i, k), passing(at, value, f"live{i}-{k}"))
        for k, example in enumerate(self.examples):
            trial.add(("fits", f.name, i, k), passing(example["inputs"], example["result"], f"fits{i}-{k}"))

    def prove_body(self, crate_dir, target, f, idea, at, new_file, log):
        """Add the clause to a copy, as a person would, and build it. Rattle has to prove the function's own body with it. In the same build,
        AnTT proves the rest again, about the contract as it stands in that copy. So what's proved is the text that gets shown."""
        copy = couplet.make_copy(crate_dir, "__suggest")
        try:
            file = copy / "src" / f.file
            source = file.read_text()
            file.write_text(f"{source[:f.body_open].rstrip()}\n{indent_of(source, f)}ensures {{ {idea['ensures']} }}\n{source[f.body_open:]}")
            lemmas = new_file()
            head, names, parts = couplet.unique_head(f, "suggested", "?")
            lemmas.add(("one", f.name), head + couplet.each_part(parts, f"first_of (grind ({', '.join(names)}), omega ({', '.join(names)}))"
                                                                 if Ty(f.ret).flat() else f"grind ({', '.join(names)})"))
            for k, lemma in enumerate(exists_lemmas(f, idea["lines"], "?", "?", "-suggested")):
                lemmas.add(("some", f.name, k), lemma)
            for k, (inputs, value) in enumerate([(at, idea["lives"][0])] + [(e["inputs"], e["result"]) for e in self.examples]):
                lemmas.add(("live", f.name, k), couplet.answer_lemma(f, inputs, value, "?", "?", f"-suggested{k}"))
            (copy / "proofs" / "Couplet.antt").write_text(lemmas.text)
            left = self.deadline - time.time()
            if left <= 0:
                return couplet.out_of_time()
            ok, output, seconds = couplet.build(copy, target, left)
            log(f"  {f.name} with the clause from the {idea['from']}: {'proved' if ok else 'refused'} in {seconds:.0f} s")
            (couplet.WORK / couplet.work_name(crate_dir) / "couplet-suggested.log").write_text(output)
        finally:
            shutil.rmtree(copy, ignore_errors=True)
        if ok:
            return "proved"
        if output.startswith("TIMEOUT"):
            return couplet.out_of_time()
        if re.search(rf"^error: `{re.escape(f.name.rpartition('::')[2])}` has goals that its tactic doesn't prove", output, re.M):
            return REFUSED
        return "the crate doesn't build with it, see couplet-suggested.log"


REFUSED = "at most one answer is left, but Rattle didn't prove that the code gives it"


def indent_of(source, f):
    """Four spaces more than the line that the function starts on."""
    line = source[source.rfind("\n", 0, f.start) + 1:f.start]
    return re.match(r"[ \t]*", line)[0] + "    "


# ---------------------------------------------------------------- the command

def run_suggest(args):
    crate_dir = couplet.find_crate(args.crate)
    couplet.require_builder(crate_dir)
    job = Suggest(args.example)
    report = couplet.check_crate(crate_dir, private=args.private, only=args.fn, suggest=job)
    if "error" in report:
        raise CoupletError(f"couplet: {report['error']}")
    report["checker"] = couplet.checker_of(crate_dir)
    entry, = report["functions"]
    entry["name"], entry["detail"] = couplet.VERDICTS[entry["verdict"]][0], couplet.detail_of(entry)
    found = report.setdefault("suggestion", {"ensures": None, "why": f"Couplet couldn't check the contract as it is. {entry['detail']}", "tried": []})
    if found["ensures"]:
        found["note"] = SAYS
    code = 0 if found["ensures"] else 2
    if args.json:
        couplet.print_json([report], code)
    else:
        show(report)
    return code


def show(report):
    entry, = report["functions"]
    found = report["suggestion"]
    name = f"{report['crate'].rsplit('/', 1)[-1]}::{entry['function']}"
    say = lambda text: print(couplet.visible(text))
    if not found["ensures"]:
        say(f"No suggestion for {name}. {found['why']}")
        for idea in found["tried"]:
            say(f"  tried {idea['ensures']}: {idea['found']}")
        return
    proved = found["proved"]
    still = proved["still_passes"]
    say(f"A tighter contract for {name}")
    print("\nThe contract now")
    for line in found["written"]:
        say(f"    {line}")
    print("\nAdd this line to it")
    say(f"    ensures {{ {found['ensures']} }}")
    print("\nProved with that line")
    print("  At every allowed input, exactly one answer passes.")
    say(f"  At {couplet.shown_inputs(still['inputs'])}, where two answers passed before, {couplet.show_value(still['result'])} still does.")
    print("  The function's own code keeps the contract.")
    if n := proved["examples"]:
        print(f"  {'Your example fits' if n == 1 else f'Your {n} examples fit'}.")
    print(f"\n{SAYS}")
    couplet.name_checker([report])
