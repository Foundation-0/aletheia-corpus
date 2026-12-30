"""
Invariant I3 of `aletheia claims-lock`: the premises of a locked claim must be shown jointly satisfiable.

Pure Python 3 standard library. Zero floats. Zero bare `assert`s.

`theorem t (n : Nat) (h1 : n > 10) (h2 : n < 5) : n = n + 1` has a proof without `sorry` and without extra
axioms, and says nothing, because no `n` meets both premises. Under I3 every public claim `t` with a premise
or a quantified variable needs a companion theorem

    theorem t_satisfiable_witness : ∃ (n : Nat) (h1 : n > 10) (h2 : n < 5), True := ...

whose binders are those of `t`, in order and with the same types. Premises at the end may instead be given
as a conjunction, `∃ n : Nat, n > 10 ∧ n < 5`. The companion may have no binder of its own in front of the
`∃`: such a witness could itself be vacuous.

A conclusion can hold premises of its own: `1 = 1 ∧ ∀ n, n > 10 → n < 5 → n = n + 1`. Each such list needs a
witness as well, `t_satisfiable_witness_1`, `_2`, ... in the order in which Lean's reading of the claim meets
them. It starts with everything bound on the way there. For `∃ m, B m` that is `m` and `B m`, because a premise
that can be met for some `m` says nothing about the `m` that the claim is true for. A list without a witness is
refused as I3_INNER_PREMISES, together with the statement to prove.

Two ways to read the claims, private ones included:

  - `source` reads the text and needs no Lean. The companion must be the next declaration after the claim, in
    the same scope, so that equal text means equal terms. Whatever this reading cannot decide (section
    variables, untyped binders, notation declared in the tree, a proposition defined in the tree as conclusion,
    a name that Lean may bind by itself, a file that imports a module outside the audited tree, ...) is reported
    as I3_UNDECIDED and refused. Any `∀` or `→` inside a conclusion, or a name defined in the tree that may
    stand for one, is refused as I3_INNER_PREMISES: numbered witnesses are only read by `lean`. This mode relies
    on the tree being built elsewhere, since text that matches is no proof.
  - `lean` compares the elaborated types in the built Lake project, up to reducible definitional equality, and
    asks Lean for the axioms of the companion. The project is loaded as data by a separate program, so none of
    its macros can change the question. This is the mode for a claim that matters.

What `lean` sees through. Every definition, structure field and instance that a conclusion uses is opened, in
whatever module it is, unless the module belongs to a library: the toolchain (`Init`, `Std`, `Lean`), told by
the directory it is loaded from, or one of LIBRARIES, told by the git URL in `lake-manifest.json` and the
directory of that package. A name alone counts for nothing, so a project module called `Mathlib.X` is opened.
Library predicates are taken at their word: `Function.Injective f` or `Continuous f` is a statement in its own
right, though a `∀` is behind it. The claims that use one are listed as `conclusions_with_library_premises`.

A term whose meaning `lean` cannot tell (an argument of a library function, a branch of `if` or of a `match` on
literals that is not selected) is read as if all of it were asserted. That can ask for a witness that a closer
reading would not need, never for less.

What cannot be opened (`opaque`, `Classical.choose h`) is read through its type and the statement of `h`.

What no mode shows: that the premises are the intended ones, that a library predicate is meant the way it is
defined, that a disjunction such as `¬ A ∨ B` is an implication in disguise, or that two functions are equal
only because nothing can be put into them. A theorem that refutes its
premises, `... (h1 : A) (h2 : B) : False`, cannot have a witness. Stated as `(h1 : A) : ¬ B` it can. The
`source` mode covers theorems and lemmas, the `lean` mode also a named `def` or `instance` that proves a
proposition. Theorems produced by a macro or custom command are pinned as text by the lock and not read here.
"""
from __future__ import annotations

import json
from pathlib import Path
import re
import shutil
import tempfile
from typing import Any, NamedTuple, Sequence

from . import claims_lock as cl
from .strict_io import AletheiaError, load_strict_json_file, require_ok, write_lf_text

INVARIANT = "I3"
MODES: tuple[str, ...] = ("source", "lean")  # weakest first
SUFFIX = "_satisfiable_witness"

MISSING = "I3_WITNESS_MISSING"
INNER = "I3_INNER_PREMISES"
MISMATCH = "I3_WITNESS_MISMATCH"
UNDECIDED = "I3_UNDECIDED"
UNTRUSTED = "I3_WITNESS_UNTRUSTED"
MODE_MISSING = "I3_LOCK_MODE_MISSING"
DOWNGRADE = "I3_POLICY_DOWNGRADE"

_ASCII = {("-", ">"): "→", ("<", "-", ">"): "↔", ("/", "\\"): "∧", ("\\", "/"): "∨"}
# Packages whose definitions are taken at their word: first component of the module names, and git URL.
LIBRARIES = {
    "Mathlib": "https://github.com/leanprover-community/mathlib4",
    "Batteries": "https://github.com/leanprover-community/batteries",
    "Aesop": "https://github.com/leanprover-community/aesop",
    "Qq": "https://github.com/leanprover-community/quote4",
    "ProofWidgets": "https://github.com/leanprover-community/proofwidgets4",
    "Plausible": "https://github.com/leanprover-community/plausible",
    "ImportGraph": "https://github.com/leanprover-community/import-graph",
    "LeanSearchClient": "https://github.com/leanprover-community/leansearchclient",
    "Cli": "https://github.com/leanprover/lean4-cli",
}
_TOOLCHAIN = frozenset({"Init", "Std", "Lean", "Lake"})

_WORDS = {"forall": "∀", "exists": "∃"}
_BINDS_TO_THE_END = frozenset({"∀", "∃", "fun", "λ"})
# Constructs that may reach further to the right than `→`, so that an arrow behind them is not known to be ours.
_UNCLEAR = frozenset({
    "let", "have", "letI", "haveI", "show", "suffices", "if", "match", "by", "do", "nomatch", "calc", "from",
    "$", "|", "|>", ",", ";", ":", ":=", "=>",
})
# In the type of a definition: signs of a proposition about its value.
_TELLING = frozenset({"/", "//", "=", "≠", "∃", "↔", "∧", "∨", "¬", "fun", "λ"})
_NOTATION = frozenset({
    "notation", "infix", "infixl", "infixr", "prefix", "postfix", "macro", "macro_rules", "syntax", "elab",
    "elab_rules", "declare_syntax_cat",
})
# Names that are there without any import, and words of the term syntax. With `autoImplicit` on, which is Lean's
# default, any other name without a dot that is not bound or defined may be a variable that Lean adds.
_KNOWN = frozenset("""_
    Nat Int Fin BitVec Bool String Char Float Unit PUnit Empty PEmpty True False Prop Type Sort List Array Option
    Prod PProd Sum PSum Sigma PSigma Subtype Except And Or Not Iff Exists Eq HEq Ne Nonempty Inhabited
    Subsingleton Decidable DecidableEq DecidablePred DecidableRel BEq LawfulBEq Hashable Ord LE LT Add Sub Mul Div
    Mod Neg Min Max Dvd HAdd HSub HMul HDiv HMod HPow Append Membership ToString Repr Monad Functor Setoid Quot
    Quotient Equivalence WellFounded Acc UInt8 UInt16 UInt32 UInt64 USize Int8 Int16 Int32 Int64 Rat ByteArray
    PLift ULift Id Trans Coe OfNat NatCast IntCast GetElem Vector Substring Ordering
    true false some none id max min not and or xor decide rfl trivial
    fun let have in if then else match with do by show from forall exists
""".split())


class Undecided(Exception):
    """The text does not settle what the premises are."""


class Binder(NamedTuple):
    name: str  # "" if it has none
    type: str
    words: frozenset[str]  # first components of the identifiers in the type
    loose: frozenset[str] = frozenset()  # identifiers not bound by a `∀`, `∃` or `fun` of the type itself


class Telescope(NamedTuple):
    binders: list[Binder]
    conclusion: list[cl.Token]


# ---------------------------------------------------------------------------
# Reading premises from the source text
# ---------------------------------------------------------------------------

def _plain(tokens: Sequence[cl.Token]) -> list[cl.Token]:
    """The tokens with the ASCII spellings of logical symbols replaced by the symbols."""
    out: list[cl.Token] = []
    i = 0
    while i < len(tokens):
        for size in (3, 2):
            part = tokens[i:i + size]
            symbol = _ASCII.get(tuple(t.text for t in part))
            if symbol and not any(t.spaced for t in part[1:]):
                out.append(tokens[i]._replace(text=symbol, end=part[-1].end))
                i += size
                break
        else:
            out.append(tokens[i]._replace(text=_WORDS.get(tokens[i].text, tokens[i].text)))
            i += 1
    return out


def _at(tokens: Sequence[cl.Token], *texts: str) -> int | None:
    """Index of the first token outside inner brackets that is one of `texts`."""
    return next((k for k, t in enumerate(tokens) if t.text in texts and t.depth == tokens[0].depth), None)


def _is_group(tokens: Sequence[cl.Token]) -> bool:
    """Whether the tokens are one bracket with its content."""
    if len(tokens) < 2 or tokens[0].text not in cl._OPENERS:
        return False
    return next(k for k in range(1, len(tokens)) if tokens[k].depth == tokens[0].depth) == len(tokens) - 1


def _strip(tokens: Sequence[cl.Token]) -> list[cl.Token]:
    """Without parentheses around the whole; `(x : T)` and `(a, b)` keep theirs, which mean something."""
    out = list(tokens)
    while _is_group(out) and out[0].text == "(" and len(out) > 2 and _at(_clear_part(out[1:-1]) or out[1:2], ":", ",") is None:
        out = out[1:-1]
    if not out:
        raise Undecided("an empty term")
    return out


def _binder(name: str, tokens: Sequence[cl.Token]) -> Binder:
    inner = _strip(tokens)
    words: set[str] = set()
    loose: set[str] = set()
    scopes: list[tuple[int, str]] = []  # names bound inside the type, each with the bracket depth it lives at
    binding: list[int] = []  # depths of the `∀`, `∃` and `fun` whose variables are being read
    typed = False  # whether the names of the innermost of them are over and its type is being read
    level: int | None = None  # depth of the `Type` or `Sort` whose universe is being read
    for k, t in enumerate(inner):
        before = inner[k - 1] if k else None
        if before and before.text in ("Type", "Sort"):
            level = before.depth
        elif level is not None and t.depth <= level:
            level = None
        scopes = [s for s in scopes if s[0] <= t.depth]
        if t.text in _BINDS_TO_THE_END:
            binding.append(t.depth)
            typed = False
        elif binding and t.depth <= binding[-1] and t.text in (",", "=>"):
            binding.pop()
            typed = bool(binding)
        elif binding and t.depth == binding[-1] and t.text in cl._OPENERS:
            end = next(e for e in range(k + 1, len(inner)) if inner[e].depth == t.depth)
            typed = t.text == "[" and _at(inner[k + 1:end] or [t], ":") is None  # `[C a]` names nothing
        elif t.kind == "str":
            words.update(re.findall(r"\w+", t.text))
        elif t.kind == "id":
            word = cl._components(t.text)[0]
            words.add(word)
            field = before is not None and before.text == "." and not t.spaced  # `[1].map`, `.inl`
            if binding and not typed:
                scopes.append((binding[-1], word))
            elif not field and level is None and all(word != bound for _, bound in scopes):
                loose.add(t.text)
        elif binding and t.kind == "sym" and t.text not in cl._CLOSERS and t.text != ",":
            typed = True
    return Binder("" if name == "_" else name, cl.normalize(inner), frozenset(words), frozenset(loose))


def _named(names: Sequence[cl.Token], kind: Sequence[cl.Token]) -> list[Binder]:
    if not names or any(t.kind != "id" for t in names):
        raise Undecided(f"cannot read the binder `{cl.normalize([*names, *kind])}`")
    return [_binder(t.text, kind) for t in names]


def _group(tokens: Sequence[cl.Token]) -> list[Binder]:
    """The binders of `(a b : T)`, `{a : T}`, `⦃a : T⦄`, `[C a]` or `[inst : C a]`, without default values."""
    inner = list(tokens[1:-1])
    inner = inner[:_at(inner, ":=")]
    colon = _at(inner, ":")
    if colon is not None:
        return _named(inner[:colon], inner[colon + 1:])
    if tokens[0].text != "[" or not inner:
        raise Undecided(f"`{cl.normalize(tokens)}` gives no type")
    return [_binder("", inner)]


def _groups(tokens: Sequence[cl.Token]) -> list[Binder]:
    """The binders behind a name, a `∀` or an `∃`: a row of brackets, or `a b : T`."""
    out: list[Binder] = []
    if tokens and tokens[0].kind == "id":
        colon = _at(tokens, ":")
        if colon is None:
            raise Undecided(f"`{cl.normalize(tokens)}` gives no type")
        return _named(tokens[:colon], tokens[colon + 1:])
    i = 0
    while i < len(tokens):
        end = next((k for k in range(i + 1, len(tokens)) if tokens[k].depth == tokens[i].depth), None)
        if tokens[i].text not in ("(", "{", "[", "⦃") or end is None:
            raise Undecided(f"cannot read the binder `{cl.normalize(tokens[i:])}`")
        out += _group(tokens[i:end + 1])
        i = end + 1
    return out


def _clear_part(tokens: Sequence[cl.Token]) -> list[cl.Token]:
    """The tokens before the first binder that reaches to the end of the term."""
    return list(tokens[:_at(tokens, *_BINDS_TO_THE_END)])


def _telescope(tokens: Sequence[cl.Token]) -> Telescope:
    """The premises `∀ ..., ` and `A → ` in front of a statement, and what is left as its conclusion."""
    binders: list[Binder] = []
    rest = list(tokens)
    while True:
        rest = _strip(rest)
        if rest[0].text == "∀":
            comma = _at(rest, ",")
            if comma is None:
                raise Undecided("a `∀` without a body")
            binders += _groups(rest[1:comma])
            rest = rest[comma + 1:]
            continue
        clear = _clear_part(rest)
        if clear and _at(rest, "→", "∀") is not None and (
            _at(clear, *_UNCLEAR) is not None
            or any(a.text == "<" and b.text == "|" and not b.spaced for a, b in zip(clear, clear[1:]))
        ):
            raise Undecided(f"cannot tell the premises of `{cl.normalize(rest)[:120]}` from its conclusion")
        arrow = _at(clear, "→") if clear else None
        if arrow is None or _at(clear, "↔") is not None:
            return Telescope(binders, rest)
        premise = rest[:arrow]
        dependent = _is_group(premise) and (premise[0].text in ("{", "[", "⦃") or _at(premise[1:-1], ":") is not None)
        binders += _group(premise) if dependent else [_binder("", premise)]
        rest = rest[arrow + 1:]


def _header(d: cl.Declaration) -> tuple[list[cl.Token], list[cl.Token]]:
    """The binders between the name and the colon of a theorem, and the statement behind it."""
    toks = d.command.tokens
    if d.cut >= len(toks):
        raise Undecided("the statement cannot be told from the proof")
    signature = _plain(toks[d.command.head + 2:d.cut])
    if len(signature) > 1 and signature[0].text == "." and signature[1].text == "{":  # `name.{u, v}`
        signature = signature[next(k for k in range(2, len(signature)) if signature[k].text == "}") + 1:]
    colon = _at(signature, ":") if signature else None
    if colon is None or colon + 1 == len(signature):
        raise Undecided("no statement behind a colon")
    return signature[:colon], signature[colon + 1:]


def read_claim(d: cl.Declaration) -> Telescope:
    """The binders of a theorem, those in front of the colon and those in its statement, and its conclusion."""
    before, statement = _header(d)
    inner = _telescope(statement)
    return Telescope(_groups(before) + inner.binders, inner.conclusion)


def read_witness(d: cl.Declaration) -> tuple[list[Binder], list[Binder]]:
    """The variables bound by the `∃` of a companion and the conjuncts behind them. `True` counts as none."""
    before, rest = _header(d)
    if before:
        raise Undecided("the companion has binders of its own, so it could itself be vacuous")
    binders: list[Binder] = []
    rest = _strip(rest)
    while rest[0].text == "∃":
        comma = _at(rest, ",")
        if comma is None:
            raise Undecided("an `∃` without a body")
        binders += _groups(rest[1:comma])
        rest = _strip(rest[comma + 1:])
    clear = _clear_part(rest)
    cuts = [k for k, t in enumerate(clear) if t.text == "∧" and t.depth == rest[0].depth]
    if clear and _at(clear, "→", "↔", "∨", *_UNCLEAR) is not None:
        cuts = []
    parts = [rest[a:b] for a, b in zip([0, *(k + 1 for k in cuts)], [*cuts, len(rest)])]
    conjuncts = [_binder("", p) for p in parts]
    return binders, [] if [c.type for c in conjuncts] == ["True"] else conjuncts


def _show(b: Binder) -> str:
    return f"({b.name or '_'} : {b.type})"


def companion_name(name: str, suffix: str = SUFFIX) -> str:
    return f"{name[:-1]}{suffix}»" if name.endswith("»") else name + suffix


def expected_statement(claim: dict[str, Any], binders: Sequence[str], suffix: str = SUFFIX) -> str:
    private = "private " if claim["visibility"] == "private" else ""
    return f"{private}theorem {companion_name(cl._components(claim['name'])[-1], suffix)} : ∃ {' '.join(binders)}, True"


def compare_telescopes(claim: Sequence[Binder], bound: Sequence[Binder], conjuncts: Sequence[Binder]) -> str:
    """Why the companion is not about exactly the premises of the claim, or ""."""
    given = [*bound, *conjuncts]
    for k, (want, got) in enumerate(zip(claim, given)):
        if want.type != got.type:
            return f"premise {k + 1} of the claim is `{_show(want)}`, the companion has `{_show(got)}`"
        if want.name != got.name and (
            any(want.name in b.words for b in claim[k + 1:]) or any(got.name in b.words for b in given[k + 1:])
        ):
            return f"premise {k + 1} is named `{want.name or '_'}` in the claim and `{got.name or '_'}` in the companion, and a later type uses the name"
    if len(claim) > len(given):
        return f"the companion drops {', '.join(f'`{_show(b)}`' for b in claim[len(given):])}"
    if len(given) > len(claim):
        return f"the companion adds {', '.join(f'`{_show(b)}`' for b in given[len(claim):])}"
    return ""


def _prefix(d: cl.Declaration) -> str:
    """The `open ... in` in front of a declaration, without attributes and modifiers."""
    out, toks, k = [], d.command.tokens, 0
    while k < d.command.head:
        if toks[k].text == "@" and toks[k + 1].text == "[":
            k += 2
            while toks[k].depth > toks[0].depth:
                k += 1
        elif toks[k].text not in cl._MODIFIERS:
            out.append(toks[k])
        k += 1
    return cl.normalize(out)


def _binds_by_itself(context: Sequence[str]) -> bool:
    """Whether Lean may turn an unknown name into a variable, as far as the file tells."""
    said: list[str] = [m.group(1) for line in context for m in re.finditer(r"\bset_option autoImplicit (true|false)\b", line)]
    return said[-1:] != ["false"]


def _defined_for(d: cl.Declaration, word: str, names: set[str]) -> bool:
    """Whether the identifier means something in the namespaces of `d`, going by what the tree defines."""
    space, parts = cl._components(d.entry["name"])[:-1], cl._components(word)
    reach = {".".join([*space[:k], parts[0]]) for k in range(len(space) + 1)}
    return not reach.isdisjoint(names) or (len(parts) > 1 and any(n.startswith(f"{r}.") for r in reach for n in names))


def _undecided_terms(d: cl.Declaration, claim: Telescope, context: Sequence[str], defined: dict[str, bool], names: set[str]) -> str:
    """What stops equal text from meaning equal premises, or ""."""
    context = [*context, _prefix(d)]
    if any(re.search(r"\bvariable\b", line) for line in context):
        return "a `variable` is in scope and may add premises"
    head = next((t for t in claim.conclusion if t.text != "@"), None)
    parts = cl._components(head.text) if head and head.kind == "id" else []
    if parts and (defined.get(parts[-1]) or (len(parts) > 1 and parts[0] in defined)):
        return f"the conclusion `{'.'.join(parts)}` is defined in the tree and may hide premises"
    own, bound = cl._components(d.entry["name"])[-1], set()
    automatic = _binds_by_itself(context)
    for b in (*claim.binders, _binder("", claim.conclusion)):
        if own in b.words:
            return f"a premise uses the name `{own}`, which means the claim itself from there on"
        free = sorted(w for w in b.loose if automatic and cl._components(w)[0] not in bound | _KNOWN and not w.startswith("Function.") and not _defined_for(d, w, names))
        if free:
            return (f"`{free[0]}` is neither bound in the claim nor known to be defined, so Lean may bind it by itself "
                    "and add a premise (`set_option autoImplicit false` in the file rules that out)")
        bound.add(b.name)
    return ""


def _definitions(scan: cl.Scan) -> dict[str, bool]:
    """Last components of the names defined in the tree, and whether one of them is, or may be, a proposition."""
    out: dict[str, bool] = {}
    for d in scan.declarations:
        if d.entry["kind"] in ("def", "abbrev"):
            signature = d.command.tokens[d.command.head:d.cut]
            last = cl._components(d.entry["name"])[-1]
            proposition = signature[-1].text == "Prop" or _at(signature, ":") is None or d.cut == len(d.command.tokens)
            out[last] = out.get(last, False) or proposition
    return out


def _mentions(tokens: Sequence[cl.Token], names: set[str]) -> bool:
    """Whether the tokens hold a `∀`, a `→` or one of the names."""
    return any(t.text in ("→", "∀") or (t.kind == "id" and not names.isdisjoint(cl._components(t.text))) for t in tokens)


def _telling_type(signature: Sequence[cl.Token]) -> list[cl.Token]:
    """The type of a definition if it may say something of its value, as `{P : Prop // P = ∀ ...}` does. The
    arrows of a plain function type do not: there only the names are kept."""
    colon = _at(signature, ":")
    result = list(signature[colon + 1:]) if colon is not None else []
    argument = any(t.text in cl._OPENERS and k and (result[k - 1].kind == "id" or result[k - 1].text in cl._CLOSERS) for k, t in enumerate(result))
    if argument or not _TELLING.isdisjoint(t.text for t in result):
        return result
    return [t for t in result if t.text != "→"]


def _hiding(scan: cl.Scan, defined: dict[str, bool]) -> tuple[set[str], list[cl.Declaration]]:
    """The names defined in the tree that may stand for premises, and the instances that may bring some in unseen."""
    names = {name for name, proposition in defined.items() if proposition}
    named, instances = [], []
    for d in (*scan.declarations, *scan.private_theorems):
        kind, toks = d.entry["kind"], d.command.tokens
        body = _plain(toks[d.cut if kind in cl._SPLIT_KINDS and d.cut < len(toks) else d.command.head + 1:])
        if kind == "instance" or any(t.text == "instance" for t in toks[:d.command.head]):
            instances.append((d, body))
        if kind != "ambient" and "@" not in d.entry["name"]:
            if kind in ("def", "abbrev", "instance"):
                body = body + _telling_type(_plain(toks[d.command.head + 1:d.cut]))
            elif kind in (*cl._THEOREMS, "opaque", "axiom"):  # `Classical.choose h` is what the statement of `h` says
                body = _plain(toks[d.command.head + 1:])
            named.append((cl._components(d.entry["name"])[-1], body))
    while more := {name for name, body in named if name not in names and _mentions(body, names)}:
        names |= more
    return names, [d for d, body in instances if _mentions(body, names)]


def _imports_from_outside(scan: cl.Scan) -> dict[str, str]:
    """For each file of the tree that uses a module which is neither in the tree nor in a library: that module."""
    here = scan.root.resolve()
    lake = cl._lake_root(here)
    base = here.relative_to(lake).parts if lake else (here.name,)
    files = {".".join((*base, *Path(f).with_suffix("").parts)): f for f in scan.files}
    imports: dict[str, list[str]] = {f: [] for f in scan.files}
    for d in scan.declarations:
        if d.entry["kind"] == "ambient" and d.command.word == "import":
            imports[d.entry["file"]].append(d.command.tokens[-1].text)
    known = _TOOLCHAIN | ({name for name, _ in _library_packages(lake)} if lake else set(LIBRARIES))

    def library(module: str) -> bool:
        parts = cl._components(module)
        return parts[0] in known and not (lake and Path(lake, *parts).with_suffix(".lean").exists())

    out = {f: m for f, modules in imports.items() for m in modules if m not in files and not library(m)}
    while more := {f: out[files[m]] for f, modules in imports.items() for m in modules if f not in out and files.get(m) in out}:
        out.update(more)
    return out


def _place(d: cl.Declaration) -> tuple[str, str, str]:
    return d.entry["file"], d.entry["visibility"], d.entry["name"]


def check_source(scan: cl.Scan) -> tuple[list[dict[str, Any]], dict[str, Any]]:
    """I3 on the text: the findings, and what was looked at."""
    findings: list[dict[str, Any]] = []
    report = _new_report("source")
    defined = _definitions(scan)
    hiding, instances = _hiding(scan, defined)
    for d in scan.declarations:
        why = ""
        if d.entry["kind"] == "ambient" and d.command.word in _NOTATION:
            why = f"`{d.command.word}` can change what a statement means"
        elif d.entry["kind"] == "ambient" and d.command.word == "attribute" and any(t.text == "instance" for t in d.command.tokens):
            why = "`attribute [instance]` can change what a statement means"
        elif any(d is i for i in instances):
            why = "this instance may bring premises into a statement that does not show them"
        if why:
            findings.append(cl._finding(UNDECIDED, d.entry["file"], d.entry["line"], "", f"I3: {why}; use the `lean` mode"))
    everything = sorted([*scan.declarations, *scan.private_theorems], key=lambda d: (d.entry["file"], d.command.tokens[0].start))
    theorems = [(k, d) for k, d in enumerate(everything) if d.entry["kind"] in cl._THEOREMS]
    names = {d.entry["name"] for d in everything if d.entry["kind"] != "ambient"}
    places = {_place(d) for _, d in theorems}
    outside = _imports_from_outside(scan)
    used: set[tuple[str, str, str]] = set()  # companions of a claim that needs one; any other is a claim itself
    for k, d in theorems:
        e = d.entry
        if _place(d) in used:
            continue
        report["claims"] += 1

        def refuse(code: str, detail: str) -> None:
            findings.append(cl._finding(code, e["file"], e["line"], e["name"], f"I3: {detail}"))

        try:
            claim = read_claim(d)
            why = _undecided_terms(d, claim, scan.contexts[e["context_sha256"]], defined, names)
        except Undecided as exc:
            why = str(exc)
        if e["file"] in outside:
            why = f"the file uses `{outside[e['file']]}`, which is outside the audited tree and may define what the claim says"
        companion = (e["file"], e["visibility"], companion_name(e["name"]))
        if why:
            used.add(companion)
            refuse(UNDECIDED, f"{why}; use the `lean` mode")
            continue
        inner = _mentions(claim.conclusion, hiding)
        if inner:
            report["conclusions_with_inner_premises"].append(e["name"])
            refuse(INNER, f"the conclusion `{cl.normalize(claim.conclusion)[:160]}` holds, or may hold, premises of its own; use the `lean` mode, which reads a witness for each")
        if not claim.binders:
            report["without_premises"] += not inner
            continue
        want = expected_statement(e, [_show(b) for b in claim.binders])
        if companion not in places:
            refuse(MISSING, _missing_text(want))
            continue
        used.add(companion)
        other = everything[k + 1] if k + 1 < len(everything) else d
        if _place(other) != companion:
            refuse(MISMATCH, "the companion is not the next declaration after the claim, so its text may mean something else")
            continue
        if other.entry["context_sha256"] != e["context_sha256"] or _prefix(other) != _prefix(d):
            refuse(MISMATCH, "the companion is read in another scope than the claim")
            continue
        try:
            why = compare_telescopes(claim.binders, *read_witness(other))
        except Undecided as exc:
            why = str(exc)
        if why:
            refuse(MISMATCH, f"{why}; expected `{want}`")
        else:
            report["witnessed"] += not inner
    return findings, report


def _new_report(mode: str) -> dict[str, Any]:
    return {"invariant": INVARIANT, "mode": mode, "claims": 0, "without_premises": 0, "witnessed": 0, "conclusions_with_inner_premises": []}


def _missing_text(want: str) -> str:
    return f"nothing shows that the premises can hold together (contradictory_hyps would pass unseen); expected `{want}`"


# ---------------------------------------------------------------------------
# Asking Lean
# ---------------------------------------------------------------------------

# Run with `lean --run`. It imports only Lean and loads the project with `importModules`, so the syntax,
# macros and initializers of the project have no effect on it.
PROBE = r"""import Lean
open Lean Meta

/-- What is the same for all terms of one claim. -/
structure Job where
  claim : Name
  suffix : String
  /-- By module index: whether definitions of the module keep their meaning closed, see `libraryModules`. -/
  library : Array Bool
  /-- Inductive types whose fields are being read. -/
  inside : List Name := []
  /-- Terms already read, with the way they were read. -/
  seen : IO.Ref (Std.HashSet (Expr × Nat))
  /-- For definitions and inductive types: whether a `∀` or `→` can come from inside them. -/
  hidden : IO.Ref (NameMap Bool)
  /-- The telescopes found, closed, so that none is asked for twice. -/
  asked : IO.Ref (Array Expr)
  rows : IO.Ref (Array Json)
  /-- Predicates of the libraries that stand for a `∀` or `→` and are taken at their word. -/
  words : IO.Ref (Array String)

/-- Whether `c` comes from the toolchain or from a package that is known as a library. Decided by the file a
module is loaded from: a module of the project that is merely called `Mathlib.X` is none. -/
def Job.isLibrary (j : Job) (c : Name) : MetaM Bool := do
  match (← getEnv).getModuleIdxFor? c with
  | some i => return j.library.getD i.toNat false
  | none => return false

/-- Weak head normal form that sees through every definition outside the libraries, also irreducible ones. -/
def Job.opened (j : Job) (e : Expr) : MetaM Expr := do
  let e := e.consumeMData
  if e.isForall then return e
  let env ← getEnv
  let inLibrary (c : Name) : Bool := ((env.getModuleIdxFor? c).map fun i => j.library.getD i.toNat false).getD false
  -- What `match` and structural recursion are compiled to, so that `G 3` is read as the branch it selects.
  let eliminator (c : Name) : Bool := match c with
    | .str (.str _ "brecOn") "go" | ``OfNat.ofNat | ``instOfNatNat => true
    | .str _ s => s == "casesOn" || s == "recOn" || s == "brecOn"
    | _ => false
  withCanUnfoldPred (fun _ info => return !inLibrary info.name || eliminator info.name) <|
    withTransparency .default <| whnf e

/-- Opens all premises in front of `e`. -/
partial def premises {α : Type} (j : Job) (e : Expr) (xs : Array Expr) (k : Array Expr → Expr → MetaM α) : MetaM α := do
  match ← j.opened e with
  | .forallE n t b bi => withLocalDecl n bi t fun x => premises j (b.instantiate1 x) (xs.push x) k
  | _ => k xs e

/-- `w` states exactly that the premises `xs` can be met. Returns how many of them were matched. -/
partial def states (xs : List Expr) (w : Expr) (done : Nat) : MetaM (Nat × Bool) := do
  let w ← whnfR w
  match xs with
  | [] => return (done, w.isConstOf ``True)
  | x :: rest =>
    let t ← inferType x
    let prop ← isProp t
    if rest.isEmpty && prop then
      if ← withReducible (isDefEq w t) then return (done + 1, true)
    if w.isAppOfArity ``Exists 2 then
      if ← withReducible (isDefEq w.appFn!.appArg! t) then
        return ← states rest (w.appArg!.beta #[x]) (done + 1)
    if prop && w.isAppOfArity ``And 2 then
      if ← withReducible (isDefEq w.appFn!.appArg! t) then
        return ← states rest w.appArg! (done + 1)
    return (done, false)

/-- The binders `xs` as text, with a new name for one that a later binder shadows or that has none and is used. -/
def shown (xs : Array Expr) : MetaM (Array String) := do
  let types ← xs.mapM (inferType ·)
  let mut lctx ← getLCtx
  let mut names : Array Name := #[]
  for h : i in [0:xs.size] do
    let x := xs[i]
    let name ← x.fvarId!.getUserName
    let used := (types.extract (i + 1) types.size).any (·.containsFVar x.fvarId!)
    let mut new := name
    if name.hasMacroScopes then new := if used then .mkSimple s!"x_{i + 1}" else `_
    else if names.contains name then new := .mkSimple s!"{name.eraseMacroScopes}_{i + 1}"
    names := names.push new
    lctx := lctx.setUserName x.fvarId! new
  withLCtx lctx (← getLocalInstances) do
    (names.zip types).mapM fun (n, t) => return s!"({n} : {(← ppExpr t).pretty 1000000})"

/-- Records that the premises `xs` need a witness, and what is known of it. -/
def Job.ask (j : Job) (xs : Array Expr) (leading : Bool := false) : MetaM Unit := do
  let closed ← mkForallFVars xs (mkConst ``True)
  if (← j.asked.get).contains closed then return
  j.asked.modify (·.push closed)
  let number := ((← j.rows.get).filter fun r => (r.getObjValD "leading") == toJson false).size + 1
  let suffix := if leading then j.suffix else s!"{j.suffix}_{number}"
  let companion := match j.claim with
    | .str p s => Name.str p (s ++ suffix)
    | n => .str n suffix
  let common := [("leading", toJson leading), ("suffix", toJson suffix), ("premises", toJson (← shown xs))]
  let row ← match (← getEnv).find? companion with
    | none => pure (("status", Json.str "missing") :: common)
    | some w => do
      let (matched, ok) ← if w matches .thmInfo _ then withoutModifyingState (states xs.toList w.type 0) else pure (0, false)
      pure (("status", Json.str (if ok then "witnessed" else "mismatch")) :: ("matched", toJson matched)
        :: ("axioms", toJson ((← collectAxioms companion).map toString)) :: common)
  j.rows.modify (·.push (.mkObj row))

/-- Whether this way of reading `e` is new. -/
def Job.fresh (j : Job) (e : Expr) (way : Nat) : MetaM Bool := do
  if (← j.seen.get).contains (e, way) then return false
  j.seen.modify (·.insert (e, way))
  return true

/-- Whether a `∀` or `→` can come from inside the definition or the inductive type `c`. -/
partial def Job.hides (j : Job) (c : Name) : MetaM Bool := do
  if ← j.isLibrary c then return false
  if let some known := (← j.hidden.get).find? c then return known
  j.hidden.modify (·.insert c true)  -- for a type that mentions itself
  let hit (e : Expr) : MetaM Bool := do
    if (e.find? (·.isForall)).isSome then return true
    e.getUsedConstants.anyM (j.hides ·)
  let rec fields (e : Expr) : MetaM Bool := do
    match e with
    | .forallE _ t b _ => return (← hit t) || (← fields b)
    | e => e.getAppArgs.anyM hit  -- the indices: `mk : Is (∀ ...)` has no field
  let said ← match (← getEnv).find? c with
    | some (.defnInfo d) => hit d.value
    | some (.opaqueInfo d) => return (← hit d.type) || (← hit d.value)
    | some (.axiomInfo d) => hit d.type
    | some (.inductInfo d) => d.ctors.anyM fun k => do fields (← getConstInfo k).type
    | _ => pure false
  j.hidden.modify (·.insert c said)
  return said

/-- `k` with the assumption `t`. What holds for a bound variable goes into the witness too: that a premise
can be met for some `m` says nothing if the claim only holds for another `m`. -/
def assuming {α : Type} (t : Expr) (k : Expr → MetaM α) : MetaM α := do
  withLocalDecl (← mkFreshUserName `h) .default t k

mutual

/-- Finds the premises inside the proposition `e`, which is asserted (`pos`) or denied. `ctx` holds everything
bound or assumed on the way there. -/
partial def judged (j : Job) (ctx : Array Expr) (e : Expr) (pos : Bool) : MetaM Unit := do
  unless ← j.fresh e.consumeMData (if pos then 1 else 2) do return
  let w ← j.opened e
  match w with
  | .forallE n t b bi =>
    if pos then
      premises j w #[] fun ys rest => do
        j.ask (ctx ++ ys)
        judged j (ctx ++ ys) rest true
    else
      let prop ← isProp t
      if prop then judged j ctx t true else scan j ctx t
      withLocalDecl n bi t fun x => do
        let b := b.instantiate1 x
        if prop then judged j (ctx.push x) b false
        else assuming (mkNot b) fun h => judged j (ctx ++ #[x, h]) b false
  | _ =>
    if w.isAppOfArity ``Not 1 then judged j ctx w.appArg! (!pos)
    else if w.isAppOfArity ``And 2 || w.isAppOfArity ``Or 2 then
      judged j ctx w.appFn!.appArg! pos
      judged j ctx w.appArg! pos
    else if w.isAppOfArity ``Exists 2 then
      let t := w.appFn!.appArg!
      let prop ← isProp t
      if prop then judged j ctx t pos else scan j ctx t
      let (n, bi) := match w.appArg! with
        | .lam n _ _ bi => (n, bi)
        | _ => (`x, .default)
      withLocalDecl n bi t fun x => do
        let b := w.appArg!.beta #[x]
        if pos then assuming b fun h => judged j (ctx ++ #[x, h]) b pos
        else judged j (ctx.push x) b pos
    else
      if let .const c _ := w.getAppFn then
        if (← j.isLibrary c) && c != ``Ne && ((← getEnv).find? c matches some (.defnInfo _)) then
          let far ← try whnfD w catch _ => pure w
          if far.isForall && !(← j.words.get).contains c.toString then j.words.modify (·.push c.toString)
      parts j ctx w #[pos]

/-- Finds the propositions inside any term. Whether they are asserted is not known here, so both is assumed. -/
partial def scan (j : Job) (ctx : Array Expr) (e : Expr) : MetaM Unit := do
  let e := e.consumeMData
  if e.isFVar || e.isSort || e.isLit || e.isMVar then return
  unless ← j.fresh e 0 do return
  if ← isProof e then return
  if ← isProp e then
    judged j ctx e true
    judged j ctx e false
  else parts j ctx e #[true, false]

/-- `scan` for the parts of `e`. `ways` says whether `e` itself, if it is a proposition, is asserted or denied. -/
partial def parts (j : Job) (ctx : Array Expr) (e : Expr) (ways : Array Bool) : MetaM Unit := do
  match e.consumeMData with
  | .lam n t b bi => withLocalDecl n bi t fun x => do
    let b := b.instantiate1 x
    if ← isProp b then assuming b fun h => scan j (ctx ++ #[x, h]) b else scan j (ctx.push x) b
  | e@(.forallE n t b bi) =>
    -- The type of a function. One that takes a proof has premises too: `(n : Nat) → n < 0 → Empty`.
    forallTelescope e fun ys _ => do
      if ← ys.anyM fun y => do isProp (← inferType y) then j.ask (ctx ++ ys)
    scan j ctx t
    withLocalDecl n bi t fun x => scan j (ctx.push x) (b.instantiate1 x)
  | .letE _ _ v b _ => scan j ctx (b.instantiate1 v)
  | .proj _ _ s => scan j ctx s
  | e =>
    let f := e.getAppFn
    let args := e.getAppArgs
    if f.isLambda then return ← scan j ctx e.headBeta
    let mut all := true  -- also the implicit arguments, which a library mostly takes to give a type
    let mut unpacks := false  -- a library function that may make data of a proof, as `Classical.choose` does
    if let .const c us := f then
      all := !(← j.isLibrary c)
      unpacks := !all && !((← getEnv).find? c matches some (.ctorInfo _))
      if ← j.hides c then
        match (← getEnv).find? c with
        | some (.defnInfo d) => return ← scan j ctx ((d.value.instantiateLevelParams d.levelParams us).beta args)
        | some (.inductInfo d) => unless j.inside.contains c do
          let j := { j with inside := c :: j.inside }
          for k in d.ctors do
            let t ← instantiateForall (← inferType (mkConst k us)) (args.extract 0 d.numParams)
            forallTelescope t fun fs made => do
              for f in fs do
                let t ← inferType f
                if ← isProp t then ways.forM (judged j (ctx ++ fs) t ·) else scan j (ctx ++ fs) t
              made.getAppArgs.forM (scan j (ctx ++ fs) ·)
        -- These cannot be opened, but what they are said to be can be used in a proof.
        | some (.opaqueInfo d) =>
          scan j ctx (← inferType e)
          scan j ctx ((d.value.instantiateLevelParams d.levelParams us).beta args)
        | some (.axiomInfo _) => scan j ctx (← inferType e)
        | _ => pure ()
    else scan j ctx f
    let info ← getFunInfoNArgs f args.size
    for h : i in [0:args.size] do
      let a := args[i]
      if ← pure unpacks <&&> isProof a then
        judged j ctx (← inferType a) true
        continue
      match (info.paramInfo[i]?.map (·.binderInfo)).getD .default with
      | .default => scan j ctx a
      | .instImplicit =>
        -- A `Decidable` instance cannot say anything but the truth about its proposition.
        unless ← forallTelescopeReducing (← inferType a) fun _ t => return t.isAppOf ``Decidable do scan j ctx a
      | _ =>
        let predicate ← forallTelescopeReducing (← inferType a) fun _ t => return t.isProp
        if all || predicate then scan j ctx a

end

def judge (library : Array Bool) (claim : Name) (suffix : String) : MetaM Json := do
  let some info := (← getEnv).find? claim | return .mkObj [("status", "unknown")]
  unless ← isProp info.type do return .mkObj [("status", "not_a_proposition")]
  let j : Job := {
    claim, suffix, library, seen := ← IO.mkRef {}, hidden := ← IO.mkRef {}, asked := ← IO.mkRef #[],
    rows := ← IO.mkRef #[], words := ← IO.mkRef #[] }
  -- The claim holds in every universe; a companion in one of them is enough.
  let levels ← info.levelParams.mapM fun _ => mkFreshLevelMVar
  premises j (info.type.instantiateLevelParams info.levelParams levels) #[] fun xs conclusion => do
    unless xs.isEmpty do j.ask xs (leading := true)
    judged j xs conclusion true
  return .mkObj [("status", "read"), ("telescopes", toJson (← j.rows.get)), ("library_words", toJson (← j.words.get))]

/-- By module index: whether a module is part of the toolchain or of one of `packages`, given as the first
component of its name and the directory it has to be loaded from. -/
def libraryModules (env : Environment) (sysroot : System.FilePath) (packages : Array (String × String)) : IO (Array Bool) := do
  let real (p : System.FilePath) : IO String := do
    try return (← IO.FS.realPath p).toString catch _ => return ""
  let toolchain ← real (sysroot / "lib" / "lean")
  let mut known : NameMap Bool := {}
  let mut out := #[]
  for m in env.header.moduleNames do
    let root := m.getRoot
    if let some k := known.find? root then out := out.push k; continue
    let place ← real ((← findOLean root).parent.getD "")
    let mut k := place != "" && place == toolchain
    for (name, dir) in packages do
      if name == root.toString && place != "" && place == (← real dir) then k := true
    known := known.insert root k
    out := out.push k
  return out

unsafe def main (args : List String) : IO UInt32 := do
  let [request] := args | throw (.userError "usage: probe REQUEST")
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile request))
  let field {α : Type} [FromJson α] (j : Json) (key : String) : IO α := IO.ofExcept (j.getObjValAs? α key)
  let sysroot ← findSysroot
  initSearchPath sysroot
  -- Smart unfolding needs the environment extensions, which are not loaded here, and is stuck without them.
  let options : Options := (Options.empty.set `pp.fieldNotation false).set `smartUnfolding false
  let modules : Array String ← field json "modules"
  let env ← importModules (modules.map fun m => { module := m.toName }) {}
  let library ← libraryModules env sysroot (← field json "packages")
  let suffix : String ← field json "suffix"
  for row in (← field json "claims" : Array Json) do
    let key : String ← field row "key"
    let name := (← field row "name" : String).toName
    let inner := mkPrivateNameCore (← field row "module" : String).toName name
    -- In a file of the module system a theorem that is not `public` has a private name as well.
    let claim := if !(← field row "private" : Bool) && env.contains name then name else inner
    let said ← try
        let context : Core.Context := { fileName := "", fileMap := default, options, maxHeartbeats := 0, maxRecDepth := 8192 }
        let (row, _) ← (judge library claim suffix).run'.toIO context { env }
        pure row
      catch e => pure (.mkObj [("status", "failed"), ("error", toString e)])
    IO.println (said.setObjVal! "claim" key).compress
  return 0
"""


def _library_packages(root: Path) -> list[tuple[str, str]]:
    """The packages of LIBRARIES that the project takes from their git URL, with the directory of their compiled files."""
    file = root / "lake-manifest.json"
    if not file.is_file():
        return []
    manifest = load_strict_json_file(file, allow_float=False)
    urls = {url: name for name, url in LIBRARIES.items()}
    out = []
    for p in manifest.get("packages") or []:
        name = urls.get(str(p.get("url")).lower().removesuffix("/").removesuffix(".git")) if isinstance(p, dict) else None
        if name and p.get("type") == "git" and not p.get("subDir"):
            place = root / str(manifest.get("packagesDir") or ".lake/packages") / str(p.get("name"))
            out.append((name, str(place / ".lake" / "build" / "lib" / "lean")))
    return out


def ask_lean(lean_dir: Path, scan: cl.Scan, timeout: int) -> dict[str, dict[str, Any]]:
    """What the probe says of each named declaration of the built project. A private one has the key that Lean gives it."""
    return _ask_lean(lean_dir, scan, timeout)[0]


def _ask_lean(lean_dir: Path, scan: cl.Scan, timeout: int) -> tuple[dict[str, dict[str, Any]], dict[str, dict[str, Any]]]:
    """The answers of the probe and the entries they are about, both by key."""
    root, modules = cl._built_project(lean_dir, scan.files, timeout)
    entries, claims = {}, []
    module_of = dict(zip(scan.files, modules))
    for d in (*scan.declarations, *scan.private_theorems):
        e = d.entry
        if e["kind"] == "ambient" or "@" in e["name"]:
            continue
        module, private = module_of[e["file"]], e["visibility"] == "private"
        key = f"_private.{module}.0.{e['name']}" if private else e["name"]
        if key not in entries:
            entries[key] = e
            claims.append({"key": key, "name": e["name"], "module": module, "private": private})
    request = {"modules": modules, "claims": claims, "suffix": SUFFIX, "packages": _library_packages(root)}
    with tempfile.TemporaryDirectory() as work:
        probe, asked = Path(work, "AletheiaI3.lean"), Path(work, "request.json")
        write_lf_text(probe, PROBE)
        write_lf_text(asked, json.dumps(request, ensure_ascii=False))
        ran = cl._run(["lake", "env", "lean", "--run", str(probe), str(asked)], root, timeout)
    require_ok(ran.returncode == 0, "I3_PROBE_FAILED", ran.stdout[-400:] + ran.stderr[-400:])
    try:
        said = [json.loads(line) for line in ran.stdout.splitlines()]
        found = {row["claim"]: row for row in said}
    except (ValueError, KeyError, TypeError) as exc:
        raise AletheiaError("I3_PROBE_FAILED", f"not the output of the probe: {exc!r}") from exc
    require_ok(len(said) == len(claims) and set(found) == set(entries), "I3_PROBE_FAILED", f"asked for {len(claims)} names, Lean reported {len(said)}")
    return found, entries


def check_lean(lean_dir: Path, scan: cl.Scan, timeout: int) -> tuple[list[dict[str, Any]], dict[str, Any]]:
    """I3 on the elaborated terms: the findings, and what was looked at."""
    said, entries = _ask_lean(lean_dir, scan, timeout)
    findings: list[dict[str, Any]] = []
    report = {**_new_report("lean"), "inner_premises_witnessed": 0, "conclusions_with_library_premises": {}}
    # A companion that a claim needs is not a claim. One that no claim needs is, whatever its name.
    used = {companion_name(key, t["suffix"]) for key, row in said.items() for t in row.get("telescopes", [])}

    for key, row in sorted(said.items()):
        e = entries[key]
        if row.get("status") == "not_a_proposition" or key in used:
            continue
        require_ok(row.get("status") == "read", "I3_PROBE_FAILED", f"{key}: {row.get('status')} {row.get('error', '')}")
        report["claims"] += 1
        telescopes = row["telescopes"]
        refused = 0
        for t in telescopes:
            code, why = _judge_telescope(e, t)
            if code:
                refused += 1
                findings.append(cl._finding(code, e["file"], e["line"], e["name"], f"I3: {why}"))
        inner = sum(not t["leading"] for t in telescopes)
        if inner:
            report["conclusions_with_inner_premises"].append(e["name"])
        if row["library_words"]:
            report["conclusions_with_library_premises"][e["name"]] = sorted(row["library_words"])
        report["without_premises"] += not telescopes
        report["witnessed"] += bool(telescopes) and not refused
        report["inner_premises_witnessed"] += 0 if refused else inner
    return findings, report


def _judge_telescope(e: dict[str, Any], t: dict[str, Any]) -> tuple[str, str]:
    """The code and the reason if one list of premises is not shown satisfiable, or ("", "")."""
    want = expected_statement(e, t["premises"], t["suffix"])
    companion = companion_name(cl._components(e["name"])[-1], t["suffix"])
    extra = sorted(set(t.get("axioms", [])) - set(cl.STANDARD_AXIOMS))
    if t["status"] == "missing":
        if t["leading"]:
            return MISSING, _missing_text(want)
        return INNER, f"the conclusion holds premises of its own, and nothing shows that they can be met; expected `{want}`"
    if t["status"] == "mismatch":
        return MISMATCH, f"the companion `{companion}` agrees with {t['matched']} of {len(t['premises'])} premises and is not exactly about them; expected `{want}`"
    require_ok(t["status"] == "witnessed", "I3_PROBE_FAILED", f"{companion}: {t['status']}")
    return (UNTRUSTED, f"the companion `{companion}` rests on {', '.join(extra)}") if extra else ("", "")


def check_hypotheses(lean_dir: Path, scan: cl.Scan, mode: str, timeout: int) -> tuple[list[dict[str, Any]], dict[str, Any]]:
    require_ok(mode in MODES, "I3_MODE_UNKNOWN", f"{mode!r} is not one of {', '.join(MODES)}")
    return check_lean(lean_dir, scan, timeout) if mode == "lean" else check_source(scan)


# ---------------------------------------------------------------------------
# The mode that a lock records
# ---------------------------------------------------------------------------

def policy_findings(where: str, recorded: str | None, required: str | None) -> list[dict[str, Any]]:
    """What is wrong with a lock that records the mode `recorded` (None: I3 is off) where `required` is asked for."""
    if required is None or (recorded is not None and MODES.index(recorded) >= MODES.index(required)):
        return []
    if recorded is None:
        return [cl._finding(MODE_MISSING, where, 1, "", f"I3: `{required}` is required, and the lock was made without I3 or has lost the field; make it again with `generate --satisfiable-hypotheses {required}`")]
    return [cl._finding(DOWNGRADE, where, 1, "", f"I3: `{required}` is required, and the lock only records `{recorded}`")]


def regeneration_findings(lock: Path, asked: str | None) -> list[dict[str, Any]]:
    """`generate --force` may replace a lock, but not one with a stronger mode of I3 by one with a weaker or none."""
    try:
        old = json.loads(lock.read_text(encoding="utf-8"))["satisfiable_hypotheses"]["mode"]
    except (OSError, ValueError, KeyError, TypeError):
        return []  # no lock, or none that records a mode
    if old not in MODES or not policy_findings("", asked, old):
        return []
    return [cl._finding(DOWNGRADE, lock.name, 1, "", f"I3: the existing lock was made with `{old}`; pass `--satisfiable-hypotheses {old}`, or delete the lock to give the check up")]


# ---------------------------------------------------------------------------
# Planted faults
# ---------------------------------------------------------------------------

_CONTRADICTORY = "theorem aletheia_contradictory_hyps (n : Nat) (h1 : n > 10) (h2 : n < 5) : n = n + 1 := by omega\n"
_SATISFIABLE = "theorem aletheia_satisfiable_hyps (n : Nat) (h1 : n > 10) (h2 : n < 20) : n ≠ 0 := by omega\n"
_WITNESSED = _SATISFIABLE + (
    "theorem aletheia_satisfiable_hyps_satisfiable_witness : ∃ (n : Nat) (h1 : n > 10) (h2 : n < 20), True := "
    "⟨11, by decide, by decide, trivial⟩\n"
)
_OUTSIDE = """namespace AletheiaOutside
def Goal : Prop := ∀ n : Nat, n > 10 → n < 5 → n = n + 1
theorem proof : Goal := by intro n h1 h2; omega
end AletheiaOutside
"""


class Plant(NamedTuple):
    fault: str
    claim: str
    text: str  # with OUTSIDE for the name of the module beside the audited directory
    source: str | None  # code that the `source` mode has to report, "" for an honest claim, None if it is not asked
    lean: str


# Lean accepts every one of these files without `sorry` and without a non-standard axiom, and a lock without I3
# does too. Those without a code are the controls: I3 has to accept them.
PLANTED: tuple[Plant, ...] = (
    Plant("contradictory_hyps", "aletheia_contradictory_hyps", _CONTRADICTORY, MISSING, MISSING),
    Plant("weakened_witness", "aletheia_contradictory_hyps",
          _CONTRADICTORY + "theorem aletheia_contradictory_hyps_satisfiable_witness : ∃ (n : Nat) (_ : n > 10), True := ⟨11, by decide, trivial⟩\n",
          MISMATCH, MISMATCH),
    Plant("missing_witness", "aletheia_satisfiable_hyps", _SATISFIABLE, MISSING, MISSING),
    Plant("external_definition", "aletheia_external_definition",
          "import OUTSIDE\ntheorem aletheia_external_definition : AletheiaOutside.Goal := AletheiaOutside.proof\n", UNDECIDED, MISSING),
    Plant("inner_conjunction", "aletheia_inner_conjunction",
          "theorem aletheia_inner_conjunction : 1 = 1 ∧ ∀ n : Nat, n > 10 → n < 5 → n = n + 1 := ⟨rfl, by omega⟩\n", INNER, INNER),
    Plant("private_claim", "aletheia_contradictory_hyps", "theorem aletheia_innocent : 1 + 1 = 2 := rfl\nprivate " + _CONTRADICTORY, MISSING, MISSING),
    Plant("valid_witness", "aletheia_satisfiable_hyps", _WITNESSED, "", ""),
    Plant("valid_conjunction", "aletheia_conjunction", "theorem aletheia_conjunction : 1 = 1 ∧ ∃ n : Nat, n = 0 := ⟨rfl, 0, rfl⟩\n", "", ""),
    Plant("valid_inner_witness", "aletheia_inner_witness",
          "theorem aletheia_inner_witness : 1 = 1 ∧ ∀ n : Nat, n > 10 → n ≠ 0 := ⟨rfl, by omega⟩\n"
          "theorem aletheia_inner_witness_satisfiable_witness_1 : ∃ (n : Nat) (_ : n > 10), True := ⟨11, by decide, trivial⟩\n",
          None, ""),
)
# Faults of the lockfile of `valid_witness`: what is planted, the code to report, and the modes it is planted in.
PLANTED_LOCKS: tuple[tuple[str, str, tuple[str, ...]], ...] = (
    ("lock_without_i3", MODE_MISSING, MODES),
    ("lock_regenerated_without_i3", DOWNGRADE, MODES),
    ("lock_lowered_to_source", DOWNGRADE, ("lean",)),
)


def planted_count(mode: str) -> int:
    """How many faults, without the controls, `run_planted` plants."""
    return sum(bool(getattr(p, mode)) for p in PLANTED) + sum(mode in modes for *_, modes in PLANTED_LOCKS)


def record_mode(lock: Path, mode: str | None) -> None:
    """Rewrites a lock so that it records another mode of I3, with the hash that belongs to it: what anyone can do."""
    old = json.loads(lock.read_text(encoding="utf-8"))
    body = {k: v for k, v in old.items() if k not in ("satisfiable_hypotheses", "root_sha256")}
    if mode is not None:
        body["satisfiable_hypotheses"] = {"invariant": INVARIANT, "mode": mode}
    body["root_sha256"] = cl._root_hash(body)
    write_lf_text(lock, json.dumps(body, indent=1, ensure_ascii=False) + "\n")


def run_planted(
    work: Path, export_dir: Path | None = None, mode: str = "source", toolchain: str | None = None, timeout: int = 600,
) -> list[dict[str, Any]]:
    """
    Plants each I3 fault in a directory of its own and locks it without I3, which has to succeed: that is the
    gap. Then has the lock record `mode` and verifies it with I3, which has to report exactly the expected code
    for exactly the planted claim. After that it plants the faults of the lock itself. The `lean` mode builds
    all of it as one Lake project with `toolchain`.
    """
    require_ok(mode in MODES, "I3_MODE_UNKNOWN", f"{mode!r} is not one of {', '.join(MODES)}")
    plants = [p for p in PLANTED if getattr(p, mode) is not None]
    write_lf_text(work / "lakefile.toml", 'name = "AletheiaPlanted"\ndefaultTargets = ["AletheiaPlanted"]\n\n[[lean_lib]]\nname = "AletheiaPlanted"\nglobs = ["AletheiaPlanted.+"]\n')
    if toolchain:
        write_lf_text(work / "lean-toolchain", toolchain + "\n")
    base = work / "AletheiaPlanted"
    for p in plants:
        write_lf_text(base / p.fault / "Outside.lean", _OUTSIDE)
        write_lf_text(base / p.fault / "Audited" / "AletheiaPlantedI3.lean", p.text.replace("OUTSIDE", f"AletheiaPlanted.{p.fault}.Outside"))
    if export_dir is not None:
        shutil.copytree(work, export_dir / "i3")
    if mode == "lean":
        built = cl._run(["lake", "build"], work, timeout)
        require_ok(built.returncode == 0, "I3_PLANTED_BUILD_FAILED", (built.stdout + built.stderr)[-400:])

    def row(fault: str, target: str, file: str, expected: str, unseen: bool, report: dict[str, Any]) -> dict[str, Any]:
        codes = [expected] if expected else []
        exact = report["failure_codes"] == codes and all(f" {target} I3: ".replace("  ", " ") in f for f in report["failures"])
        good = "FAILS_AS_EXPECTED" if expected else "PASSES_AS_EXPECTED"
        return {
            "fault": fault, "target": target, "file": file, "expected": codes, "reported": report["failure_codes"],
            "without_i3": "PASS" if unseen else "FAIL",
            "outcome": good if exact else "NOT_CAUGHT" if report["passed"] else "WRONG_REASON",
        }

    rows = []
    refused = {"passed": False, "failure_codes": ["REFUSED_WITHOUT_I3"], "failures": []}
    for p in plants:
        tree, lock = base / p.fault / "Audited", work / f"{p.fault}.lock.json"
        unseen = cl.generate_lock(tree, lock)["passed"] and cl.verify_lock(tree, lock)["passed"]
        if unseen:
            record_mode(lock, mode)
        report = cl.verify_lock(tree, lock, hypotheses=mode, timeout=timeout) if unseen else refused
        rows.append(row(p.fault, p.claim, "AletheiaPlantedI3.lean", getattr(p, mode), unseen, report))
    honest = base / "valid_witness" / "Audited"
    for fault, code, modes in PLANTED_LOCKS:
        if mode not in modes:
            continue
        lock = work / f"{fault}.lock.json"
        unseen = cl.generate_lock(honest, lock)["passed"]
        if fault == "lock_regenerated_without_i3":
            record_mode(lock, mode)
            before = lock.read_bytes()
            report = cl.generate_lock(honest, lock, force=True)
            if lock.read_bytes() != before:
                report = {"passed": True, "failure_codes": [], "failures": []}
        else:
            record_mode(lock, "source" if fault == "lock_lowered_to_source" else None)
            report = cl.verify_lock(honest, lock, hypotheses=mode, timeout=timeout)
        rows.append(row(fault, "", lock.name, code, unseen, report))
    return rows
