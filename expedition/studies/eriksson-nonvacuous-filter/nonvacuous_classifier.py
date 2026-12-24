"""Pure-Init Lean 4.36.0 AST non-vacuity and non-triviality classifier.

Zero external dependencies, zero bare ``assert`` statements (safe under ``-O``),
zero host-path literals, exact ``Fraction`` ratios (no float rounding drift).

Classifies every theorem/lemma in a Lean 4 source file strictly from its
lexed syntax and AST structure (100% filename-agnostic):
  1. ``NON_PURE_INIT_IMPORT``          — external imports outside ``Init`` / local modules
  2. ``FORBIDDEN_ESCAPE``              — ``sorry``, ``admit``, ``native_decide``, ``axiom``,
                                         ``opaque``, ``unsafe``, ``implemented_by``, ``extern``,
                                         ``Lean.ofReduceBool``, ``Lean.trustCompiler``, etc.
  3. ``CONTRADICTORY_HYPOTHESIS``      — ``False``/``Empty``/``Fin 0`` hyps, false ground
                                         comparisons (``0 = 1``), irreflexive ``x ≠ x`` / ``x < x``,
                                         ``n < 0`` on ``Nat``, ``P`` vs ``¬P``, or empty integer
                                         bound intervals across hypotheses
  4. ``TRIVIAL_TAUTOLOGY``             — ``True``/``True.intro``, syntactic ``e = e``/``e ↔ e``,
                                         hypothesis-copy (``P → P`` / ``A ∧ B → A``), or 1-step
                                         identity-law equalities (``D + 0 - 0 = D``, ``e = e * 1``)
  5. ``GROUND_NUMERIC_TAUTOLOGY``      — zero-quantifier pure literal arithmetic/boolean
                                         evaluations (``1960 + 28 + 174 = 2162``, ``7723 > 7700``,
                                         ``(36 - 20) / 2 = 8``) referencing zero user-defined defs
  6. ``DEFINITIONAL_ONLY_WRAPPER``     — bare ``rfl`` / ``⟨rfl, ...⟩`` closed match/table
                                         lookups, direct non-recursive ``def`` restatements, or
                                         zero-step single-identifier theorem aliases
  7. ``UNREFERENCED_EXISTENTIAL_SHELL``— ``∃ _ : T, P``, ``∃ x, P`` where ``x`` does not occur
                                         in ``P``, or existential over a trivial/ground body
  8. ``UNINSTANTIATED_PREDICATE_SHELL``— abstract ``Prop`` predicate parameter whose hypothesis
                                         is unreferenced by the conclusion (masks vacuity)
"""
from __future__ import annotations

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
import hashlib
import json
import re
from typing import Any


REQUIRED_LEAN_TOOLCHAIN = "leanprover/lean4:v4.36.0"

# Safe resource/display options permitted in Pure-Init files (e.g., for kernel `decide` on D_4).
ALLOWED_SET_OPTIONS: frozenset[str] = frozenset(
    {
        "maxRecDepth",
        "maxHeartbeats",
        "pp.all",
        "pp.explicit",
        "pp.universes",
        "pp.notation",
        "pp.raw",
        "pp.unicode.fun",
    }
)

FORBIDDEN_ESCAPE_TOKENS: frozenset[str] = frozenset(
    {
        "sorry",
        "admit",
        "axiom",
        "opaque",
        "unsafe",
        "native_decide",
        "bv_decide",
        "bv_check",
        "sorryAx",
        "Lean.ofReduceBool",
        "Lean.ofReduceNat",
        "Lean.trustCompiler",
        "ofReduceBool",
        "ofReduceNat",
        "trustCompiler",
        "implemented_by",
        "extern",
        "run_cmd",
        "elab",
        "addDecl",
        "macro",
        "macro_rules",
        "declare_syntax_cat",
        "#eval",
        "IO.println",
        "IO.eprintln",
    }
)

FORBIDDEN_OPTIONS_SUBSTRINGS: tuple[str, ...] = (
    "skipKernelTC",
    "trustCompiler",
    "sorry",
    "autoImplicit",
    "relaxedAutoImplicit",
    "linter.",
    "debug.",
)

# Built-in non-user identifiers allowed inside ground numeric/boolean tautologies.
BUILTIN_GROUND_SYMBOLS: frozenset[str] = frozenset(
    {
        "Nat",
        "Int",
        "Bool",
        "Prop",
        "True",
        "False",
        "true",
        "false",
        "Nat.zero",
        "Nat.succ",
        "Nat.add",
        "Nat.sub",
        "Nat.mul",
        "Nat.div",
        "Nat.mod",
        "Nat.pow",
        "Int.ofNat",
        "Int.negSucc",
        "Int.add",
        "Int.sub",
        "Int.mul",
        "Int.ediv",
        "Int.emod",
        "Int.tdiv",
        "Int.tmod",
        "Int.neg",
        "Int.natAbs",
        "Bool.and",
        "Bool.or",
        "Bool.not",
        "Bool.xor",
        "And",
        "Or",
        "Not",
        "Eq",
        "Ne",
        "Iff",
        "LT",
        "LE",
        "GT",
        "GE",
        "decide",
        "Decidable.decide",
        "if",
        "then",
        "else",
        "let",
        "in",
        "by",
        "rfl",
        "trivial",
        "True.intro",
    }
)

INHABITED_DATA_HEADS: frozenset[str] = frozenset(
    {
        "Nat",
        "Int",
        "Bool",
        "String",
        "Char",
        "UInt8",
        "UInt16",
        "UInt32",
        "UInt64",
        "USize",
        "Float",
        "List",
        "Array",
        "Option",
        "Sum",
        "Prod",
        "BitVec",
        "ByteArray",
    }
)

EMPTY_OR_FALSE_HEADS: frozenset[str] = frozenset({"False", "Empty", "PEmpty"})

PROP_RELATION_OPS: frozenset[str] = frozenset({"=", "≠", "!=", "<", "≤", "<=", ">", "≥", ">=", "↔", "<->", "∧", "/\\", "∨", "\\/", "¬", "∣", "∈"})

OPEN_TO_CLOSE: dict[str, str] = {"(": ")", "[": "]", "{": "}", "⟨": "⟩", "⦃": "⦄"}
CLOSE_BRACKETS: frozenset[str] = frozenset(OPEN_TO_CLOSE.values())

_MULTI_CHAR_OPS: tuple[str, ...] = (
    "<->",
    "<;>",
    ":=",
    "->",
    "=>",
    "/\\",
    "\\/",
    "!=",
    "<=",
    ">=",
    "&&",
    "||",
    "++",
    "==",
)

_SINGLE_CHAR_SYMS: frozenset[str] = frozenset(
    "()[]{}⟨⟩⦃⦄:;,=<>+-*/%^!|&·∀∃→←↔∧∨¬≠≤≥∣∈×@#"
)

_DECL_STARTERS: frozenset[str] = frozenset(
    {
        "theorem",
        "lemma",
        "def",
        "abbrev",
        "structure",
        "inductive",
        "class",
        "instance",
        "example",
        "axiom",
        "opaque",
        "constant",
        "namespace",
        "section",
        "end",
        "mutual",
        "import",
        "open",
        "variable",
        "universe",
        "set_option",
        "attribute",
        "notation",
        "infix",
        "infixl",
        "infixr",
        "prefix",
        "postfix",
        "macro",
        "macro_rules",
        "syntax",
        "elab",
    }
)

_MODIFIERS: frozenset[str] = frozenset(
    {"private", "protected", "noncomputable", "partial", "unsafe", "scoped", "local", "nonrec"}
)

_SIG_MODIFIERS: frozenset[str] = _MODIFIERS
_QUANT_KEYWORDS: frozenset[str] = frozenset({"∀", "forall", "Π"})


class ClassifierError(Exception):
    """Fail-closed classifier error carrying a stable machine code."""

    def __init__(self, code: str, detail: str) -> None:
        super().__init__(f"{code}: {detail}")
        self.code = code
        self.detail = detail


def require_ok(cond: bool, code: str, detail: str) -> None:
    """Runtime invariant check unaffected by ``python3 -O``."""
    if not cond:
        raise ClassifierError(code, detail)


def sha256_text(text: str) -> str:
    """Return lowercase hex SHA-256 of UTF-8 text."""
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def format_exact_fraction(num: int, den: int) -> str:
    """Return reduced exact rational string ``p/q``."""
    require_ok(type(num) is int and type(den) is int, "ERR_TYPE", "num/den must be exact int")
    if den <= 0:
        return "0/1"
    f = Fraction(num, den)
    return f"{f.numerator}/{f.denominator}"


# ---------------------------------------------------------------------------
# Comment / string / char aware Lean 4 lexer
# ---------------------------------------------------------------------------

_CHAR_LIT_RE = re.compile(
    r"'(?:[^'\\\n]|\\(?:[\\'\"nrt]|x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|u\{[0-9a-fA-F]+\}))'"
)


def _is_id_start(ch: str) -> bool:
    return ch.isalpha() or ch == "_"


def _is_id_cont(ch: str) -> bool:
    return ch.isalnum() or ch in ("_", "'", "!", "?")


def strip_lean_comments_and_strings(source: str, *, strict_unclosed: bool = False) -> str:
    """Replace Lean 4 comments, string literals, and char literals with same-length spaces
    (preserving newlines) so character offsets and line numbers remain invariant.
    """
    require_ok(type(source) is str, "ERR_TYPE", "source must be str")
    out: list[str] = []
    i = 0
    n = len(source)
    while i < n:
        ch = source[i]
        # Line comment --
        if ch == "-" and i + 1 < n and source[i + 1] == "-":
            while i < n and source[i] != "\n":
                out.append(" ")
                i += 1
            continue
        # Nested block comment /- ... -/
        if ch == "/" and i + 1 < n and source[i + 1] == "-":
            depth = 1
            out.append(" ")
            out.append(" ")
            i += 2
            while i < n and depth > 0:
                if source[i] == "/" and i + 1 < n and source[i + 1] == "-":
                    depth += 1
                    out.append(" ")
                    out.append(" ")
                    i += 2
                elif source[i] == "-" and i + 1 < n and source[i + 1] == "/":
                    depth -= 1
                    out.append(" ")
                    out.append(" ")
                    i += 2
                else:
                    out.append("\n" if source[i] == "\n" else " ")
                    i += 1
            if strict_unclosed and depth > 0:
                raise ClassifierError("ERR_UNCLOSED_COMMENT", "Unclosed /- block comment")
            continue
        # Raw string r#"..."#
        if ch == "r" and i + 1 < n and source[i + 1] == "#":
            j = i + 1
            hashes = 0
            while j < n and source[j] == "#":
                hashes += 1
                j += 1
            if j < n and source[j] == '"':
                closing = '"' + ("#" * hashes)
                end_pos = source.find(closing, j + 1)
                if end_pos < 0:
                    if strict_unclosed:
                        raise ClassifierError("ERR_UNCLOSED_RAW_STR", "Unclosed raw string")
                    end_pos = n - len(closing)
                span_end = min(n, end_pos + len(closing))
                for k in range(i, span_end):
                    out.append("\n" if source[k] == "\n" else " ")
                i = span_end
                continue
        # Standard string literal "..."
        if ch == '"':
            out.append(" ")
            i += 1
            closed = False
            while i < n:
                if source[i] == "\\" and i + 1 < n:
                    out.append("\n" if source[i] == "\n" else " ")
                    out.append("\n" if source[i + 1] == "\n" else " ")
                    i += 2
                elif source[i] == '"':
                    out.append(" ")
                    i += 1
                    closed = True
                    break
                else:
                    out.append("\n" if source[i] == "\n" else " ")
                    i += 1
            if strict_unclosed and not closed:
                raise ClassifierError("ERR_UNCLOSED_STR", "Unclosed string literal")
            continue
        # Char literal 'x'
        if ch == "'":
            m = _CHAR_LIT_RE.match(source, i)
            if m is not None:
                for k in range(i, m.end()):
                    out.append(" ")
                i = m.end()
                continue
        out.append(ch)
        i += 1
    return "".join(out)


@dataclass(frozen=True)
class LeanToken:
    kind: str  # "ident" | "num" | "sym"
    text: str
    start: int
    end: int


def tokenize_clean_lean(cleaned: str) -> list[LeanToken]:
    """Tokenize comment/string-stripped Lean 4 text into LeanToken objects."""
    toks: list[LeanToken] = []
    i = 0
    n = len(cleaned)
    while i < n:
        ch = cleaned[i]
        if ch.isspace():
            i += 1
            continue
        # Guillemet identifier «...»
        if ch == "«":
            end = cleaned.find("»", i + 1)
            if end < 0:
                end = n - 1
            toks.append(LeanToken("ident", cleaned[i : end + 1], i, end + 1))
            i = end + 1
            continue
        # Hash command like #eval, #print
        if ch == "#" and i + 1 < n and _is_id_start(cleaned[i + 1]):
            j = i + 2
            while j < n and _is_id_cont(cleaned[j]):
                j += 1
            toks.append(LeanToken("ident", cleaned[i:j], i, j))
            i = j
            continue
        # Numeric literal (decimal or hex/bin/oct)
        if ch.isdigit():
            j = i + 1
            if ch == "0" and j < n and cleaned[j] in ("x", "X", "b", "B", "o", "O"):
                j += 1
                while j < n and (cleaned[j].isalnum() or cleaned[j] == "_"):
                    j += 1
            else:
                while j < n and (cleaned[j].isdigit() or cleaned[j] == "_"):
                    j += 1
            toks.append(LeanToken("num", cleaned[i:j], i, j))
            i = j
            continue
        # Multi-char operators
        matched_op = False
        for op in _MULTI_CHAR_OPS:
            if cleaned.startswith(op, i):
                toks.append(LeanToken("sym", op, i, i + len(op)))
                i += len(op)
                matched_op = True
                break
        if matched_op:
            continue
        # Identifier (including dotted qualified names like Nat.add_zero or x.1)
        if _is_id_start(ch):
            j = i + 1
            while j < n and _is_id_cont(cleaned[j]):
                j += 1
            while j + 1 < n and cleaned[j] == "." and (_is_id_start(cleaned[j + 1]) or cleaned[j + 1].isdigit()):
                k = j + 1
                if cleaned[k].isdigit():
                    while k < n and cleaned[k].isdigit():
                        k += 1
                else:
                    k += 1
                    while k < n and _is_id_cont(cleaned[k]):
                        k += 1
                j = k
            toks.append(LeanToken("ident", cleaned[i:j], i, j))
            i = j
            continue
        # Single-char symbol or fallback punctuation
        toks.append(LeanToken("sym", ch, i, i + 1))
        i += 1
    return toks


# ---------------------------------------------------------------------------
# Alpha-canonical signature hash (bit-compatible with sgq4_dataset.py)
# ---------------------------------------------------------------------------

_SGQ4_MULTI_OPS: tuple[str, ...] = tuple(
    sorted(
        ["...", ":=", "::", "->", "=>", "<-", "==", "!=", "&&", "||", "<=", ">=", "<<", ">>", ".."],
        key=len,
        reverse=True,
    )
)


def _is_sig_ident_start(ch: str) -> bool:
    return ch.isalpha() or ch == "_" or ch == "«"


def _is_sig_ident_char(ch: str) -> bool:
    return ch.isalnum() or ch in ("_", "'")


def _sig_ident_name(tok: str) -> str:
    if tok.startswith("«") and tok.endswith("»"):
        return tok[1:-1]
    return tok


def _is_sig_ident_tok(tok: str) -> bool:
    return bool(tok) and _is_sig_ident_start(tok[0]) and tok not in OPEN_TO_CLOSE and tok not in CLOSE_BRACKETS


def _tokenize_lean_sig(src: str) -> list[str]:
    toks: list[str] = []
    i = 0
    n = len(src)
    while i < n:
        ch = src[i]
        if ch.isspace():
            i += 1
            continue
        if ch == "«":
            end = src.find("»", i + 1)
            require_ok(end != -1, "ERR_CANON_GUILLEMET", "Unclosed guillemet identifier in signature")
            toks.append(src[i : end + 1])
            i = end + 1
            continue
        if _is_sig_ident_start(ch):
            j = i + 1
            while j < n and _is_sig_ident_char(src[j]):
                j += 1
            while j < n and src[j] == "." and j + 1 < n and (src[j + 1].isalnum() or src[j + 1] == "_"):
                j += 1
                while j < n and _is_sig_ident_char(src[j]):
                    j += 1
            toks.append(src[i:j])
            i = j
            continue
        if ch.isdigit():
            j = i + 1
            while j < n and (src[j].isalnum() or src[j] == "_"):
                j += 1
            toks.append(src[i:j])
            i = j
            continue
        matched = False
        for op in _SGQ4_MULTI_OPS:
            if src.startswith(op, i):
                toks.append(op)
                i += len(op)
                matched = True
                break
        if matched:
            continue
        toks.append(ch)
        i += 1
    return toks


def _sig_match_close(toks: list[str], i: int) -> int:
    opener = toks[i]
    closer = OPEN_TO_CLOSE.get(opener)
    if closer is None:
        return i
    depth = 0
    for j in range(i, len(toks)):
        if toks[j] == opener:
            depth += 1
        elif toks[j] == closer:
            depth -= 1
            if depth == 0:
                return j
    return len(toks) - 1


def _sig_split_top(toks: list[str], sep: str) -> tuple[list[str], list[str]] | None:
    depth = 0
    for i, t in enumerate(toks):
        if t in OPEN_TO_CLOSE:
            depth += 1
        elif t in CLOSE_BRACKETS:
            depth = max(0, depth - 1)
        elif depth == 0 and t == sep:
            return toks[:i], toks[i + 1 :]
    return None


def _sig_find_boundary(toks: list[str], start: int, seps: tuple[str, ...]) -> int:
    depth = 0
    for i in range(start, len(toks)):
        t = toks[i]
        if t in OPEN_TO_CLOSE:
            depth += 1
        elif t in CLOSE_BRACKETS:
            depth = max(0, depth - 1)
        elif depth == 0 and t in seps:
            return i
    return len(toks)


class _AlphaCanon:
    def __init__(self, universe_map: dict[str, str]) -> None:
        self.universe_map = dict(universe_map)
        self.scopes: list[dict[str, str]] = [{}]
        self.counter = 0
        self.binders: list[str] = []

    def _new_name(self) -> str:
        nm = f"_v{self.counter}"
        self.counter += 1
        return nm

    def _bind(self, name: str, canon: str) -> None:
        if name and name != "_":
            self.scopes[-1][name] = canon

    def _lookup(self, name: str) -> str | None:
        for sc in reversed(self.scopes):
            if name in sc:
                return sc[name]
        return None

    def _resolve_token(self, t: str) -> str:
        raw = _sig_ident_name(t)
        if raw in self.universe_map:
            return self.universe_map[raw]
        hit = self._lookup(raw)
        if hit is not None:
            return hit
        if "." in raw:
            head, tail = raw.split(".", 1)
            h_hit = self._lookup(head)
            if h_hit is not None:
                return f"{h_hit}.{tail}"
        return t

    def _make_binders(
        self,
        names: list[str],
        type_toks: list[str],
        kind: str,
        collect: list[str],
        *,
        default_toks: list[str] | None = None,
    ) -> None:
        type_str = " ".join(self._walk(type_toks)) if type_toks else ""
        default_str = " ".join(self._walk(default_toks)) if default_toks else None
        for nm in names:
            canon = self._new_name()
            if nm:
                self._bind(nm, canon)
            if kind == "instance":
                collect.append(f"[{canon} : {type_str}]" if type_str else f"[{canon}]")
            else:
                core = f"{canon} : {type_str}" if type_str else canon
                if default_str is not None:
                    core += f" := {default_str}"
                collect.append(f"({core})")

    def _binder_group(self, opener: str, inner: list[str], collect: list[str]) -> None:
        if opener == "[":
            sp = _sig_split_top(inner, ":")
            if sp is not None:
                names = [_sig_ident_name(t) for t in sp[0] if _is_sig_ident_tok(t)]
                self._make_binders(names or [""], sp[1], "instance", collect)
            else:
                self._make_binders([""], inner, "instance", collect)
            return
        sp = _sig_split_top(inner, ":")
        if sp is None:
            names = [_sig_ident_name(t) for t in inner if _is_sig_ident_tok(t)]
            self._make_binders(names, [], "regular", collect)
            return
        names = [_sig_ident_name(t) for t in sp[0] if _is_sig_ident_tok(t)]
        sp2 = _sig_split_top(sp[1], ":=")
        if sp2 is not None:
            self._make_binders(names, sp2[0], "regular", collect, default_toks=sp2[1])
        else:
            self._make_binders(names, sp[1], "regular", collect)

    def _parse_binder_specs(self, region: list[str], collect: list[str]) -> None:
        k = 0
        while k < len(region):
            if region[k] in OPEN_TO_CLOSE:
                m = _sig_match_close(region, k)
                self._binder_group(region[k], region[k + 1 : m], collect)
                k = m + 1
            else:
                sp = _sig_split_top(region[k:], ":")
                if sp is None:
                    names = [_sig_ident_name(t) for t in region[k:] if _is_sig_ident_tok(t)]
                    self._make_binders(names, [], "regular", collect)
                else:
                    names = [_sig_ident_name(t) for t in sp[0] if _is_sig_ident_tok(t)]
                    self._make_binders(names, sp[1], "regular", collect)
                k = len(region)

    def _inline_quant(self, toks: list[str], i: int, out: list[str], sep: str) -> int:
        kw = toks[i]
        j = _sig_find_boundary(toks, i + 1, (sep,))
        region = toks[i + 1 : j]
        local: list[str] = []
        self._parse_binder_specs(region, local)
        out.append(kw)
        out.extend(local)
        if j < len(toks) and toks[j] == sep:
            out.append(sep)
            return j + 1
        return j

    def _inline_let(self, toks: list[str], i: int, out: list[str]) -> int:
        i += 1
        require_ok(i < len(toks), "ERR_CANON_LET_EOF", "Truncated `let` binder in signature")
        bound_names: list[str] = []
        pat_toks: list[str] = []
        if toks[i] in ("(", "⟨"):
            m = _sig_match_close(toks, i)
            pat_toks = toks[i : m + 1]
            for pt in toks[i + 1 : m]:
                if _is_sig_ident_tok(pt):
                    bound_names.append(_sig_ident_name(pt))
            i = m + 1
        else:
            require_ok(_is_sig_ident_tok(toks[i]), "ERR_CANON_LET_NAME", f"let missing binder name near {toks[i]!r}")
            bound_names.append(_sig_ident_name(toks[i]))
            pat_toks = [toks[i]]
            i += 1
        type_toks: list[str] | None = None
        if i < len(toks) and toks[i] == ":":
            j = _sig_find_boundary(toks, i + 1, (":=",))
            type_toks = toks[i + 1 : j]
            i = j
        require_ok(i < len(toks) and toks[i] == ":=", "ERR_CANON_LET_ASSIGN", "let missing ':='")
        i += 1
        j = _sig_find_boundary(toks, i, (";", "in", "let"))
        value_toks = toks[i:j]
        require_ok(len(value_toks) > 0, "ERR_CANON_LET_EMPTY_RHS", "let empty RHS")
        type_str = " ".join(self._walk(type_toks)) if type_toks else None
        value_str = " ".join(self._walk(value_toks))
        canon_map: dict[str, str] = {}
        for nm in bound_names:
            c = self._new_name()
            self._bind(nm, c)
            canon_map[nm] = c
        out.append("let")
        for pt in pat_toks:
            if _is_sig_ident_tok(pt):
                out.append(canon_map.get(_sig_ident_name(pt), pt))
            else:
                out.append(pt)
        if type_str is not None:
            out.append(":")
            out.append(type_str)
        out.append(":=")
        out.append(value_str)
        return j

    def _walk(self, toks: list[str]) -> list[str]:
        out: list[str] = []
        i = 0
        while i < len(toks):
            t = toks[i]
            if t in ("∀", "forall", "Π", "∃", "exists"):
                self.scopes.append({})
                nxt = self._inline_quant(toks, i, out, ",")
                rest = self._walk(toks[nxt:])
                self.scopes.pop()
                out.extend(rest)
                return out
            if t in ("fun", "λ"):
                self.scopes.append({})
                nxt = self._inline_quant(toks, i, out, "=>")
                rest = self._walk(toks[nxt:])
                self.scopes.pop()
                out.extend(rest)
                return out
            if t == "let":
                self.scopes.append({})
                nxt = self._inline_let(toks, i, out)
                if nxt < len(toks) and toks[nxt] in (";", "in"):
                    out.append(toks[nxt])
                    nxt += 1
                rest = self._walk(toks[nxt:])
                self.scopes.pop()
                out.extend(rest)
                return out
            if t in OPEN_TO_CLOSE:
                m = _sig_match_close(toks, i)
                out.append(t)
                out.extend(self._walk(toks[i + 1 : m]))
                if m < len(toks):
                    out.append(toks[m])
                i = m + 1
                continue
            out.append(self._resolve_token(t))
            i += 1
        return out


def canonicalize_lean_signature_alpha(stmt_sig: str) -> str:
    """Alpha-equivalent canonical representation of a Lean 4 theorem signature."""
    require_ok(type(stmt_sig) is str, "ERR_CANON_TYPE", "stmt_sig must be str")
    cleaned = strip_lean_comments_and_strings(stmt_sig, strict_unclosed=True)
    toks = _tokenize_lean_sig(cleaned)
    i = 0
    while i + 1 < len(toks) and toks[i] == "@" and toks[i + 1] == "[":
        i = _sig_match_close(toks, i + 1) + 1
    while i < len(toks) and toks[i] in _SIG_MODIFIERS:
        i += 1
    universe_map: dict[str, str] = {}
    if i < len(toks) and toks[i] in ("theorem", "lemma"):
        i += 1
        require_ok(i < len(toks), "ERR_CANON_NO_NAME", "theorem/lemma missing name")
        i += 1
        if i + 1 < len(toks) and toks[i] == "." and toks[i + 1] == "{":
            m = _sig_match_close(toks, i + 1)
            uvars = [t for t in toks[i + 2 : m] if _is_sig_ident_start(t[0])]
            for k, uv in enumerate(uvars):
                universe_map[uv] = f"_u{k}"
            i = m + 1
    remainder = toks[i:]
    canon = _AlphaCanon(universe_map)
    p = 0
    while p < len(remainder) and remainder[p] in ("(", "{", "⦃", "["):
        m = _sig_match_close(remainder, p)
        canon._binder_group(remainder[p], remainder[p + 1 : m], canon.binders)
        p = m + 1
    require_ok(p < len(remainder) and remainder[p] == ":", "ERR_CANON_NO_COLON", "Signature missing ':'")
    body = remainder[p + 1 :]
    while body and body[0] in _QUANT_KEYWORDS:
        j = _sig_find_boundary(body, 1, (",",))
        if j >= len(body) or body[j] != ",":
            break
        canon._parse_binder_specs(body[1:j], canon.binders)
        body = body[j + 1 :]
    canon_body = canon._walk(body)
    result = " ".join(canon.binders) + " : " + " ".join(canon_body)
    return " ".join(result.split())


def normalize_statement_signature(stmt_sig: str) -> tuple[str, str]:
    """Return ``(normalized_header, normalized_anon_statement)``."""
    cleaned = strip_lean_comments_and_strings(stmt_sig, strict_unclosed=False)
    norm_header = " ".join(cleaned.split())
    m = re.match(r"^(?:(?:private|protected|noncomputable|partial|unsafe|scoped|local)\s+)*(?:theorem|lemma)\s+\S+\s*(.*)$", norm_header)
    norm_anon = m.group(1).strip() if m is not None else norm_header
    return norm_header, norm_anon


# ---------------------------------------------------------------------------
# AST Helper Evaluators (Exact Ground Integer Arithmetic & Identity Rewriting)
# ---------------------------------------------------------------------------

def _strip_outer_parens(toks: list[str]) -> list[str]:
    res = list(toks)
    while len(res) >= 2 and res[0] == "(" and res[-1] == ")":
        depth = 0
        wraps_all = True
        for i, t in enumerate(res):
            if t == "(":
                depth += 1
            elif t == ")":
                depth -= 1
                if depth == 0 and i < len(res) - 1:
                    wraps_all = False
                    break
        if wraps_all and depth == 0:
            res = res[1:-1]
        else:
            break
    return res


def _split_top_by_any(toks: list[str], seps: frozenset[str]) -> list[tuple[list[str], str | None]]:
    """Split token list at depth 0 on any separator in ``seps``."""
    parts: list[tuple[list[str], str | None]] = []
    cur: list[str] = []
    depth = 0
    for t in toks:
        if t in OPEN_TO_CLOSE:
            depth += 1
            cur.append(t)
        elif t in CLOSE_BRACKETS:
            depth = max(0, depth - 1)
            cur.append(t)
        elif depth == 0 and t in seps:
            parts.append((cur, t))
            cur = []
        else:
            cur.append(t)
    parts.append((cur, None))
    return parts


def _split_top_binary(toks: list[str], ops: tuple[str, ...]) -> tuple[list[str], str, list[str]] | None:
    """Find the first top-level binary operator in ``ops``."""
    toks = _strip_outer_parens(toks)
    depth = 0
    for i, t in enumerate(toks):
        if t in OPEN_TO_CLOSE:
            depth += 1
        elif t in CLOSE_BRACKETS:
            depth = max(0, depth - 1)
        elif depth == 0 and t in ops:
            return toks[:i], t, toks[i + 1 :]
    return None


def _eval_ground_int_expr(toks: list[str]) -> int | None:
    """Exact arbitrary-precision integer evaluator for closed arithmetic expressions.

    Returns ``None`` if any non-ground token or unsupported operation appears.
    Handles ``+``, ``-``, ``*``, ``/`` (Euclidean/Nat floor div when nonneg, truncated),
    ``%``, ``^``, unary ``-``, and type ascriptions like ``(1 : Nat)`` or ``(-7 : Int)``.
    """
    toks = _strip_outer_parens(toks)
    if not toks:
        return None
    # Strip type ascription `(expr : Nat)` / `(expr : Int)`
    depth = 0
    for i, t in enumerate(toks):
        if t in OPEN_TO_CLOSE:
            depth += 1
        elif t in CLOSE_BRACKETS:
            depth = max(0, depth - 1)
        elif depth == 0 and t == ":":
            rhs = _strip_outer_parens(toks[i + 1 :])
            if rhs in (["Nat"], ["Int"]):
                return _eval_ground_int_expr(toks[:i])
            return None

    # Lowest precedence: binary + and - (rightmost at depth 0 for left-associativity)
    depth = 0
    for i in range(len(toks) - 1, -1, -1):
        t = toks[i]
        if t in CLOSE_BRACKETS:
            depth += 1
        elif t in OPEN_TO_CLOSE:
            depth = max(0, depth - 1)
        elif depth == 0 and t in ("+", "-") and i > 0 and toks[i - 1] not in ("+", "-", "*", "/", "%", "^", "("):
            lv = _eval_ground_int_expr(toks[:i])
            rv = _eval_ground_int_expr(toks[i + 1 :])
            if lv is None or rv is None:
                return None
            return lv + rv if t == "+" else lv - rv

    # Multiplicative: *, /, % (rightmost at depth 0)
    depth = 0
    for i in range(len(toks) - 1, -1, -1):
        t = toks[i]
        if t in CLOSE_BRACKETS:
            depth += 1
        elif t in OPEN_TO_CLOSE:
            depth = max(0, depth - 1)
        elif depth == 0 and t in ("*", "/", "%") and i > 0:
            lv = _eval_ground_int_expr(toks[:i])
            rv = _eval_ground_int_expr(toks[i + 1 :])
            if lv is None or rv is None:
                return None
            if t == "*":
                return lv * rv
            if rv == 0:
                return 0  # Lean Nat/Int division by 0 evaluates to 0
            if t == "/":
                return lv // rv if (lv >= 0 and rv > 0) else int(lv / rv)
            return lv % rv if (lv >= 0 and rv > 0) else lv - int(lv / rv) * rv

    # Unary minus
    if toks[0] == "-" and len(toks) >= 2:
        rv = _eval_ground_int_expr(toks[1:])
        return None if rv is None else -rv

    # Power ^ (leftmost at depth 0 for right-associativity)
    depth = 0
    for i, t in enumerate(toks):
        if t in OPEN_TO_CLOSE:
            depth += 1
        elif t in CLOSE_BRACKETS:
            depth = max(0, depth - 1)
        elif depth == 0 and t == "^" and i > 0:
            lv = _eval_ground_int_expr(toks[:i])
            rv = _eval_ground_int_expr(toks[i + 1 :])
            if lv is None or rv is None or rv < 0 or rv > 256:
                return None
            return int(lv**rv)

    # Single literal
    if len(toks) == 1:
        raw = toks[0].replace("_", "")
        if raw.isdigit():
            return int(raw)
        if raw.startswith(("0x", "0X", "0b", "0B", "0o", "0O")):
            try:
                return int(raw, 0)
            except ValueError:
                return None
    if len(toks) == 2 and toks[0] == "Int.ofNat":
        return _eval_ground_int_expr([toks[1]])
    return None


def _eval_ground_comparison(toks: list[str]) -> bool | None:
    """Evaluate a ground comparison ``lhs op rhs`` over exact integers or booleans."""
    toks = _strip_outer_parens(toks)
    if not toks:
        return None
    if toks in (["True"], ["true"]):
        return True
    if toks in (["False"], ["false"]):
        return False
    if toks[0] in ("¬", "Not") and len(toks) >= 2:
        sub = _eval_ground_comparison(toks[1:])
        return None if sub is None else (not sub)

    rel = _split_top_binary(toks, ("=", "≠", "!=", "<", "≤", "<=", ">", "≥", ">="))
    if rel is None:
        return None
    lhs, op, rhs = rel
    lhs = _strip_outer_parens(lhs)
    rhs = _strip_outer_parens(rhs)

    # Bool equality/inequality
    if lhs in (["true"], ["false"]) and rhs in (["true"], ["false"]):
        lv_b = lhs == ["true"]
        rv_b = rhs == ["true"]
        if op == "=":
            return lv_b == rv_b
        if op in ("≠", "!="):
            return lv_b != rv_b
        return None

    lv = _eval_ground_int_expr(lhs)
    rv = _eval_ground_int_expr(rhs)
    if lv is None or rv is None:
        return None
    if op == "=":
        return lv == rv
    if op in ("≠", "!="):
        return lv != rv
    if op == "<":
        return lv < rv
    if op in ("≤", "<="):
        return lv <= rv
    if op == ">":
        return lv > rv
    if op in ("≥", ">="):
        return lv >= rv
    return None


def _normalize_identity_expr(toks: list[str]) -> tuple[str, ...]:
    """Fixed-point simplification of 1-step algebraic identity laws:
    ``e + 0``, ``0 + e``, ``e - 0``, ``e * 1``, ``1 * e``, ``e / 1``, ``e ^ 1``,
    ``e ++ []``, ``[] ++ e``, ``e && true``, ``true && e``, ``e || false``, ``false || e``.
    Never applies commutativity, associativity, or distributivity so genuine algebraic
    identities like ``(-14 * t - 8) + 1 = (2 * t + 1) * (-7)`` remain distinct!
    """
    cur = _strip_outer_parens(toks)
    if not cur:
        return ()

    # Strip simple type ascriptions `(e : Nat)` / `(e : Int)`
    depth = 0
    for i, t in enumerate(cur):
        if t in OPEN_TO_CLOSE:
            depth += 1
        elif t in CLOSE_BRACKETS:
            depth = max(0, depth - 1)
        elif depth == 0 and t == ":":
            rhs = _strip_outer_parens(cur[i + 1 :])
            if rhs in (["Nat"], ["Int"], ["Bool"]):
                return _normalize_identity_expr(cur[:i])

    # Recursively simplify parenthesized subexpressions first
    rebuilt: list[str] = []
    i = 0
    while i < len(cur):
        if cur[i] == "(":
            m = _sig_match_close(cur, i)
            sub_norm = list(_normalize_identity_expr(cur[i + 1 : m]))
            if len(sub_norm) == 1:
                rebuilt.extend(sub_norm)
            else:
                rebuilt.append("(")
                rebuilt.extend(sub_norm)
                rebuilt.append(")")
            i = m + 1
        else:
            rebuilt.append(cur[i])
            i += 1
    cur = _strip_outer_parens(rebuilt)

    # Try top-level additive +/-
    depth = 0
    for i in range(len(cur) - 1, -1, -1):
        t = cur[i]
        if t in CLOSE_BRACKETS:
            depth += 1
        elif t in OPEN_TO_CLOSE:
            depth = max(0, depth - 1)
        elif depth == 0 and t in ("+", "-") and i > 0 and cur[i - 1] not in ("+", "-", "*", "/", "%", "^", "("):
            l_norm = _normalize_identity_expr(cur[:i])
            r_norm = _normalize_identity_expr(cur[i + 1 :])
            if t == "+":
                if r_norm == ("0",):
                    return l_norm
                if l_norm == ("0",):
                    return r_norm
            elif t == "-":
                if r_norm == ("0",):
                    return l_norm
            return (*l_norm, t, *r_norm)

    # Top-level multiplicative *, /, ^
    depth = 0
    for i in range(len(cur) - 1, -1, -1):
        t = cur[i]
        if t in CLOSE_BRACKETS:
            depth += 1
        elif t in OPEN_TO_CLOSE:
            depth = max(0, depth - 1)
        elif depth == 0 and t in ("*", "/", "^") and i > 0:
            l_norm = _normalize_identity_expr(cur[:i])
            r_norm = _normalize_identity_expr(cur[i + 1 :])
            if t == "*":
                if r_norm == ("1",):
                    return l_norm
                if l_norm == ("1",):
                    return r_norm
            elif t in ("/", "^"):
                if r_norm == ("1",):
                    return l_norm
            return (*l_norm, t, *r_norm)

    # Top-level ++, &&, ||
    depth = 0
    for i in range(len(cur) - 1, -1, -1):
        t = cur[i]
        if t in CLOSE_BRACKETS:
            depth += 1
        elif t in OPEN_TO_CLOSE:
            depth = max(0, depth - 1)
        elif depth == 0 and t in ("++", "&&", "||") and i > 0:
            l_norm = _normalize_identity_expr(cur[:i])
            r_norm = _normalize_identity_expr(cur[i + 1 :])
            if t == "++":
                if r_norm == ("[", "]"):
                    return l_norm
                if l_norm == ("[", "]"):
                    return r_norm
            elif t == "&&":
                if r_norm == ("true",):
                    return l_norm
                if l_norm == ("true",):
                    return r_norm
            elif t == "||":
                if r_norm == ("false",):
                    return l_norm
                if l_norm == ("false",):
                    return r_norm
            return (*l_norm, t, *r_norm)

    return tuple(cur)


# ---------------------------------------------------------------------------
# Module Parsing & Theorem Extraction
# ---------------------------------------------------------------------------

_IMPORT_RE = re.compile(r"^\s*import\s+([A-Za-z0-9_.'«»]+)")
_SET_OPT_RE = re.compile(r"^\s*set_option\s+([A-Za-z0-9_.]+)\s+([^\n]+?)(?:\s+in\b|$)")
_THEOREM_LINE_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|partial|unsafe|scoped|local)\s+)*(theorem|lemma)\s+([^\s:({\[⦃]+)"
)
_DEF_DECL_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|partial|unsafe|scoped|local)\s+)*(def|abbrev|structure|inductive|class|opaque|axiom|constant)\s+([^\s:({\[⦃]+)"
)
_NS_RE = re.compile(r"^\s*namespace\s+([A-Za-z0-9_.]+)")
_SEC_RE = re.compile(r"^\s*section(?:\s+([A-Za-z0-9_.]+))?")
_END_RE = re.compile(r"^\s*end(?:\s+([A-Za-z0-9_.]+))?")


def _find_proof_split_offset(clean_block: str) -> int | None:
    """Find character offset of proof separator (`:=` or equation-compiler `|`) at depth 0."""
    i = 0
    n = len(clean_block)
    depth = 0
    seen_colon = False
    while i < n:
        ch = clean_block[i]
        if ch in OPEN_TO_CLOSE:
            depth += 1
            i += 1
            continue
        if ch in CLOSE_BRACKETS:
            depth = max(0, depth - 1)
            i += 1
            continue
        if depth == 0:
            if clean_block.startswith(":=", i):
                # Skip `let x := ...` inside statement signature!
                # Check whether the nearest preceding keyword at depth 0 on this line is `let`.
                line_start = clean_block.rfind("\n", 0, i) + 1
                prefix_line = clean_block[line_start:i].lstrip()
                if prefix_line.startswith("let ") or prefix_line.startswith("let\t"):
                    i += 2
                    continue
                return i
            if ch == ":" and not clean_block.startswith(":=", i):
                seen_colon = True
            if seen_colon and ch == "|" and (i == 0 or clean_block[i - 1] in (" ", "\t", "\n")):
                # Ensure not `||`
                if i + 1 < n and clean_block[i + 1] == "|":
                    i += 2
                    continue
                # Ensure this is line-leading equation compiler `|`
                line_start = clean_block.rfind("\n", 0, i) + 1
                if clean_block[line_start:i].strip() == "":
                    return i
        i += 1
    return None


def _is_top_level_decl_line(stripped_line: str, indent: int) -> bool:
    if not stripped_line or indent > 0:
        return False
    if stripped_line.startswith("@[") or stripped_line.startswith("#"):
        return True
    first = stripped_line.split(None, 1)[0]
    if first in _DECL_STARTERS or first in _MODIFIERS:
        return True
    return False


def audit_module_preamble(
    source: str,
    *,
    allowed_local_prefixes: tuple[str, ...] = (),
) -> dict[str, Any]:
    """Audit imports, set_option directives, user-defined symbols, and module-level escapes."""
    cleaned = strip_lean_comments_and_strings(source, strict_unclosed=False)
    lines = cleaned.splitlines()

    imports: list[str] = []
    disallowed_imports: list[str] = []
    forbidden_options: list[str] = []
    module_escapes: list[str] = []
    user_defs: dict[str, dict[str, Any]] = {}
    custom_prop_defs: set[str] = set()
    has_concrete_witness = False

    scope_stack: list[tuple[str, str]] = []
    for idx, ln in enumerate(lines):
        s = ln.strip()
        if not s:
            continue
        indent = len(ln) - len(ln.lstrip(" \t"))
        if indent == 0:
            im = _IMPORT_RE.match(ln)
            if im is not None:
                mod = im.group(1)
                imports.append(mod)
                root = mod.split(".", 1)[0]
                is_init = mod == "Init" or mod.startswith("Init.")
                is_local = root in allowed_local_prefixes or mod in allowed_local_prefixes
                if not is_init and not is_local:
                    disallowed_imports.append(mod)
                continue

            om = _SET_OPT_RE.match(ln)
            if om is not None:
                opt_name = om.group(1)
                if opt_name not in ALLOWED_SET_OPTIONS:
                    forbidden_options.append(opt_name)
                continue

            nsm = _NS_RE.match(ln)
            if nsm is not None:
                scope_stack.append(("namespace", nsm.group(1)))
                continue
            secm = _SEC_RE.match(ln)
            if secm is not None:
                scope_stack.append(("section", secm.group(1) or ""))
                continue
            endm = _END_RE.match(ln)
            if endm is not None:
                if scope_stack:
                    scope_stack.pop()
                continue

            if s.startswith(("example ", "example:", "instance ", "instance:")):
                has_concrete_witness = True

            dm = _DEF_DECL_RE.match(s)
            if dm is not None:
                kind, nm = dm.group(1), dm.group(2)
                if kind in ("axiom", "opaque", "constant"):
                    module_escapes.append(f"{kind}:{nm}")
                active_ns = [n for k, n in scope_stack if k == "namespace" and n]
                qual = ".".join(active_ns + [nm]) if active_ns else nm
                # Inspect block lines up to next top-level decl for recursiveness / match-only
                end_i = idx + 1
                while end_i < len(lines):
                    nxt = lines[end_i]
                    nxt_s = nxt.strip()
                    nxt_ind = len(nxt) - len(nxt.lstrip(" \t"))
                    if nxt_s and _is_top_level_decl_line(nxt_s, nxt_ind):
                        break
                    end_i += 1
                block_text = "\n".join(lines[idx:end_i])
                block_toks = [t.text for t in tokenize_clean_lean(block_text)]
                # Check if definition is a flat finite match table (like nfixE6) or recursive
                occurrences_of_self = sum(1 for t in block_toks[2:] if t == nm or t == qual)
                is_recursive = occurrences_of_self > 0
                is_flat_match_table = (
                    kind == "def"
                    and not is_recursive
                    and "match" in block_toks
                    and "foldl" not in block_toks
                    and "flatMap" not in block_toks
                    and "map" not in block_toks
                )
                # Detect 0-argument scalar literal constants (e.g. `def prCount : Nat := 1960`)
                # so wrapping PR-seal numbers in trivial constant defs cannot bypass GROUND_NUMERIC_TAUTOLOGY.
                is_scalar_literal_const = False
                if kind in ("def", "abbrev") and not is_recursive:
                    eq_split = _sig_split_top(block_toks, ":=")
                    if eq_split is not None:
                        hdr_t, rhs_t = eq_split
                        # Header has no parameter binders `(x : T)` (just `def name [: Nat|Int|Bool]`)
                        has_param_binder = any(t in ("(", "{", "[") for t in hdr_t)
                        if not has_param_binder:
                            rhs_clean = _strip_outer_parens(rhs_t)
                            if (
                                _eval_ground_int_expr(rhs_clean) is not None
                                or rhs_clean in (["true"], ["false"])
                            ):
                                is_scalar_literal_const = True
                is_computational = is_recursive or any(
                    t in ("flatMap", "filterMap", "foldl", "foldr", "List.range", "List.finRange")
                    or t.endswith((".flatMap", ".filterMap", ".foldl", ".foldr"))
                    for t in block_toks
                )
                is_prop_def = (": Prop" in block_text) or ("-> Prop" in block_text) or ("→ Prop" in block_text)
                if is_prop_def:
                    custom_prop_defs.add(nm)
                    custom_prop_defs.add(qual)
                info = {
                    "kind": kind,
                    "name": nm,
                    "qualified_name": qual,
                    "line": idx + 1,
                    "is_recursive": is_recursive,
                    "is_computational": is_computational,
                    "is_flat_match_table": is_flat_match_table,
                    "is_scalar_literal_const": is_scalar_literal_const,
                    "is_prop_def": is_prop_def,
                    "block_text": block_text,
                    "block_toks": set(block_toks[2:]),
                }
                user_defs[nm] = info
                user_defs[qual] = info

    # Propagate is_computational transitively across module defs (fixed point)
    changed = True
    while changed:
        changed = False
        for info in list(user_defs.values()):
            if info["is_computational"]:
                continue
            for tok_ref in info["block_toks"]:
                ref_info = user_defs.get(tok_ref) or user_defs.get(tok_ref.split(".", 1)[0])
                if ref_info is not None and ref_info["is_computational"]:
                    info["is_computational"] = True
                    changed = True
                    break

    # Scan whole module tokens for module-level escapes like `implemented_by`, `run_cmd`, `elab`
    mod_toks = tokenize_clean_lean(cleaned)
    for tok in mod_toks:
        if tok.text in ("implemented_by", "extern", "run_cmd", "elab", "addDecl", "Lean.ofReduceBool", "Lean.trustCompiler", "sorryAx"):
            if tok.text not in module_escapes:
                module_escapes.append(tok.text)

    return {
        "imports": imports,
        "disallowed_imports": sorted(set(disallowed_imports)),
        "forbidden_options": sorted(set(forbidden_options)),
        "module_escapes": sorted(set(module_escapes)),
        "user_defs": user_defs,
        "custom_prop_defs": sorted(custom_prop_defs),
        "has_concrete_witness": has_concrete_witness,
    }


def extract_theorem_blocks(source: str) -> list[dict[str, Any]]:
    """Extract all top-level ``theorem`` and ``lemma`` declarations with exact spans."""
    cleaned = strip_lean_comments_and_strings(source, strict_unclosed=False)
    raw_lines = source.splitlines(keepends=True)
    clean_lines = cleaned.splitlines(keepends=True)

    line_offsets: list[int] = []
    pos = 0
    for ln in raw_lines:
        line_offsets.append(pos)
        pos += len(ln)
    line_offsets.append(len(source))

    decl_starts: list[int] = []
    for idx, cln in enumerate(clean_lines):
        stripped = cln.strip()
        indent = len(cln) - len(cln.lstrip(" \t"))
        if _is_top_level_decl_line(stripped, indent):
            decl_starts.append(idx)

    scope_stack: list[tuple[str, str]] = []
    mutual_depth = 0
    extracted: list[dict[str, Any]] = []

    for pos_idx, line_idx in enumerate(decl_starts):
        cln = clean_lines[line_idx].strip()
        if cln.startswith("namespace "):
            nsm = _NS_RE.match(cln)
            if nsm is not None:
                scope_stack.append(("namespace", nsm.group(1)))
            continue
        if cln == "section" or cln.startswith("section "):
            secm = _SEC_RE.match(cln)
            scope_stack.append(("section", (secm.group(1) or "") if secm else ""))
            continue
        if cln == "mutual":
            scope_stack.append(("mutual", ""))
            mutual_depth += 1
            continue
        if cln == "end" or cln.startswith("end "):
            em = _END_RE.match(cln)
            end_name = (em.group(1) or "") if em else ""
            if scope_stack:
                kind, nm = scope_stack.pop()
                if kind == "mutual":
                    mutual_depth = max(0, mutual_depth - 1)
                elif end_name and nm and end_name != nm:
                    while scope_stack and scope_stack[-1][1] != end_name:
                        pk, _ = scope_stack.pop()
                        if pk == "mutual":
                            mutual_depth = max(0, mutual_depth - 1)
                    if scope_stack and scope_stack[-1][1] == end_name:
                        scope_stack.pop()
            continue

        tm = _THEOREM_LINE_RE.match(cln)
        if tm is None or mutual_depth > 0:
            continue

        decl_kind = tm.group(1)
        local_name = tm.group(2)
        is_private = bool(re.match(r"^(?:@\[[^\]]*\]\s*)*private\b", cln))

        next_line_idx = decl_starts[pos_idx + 1] if pos_idx + 1 < len(decl_starts) else len(clean_lines)
        end_line_idx = next_line_idx
        while end_line_idx > line_idx + 1 and clean_lines[end_line_idx - 1].strip() == "":
            end_line_idx -= 1

        # Include immediately preceding `set_option ... in` lines in decl_start_char context check
        preceding_options: list[str] = []
        scan_back = line_idx - 1
        while scan_back >= 0:
            prev_s = clean_lines[scan_back].strip()
            if not prev_s:
                scan_back -= 1
                continue
            om = _SET_OPT_RE.match(prev_s)
            if om is not None and prev_s.endswith(" in"):
                preceding_options.append(om.group(1))
                scan_back -= 1
                continue
            break

        decl_start = line_offsets[line_idx]
        decl_end = line_offsets[end_line_idx]
        raw_block = source[decl_start:decl_end]
        clean_block = cleaned[decl_start:decl_end]

        split_off = _find_proof_split_offset(clean_block)
        if split_off is None:
            statement_sig = raw_block.rstrip()
            proof_body = ""
            clean_sig = clean_block.rstrip()
            clean_proof = ""
        else:
            statement_sig = raw_block[:split_off].rstrip()
            clean_sig = clean_block[:split_off].rstrip()
            if raw_block[split_off : split_off + 1] == "|":
                bar_start = raw_block.rfind("\n", 0, split_off) + 1
                proof_body = raw_block[bar_start:].rstrip()
                clean_proof = clean_block[bar_start:].rstrip()
            else:
                proof_body = raw_block[split_off:].strip()
                clean_proof = clean_block[split_off:].strip()

        active_ns = [nm for kind, nm in scope_stack if kind == "namespace" and nm]
        qualified_name = ".".join(active_ns + [local_name]) if active_ns else local_name
        norm_header, norm_anon = normalize_statement_signature(statement_sig)
        try:
            alpha_canon = canonicalize_lean_signature_alpha(statement_sig)
            alpha_sha = sha256_text(alpha_canon)
        except ClassifierError:
            alpha_canon = norm_anon
            alpha_sha = sha256_text(norm_anon)

        extracted.append(
            {
                "decl_kind": decl_kind,
                "theorem_name": local_name,
                "qualified_name": qualified_name,
                "is_private": is_private,
                "line_number": line_idx + 1,
                "decl_start_char": decl_start,
                "context_prefix_sha256": sha256_text(source[:decl_start]),
                "statement_signature": statement_sig,
                "proof_body": proof_body,
                "clean_sig": clean_sig,
                "clean_proof": clean_proof,
                "preceding_options": preceding_options,
                "exact_header_sha256": sha256_text(norm_header),
                "normalized_statement_sha256": sha256_text(norm_anon),
                "alpha_canonical_statement_sha256": alpha_sha,
            }
        )

    return extracted


# ---------------------------------------------------------------------------
# Signature AST Decomposition & Per-Theorem Classification
# ---------------------------------------------------------------------------

def _is_prop_type_tokens(
    ty: list[str],
    prop_vars: set[str],
    prop_pred_vars: set[str],
    custom_prop_defs: set[str],
) -> bool:
    ty = _strip_outer_parens(ty)
    if not ty:
        return False
    if ty[0] in ("∀", "forall", "∃", "exists", "¬", "Not", "False", "True"):
        return True
    if any(t in PROP_RELATION_OPS for t in ty):
        return True
    if ty[0] in prop_vars or ty[0] in prop_pred_vars or ty[0] in custom_prop_defs:
        return True
    if ty[0] in EMPTY_OR_FALSE_HEADS:
        return True
    if ty == ["Fin", "0"]:
        return True
    # Check arrow returning Prop at top level
    arrow = _split_top_binary(ty, ("→", "->"))
    if arrow is not None:
        _, _, rhs = arrow
        if _strip_outer_parens(rhs) == ["Prop"]:
            return False  # This is a predicate type `T → Prop`, NOT a proof hypothesis!
        return _is_prop_type_tokens(rhs, prop_vars, prop_pred_vars, custom_prop_defs)
    return False


def _is_predicate_param_type(ty: list[str]) -> bool:
    """True for abstract predicate/Prop parameters like ``Prop``, ``T → Prop``, ``T → T → Prop``."""
    ty = _strip_outer_parens(ty)
    if ty == ["Prop"]:
        return True
    arrow = _split_top_binary(ty, ("→", "->"))
    if arrow is not None:
        _, _, rhs = arrow
        return _is_predicate_param_type(rhs)
    return False


def _split_conjuncts(expr: list[str]) -> list[list[str]]:
    expr = _strip_outer_parens(expr)
    parts = _split_top_by_any(expr, frozenset({"∧", "/\\"}))
    out: list[list[str]] = []
    for seg, _ in parts:
        seg = _strip_outer_parens(seg)
        if seg:
            out.append(seg)
    return out


def _decompose_signature(
    clean_sig: str,
    custom_prop_defs: set[str],
) -> dict[str, Any]:
    """Parse theorem signature into data binders, predicate params, prop hypotheses, and conclusion."""
    toks = [t.text for t in tokenize_clean_lean(clean_sig)]
    i = 0
    while i + 1 < len(toks) and toks[i] == "@" and toks[i + 1] == "[":
        i = _sig_match_close(toks, i + 1) + 1
    while i < len(toks) and toks[i] in _MODIFIERS:
        i += 1
    if i < len(toks) and toks[i] in ("theorem", "lemma"):
        i += 2  # skip keyword + name
        if i + 1 < len(toks) and toks[i] == "." and toks[i + 1] == "{":
            i = _sig_match_close(toks, i + 1) + 1

    data_binders: list[tuple[str, list[str]]] = []
    prop_vars: set[str] = set()
    prop_pred_vars: set[str] = set()
    prop_hyps: list[tuple[str | None, list[str]]] = []
    empty_type_binders: list[tuple[str, list[str]]] = []

    def _record_binder_names_and_type(names: list[str], ty: list[str]) -> None:
        ty_s = _strip_outer_parens(ty)
        if _is_predicate_param_type(ty_s):
            for nm in names:
                if ty_s == ["Prop"]:
                    prop_vars.add(nm)
                else:
                    prop_pred_vars.add(nm)
            return
        if ty_s and (ty_s[0] in EMPTY_OR_FALSE_HEADS or ty_s == ["Fin", "0"]):
            for nm in names:
                empty_type_binders.append((nm, ty_s))
                prop_hyps.append((nm, ty_s))
            return
        if _is_prop_type_tokens(ty_s, prop_vars, prop_pred_vars, custom_prop_defs):
            for nm in names:
                prop_hyps.append((nm, ty_s))
            return
        for nm in names:
            data_binders.append((nm, ty_s))

    # Consume header binder groups `(x y : T)`, `{x : T}`, `[Inst]`, `⦃x : T⦄`
    while i < len(toks) and toks[i] in ("(", "{", "⦃", "["):
        m = _sig_match_close(toks, i)
        inner = toks[i + 1 : m]
        split = _sig_split_top(inner, ":")
        if split is not None:
            lhs, rhs = split
            names = [t for t in lhs if _is_id_start(t[0])]
            _record_binder_names_and_type(names or ["_"], rhs)
        i = m + 1

    # Expect top-level `:` separating header from proposition body
    if i < len(toks) and toks[i] == ":":
        body = toks[i + 1 :]
    else:
        body = toks[i:]

    # Peel leading `∀ ... ,` / `forall ... ,` and leading `P → Q` / `(x : T) → Q`
    peeled = _strip_outer_parens(body)
    guard_iters = 0
    while peeled and guard_iters < 64:
        guard_iters += 1
        # Peel `∀ binders, rest`
        if peeled[0] in ("∀", "forall", "Π"):
            comma_idx = _sig_find_boundary(peeled, 1, (",",))
            if comma_idx < len(peeled) and peeled[comma_idx] == ",":
                spec = peeled[1:comma_idx]
                p = 0
                while p < len(spec):
                    if spec[p] in ("(", "{", "⦃", "["):
                        m = _sig_match_close(spec, p)
                        inner = spec[p + 1 : m]
                        sp = _sig_split_top(inner, ":")
                        if sp is not None:
                            names = [t for t in sp[0] if _is_id_start(t[0])]
                            _record_binder_names_and_type(names or ["_"], sp[1])
                        p = m + 1
                    else:
                        sp = _sig_split_top(spec[p:], ":")
                        if sp is not None:
                            names = [t for t in sp[0] if _is_id_start(t[0])]
                            _record_binder_names_and_type(names or ["_"], sp[1])
                        else:
                            for nm in spec[p:]:
                                if _is_id_start(nm[0]):
                                    data_binders.append((nm, ["_"]))
                        break
                peeled = _strip_outer_parens(peeled[comma_idx + 1 :])
                continue

        # Peel top-level arrow `lhs → rhs` or `lhs -> rhs`
        arrow = _split_top_binary(peeled, ("→", "->"))
        if arrow is not None:
            lhs, _, rhs = arrow
            lhs_s = _strip_outer_parens(lhs)
            # Dependent binder arrow `(x : T) -> ...` or `{n : Nat} -> ...`
            if lhs and lhs[0] in ("(", "{", "⦃", "[") and _sig_match_close(lhs, 0) == len(lhs) - 1:
                sp = _sig_split_top(lhs[1:-1], ":")
                if sp is not None:
                    names = [t for t in sp[0] if _is_id_start(t[0])]
                    _record_binder_names_and_type(names or ["_"], sp[1])
                    peeled = _strip_outer_parens(rhs)
                    continue
            if _is_prop_type_tokens(lhs_s, prop_vars, prop_pred_vars, custom_prop_defs):
                prop_hyps.append((None, lhs_s))
            else:
                data_binders.append(("_", lhs_s))
            peeled = _strip_outer_parens(rhs)
            continue
        break

    # Peel leading `let x := expr` definitions inside statement body (e.g. D_4 K_4 theorems)
    let_names: set[str] = set()
    # Clean `let x := expr` blocks if conclusion starts with `let`
    while peeled and peeled[0] == "let":
        # Find next `;` or top-level line-bound expression after `:=`
        eq_idx = _sig_find_boundary(peeled, 1, (":=",))
        if eq_idx < len(peeled):
            if eq_idx >= 2 and _is_id_start(peeled[1][0]):
                let_names.add(peeled[1])
            # Advance past `let` only when `let` is terminated by `;` or another `let`
            # For layout-delimited `let` blocks in Lean, keep the full conclusion tokens intact
            # so references to `T0`, `P1`, etc. remain visible.
        break

    return {
        "data_binders": data_binders,
        "prop_vars": prop_vars,
        "prop_pred_vars": prop_pred_vars,
        "prop_hyps": prop_hyps,
        "empty_type_binders": empty_type_binders,
        "conclusion": peeled,
        "let_names": let_names,
    }


def _eval_ground_rational_expr(toks: list[str]) -> Fraction | None:
    """Exact rational evaluator for closed field expressions like ``1 / 4`` or ``-3 / 2``."""
    toks = _strip_outer_parens(toks)
    if not toks:
        return None
    depth = 0
    for i, t in enumerate(toks):
        if t in OPEN_TO_CLOSE:
            depth += 1
        elif t in CLOSE_BRACKETS:
            depth = max(0, depth - 1)
        elif depth == 0 and t == ":":
            return _eval_ground_rational_expr(toks[:i])
    depth = 0
    for i in range(len(toks) - 1, -1, -1):
        t = toks[i]
        if t in CLOSE_BRACKETS:
            depth += 1
        elif t in OPEN_TO_CLOSE:
            depth = max(0, depth - 1)
        elif depth == 0 and t in ("+", "-") and i > 0 and toks[i - 1] not in ("+", "-", "*", "/", "%", "^", "("):
            lv = _eval_ground_rational_expr(toks[:i])
            rv = _eval_ground_rational_expr(toks[i + 1 :])
            if lv is None or rv is None:
                return None
            return lv + rv if t == "+" else lv - rv
    depth = 0
    for i in range(len(toks) - 1, -1, -1):
        t = toks[i]
        if t in CLOSE_BRACKETS:
            depth += 1
        elif t in OPEN_TO_CLOSE:
            depth = max(0, depth - 1)
        elif depth == 0 and t in ("*", "/") and i > 0:
            lv = _eval_ground_rational_expr(toks[:i])
            rv = _eval_ground_rational_expr(toks[i + 1 :])
            if lv is None or rv is None:
                return None
            if t == "*":
                return lv * rv
            if rv == 0:
                return Fraction(0, 1)
            return lv / rv
    if toks[0] == "-" and len(toks) >= 2:
        rv = _eval_ground_rational_expr(toks[1:])
        return None if rv is None else -rv
    if len(toks) == 1:
        raw = toks[0].replace("_", "")
        if raw.isdigit():
            return Fraction(int(raw), 1)
    return None


def _check_contradictory_hypotheses(
    data_binders: list[tuple[str, list[str]]],
    prop_hyps: list[tuple[str | None, list[str]]],
    empty_type_binders: list[tuple[str, list[str]]],
) -> str | None:
    """Return contradiction detail string if hypotheses are provably unsatisfiable, else None.

    Uses discrete integer bounds ONLY for variables explicitly typed ``Nat`` or ``Int``,
    and exact rational (``Fraction``) open/closed interval bounds for ordered-field /
    generic variables (so ``{x : F} (hx : 0 < x) (hzone : x ≤ 1 / 4)`` is properly
    recognized as satisfiable while ``0 < x ∧ x ≤ 0`` is rejected).
    """
    if empty_type_binders:
        nm, ty = empty_type_binders[0]
        return f"empty_type_binder:{nm}:{' '.join(ty)}"

    nat_vars: set[str] = {nm for nm, ty in data_binders if ty == ["Nat"]}
    int_vars: set[str] = {nm for nm, ty in data_binders if ty in (["Nat"], ["Int"])}
    all_conjuncts: list[list[str]] = []
    for _, h_toks in prop_hyps:
        all_conjuncts.extend(_split_conjuncts(h_toks))

    pos_atoms: set[tuple[str, ...]] = set()
    neg_atoms: set[tuple[str, ...]] = set()
    # Map expr_key -> [lo: Fraction|None, lo_strict: bool, hi: Fraction|None, hi_strict: bool, ne_vals: set[Fraction], is_discrete: bool]
    bounds: dict[tuple[str, ...], list[Any]] = {}
    strict_lt_edges: set[tuple[tuple[str, ...], tuple[str, ...]]] = set()
    le_edges: set[tuple[tuple[str, ...], tuple[str, ...]]] = set()

    def _is_discrete_expr(ekey: tuple[str, ...]) -> bool:
        return len(ekey) == 1 and ekey[0] in int_vars

    def _get_bounds(ekey: tuple[str, ...]) -> list[Any]:
        if ekey not in bounds:
            is_nat = len(ekey) == 1 and ekey[0] in nat_vars
            is_disc = _is_discrete_expr(ekey)
            lo = Fraction(0, 1) if is_nat else None
            bounds[ekey] = [lo, False, None, False, set(), is_disc]
        return bounds[ekey]

    def _tighten_lo(ekey: tuple[str, ...], val: Fraction, strict: bool) -> None:
        b = _get_bounds(ekey)
        if b[5] and strict and val.denominator == 1:
            val = val + 1
            strict = False
        cur_lo, cur_strict = b[0], b[1]
        if cur_lo is None or val > cur_lo:
            b[0], b[1] = val, strict
        elif val == cur_lo and strict:
            b[1] = True

    def _tighten_hi(ekey: tuple[str, ...], val: Fraction, strict: bool) -> None:
        b = _get_bounds(ekey)
        if b[5] and strict and val.denominator == 1:
            val = val - 1
            strict = False
        cur_hi, cur_strict = b[2], b[3]
        if cur_hi is None or val < cur_hi:
            b[2], b[3] = val, strict
        elif val == cur_hi and strict:
            b[3] = True

    for conj in all_conjuncts:
        c = _strip_outer_parens(conj)
        if not c:
            continue
        if c[0] in EMPTY_OR_FALSE_HEADS or c == ["Fin", "0"]:
            return f"direct_false_hyp:{' '.join(c)}"

        # Ground comparison evaluation
        gval = _eval_ground_comparison(c)
        if gval is False:
            return f"false_ground_hyp:{' '.join(c)}"

        # Negation `¬ P` / `Not P`
        if c[0] in ("¬", "Not") and len(c) >= 2:
            inner = tuple(_strip_outer_parens(c[1:]))
            if inner == ("True",):
                return "negated_true_hyp"
            neg_atoms.add(inner)
        else:
            pos_atoms.add(tuple(c))

        rel = _split_top_binary(c, ("=", "≠", "!=", "<", "≤", "<=", ">", "≥", ">="))
        if rel is None:
            continue
        lhs = _strip_outer_parens(rel[0])
        op = rel[1]
        rhs = _strip_outer_parens(rel[2])
        lk = tuple(lhs)
        rk = tuple(rhs)

        # Irreflexive contradiction: x ≠ x, x < x, x > x
        if lk == rk and op in ("≠", "!=", "<", ">"):
            return f"irreflexive_hyp:{' '.join(c)}"

        # Nat positive-offset zero contradiction: `n + k = 0` or `k + n = 0` with `n : Nat` and `k > 0`
        if op == "=":
            for side_expr, zero_side in ((lhs, rhs), (rhs, lhs)):
                if _eval_ground_int_expr(zero_side) == 0:
                    add_sp = _split_top_binary(side_expr, ("+",))
                    if add_sp is not None:
                        a_l, _, a_r = add_sp
                        a_l = _strip_outer_parens(a_l)
                        a_r = _strip_outer_parens(a_r)
                        val_r = _eval_ground_int_expr(a_r)
                        val_l = _eval_ground_int_expr(a_l)
                        if len(a_l) == 1 and a_l[0] in nat_vars and val_r is not None and val_r > 0:
                            return f"nat_pos_offset_zero:{' '.join(c)}"
                        if len(a_r) == 1 and a_r[0] in nat_vars and val_l is not None and val_l > 0:
                            return f"nat_pos_offset_zero:{' '.join(c)}"

        # Record eq/neq pair contradictions
        if op == "=":
            pos_atoms.add(("=", lk, rk))
            pos_atoms.add(("=", rk, lk))
        elif op in ("≠", "!="):
            neg_atoms.add(("=", lk, rk))
            neg_atoms.add(("=", rk, lk))
        elif op == "<":
            strict_lt_edges.add((lk, rk))
            le_edges.add((lk, rk))
        elif op in ("≤", "<="):
            le_edges.add((lk, rk))
        elif op == ">":
            strict_lt_edges.add((rk, lk))
            le_edges.add((rk, lk))
        elif op in ("≥", ">="):
            le_edges.add((rk, lk))

        # Exact bound extraction (discrete int for Nat/Int, exact Fraction for ordered fields)
        lv_q = Fraction(_eval_ground_int_expr(lhs), 1) if (_is_discrete_expr(rk) and _eval_ground_int_expr(lhs) is not None) else _eval_ground_rational_expr(lhs)
        rv_q = Fraction(_eval_ground_int_expr(rhs), 1) if (_is_discrete_expr(lk) and _eval_ground_int_expr(rhs) is not None) else _eval_ground_rational_expr(rhs)
        if lv_q is None and rv_q is not None:
            if op == "=":
                _tighten_lo(lk, rv_q, False)
                _tighten_hi(lk, rv_q, False)
            elif op in ("≠", "!="):
                _get_bounds(lk)[4].add(rv_q)
            elif op == "<":
                _tighten_hi(lk, rv_q, True)
            elif op in ("≤", "<="):
                _tighten_hi(lk, rv_q, False)
            elif op == ">":
                _tighten_lo(lk, rv_q, True)
            elif op in ("≥", ">="):
                _tighten_lo(lk, rv_q, False)
        elif lv_q is not None and rv_q is None:
            if op == "=":
                _tighten_lo(rk, lv_q, False)
                _tighten_hi(rk, lv_q, False)
            elif op in ("≠", "!="):
                _get_bounds(rk)[4].add(lv_q)
            elif op == "<":
                _tighten_lo(rk, lv_q, True)
            elif op in ("≤", "<="):
                _tighten_lo(rk, lv_q, False)
            elif op == ">":
                _tighten_hi(rk, lv_q, True)
            elif op in ("≥", ">="):
                _tighten_hi(rk, lv_q, False)

    both = pos_atoms.intersection(neg_atoms)
    if both:
        return "contradictory_hyp_pair"

    for a, b in strict_lt_edges:
        if (b, a) in le_edges:
            return "contradictory_order_cycle"

    for ekey, (lo, lo_s, hi, hi_s, ne_vals, _is_disc) in bounds.items():
        if lo is not None and hi is not None:
            if lo > hi:
                return f"empty_interval:{' '.join(ekey)}:[{lo},{hi}]"
            if lo == hi and (lo_s or hi_s):
                return f"empty_open_interval:{' '.join(ekey)}:{lo}"
            if lo == hi and lo in ne_vals:
                return f"excluded_singleton:{' '.join(ekey)}={lo}"

    return None


def _is_trivial_tautology(
    conclusion: list[str],
    prop_hyps: list[tuple[str | None, list[str]]],
    proof_tokens: list[str],
) -> str | None:
    """Detect True/True.intro, syntactic reflexivity, hyp-copy, and 1-step identity laws."""
    c = _strip_outer_parens(conclusion)
    if not c:
        return None
    conjs = _split_conjuncts(c)
    if conjs and all(_strip_outer_parens(x) == ["True"] for x in conjs):
        return "conclusion_is_True"

    # Proof body is solely `:= True.intro` / `:= trivial` / `:= by trivial`
    pt = _strip_proof_prefix(proof_tokens)
    if pt in (["True.intro"], ["trivial"], ["by", "trivial"], ["by", "exact", "True.intro"]):
        return "trivial_True_proof"

    # Syntactic reflexivity: `e = e`, `e ↔ e`, `e ≤ e`, `e ≥ e`
    rel = _split_top_binary(c, ("=", "↔", "<->", "≤", "<=", "≥", ">="))
    if rel is not None:
        lhs = _strip_outer_parens(rel[0])
        op = rel[1]
        rhs = _strip_outer_parens(rel[2])
        if lhs == rhs:
            return f"syntactic_reflexive_{op}"
        if op == "=":
            if _normalize_identity_expr(lhs) == _normalize_identity_expr(rhs):
                return "algebraic_identity_law_tautology"

    # Conclusion matches a hypothesis conjunct directly (P → P, A ∧ B → A)
    hyp_conj_set: set[tuple[str, ...]] = set()
    hyp_names: set[str] = set()
    for nm, h_toks in prop_hyps:
        if nm:
            hyp_names.add(nm)
        for hc in _split_conjuncts(h_toks):
            hyp_conj_set.add(tuple(_strip_outer_parens(hc)))
    if tuple(c) in hyp_conj_set:
        return "conclusion_repeats_hypothesis"

    # Disjunction directly satisfied by a hypothesis: `A → A ∨ B`
    disj_parts = _split_top_by_any(c, frozenset({"∨", "\\/"}))
    if len(disj_parts) >= 2:
        for seg, _ in disj_parts:
            if tuple(_strip_outer_parens(seg)) in hyp_conj_set:
                return "disjunction_repeats_hypothesis"

    # Direct trivial projection proof body (`:= h`, `:= h.1`, `:= h.left`, `:= fun h => h`)
    if len(pt) == 1 and (pt[0] in hyp_names or pt[0].split(".", 1)[0] in hyp_names):
        return "direct_hypothesis_projection_proof"
    if pt == ["id"]:
        return "identity_function_proof"

    return None


def _strip_proof_prefix(proof_tokens: list[str]) -> list[str]:
    if proof_tokens and proof_tokens[0] == ":=":
        return proof_tokens[1:]
    return list(proof_tokens)


def _is_ground_numeric_tautology(
    data_binders: list[tuple[str, list[str]]],
    prop_hyps: list[tuple[str | None, list[str]]],
    conclusion: list[str],
    user_defs: dict[str, dict[str, Any]],
) -> bool:
    """True iff theorem has 0 binders/quantifiers/hyps and uses ONLY built-in numeric/bool
    literals and operators (zero references to user-defined mathematical definitions).
    """
    if data_binders or prop_hyps:
        return False
    c = _strip_outer_parens(conclusion)
    if not c:
        return False
    # Any inner universal/existential quantifier disqualifies ground-numeric status
    if any(t in ("∀", "forall", "Π", "∃", "exists") for t in c):
        return False

    # Must contain at least one numeric or boolean literal
    has_literal = False
    for t in c:
        if t in ("true", "false") or (t[0].isdigit()):
            has_literal = True
            continue
        if t in OPEN_TO_CLOSE or t in CLOSE_BRACKETS or t in _SINGLE_CHAR_SYMS or t in _MULTI_CHAR_OPS:
            continue
        if t in BUILTIN_GROUND_SYMBOLS:
            continue
        # Check if token references any user-defined symbol (or external non-builtin symbol)
        head = t.split(".", 1)[0]
        udef = user_defs.get(t) or user_defs.get(head)
        if udef is not None:
            # Scalar literal constants (`def prCount := 1960`) still count as ground arithmetic!
            if udef.get("is_scalar_literal_const", False):
                has_literal = True
                continue
            return False
        # Any other unknown non-builtin identifier -> conservative False (not pure literal)
        return False

    return has_literal


def _is_pure_rfl_proof(pt: list[str]) -> bool:
    """True iff proof body consists solely of rfl / Eq.refl / Iff.rfl / tuple of rfl."""
    if not pt:
        return False
    if pt in (
        ["rfl"],
        ["by", "rfl"],
        ["Iff.rfl"],
        ["by", "exact", "rfl"],
        ["Eq.refl", "_"],
        ["by", "exact", "Eq.refl", "_"],
    ):
        return True
    # Tuple of rfls: `⟨rfl, rfl⟩` or `⟨rfl, rfl, rfl, rfl⟩`
    if pt[0] == "⟨" and pt[-1] == "⟩":
        inner = [t for t in pt[1:-1] if t != ","]
        if inner and all(t in ("rfl", "Iff.rfl", "True.intro", "trivial") for t in inner):
            return True
    # `And.intro rfl rfl`
    if all(t in ("And.intro", "rfl", "Iff.rfl", "True.intro", "(", ")") for t in pt) and "rfl" in pt:
        return True
    return False


def _is_definitional_only_wrapper(
    data_binders: list[tuple[str, list[str]]],
    conclusion: list[str],
    proof_tokens: list[str],
    user_defs: dict[str, dict[str, Any]],
    known_theorems: set[str],
) -> str | None:
    """Detect bare rfl closed lookup wrappers, non-recursive def restatements, and 1-ident aliases."""
    pt = _strip_proof_prefix(proof_tokens)
    if not pt:
        return None

    # Single-identifier alias wrapper: `theorem foo := bar` where `bar` is another theorem
    if len(pt) == 1 and pt[0] in known_theorems:
        return f"theorem_alias_wrapper:{pt[0]}"

    if not _is_pure_rfl_proof(pt):
        return None

    c = _strip_outer_parens(conclusion)
    # Check referenced user definitions
    ref_defs: list[dict[str, Any]] = []
    for t in c:
        if t in user_defs:
            ref_defs.append(user_defs[t])
        elif "." in t and t.split(".", 1)[0] in user_defs:
            ref_defs.append(user_defs[t.split(".", 1)[0]])

    # Closed (0-binder) pure-rfl evaluation of flat match/table lookup (e.g. nfixE6 1 = 0 ∧ nfixE6 6 = 0 := ⟨rfl, rfl⟩)
    # Allows genuine finite computational kernel certificates over recursive/foldl/flatMap definitions!
    if not data_binders and not any(t in ("∀", "forall", "∃", "exists") for t in c):
        if not ref_defs or all(not d.get("is_computational", d["is_recursive"]) for d in ref_defs):
            return "closed_definitional_lookup_rfl"

    # Quantified bare-rfl with zero recursive/computational defs (pure 1-step def unfolding / identity)
    if ref_defs and all(not d.get("is_computational", d["is_recursive"]) for d in ref_defs):
        return "nonrecursive_def_unfolding_rfl"
    if not ref_defs:
        return "builtin_definitional_rfl"

    return None


def _is_unreferenced_existential_shell(
    conclusion: list[str],
    user_defs: dict[str, dict[str, Any]],
) -> str | None:
    """Detect ``∃ _ : T, P``, ``∃ x, P`` with ``x`` unused in ``P``, or trivial existential body."""
    c = _strip_outer_parens(conclusion)
    if not c or c[0] not in ("∃", "exists"):
        return None
    comma_idx = _sig_find_boundary(c, 1, (",",))
    if comma_idx >= len(c) or c[comma_idx] != ",":
        return None
    spec = c[1:comma_idx]
    body = _strip_outer_parens(c[comma_idx + 1 :])

    # Extract existential bound variable names
    bound_names: list[str] = []
    p = 0
    while p < len(spec):
        if spec[p] in ("(", "{", "⦃"):
            m = _sig_match_close(spec, p)
            inner = spec[p + 1 : m]
            sp = _sig_split_top(inner, ":")
            lhs = sp[0] if sp is not None else inner
            bound_names.extend(t for t in lhs if _is_id_start(t[0]))
            p = m + 1
        else:
            sp = _sig_split_top(spec[p:], ":")
            lhs = sp[0] if sp is not None else spec[p:]
            bound_names.extend(t for t in lhs if _is_id_start(t[0]))
            break

    if not bound_names or all(nm == "_" for nm in bound_names):
        return "wildcard_existential_binder"

    # Check if every named bound variable is unused in body
    body_heads = {t.split(".", 1)[0] for t in body}
    used = [nm for nm in bound_names if nm != "_" and (nm in body or nm in body_heads)]
    if not used:
        return f"unreferenced_existential_var:{','.join(bound_names)}"

    # Check if existential body is itself trivial (`True`, `x = x`, `x + 0 = x`), ground numeric,
    # or a trivial bare-constant witness `x = <literal>` / `<literal> = x` with zero user predicates.
    triv = _is_trivial_tautology(body, [], [])
    if triv is not None:
        return f"trivial_existential_body:{triv}"
    if _is_ground_numeric_tautology([], [], body, user_defs):
        return "ground_numeric_existential_body"
    rel = _split_top_binary(body, ("=",))
    if rel is not None:
        bl = _strip_outer_parens(rel[0])
        br = _strip_outer_parens(rel[2])
        if (len(bl) == 1 and bl[0] in bound_names and (_eval_ground_int_expr(br) is not None or br in (["true"], ["false"]))) or (
            len(br) == 1 and br[0] in bound_names and (_eval_ground_int_expr(bl) is not None or bl in (["true"], ["false"]))
        ):
            return "trivial_constant_witness_existential"

    return None


def _is_uninstantiated_predicate_shell(
    prop_vars: set[str],
    prop_pred_vars: set[str],
    prop_hyps: list[tuple[str | None, list[str]]],
    conclusion: list[str],
) -> str | None:
    """Detect abstract ``Prop`` predicate hypotheses that never appear in the conclusion
    (P536 statement-nontriviality concept: unreferenced abstract Prop assumptions mask vacuity).
    """
    abstract_preds = prop_vars.union(prop_pred_vars)
    if not abstract_preds or not prop_hyps:
        return None
    concl_heads = {t.split(".", 1)[0] for t in conclusion}
    concl_set = set(conclusion).union(concl_heads)

    for pred in sorted(abstract_preds):
        used_in_hyp = any(pred in h_toks or pred in {t.split(".", 1)[0] for t in h_toks} for _, h_toks in prop_hyps)
        used_in_concl = pred in concl_set
        if used_in_hyp and not used_in_concl:
            return f"unreferenced_abstract_prop_hyp:{pred}"
    return None


def classify_lean_source(
    source: str,
    *,
    allowed_local_prefixes: tuple[str, ...] = (),
    source_repo: str = "",
    rel_path: str = "",
) -> dict[str, Any]:
    """Run the full filename-agnostic AST non-vacuity classifier on a Lean 4 source file.

    Returns exact counts, exact-``Fraction`` accept/reject rates, module-level diagnostics,
    and per-theorem classification records.
    """
    require_ok(type(source) is str, "ERR_TYPE", "source must be str")
    preamble = audit_module_preamble(source, allowed_local_prefixes=allowed_local_prefixes)
    theorems = extract_theorem_blocks(source)

    user_defs = preamble["user_defs"]
    custom_prop_defs = set(preamble["custom_prop_defs"])
    known_theorem_names: set[str] = set()
    for t in theorems:
        known_theorem_names.add(t["theorem_name"])
        known_theorem_names.add(t["qualified_name"])

    results: list[dict[str, Any]] = []
    reason_counts: Counter[str] = Counter()
    accepted_count = 0
    rejected_count = 0

    for thm in theorems:
        reasons: list[str] = []
        details: dict[str, str] = {}

        # 1. Pure-Init import check
        if preamble["disallowed_imports"]:
            reasons.append("NON_PURE_INIT_IMPORT")
            details["NON_PURE_INIT_IMPORT"] = ",".join(preamble["disallowed_imports"])

        # 2. Forbidden escapes (module-level, preceding options, theorem signature/proof)
        sig_toks = [t.text for t in tokenize_clean_lean(thm["clean_sig"])]
        proof_toks = [t.text for t in tokenize_clean_lean(thm["clean_proof"])]
        all_thm_toks = sig_toks + proof_toks
        esc_hits = sorted(
            {
                t
                for t in all_thm_toks
                if t in FORBIDDEN_ESCAPE_TOKENS or t.split(".")[-1] in FORBIDDEN_ESCAPE_TOKENS
            }
        )
        bad_opts = [opt for opt in thm["preceding_options"] if opt not in ALLOWED_SET_OPTIONS]
        if preamble["module_escapes"] or preamble["forbidden_options"] or esc_hits or bad_opts:
            reasons.append("FORBIDDEN_ESCAPE")
            all_esc = sorted(set(preamble["module_escapes"] + preamble["forbidden_options"] + esc_hits + bad_opts))
            details["FORBIDDEN_ESCAPE"] = ",".join(all_esc)

        # Decompose signature AST
        ast_sig = _decompose_signature(thm["clean_sig"], custom_prop_defs)
        data_binders = ast_sig["data_binders"]
        prop_hyps = ast_sig["prop_hyps"]
        conclusion = ast_sig["conclusion"]

        # 3. Contradictory hypothesis check
        contra = _check_contradictory_hypotheses(
            data_binders,
            prop_hyps,
            ast_sig["empty_type_binders"],
        )
        if contra is not None:
            reasons.append("CONTRADICTORY_HYPOTHESIS")
            details["CONTRADICTORY_HYPOTHESIS"] = contra

        # 4. Trivial tautology check
        triv = _is_trivial_tautology(conclusion, prop_hyps, proof_toks)
        if triv is not None:
            reasons.append("TRIVIAL_TAUTOLOGY")
            details["TRIVIAL_TAUTOLOGY"] = triv

        # 5. Ground numeric tautology check (catches TEP PR-seal & FKH literal arithmetic)
        if _is_ground_numeric_tautology(data_binders, prop_hyps, conclusion, user_defs):
            reasons.append("GROUND_NUMERIC_TAUTOLOGY")
            details["GROUND_NUMERIC_TAUTOLOGY"] = "zero_quantifier_literal_arithmetic"

        # 6. Definitional-only wrapper check
        def_wrap = _is_definitional_only_wrapper(
            data_binders,
            conclusion,
            proof_toks,
            user_defs,
            known_theorem_names - {thm["theorem_name"], thm["qualified_name"]},
        )
        if def_wrap is not None:
            reasons.append("DEFINITIONAL_ONLY_WRAPPER")
            details["DEFINITIONAL_ONLY_WRAPPER"] = def_wrap

        # 7. Unreferenced existential shell check
        ex_shell = _is_unreferenced_existential_shell(conclusion, user_defs)
        if ex_shell is not None:
            reasons.append("UNREFERENCED_EXISTENTIAL_SHELL")
            details["UNREFERENCED_EXISTENTIAL_SHELL"] = ex_shell

        # 8. Uninstantiated abstract predicate shell (P536 insight)
        pred_shell = _is_uninstantiated_predicate_shell(
            ast_sig["prop_vars"],
            ast_sig["prop_pred_vars"],
            prop_hyps,
            conclusion,
        )
        if pred_shell is not None:
            reasons.append("UNINSTANTIATED_PREDICATE_SHELL")
            details["UNINSTANTIATED_PREDICATE_SHELL"] = pred_shell

        # Missing proof body
        if not proof_toks:
            reasons.append("MISSING_PROOF_BODY")
            details["MISSING_PROOF_BODY"] = "no_proof_separator_found"

        reasons_sorted = sorted(set(reasons))
        status = "ACCEPT" if not reasons_sorted else "REJECT"
        if status == "ACCEPT":
            accepted_count += 1
        else:
            rejected_count += 1
            for r in reasons_sorted:
                reason_counts[r] += 1

        ref_user_syms = sorted(
            {
                t
                for t in conclusion
                if t in user_defs or (t.split(".", 1)[0] in user_defs)
            }
        )

        results.append(
            {
                "theorem_name": thm["theorem_name"],
                "qualified_name": thm["qualified_name"],
                "decl_kind": thm["decl_kind"],
                "is_private": thm["is_private"],
                "line_number": thm["line_number"],
                "decl_start_char": thm["decl_start_char"],
                "status": status,
                "reasons": reasons_sorted,
                "reason_details": details,
                "features": {
                    "data_binder_count": len(data_binders),
                    "prop_hyp_count": len(prop_hyps),
                    "proof_token_count": len(_strip_proof_prefix(proof_toks)),
                    "user_symbol_refs": ref_user_syms,
                },
                "context_prefix_sha256": thm["context_prefix_sha256"],
                "exact_header_sha256": thm["exact_header_sha256"],
                "normalized_statement_sha256": thm["normalized_statement_sha256"],
                "alpha_canonical_statement_sha256": thm["alpha_canonical_statement_sha256"],
                "statement_signature": thm["statement_signature"],
                "proof_body": thm["proof_body"],
            }
        )

    total = len(results)
    return {
        "classifier_version": "1.0.0",
        "source_repo": source_repo,
        "rel_path": rel_path,
        "file_sha256": sha256_text(source),
        "imports": preamble["imports"],
        "disallowed_imports": preamble["disallowed_imports"],
        "module_escapes": preamble["module_escapes"],
        "custom_prop_defs": preamble["custom_prop_defs"],
        "has_concrete_witness": preamble["has_concrete_witness"],
        "total_theorems": total,
        "accepted_count": accepted_count,
        "rejected_count": rejected_count,
        "accept_rate_exact": format_exact_fraction(accepted_count, total),
        "reject_rate_exact": format_exact_fraction(rejected_count, total),
        "rejection_reason_counts": dict(sorted(reason_counts.items())),
        "theorems": results,
    }


def evaluate_labeled_benchmark(cases: list[dict[str, Any]]) -> dict[str, Any]:
    """Compute exact-Fraction precision, recall, F1, and confusion matrix on a labeled benchmark.

    Each case dict must contain:
      - ``case_id``: str
      - ``expected``: ``"ACCEPT"`` (positive / genuine non-vacuous) or ``"REJECT"`` (vacuous/trap)
      - ``source``: Lean 4 source snippet
      - optional ``allowed_local_prefixes``: tuple[str, ...]
      - optional ``theorem_name``: str (if snippet has multiple theorems, selects matching one)
      - optional ``expected_reason``: str (if expected == "REJECT", asserts this reason fires)
    """
    tp = fp = tn = fn = 0
    per_case: list[dict[str, Any]] = []
    reason_hits: Counter[str] = Counter()
    mismatches: list[dict[str, Any]] = []

    for case in cases:
        cid = str(case["case_id"])
        expected = str(case["expected"])
        require_ok(expected in ("ACCEPT", "REJECT"), "ERR_LABEL", f"Invalid expected label {expected!r}")
        report = classify_lean_source(
            case["source"],
            allowed_local_prefixes=tuple(case.get("allowed_local_prefixes", ())),
        )
        target_name = case.get("theorem_name")
        if target_name:
            matches = [t for t in report["theorems"] if t["theorem_name"] == target_name or t["qualified_name"] == target_name]
            require_ok(len(matches) == 1, "ERR_CASE_THEOREM", f"Case {cid}: expected 1 theorem named {target_name}, got {len(matches)}")
            thm = matches[0]
        else:
            require_ok(len(report["theorems"]) >= 1, "ERR_CASE_EMPTY", f"Case {cid}: no theorem extracted")
            thm = report["theorems"][-1]

        actual = thm["status"]
        for r in thm["reasons"]:
            reason_hits[r] += 1

        # Positive class = "REJECT" (vacuity detector recall & precision on vacuous traps!)
        if expected == "REJECT" and actual == "REJECT":
            tp += 1
        elif expected == "ACCEPT" and actual == "REJECT":
            fp += 1
        elif expected == "ACCEPT" and actual == "ACCEPT":
            tn += 1
        else:
            fn += 1

        exp_reason = case.get("expected_reason")
        reason_ok = (exp_reason is None) or (exp_reason in thm["reasons"])
        ok = (actual == expected) and reason_ok
        rec = {
            "case_id": cid,
            "expected": expected,
            "actual": actual,
            "reasons": thm["reasons"],
            "expected_reason": exp_reason,
            "ok": ok,
        }
        per_case.append(rec)
        if not ok:
            mismatches.append(rec)

    prec = Fraction(tp, tp + fp) if (tp + fp) > 0 else Fraction(0, 1)
    rec_q = Fraction(tp, tp + fn) if (tp + fn) > 0 else Fraction(0, 1)
    f1 = (2 * prec * rec_q / (prec + rec_q)) if (prec + rec_q) > 0 else Fraction(0, 1)
    acc = Fraction(tp + tn, tp + fp + tn + fn) if (tp + fp + tn + fn) > 0 else Fraction(0, 1)

    return {
        "total_cases": len(cases),
        "tp_vacuous_caught": tp,
        "fp_genuine_rejected": fp,
        "tn_genuine_accepted": tn,
        "fn_vacuous_leaked": fn,
        "vacuity_precision_exact": f"{prec.numerator}/{prec.denominator}",
        "vacuity_recall_exact": f"{rec_q.numerator}/{rec_q.denominator}",
        "vacuity_f1_exact": f"{f1.numerator}/{f1.denominator}",
        "overall_accuracy_exact": f"{acc.numerator}/{acc.denominator}",
        "all_cases_matched": len(mismatches) == 0,
        "mismatches": mismatches,
        "reason_hits": dict(sorted(reason_hits.items())),
        "cases": per_case,
    }


if __name__ == "__main__":
    import sys
    from pathlib import Path

    if len(sys.argv) < 2:
        raise SystemExit("Usage: nonvacuous_classifier.py <file.lean> [allowed_local_prefix ...]")
    fp = Path(sys.argv[1])
    prefixes = tuple(sys.argv[2:])
    rep = classify_lean_source(fp.read_text(encoding="utf-8"), allowed_local_prefixes=prefixes, rel_path=fp.name)
    compact = {k: v for k, v in rep.items() if k != "theorems"}
    compact["theorems"] = [
        {
            "qualified_name": t["qualified_name"],
            "line": t["line_number"],
            "status": t["status"],
            "reasons": t["reasons"],
            "details": t["reason_details"],
        }
        for t in rep["theorems"]
    ]
    print(json.dumps(compact, indent=2, sort_keys=True))
