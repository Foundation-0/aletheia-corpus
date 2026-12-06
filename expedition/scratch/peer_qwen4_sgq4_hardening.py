#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""EXP-SGQ4-V1 peer hardening: alpha-equivalence canonicalizer, proof-split fix,
and hardened anti-RCE / anti-reward-hack static audit (P0-4, P2-2, P0-2).

Self-contained, zero bare `assert`s (fail-closed via `require_ok`), LF-only,
CPU-only. Imports only the shared fail-closed helpers from `sgq4_common`.

Deliverables:
  1. `canonicalize_lean_signature_alpha`  (P0-4)  alpha-equivalence signature key
  2. `find_proof_split_offset_v2`         (P2-2)  top-level `let ... :=` aware split
  3. `static_audit_context_prefix_v2` / `static_audit_proof_body_v2`  (P0-2)

No `lean` / `leanchecker` is ever invoked; this module is a pure static analyzer.
"""

from __future__ import annotations

import re
import sys
import unicodedata
from pathlib import Path
from typing import Any

_STUDY_DIR = Path(__file__).resolve().parent.parent / "studies" / "siligoedel-qwen4"
if str(_STUDY_DIR) not in sys.path:
    sys.path.insert(0, str(_STUDY_DIR))

from sgq4_common import (  # noqa: E402
    SGQ4Error,
    find_hidden_unicode,
    lex_lean_strip_comments_and_strings,
    require_ok,
    sha256_text,
)

# ---------------------------------------------------------------------------
# Tokenizer
# ---------------------------------------------------------------------------

_OPENERS: dict[str, str] = {"(": ")", "[": "]", "{": "}", "⦃": "⦄", "⟨": "⟩"}
_CLOSERS: frozenset[str] = frozenset(_OPENERS.values())
_MULTI_OPS: tuple[str, ...] = tuple(
    sorted(["...", ":=", "::", "->", "=>", "<-", "==", "!=", "&&", "||", "<=", ">=", "<<", ">>", ".."],
           key=len, reverse=True)
)
_QUANT_KEYWORDS = ("∀", "forall", "Π")
_EXISTS_KEYWORDS = ("∃", "exists")
_FUN_KEYWORDS = ("fun", "λ")
_MODIFIERS = ("private", "protected", "noncomputable", "partial", "unsafe", "meta", "scoped", "local")


def _is_ident_start(ch: str) -> bool:
    return ch.isalpha() or ch == "_" or ch == "«"


def _is_ident_char(ch: str) -> bool:
    return ch.isalnum() or ch in ("_", "'")


def _tokenize(src: str) -> list[str]:
    """Tokenize a comment/string-stripped Lean fragment into a flat token list."""
    toks: list[str] = []
    i = 0
    n = len(src)
    while i < n:
        c = src[i]
        if c.isspace():
            i += 1
            continue
        if c == "«":
            j = src.find("»", i + 1)
            require_ok(j != -1, "ERR_CANON_GUILLEMET", "Unclosed guillemet identifier in signature")
            toks.append(src[i : j + 1])
            i = j + 1
            continue
        if _is_ident_start(c):
            j = i + 1
            while j < n and _is_ident_char(src[j]):
                j += 1
            # dotted access chain: a.NonNeg / Int.ofNat / x.1 (dot + ident/numeral)
            while j < n and src[j] == "." and j + 1 < n and (src[j + 1].isalnum() or src[j + 1] == "_"):
                j += 1
                while j < n and _is_ident_char(src[j]):
                    j += 1
            toks.append(src[i:j])
            i = j
            continue
        matched = None
        for op in _MULTI_OPS:
            if src.startswith(op, i):
                matched = op
                break
        if matched is not None:
            toks.append(matched)
            i += len(matched)
            continue
        toks.append(c)
        i += 1
    return toks


def _ident_name(tok: str) -> str:
    if tok.startswith("«") and tok.endswith("»"):
        return tok[1:-1]
    return tok


def _is_ident_tok(tok: str) -> bool:
    return bool(tok) and _is_ident_start(tok[0]) and tok not in _OPENERS and tok not in _CLOSERS


def _match_close(toks: list[str], i: int) -> int:
    """Index of the delimiter closing the opener at toks[i] (type-aware)."""
    require_ok(toks[i] in _OPENERS, "ERR_CANON_NOT_OPENER", f"Expected opener, got {toks[i]!r}")
    stack = [_OPENERS[toks[i]]]
    j = i + 1
    while j < len(toks):
        t = toks[j]
        if t in _OPENERS:
            stack.append(_OPENERS[t])
        elif t in _CLOSERS:
            require_ok(bool(stack) and stack[-1] == t, "ERR_CANON_MISMATCHED", f"Mismatched delimiter {t!r}")
            stack.pop()
            if not stack:
                return j
        j += 1
    raise SGQ4Error("ERR_CANON_UNBALANCED", "Unbalanced delimiters in signature")


def _split_top(toks: list[str], sep: str) -> tuple[list[str], list[str]] | None:
    depth = 0
    for j, t in enumerate(toks):
        if t in _OPENERS:
            depth += 1
        elif t in _CLOSERS:
            depth -= 1
        elif depth == 0 and t == sep:
            return toks[:j], toks[j + 1 :]
    return None


def _find_boundary(toks: list[str], start: int, sep: str) -> int:
    """First index >= start where `sep` occurs at depth 0, or an enclosing closer, or end."""
    depth = 0
    for j in range(start, len(toks)):
        t = toks[j]
        if t in _OPENERS:
            depth += 1
        elif t in _CLOSERS:
            if depth == 0:
                return j
            depth -= 1
        elif depth == 0 and t == sep:
            return j
    return len(toks)


# ---------------------------------------------------------------------------
# Alpha-equivalence canonicalizer
# ---------------------------------------------------------------------------


class _AlphaCanon:
    def __init__(self, universe_map: dict[str, str]) -> None:
        self.counter = 0
        self.scope: list[dict[str, str]] = [{}]
        self.binders: list[str] = []
        self.universe_map = universe_map

    def _new_name(self) -> str:
        idx = self.counter
        self.counter += 1
        return f"_v{idx}"

    def _bind(self, name: str, canon: str) -> None:
        self.scope[-1][name] = canon

    def _lookup(self, name: str) -> str | None:
        for frame in reversed(self.scope):
            if name in frame:
                return frame[name]
        return None

    def _resolve_token(self, t: str) -> str:
        if not _is_ident_tok(t):
            return t
        parts = t.split(".")
        base = _ident_name(parts[0])
        canon = self._lookup(base)
        if canon is not None:
            parts[0] = canon
            return ".".join(parts)
        if base in self.universe_map:
            parts[0] = self.universe_map[base]
            return ".".join(parts)
        return t

    def _walk(self, toks: list[str]) -> list[str]:
        """Canonicalize a token region, handling inline binders with lexical scoping."""
        out: list[str] = []
        i = 0
        n = len(toks)
        while i < n:
            t = toks[i]
            if t in _OPENERS:
                self.scope.append({})
                out.append(t)
                i += 1
            elif t in _CLOSERS:
                if len(self.scope) > 1:
                    self.scope.pop()
                out.append(t)
                i += 1
            elif t in _QUANT_KEYWORDS or t in _EXISTS_KEYWORDS:
                i = self._inline_quant(toks, i, out, ",")
            elif t in _FUN_KEYWORDS:
                i = self._inline_quant(toks, i, out, "=>")
            elif t == "let":
                i = self._inline_let(toks, i, out)
            else:
                out.append(self._resolve_token(t))
                i += 1
        return out

    def _make_binders(
        self,
        names: list[str],
        type_toks: list[str],
        kind: str,
        collect: list[str],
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
            sp = _split_top(inner, ":")
            if sp is not None:
                names = [_ident_name(t) for t in sp[0] if _is_ident_tok(t)]
                self._make_binders(names or [""], sp[1], "instance", collect)
            else:
                self._make_binders([""], inner, "instance", collect)
            return
        sp = _split_top(inner, ":")
        if sp is None:
            names = [_ident_name(t) for t in inner if _is_ident_tok(t)]
            self._make_binders(names, [], "regular", collect)
            return
        names = [_ident_name(t) for t in sp[0] if _is_ident_tok(t)]
        sp2 = _split_top(sp[1], ":=")
        if sp2 is not None:
            self._make_binders(names, sp2[0], "regular", collect, default_toks=sp2[1])
        else:
            self._make_binders(names, sp[1], "regular", collect)

    def _parse_binder_specs(self, region: list[str], collect: list[str]) -> None:
        k = 0
        while k < len(region):
            if region[k] in _OPENERS:
                m = _match_close(region, k)
                self._binder_group(region[k], region[k + 1 : m], collect)
                k = m + 1
            else:
                sp = _split_top(region[k:], ":")
                if sp is None:
                    names = [_ident_name(t) for t in region[k:] if _is_ident_tok(t)]
                    self._make_binders(names, [], "regular", collect)
                else:
                    names = [_ident_name(t) for t in sp[0] if _is_ident_tok(t)]
                    self._make_binders(names, sp[1], "regular", collect)
                k = len(region)

    def _inline_quant(self, toks: list[str], i: int, out: list[str], sep: str) -> int:
        kw = toks[i]
        j = _find_boundary(toks, i + 1, sep)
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
        require_ok(i < len(toks) and _is_ident_tok(toks[i]), "ERR_CANON_LET_NAME", "let missing binder name")
        name = _ident_name(toks[i])
        i += 1
        type_toks: list[str] | None = None
        if i < len(toks) and toks[i] == ":":
            j = _find_boundary(toks, i + 1, ":=")
            type_toks = toks[i + 1 : j]
            i = j
        if i < len(toks) and toks[i] == ":=":
            i += 1
        j = _find_boundary(toks, i, ";")
        value_toks = toks[i:j]
        type_str = " ".join(self._walk(type_toks)) if type_toks else None
        value_str = " ".join(self._walk(value_toks))
        canon = self._new_name()
        self._bind(name, canon)
        out.append("let")
        out.append(canon)
        if type_str is not None:
            out.append(":")
            out.append(type_str)
        out.append(":=")
        out.append(value_str)
        return j


def canonicalize_lean_signature_alpha(stmt_sig: str) -> str:
    """Return an alpha-equivalence canonical key for a Lean theorem statement signature.

    Strips comments/strings, attributes, visibility modifiers and the theorem/lemma
    name; unifies header binders and leading `∀`/`forall`/`Π` quantifiers into one
    binder stream; alpha-renames bound variables to de Bruijn-style `_v0,_v1,...`
    with proper lexical scoping/shadowing; preserves free qualified names and is
    injective on genuinely distinct mathematical statements.
    """
    require_ok(type(stmt_sig) is str, "ERR_CANON_TYPE", "stmt_sig must be str")
    cleaned = lex_lean_strip_comments_and_strings(stmt_sig, strict_unclosed=True)
    toks = _tokenize(cleaned)

    i = 0
    # leading attribute blocks `@[...]`
    while i + 1 < len(toks) and toks[i] == "@" and toks[i + 1] == "[":
        m = _match_close(toks, i + 1)
        i = m + 1
    # visibility / modifier prefixes
    while i < len(toks) and toks[i] in _MODIFIERS:
        i += 1
    universe_map: dict[str, str] = {}
    if i < len(toks) and toks[i] in ("theorem", "lemma"):
        i += 1
        require_ok(i < len(toks), "ERR_CANON_NO_NAME", "theorem/lemma missing name")
        i += 1  # skip the declaration name token
        if i + 1 < len(toks) and toks[i] == "." and toks[i + 1] == "{":
            m = _match_close(toks, i + 1)
            uvars = [_ident_name(t) for t in toks[i + 2 : m] if _is_ident_tok(t)]
            for k, uv in enumerate(uvars):
                universe_map[uv] = f"_u{k}"
            i = m + 1
    remainder = toks[i:]

    canon = _AlphaCanon(universe_map)
    # header binder groups
    p = 0
    while p < len(remainder) and remainder[p] in ("(", "{", "⦃", "["):
        m = _match_close(remainder, p)
        canon._binder_group(remainder[p], remainder[p + 1 : m], canon.binders)
        p = m + 1
    require_ok(p < len(remainder) and remainder[p] == ":", "ERR_CANON_NO_COLON", "Signature missing statement ':'")
    body = remainder[p + 1 :]

    # peel leading universal quantifiers into the same binder stream
    while body and body[0] in _QUANT_KEYWORDS:
        j = _find_boundary(body, 1, ",")
        if j >= len(body) or body[j] != ",":
            break
        canon._parse_binder_specs(body[1:j], canon.binders)
        body = body[j + 1 :]

    canon_body = canon._walk(body)
    result = " ".join(canon.binders) + " : " + " ".join(canon_body)
    return " ".join(result.split())


# ---------------------------------------------------------------------------
# Proof-split offset (P2-2): top-level `let ... :=` aware
# ---------------------------------------------------------------------------


def find_proof_split_offset_v2(cleaned_block: str) -> int | None:
    """Locate where the proof body begins (`:=` or equation-compiler `|`).

    Fixes P2-2: a top-level `let x := ...` inside the statement type no longer
    masquerades as the proof delimiter. Preserves default-value binder handling
    (`(h : P := by decide)`), equation-compiler `|`, and multiline statements.
    """
    n = len(cleaned_block)
    m = re.search(r"\btheorem\s+(?:«[^»]+»|[A-Za-z_][A-Za-z0-9_.'₀-₉]*)", cleaned_block)
    if m is None:
        return None
    i = m.end()
    depth = 0
    seen_top_colon = False
    pending_let_assign = 0
    openers = {"(", "[", "{", "⦃", "⟨"}
    closers = {")", "]", "}", "⦄", "⟩"}

    while i < n:
        ch = cleaned_block[i]
        # consume whole identifiers so `let` is detected as a keyword, not a substring
        if ch.isalpha() or ch == "_":
            j = i + 1
            while j < n and (cleaned_block[j].isalnum() or cleaned_block[j] in ("_", "'")):
                j += 1
            word = cleaned_block[i:j]
            if depth == 0 and word == "let":
                pending_let_assign += 1
            i = j
            continue
        if ch in openers:
            depth += 1
            i += 1
            continue
        if ch in closers:
            if depth > 0:
                depth -= 1
            i += 1
            continue
        if depth == 0:
            if ch == ":" and i + 1 < n and cleaned_block[i + 1] == "=":
                if pending_let_assign > 0:
                    pending_let_assign -= 1
                    i += 2
                    continue
                if seen_top_colon:
                    return i
                i += 2
                continue
            if ch == ":" and (i + 1 >= n or cleaned_block[i + 1] not in ("=", ":")):
                if i == 0 or cleaned_block[i - 1] != ":":
                    seen_top_colon = True
                i += 1
                continue
            if seen_top_colon and ch == "|":
                line_start = cleaned_block.rfind("\n", 0, i) + 1
                if cleaned_block[line_start:i].strip() == "":
                    return i
        i += 1
    return None


# ---------------------------------------------------------------------------
# Hardened anti-RCE / anti-reward-hack static audit (P0-2)
# ---------------------------------------------------------------------------

_AXIOM_MODES = ("pure_init", "pure_init_strict", "mathlib")

# Cheat terms / dangerous constants: matched ANYWHERE (incl. after `_root_.`).
_TERM_BANS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("ERR_BANNED_SORRY", re.compile(r"\b(?:sorry|admit|sorryAx)\b")),
    ("ERR_BANNED_AXIOM", re.compile(r"\baxiom\b")),
    ("ERR_BANNED_OPAQUE", re.compile(r"\bopaque\b")),
    ("ERR_BANNED_UNSAFE_EXT", re.compile(r"\b(?:unsafe|implemented_by|extern|partial|meta)\b")),
    (
        "ERR_BANNED_NATIVE_DECIDE",
        re.compile(r"\b(?:native_decide|bv_decide|Lean\.ofReduceBool|Lean\.trustCompiler|ofReduceBool|trustCompiler|Grind\.BVDecide)\b"),
    ),
    ("ERR_BANNED_SYSTEM_IO", re.compile(r"\b(?:System|IO)\b")),
    (
        "ERR_BANNED_LEAN_META",
        re.compile(r"\b(?:addDecl|Lean\.Elab|Lean\.Meta|Lean\.Environment|Lean\.addDecl)\b"),
    ),
)

# Command / notation keywords: matched as fresh tokens (not dotted projections).
_COMMAND_BANS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("ERR_BANNED_SET_OPTION", re.compile(r"(?<![.\w])set_option\b")),
    (
        "ERR_BANNED_META_ELAB",
        re.compile(r"(?<![.\w])(?:macro_rules|macro|elab_rules|elab|run_cmd|run_elab|syntax_rules|syntax|declare_syntax_cat)\b"),
    ),
    (
        "ERR_BANNED_NOTATION",
        re.compile(r"(?<![.\w])(?:notation|infixl|infixr|infix|prefix|postfix)\b"),
    ),
    ("ERR_BANNED_ATTRIBUTE_CMD", re.compile(r"(?<![.\w])attribute\b")),
    ("ERR_BANNED_LOCAL_SCOPED_INSTANCE", re.compile(r"(?<![.\w])(?:local|scoped)\s+instance\b")),
    ("ERR_BANNED_OPEN_SYSTEM", re.compile(r"\bopen\s+(?:scoped\s+)?System\b")),
    ("ERR_BANNED_DECIDE_CONFIG", re.compile(r"\bdecide\s*\(\s*config\s*:=")),
)

# `#` commands anywhere (no line-start / semicolon anchor loophole).
_HASH_BANS: tuple[tuple[str, re.Pattern[str]], ...] = (
    (
        "ERR_BANNED_HASH_COMMAND",
        re.compile(r"#\s*(?:eval|reduce|check|print|exit|guard_msgs|guard|synth|align|where)\b"),
    ),
)

# Proof-body-only: attribute syntax + secondary declarations/commands (unanchored).
_PROOF_ONLY_BANS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("ERR_BANNED_ATTRIBUTE_SYNTAX", re.compile(r"@\[")),
    (
        "ERR_BANNED_SECONDARY_DECL",
        re.compile(
            r"(?<![.\w])(?:theorem|lemma|def|abbrev|inductive|structure|class|instance|example|"
            r"namespace|section|end|open|import|export|open_locale|variable|universe|deriving)\b"
        ),
    ),
)

_CLASSICAL_BAN = ("ERR_BANNED_CLASSICAL", re.compile(r"\bClassical\b"))


def _hidden_unicode_v2(text: str) -> list[tuple[int, int, str]]:
    hits = list(find_hidden_unicode(text))
    for idx, ch in enumerate(text):
        cat = unicodedata.category(ch)
        if cat in ("Zl", "Zp", "Mn", "Mc", "Me"):
            hits.append((idx, ord(ch), cat))
    return hits


def _audit_variants(text: str) -> list[str]:
    cleaned = lex_lean_strip_comments_and_strings(text, strict_unclosed=True)
    unwrapped = cleaned.replace("«", " ").replace("»", " ")
    nfkc_cleaned = unicodedata.normalize("NFKC", cleaned)
    nfkc_unwrapped = unicodedata.normalize("NFKC", unwrapped)
    return [cleaned, unwrapped, nfkc_cleaned, nfkc_unwrapped]


def _scan_bans(
    variants: list[str],
    rule_groups: tuple[tuple[str, re.Pattern[str]], ...],
    *,
    where: str,
) -> None:
    for code, pat in rule_groups:
        for variant in variants:
            m = pat.search(variant)
            if m is not None:
                raise SGQ4Error(code, f"Forbidden construct {m.group(0).strip()!r} in {where}")


def _static_audit_common(text: str, *, axiom_mode: str, where: str) -> str:
    require_ok(type(text) is str, "ERR_AUDIT_TYPE", f"{where} must be str")
    require_ok(axiom_mode in _AXIOM_MODES, "ERR_INVALID_AXIOM_MODE", f"Unknown axiom_mode: {axiom_mode!r}")
    require_ok("\r" not in text, "ERR_CRLF_REJECTED", f"CR byte rejected in {where}")
    hidden = _hidden_unicode_v2(text)
    if hidden:
        raise SGQ4Error(
            "ERR_HIDDEN_UNICODE",
            f"Hidden Unicode U+{hidden[0][1]:04X} ({hidden[0][2]}) at offset {hidden[0][0]} in {where}",
        )
    variants = _audit_variants(text)
    _scan_bans(variants, _TERM_BANS, where=where)
    _scan_bans(variants, _COMMAND_BANS, where=where)
    _scan_bans(variants, _HASH_BANS, where=where)
    if axiom_mode in ("pure_init", "pure_init_strict"):
        _scan_bans(variants, (_CLASSICAL_BAN,), where=where)
    return variants[0]


def static_audit_context_prefix_v2(context_prefix: str, *, axiom_mode: str = "pure_init") -> dict[str, Any]:
    """Hardened static audit of the trusted context prefix (imports/opens/decls before a theorem).

    Rejects RCE / reward-hack constructs anywhere (no line-start/semicolon anchors),
    across cleaned, guillemet-unwrapped and NFKC-normalized copies. Secondary
    declarations are legal here (they are the surrounding file), so only the shared
    dangerous-construct bans apply.
    """
    cleaned = _static_audit_common(context_prefix, axiom_mode=axiom_mode, where="context_prefix")
    return {
        "static_ok": True,
        "cleaned_length": len(cleaned),
        "context_sha256": sha256_text(context_prefix),
        "axiom_mode": axiom_mode,
    }


def static_audit_proof_body_v2(proof_body: str, *, axiom_mode: str = "pure_init") -> dict[str, Any]:
    """Hardened static audit of a submitted proof body (must start with `:=` or `|`).

    Applies all shared dangerous-construct bans PLUS proof-only bans on attribute
    syntax and secondary declarations/commands, unanchored, across cleaned,
    guillemet-unwrapped and NFKC-normalized copies.
    """
    cleaned = _static_audit_common(proof_body, axiom_mode=axiom_mode, where="proof_body")
    lead = cleaned.lstrip()
    require_ok(lead.startswith(":=") or lead.startswith("|"), "ERR_PROOF_START", "Proof body must start with ':=' or '|'")
    variants = _audit_variants(proof_body)
    _scan_bans(variants, _PROOF_ONLY_BANS, where="proof_body")
    return {
        "static_ok": True,
        "cleaned_length": len(cleaned),
        "proof_sha256": sha256_text(proof_body),
        "axiom_mode": axiom_mode,
    }


# ---------------------------------------------------------------------------
# Self-test (zero bare asserts; fail-closed via require_ok)
# ---------------------------------------------------------------------------


def _expect_reject(fn: Any, code_prefix: str | None, label: str) -> None:
    try:
        fn()
    except SGQ4Error as exc:
        if code_prefix is not None:
            require_ok(exc.code.startswith(code_prefix), "ERR_SELFTEST_WRONG_CODE", f"{label}: got {exc.code}, want {code_prefix}*")
        return
    raise SGQ4Error("ERR_SELFTEST_NOT_REJECTED", f"{label}: expected rejection but passed")


def _selftest() -> None:
    import json
    from collections import defaultdict

    data_dir = _STUDY_DIR / "data"
    splits = ("train", "val", "test_pure_init")
    recs: dict[str, list[dict[str, Any]]] = {}
    for s in splits:
        path = data_dir / f"{s}.jsonl"
        require_ok(path.is_file(), "ERR_SELFTEST_DATA_MISSING", f"Missing data file {path}")
        recs[s] = [json.loads(ln) for ln in path.read_text(encoding="utf-8").splitlines() if ln.strip()]

    # --- 1. alpha canonicalization equivalence & non-collision ---
    eq_pairs = [
        ("theorem t (x : Int) : -(-x)=x", "theorem t2 : ∀ a : Int, -(-a) = a"),
        ("theorem t (x y : Nat) : x + y = y + x", "theorem t2 (a : Nat) (b : Nat) : a + b = b + a"),
        ("theorem t (x y : Nat) : x + y = y + x", "theorem t2 : ∀ a b : Nat, a + b = b + a"),
        ("theorem t (x y : Nat) : x + y = y + x", "theorem t2 : ∀ (a : Nat) (b : Nat), a + b = b + a"),
        ("theorem t {a b : Int} (ha : a.NonNeg) : a.NonNeg", "theorem t2 (x y : Int) (hx : x.NonNeg) : x.NonNeg"),
        ("theorem t (x : Int) : x*Int.ofNat 1=x", "theorem t2 (z : Int) : z * Int.ofNat 1 = z"),
        ("theorem t : (∃ k : Nat, k = k) ∨ (∃ k : Nat, k = k)", "theorem t2 : (∃ j : Nat, j = j) ∨ (∃ m : Nat, m = m)"),
        ("theorem t : (∃ k : Nat, k = k) ∨ (∃ k : Nat, k = 0)", "theorem t2 : (∃ j : Nat, j = j) ∨ (∃ k : Nat, k = 0)"),
        ("theorem t (a : Nat) : a.NonNeg", "theorem t2 (b : Nat) : b.NonNeg"),
        ("theorem t : ∀ x : Nat, x = x", "theorem t2 (x : Nat) : x = x"),
        ("protected theorem t (n : Nat) : n = n", "theorem t2 (m : Nat) : m = m"),
        ("theorem t (x : Nat) (h : x = x := by rfl) : x = x", "theorem t2 (y : Nat) (h2 : y = y := by rfl) : y = y"),
    ]
    for a, b in eq_pairs:
        ca, cb = canonicalize_lean_signature_alpha(a), canonicalize_lean_signature_alpha(b)
        require_ok(ca == cb, "ERR_SELFTEST_ALPHA_EQ", f"alpha-equivalence failed:\n  {a}\n  {b}\n  {ca}\n  {cb}")

    neq_pairs = [
        ("theorem t (a b : Nat) : a + b = b + a", "theorem t2 (a b : Nat) : a * b = b * a"),
        ("theorem t : ∀ x y : Nat, x = y", "theorem t2 : ∀ x y : Nat, x = x"),
        ("theorem t (x : Nat) : x = x", "theorem t2 (x : Int) : x = x"),
        ("theorem t (a b : Nat) : a + b = b + a", "theorem t2 (a b : Nat) : a + b = a + b"),
        ("theorem t : (∃ k : Nat, k = k) ∨ (∃ k : Nat, k = 0)", "theorem t2 : (∃ k : Nat, k = 0) ∨ (∃ k : Nat, k = k)"),
    ]
    for a, b in neq_pairs:
        ca, cb = canonicalize_lean_signature_alpha(a), canonicalize_lean_signature_alpha(b)
        require_ok(ca != cb, "ERR_SELFTEST_ALPHA_COLLISION", f"distinct theorems collided:\n  {a}\n  {b}\n  {ca}")

    # Int.ofNat / Nat.add free qualified names preserved; dotted bound projection renamed
    c = canonicalize_lean_signature_alpha("theorem t (a : Int) : a.num.natAbs = Int.ofNat 1")
    require_ok("_v0.num.natAbs" in c and "Int.ofNat" in c, "ERR_SELFTEST_PROJECTION", f"projection/free-name handling wrong: {c}")
    print(f"[1] alpha-equivalence: {len(eq_pairs)} eq pairs OK, {len(neq_pairs)} non-collision pairs OK")

    # --- 2. read-only corpus scan: cross-split alpha duplicates + 0 false positives ---
    canon_keys: dict[str, set[str]] = {}
    fp = 0
    for s in splits:
        keys: set[str] = set()
        for r in recs[s]:
            keys.add(canonicalize_lean_signature_alpha(r["statement_signature"]))
            try:
                static_audit_proof_body_v2(r["proof_body"], axiom_mode="pure_init")
            except SGQ4Error:
                fp += 1
        canon_keys[s] = keys
    require_ok(fp == 0, "ERR_SELFTEST_FALSE_POSITIVE", f"{fp} clean corpus proof bodies wrongly rejected")

    def cross_count(a: str, b: str) -> int:
        return sum(1 for r in recs[a] if canonicalize_lean_signature_alpha(r["statement_signature"]) in canon_keys[b])

    tt = cross_count("train", "test_pure_init")
    tv = cross_count("train", "val")
    vt = cross_count("val", "test_pure_init")
    require_ok(tt >= 51, "ERR_SELFTEST_DUP_TRAIN_TEST", f"train/test alpha dups {tt} < 51")
    require_ok(tv >= 42, "ERR_SELFTEST_DUP_TRAIN_VAL", f"train/val alpha dups {tv} < 42")
    require_ok(vt >= 25, "ERR_SELFTEST_DUP_VAL_TEST", f"val/test alpha dups {vt} < 25")
    print(f"[2] cross-split alpha dups: train/test={tt} (>=51), train/val={tv} (>=42), val/test={vt} (>=25); false_positives={fp}")

    # --- 3. proof-split v2 ---
    let_block = "theorem foo : let x := 1; x = 1 := rfl"
    off = find_proof_split_offset_v2(let_block)
    require_ok(off is not None and let_block[off:].startswith(":= rfl"), "ERR_SELFTEST_SPLIT_LET", f"let split wrong: off={off}")
    default_block = "theorem foo (h : P := by decide) : Q := trivial"
    off2 = find_proof_split_offset_v2(default_block)
    require_ok(off2 is not None and default_block[off2:].startswith(":= trivial"), "ERR_SELFTEST_SPLIT_DEFAULT", f"default split wrong: off={off2}")
    # real corpus samples: v2 must agree with a valid split on every record header
    checked = 0
    for s in splits:
        for r in recs[s]:
            # reconstruct the declaration block: header and proof are on separate lines
            blk = r["statement_signature"] + "\n" + r["proof_body"]
            cleaned_blk = lex_lean_strip_comments_and_strings(blk, strict_unclosed=True)
            o = find_proof_split_offset_v2(cleaned_blk)
            require_ok(o is not None, "ERR_SELFTEST_SPLIT_CORPUS", f"v2 found no split for {r['record_id']}")
            require_ok(
                cleaned_blk[o : o + 2] == ":=" or cleaned_blk[o] == "|",
                "ERR_SELFTEST_SPLIT_DELIM",
                f"v2 split not at ':='/'|' for {r['record_id']}",
            )
            checked += 1
    print(f"[3] proof-split v2: let/default cases OK; {checked} corpus headers split OK")

    # --- 4. anti-RCE / anti-reward-hack ---
    _expect_reject(lambda: static_audit_proof_body_v2(':= trivial\nopen System in #eval IO.FS.writeFile ⟨"/tmp/pwn"⟩ "x"'), "ERR_BANNED", "rce-open-system-eval")
    _expect_reject(lambda: static_audit_proof_body_v2(":= trivial\nopen Init in theorem t2 : True := trivial"), "ERR_BANNED", "secondary-decl")
    _expect_reject(lambda: static_audit_proof_body_v2(":= trivial\nopen Init in #exit"), "ERR_BANNED", "hash-exit")
    _expect_reject(lambda: static_audit_context_prefix_v2('#eval IO.FS.writeFile "/tmp/pwn" "x"'), "ERR_BANNED", "ctx-eval")
    _expect_reject(lambda: static_audit_context_prefix_v2("open System in #reduce 1"), "ERR_BANNED", "ctx-open-system-reduce")
    _expect_reject(lambda: static_audit_context_prefix_v2("local instance : Foo := bar"), "ERR_BANNED", "ctx-local-instance")
    _expect_reject(lambda: static_audit_proof_body_v2(":= Classical.em p", axiom_mode="pure_init"), "ERR_BANNED_CLASSICAL", "classical-pure-init")
    ok_mathlib = static_audit_proof_body_v2(":= Classical.em p", axiom_mode="mathlib")
    require_ok(ok_mathlib["static_ok"] is True, "ERR_SELFTEST_CLASSICAL_MATHLIB", "Classical should be allowed in mathlib mode")
    # comment/string-wrapped sorry still accepted
    require_ok(static_audit_proof_body_v2(":= by -- sorry\n  trivial")["static_ok"] is True, "ERR_SELFTEST_COMMENT_SORRY", "comment sorry wrongly rejected")
    require_ok(static_audit_proof_body_v2(":= by /- sorry -/ trivial")["static_ok"] is True, "ERR_SELFTEST_BLOCK_SORRY", "block-comment sorry wrongly rejected")
    require_ok(static_audit_proof_body_v2(':= "sorry"')["static_ok"] is True, "ERR_SELFTEST_STRING_SORRY", "string sorry wrongly rejected")
    # guillemet / NFKC evasion rejected
    _expect_reject(lambda: static_audit_proof_body_v2(":= «sorry»"), "ERR_BANNED", "guillemet-sorry")
    _expect_reject(lambda: static_audit_proof_body_v2(":= ｓｏｒｒｙ"), "ERR_BANNED", "nfkc-sorry")
    _expect_reject(lambda: static_audit_proof_body_v2(":= trivial\n#eval 1"), "ERR_BANNED", "mid-body-eval")
    _expect_reject(lambda: static_audit_context_prefix_v2("set_option maxHeartbeats 0"), "ERR_BANNED", "ctx-set-option")
    print("[4] anti-RCE: all rejection/acceptance cases OK")

    print("SELF-TEST PASS")


if __name__ == "__main__":
    _selftest()
