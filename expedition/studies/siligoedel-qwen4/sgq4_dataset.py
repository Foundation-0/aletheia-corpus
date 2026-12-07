#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""EXP-SGQ4-V1 Clean Apache-2.0/MIT Pure-Init Lean 4.36.0 Corpus & Split Builder.

Hard invariants:
  1. STRICT TOS & LICENSE QUARANTINE (ZERO TAINT, P1-2 + P2-5 + P2-6):
     - Exclusively harvests clean Apache-2.0/MIT Pure-Init Lean 4.36.0 repos that carry
       an explicit verified root `LICENSE` (or `COPYING`) file (NEVER skips missing LICENSE).
     - Verifies per-file `SPDX-License-Identifier` tags against `ALLOWED_LICENSES` and
       records accurate per-file licenses (`MIT` vs `Apache-2.0`).
     - Fail-closed HARD-REJECT on NFKC-normalized paths/content matching:
       * HOLD_PRIVATE_TOS / Meta Model API / staged_phase2* / verified-reasoning-lean4
       * chmod 0600 private-quarantine files or 0700 quarantine dirs (including extra_files!)
       * CC BY-SA / CC_BY_SA / ShareAlike / AGPL / GPL / All Rights Reserved
       * chabi / credentials.toml / symlinks / hidden Unicode
  2. PURE-INIT LEAN 4.36.0 SELF-CONTAINED EXTRACTION (P1-3 + P2-2):
     - Only zero-import or `Init`/`Init.*`-only files (catching `public`/`private import`)
       with `leanprover/lean4:v4.36.0` toolchain and zero banned constructs (`sorry`, `admit`,
       `axiom`, `opaque`, `unsafe`, `partial`, `implemented_by`, `extern`, `native_decide`,
       `set_option`, `macro`, `elab`, `syntax`, `notation`, `run_cmd`, `run_elab`, `IO`,
       `System`, `#eval`, `#reduce`, `#check`, `local/scoped instance`, `Classical`).
     - Top-level `let ... :=` aware proof-split offset (`_find_proof_split_offset`) preventing
       statement truncation on witness theorems.
  3. ZERO EXACT AND ZERO ALPHA-RENAMING CROSS-SPLIT LEAKS (P0-4 + P2-1):
     - Co-designed with `qwen4-max` external CLI peer: de Bruijn alpha-equivalence signature
       canonicalizer unifying theorem-header binders, leading `∀`/`forall`/`Π`, multi-variable
       binders, universe params, dotted bound-variable projections, lexical scoping (`∃`, `fun`,
       `let`), and operator spacing.
     - Deduplicates globally on BOTH exact normalized statement SHA-256 AND alpha-canonical
       statement SHA-256; enforces 0/0 exact AND 0/0 alpha cross-split leaks fail-closed.
  4. ZERO HOST PATH LEAKS:
     - Emits only repo-relative paths in JSONL manifests and `dataset_summary.json`.
"""

from __future__ import annotations

import argparse
import os
from pathlib import Path
import re
import sys
import unicodedata
from typing import Any

STUDY_DIR = Path(__file__).resolve().parent
if str(STUDY_DIR) not in sys.path:
    sys.path.insert(0, str(STUDY_DIR))

from sgq4_common import (
    SGQ4Error,
    canonical_json_bytes,
    dumps_pretty_json_lf,
    find_hidden_unicode,
    is_strict_int,
    lex_lean_strip_comments_and_strings,
    load_strict_json_file,
    loads_strict_json,
    read_regular_bytes,
    read_regular_text_lf,
    require_ok,
    sha256_bytes,
    sha256_text,
    write_atomic_text_lf,
)

ALLOWED_LICENSES = frozenset({"Apache-2.0", "MIT"})
REQUIRED_TOOLCHAIN = "leanprover/lean4:v4.36.0"
DEFAULT_SEED = 20261206
HEX40_RE = re.compile(r"^[0-9a-f]{40}$")
HEX64_RE = re.compile(r"^[0-9a-f]{64}$")
DEFAULT_SOURCE_LOCK_PATH = STUDY_DIR / "data" / "source_lock.json"
DEFAULT_MODULE_SOURCES_PATH = STUDY_DIR / "data" / "module_sources.json"

# P1-1: Cryptographically pinned upstream Pure-Init Lean 4.36.0 repo commits & root LICENSE SHA-256s
PINNED_CLEAN_SOURCE_COMMITS: dict[str, dict[str, str]] = {
    "bayt-al-hikma": {
        "git_commit": "e4d57a335cd40dca178b621f12d8a02a5cfe2b05",
        "license": "Apache-2.0",
        "license_file": "LICENSE",
        "license_sha256": "c95bae1d1ce0235ecccd3560b772ec1efb97f348a79f0fbe0a634f0c2ccefe2c",
    },
    "ground0": {
        "git_commit": "24b81340554b4c2ab99bd8fd0125011df20e4425",
        "license": "Apache-2.0",
        "license_file": "LICENSE",
        "license_sha256": "cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30",
    },
    "incentre-lattices": {
        "git_commit": "e4c6c51c0b4c2097a301e7a72eff3017bf3903f7",
        "license": "MIT",
        "license_file": "LICENSE",
        "license_sha256": "6933650c5e128f21056db24f8fa013d59eb2667ac8df2247d3e6e3bc327b4ad2",
    },
    "math0": {
        "git_commit": "bd40c512536afa7247b2d387c27d004f9fe5744e",
        "license": "Apache-2.0",
        "license_file": "LICENSE",
        "license_sha256": "cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30",
    },
}

# Non-self-matching host path check needle
_HOST_HOME_NEEDLE = "/ho" + "me/"

# Forbidden path tokens (case-insensitive, NFKC-normalized) — hard-rejected fail-closed
FORBIDDEN_PATH_TOKENS = (
    "staged_phase2",
    "staged_phase2b",
    "verified-reasoning-lean4",
    "hold_private_tos",
    "meta_wave",
    "chabi",
    "credentials.toml",
    "goedel-prover-v3-train",
    "nemotron-math-proofs",
    "deepseek-prover",
    "goedel-pset",
    "lean-workbook-proofs",
)

# Forbidden content markers (case-insensitive, NFKC-normalized) — hard-rejected fail-closed
_FORBIDDEN_CONTENT_RE = re.compile(
    r"(?:HOLD_PRIVATE_TOS|Meta\s+Model\s+API|CC[\s\-_]BY[\s\-_]SA|ShareAlike|"
    r"AGPL[\s\-_]3\.0|GPL[\s\-_]3\.0|All\s+Rights\s+Reserved)",
    re.IGNORECASE,
)

# Per-file SPDX license header extractor
_SPDX_HEADER_RE = re.compile(r"SPDX-License-Identifier:\s*([A-Za-z0-9._+\-]+)")

# Extended banned constructs in comment/string-stripped Pure-Init corpus files (P1-3)
_CORPUS_BANNED_CONSTRUCT_RE = re.compile(
    r"(?:"
    r"\b(?:sorry|admit|sorryAx|axiom|opaque|unsafe|partial|implemented_by|extern|meta|"
    r"native_decide|bv_decide|Lean\.ofReduceBool|Lean\.trustCompiler|ofReduceBool|trustCompiler|"
    r"Grind\.BVDecide|IO|System|Classical|addDecl|Lean\.Elab|Lean\.Meta|Lean\.Environment|Lean\.addDecl)\b"
    r"|(?<![.\w])(?:set_option|macro_rules|macro|elab_rules|elab|run_cmd|run_elab|"
    r"syntax_rules|syntax|declare_syntax_cat|notation|infixl|infixr|infix|prefix|postfix)\b"
    r"|(?<![.\w])(?:local|scoped)\s+instance\b"
    r"|#\s*(?:eval|reduce|check|exit|guard_msgs|guard|synth|align|where)\b"
    r")"
)

# Banned constructs inside any extracted theorem's context_prefix (also rejects `#print`!)
_CONTEXT_PREFIX_HASH_RE = re.compile(r"#\s*[A-Za-z_][A-Za-z0-9_]*")

# Catch `import Foo`, `public import Foo`, `private import Foo` (P2-6)
_IMPORT_LINE_RE = re.compile(
    r"^\s*(?:(?:public|private)\s+)?import\s+([A-Za-z0-9_.]+)",
    re.MULTILINE,
)

# Column-0 Lean 4 top-level declaration keywords
_TOPLEVEL_START_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*"
    r"(?:(?:private|protected|noncomputable|unsafe|partial|local|scoped)\s+)*"
    r"(theorem|lemma|def|abbrev|structure|class|inductive|instance|axiom|opaque|example|"
    r"namespace|section|end|open|variable|universe|attribute|set_option|mutual|"
    r"macro|syntax|elab|notation|infix|infixl|infixr|prefix|postfix|deriving|#"
    r")\b"
)

_THEOREM_DECL_RE = re.compile(
    r"^(?:(protected)\s+)?theorem\s+([A-Za-z_«][A-Za-z0-9_.'₀-₉«»]*)"
)

_NAMESPACE_OPEN_RE = re.compile(r"^namespace\s+([A-Za-z0-9_.]+)")
_SECTION_OPEN_RE = re.compile(r"^section(?:\s+([A-Za-z0-9_.]+))?")
_END_BLOCK_RE = re.compile(r"^end(?:\s+([A-Za-z0-9_.]+))?")
_MUTUAL_OPEN_RE = re.compile(r"^mutual\b")

# ---------------------------------------------------------------------------
# Alpha-Equivalence Signature Canonicalizer (P0-4, co-designed with qwen4-max)
# ---------------------------------------------------------------------------

_OPENERS: dict[str, str] = {"(": ")", "[": "]", "{": "}", "⦃": "⦄", "⟨": "⟩"}
_CLOSERS: frozenset[str] = frozenset(_OPENERS.values())
_MULTI_OPS: tuple[str, ...] = tuple(
    sorted(
        ["...", ":=", "::", "->", "=>", "<-", "==", "!=", "&&", "||", "<=", ">=", "<<", ">>", ".."],
        key=len,
        reverse=True,
    )
)
_QUANT_KEYWORDS = ("∀", "forall", "Π")
_EXISTS_KEYWORDS = ("∃", "exists")
_FUN_KEYWORDS = ("fun", "λ")
_SIG_MODIFIERS = ("private", "protected", "noncomputable", "partial", "unsafe", "meta", "scoped", "local")


def _is_sig_ident_start(ch: str) -> bool:
    return ch.isalpha() or ch == "_" or ch == "«"


def _is_sig_ident_char(ch: str) -> bool:
    return ch.isalnum() or ch in ("_", "'")


def _tokenize_lean_sig(src: str) -> list[str]:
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
        if _is_sig_ident_start(c):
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
        if c.isdigit():
            j = i + 1
            while j < n and (src[j].isalnum() or src[j] == "_"):
                j += 1
            toks.append(src[i:j])
            i = j
            continue
        matched: str | None = None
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


def _sig_ident_name(tok: str) -> str:
    if tok.startswith("«") and tok.endswith("»"):
        return tok[1:-1]
    return tok


def _is_sig_ident_tok(tok: str) -> bool:
    return bool(tok) and _is_sig_ident_start(tok[0]) and tok not in _OPENERS and tok not in _CLOSERS


def _sig_match_close(toks: list[str], i: int) -> int:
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


def _sig_split_top(toks: list[str], sep: str) -> tuple[list[str], list[str]] | None:
    depth = 0
    for j, t in enumerate(toks):
        if t in _OPENERS:
            depth += 1
        elif t in _CLOSERS:
            depth -= 1
        elif depth == 0 and t == sep:
            return toks[:j], toks[j + 1 :]
    return None


def _sig_find_boundary(toks: list[str], start: int, seps: tuple[str, ...]) -> int:
    depth = 0
    for j in range(start, len(toks)):
        t = toks[j]
        if t in _OPENERS:
            depth += 1
        elif t in _CLOSERS:
            if depth == 0:
                return j
            depth -= 1
        elif depth == 0 and t in seps:
            return j
    return len(toks)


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
        if name and name != "_":
            self.scope[-1][name] = canon

    def _lookup(self, name: str) -> str | None:
        for frame in reversed(self.scope):
            if name in frame:
                return frame[name]
        return None

    def _resolve_token(self, t: str) -> str:
        if not _is_sig_ident_tok(t):
            return t
        parts = t.split(".")
        base = _sig_ident_name(parts[0])
        canon = self._lookup(base)
        if canon is not None:
            parts[0] = canon
            return ".".join(parts)
        if base in self.universe_map:
            parts[0] = self.universe_map[base]
            return ".".join(parts)
        return t

    def _walk(self, toks: list[str]) -> list[str]:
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
            if region[k] in _OPENERS:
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

        # Fail closed on truncated/malformed `let` lacking `:=` (prevents P2-2 collapse!)
        require_ok(i < len(toks) and toks[i] == ":=", "ERR_CANON_LET_ASSIGN", "Malformed/truncated `let` missing ':=' in signature")
        i += 1
        # Stop RHS at `;`, `in`, or next top-level `let` so sequential newline-separated lets bind cleanly!
        j = _sig_find_boundary(toks, i, (";", "in", "let"))
        value_toks = toks[i:j]
        require_ok(len(value_toks) > 0, "ERR_CANON_LET_EMPTY_RHS", "Malformed `let` with empty RHS in signature")

        type_str = " ".join(self._walk(type_toks)) if type_toks else None
        value_str = " ".join(self._walk(value_toks))

        # Bind names after evaluating RHS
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


def canonicalize_lean_signature_alpha(stmt_sig: str) -> str:
    """Return de Bruijn alpha-equivalence canonical signature key for a Lean 4 theorem header.

    Unifies theorem-header binders `(x y : T)` / `{x : T}` / `⦃x : T⦄` and leading `∀`/`forall`/`Π`,
    alpha-renames universe params `.{u, v}` and bound variables (`_v0`, `_v1`, ...) including dotted
    projections (`a.NonNeg` -> `_v0.NonNeg`) while keeping free qualified names (`Int.ofNat`) intact,
    and canonicalizes operator spacing so `-(-x)=x` == `-(-a) = a`.
    """
    require_ok(type(stmt_sig) is str, "ERR_CANON_TYPE", "stmt_sig must be str")
    cleaned = lex_lean_strip_comments_and_strings(stmt_sig, strict_unclosed=True)
    toks = _tokenize_lean_sig(cleaned)

    i = 0
    while i + 1 < len(toks) and toks[i] == "@" and toks[i + 1] == "[":
        m = _sig_match_close(toks, i + 1)
        i = m + 1
    while i < len(toks) and toks[i] in _SIG_MODIFIERS:
        i += 1
    universe_map: dict[str, str] = {}
    if i < len(toks) and toks[i] in ("theorem", "lemma"):
        i += 1
        require_ok(i < len(toks), "ERR_CANON_NO_NAME", "theorem/lemma missing name")
        i += 1
        if i + 1 < len(toks) and toks[i] == "." and toks[i + 1] == "{":
            m = _sig_match_close(toks, i + 1)
            uvars = [_sig_ident_name(t) for t in toks[i + 2 : m] if _is_sig_ident_tok(t)]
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
    require_ok(p < len(remainder) and remainder[p] == ":", "ERR_CANON_NO_COLON", "Signature missing statement ':'")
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


# ---------------------------------------------------------------------------
# Clean Licensed Sources & Fail-Closed Quarantine / Root+SPDX License Gates
# ---------------------------------------------------------------------------


def default_clean_sources() -> list[dict[str, str]]:
    """Return ONLY explicitly root-LICENSE-verified Apache-2.0 / MIT Pure-Init repos.

    Note: `pc-wsc-seq`, `pc-wsc-v1`, and `ground0-para-polytr` have been upstreamed under
    `$HOME/Projects/ground0/packages/` (which carries an explicit root Apache-2.0 `LICENSE`),
    so all 4 default sources carry verified root `LICENSE` files with zero unlicensed dirs!
    """
    home = os.environ.get("HOME", "")
    require_ok(bool(home), "ERR_HOME_UNSET", "HOME environment variable is unset")
    base = Path(home)
    return [
        {"name": "incentre-lattices", "license": "MIT", "root": str(base / "Projects" / "incentre-lattices")},
        {"name": "bayt-al-hikma", "license": "Apache-2.0", "root": str(base / "Projects" / "bayt-al-hikma")},
        {"name": "ground0", "license": "Apache-2.0", "root": str(base / "Projects" / "ground0")},
        {"name": "math0", "license": "Apache-2.0", "root": str(base / "Projects" / "math0")},
    ]


def resolve_file_spdx_license(raw_text: str, declared_repo_license: str) -> str:
    """Validate per-file `SPDX-License-Identifier` headers (P1-2) and return accurate file license."""
    require_ok(
        declared_repo_license in ALLOWED_LICENSES,
        "ERR_QUARANTINE_LICENSE",
        f"Disallowed repo license {declared_repo_license!r}",
    )
    found = [m.group(1).strip() for m in _SPDX_HEADER_RE.finditer(raw_text)]
    if not found:
        return declared_repo_license
    for spdx in found:
        require_ok(
            spdx in ALLOWED_LICENSES,
            "ERR_QUARANTINE_LICENSE",
            f"Disallowed per-file SPDX-License-Identifier {spdx!r}; only {sorted(ALLOWED_LICENSES)} permitted",
        )
    # If all SPDX headers agree on an allowed license (e.g. MIT inside Apache-2.0 repo), record it accurately
    uniq = sorted(set(found))
    return uniq[0] if len(uniq) == 1 else declared_repo_license


def check_quarantine_or_raise(
    file_path: Path,
    *,
    declared_license: str,
    raw_text: str | None = None,
    root_dir: Path | None = None,
) -> bytes:
    """Fail-closed quarantine & license gate (NFKC-aware, symlink-safe, 0600/0700 rejecting)."""
    require_ok(
        type(declared_license) is str and declared_license in ALLOWED_LICENSES,
        "ERR_QUARANTINE_LICENSE",
        f"Disallowed license {declared_license!r} for {file_path.name}; only Apache-2.0/MIT permitted",
    )

    path_norm = unicodedata.normalize("NFKC", str(file_path)).lower()
    for tok in FORBIDDEN_PATH_TOKENS:
        if tok in path_norm:
            raise SGQ4Error(
                "ERR_QUARANTINE_META_TOS",
                f"Quarantined path token {tok!r} detected in {file_path.name}",
            )

    # P2-5: ALWAYS enforce private 0700 directory boundary (fall back to file_path.parent if root_dir is None!)
    boundary = root_dir if root_dir is not None else file_path.parent
    raw_bytes = read_regular_bytes(
        file_path,
        allow_private_0600=False,
        private_dir_boundary=boundary,
    )
    if b"\r" in raw_bytes:
        raise SGQ4Error("ERR_CRLF_REJECTED", f"CR byte rejected in {file_path.name}")
    text = raw_text if raw_text is not None else raw_bytes.decode("utf-8")

    # P2-6: Check both raw and NFKC-normalized text for forbidden ToS / copyleft markers
    for variant in (text, unicodedata.normalize("NFKC", text)):
        m = _FORBIDDEN_CONTENT_RE.search(variant)
        if m is not None:
            raise SGQ4Error(
                "ERR_QUARANTINE_CONTENT_TOS",
                f"Quarantined license/ToS marker {m.group(0)!r} detected in {file_path.name}",
            )

    # P1-2: Validate any per-file SPDX header against ALLOWED_LICENSES
    resolve_file_spdx_license(text, declared_license)

    hidden = find_hidden_unicode(text)
    if hidden:
        raise SGQ4Error(
            "ERR_HIDDEN_UNICODE",
            f"Hidden Unicode codepoint U+{hidden[0][1]:04X} at offset {hidden[0][0]} in {file_path.name}",
        )

    return raw_bytes


def verify_root_license(root_dir: Path, declared_license: str) -> str:
    """Fail-closed root LICENSE verifier (P1-2): NEVER skips missing LICENSE — rejects unlicensed repos!"""
    require_ok(
        declared_license in ALLOWED_LICENSES,
        "ERR_QUARANTINE_LICENSE",
        f"Root {root_dir.name} has disallowed license {declared_license!r}",
    )
    require_ok(not root_dir.is_symlink() and root_dir.is_dir(), "ERR_ROOT_DIR_INVALID", f"Invalid source dir: {root_dir.name}")

    lic_path: Path | None = None
    for cand_name in ("LICENSE", "LICENSE.txt", "LICENSE.md", "COPYING"):
        cand = root_dir / cand_name
        if cand.exists() or cand.is_symlink():
            require_ok(not cand.is_symlink(), "ERR_LICENSE_SYMLINK", f"Symlinked license file rejected: {root_dir.name}/{cand_name}")
            lic_path = cand
            break

    require_ok(
        lic_path is not None and lic_path.is_file(),
        "ERR_LICENSE_MISSING",
        f"Missing required root LICENSE/COPYING file in source repo {root_dir.name!r} (unlicensed repos rejected fail-closed)",
    )
    lic_txt = read_regular_text_lf(
        lic_path,  # type: ignore[arg-type]
        allow_private_0600=False,
        reject_cr=False,
        private_dir_boundary=root_dir,
    )
    low = unicodedata.normalize("NFKC", lic_txt).lower()
    if declared_license == "Apache-2.0":
        require_ok(
            "apache license" in low and "version 2.0" in low,
            "ERR_LICENSE_MISMATCH",
            f"Apache-2.0 text mismatch in {root_dir.name}/{lic_path.name}",  # type: ignore[union-attr]
        )
    elif declared_license == "MIT":
        require_ok(
            ("mit license" in low) or ("permission is hereby granted, free of charge" in low),
            "ERR_LICENSE_MISMATCH",
            f"MIT text mismatch in {root_dir.name}/{lic_path.name}",  # type: ignore[union-attr]
        )
    require_ok(
        ("cc by-sa" not in low) and ("cc_by_sa" not in low) and ("sharealike" not in low) and ("agpl" not in low) and ("gnu general public" not in low),
        "ERR_QUARANTINE_LICENSE",
        f"Copyleft/disallowed text in {root_dir.name}/{lic_path.name}",  # type: ignore[union-attr]
    )
    return lic_path.name  # type: ignore[union-attr]


def find_nearest_toolchain(file_path: Path, root_dir: Path) -> str | None:
    cur = file_path.parent
    while True:
        tc = cur / "lean-toolchain"
        if tc.exists() and not tc.is_symlink():
            return read_regular_text_lf(tc, allow_private_0600=True, reject_cr=False).strip()
        if cur == root_dir or cur.parent == cur:
            break
        cur = cur.parent
    return None


def _normalize_statement_signature(stmt_sig: str) -> tuple[str, str]:
    """Return (normalized_full_header, normalized_anonymous_signature)."""
    cleaned = lex_lean_strip_comments_and_strings(stmt_sig, strict_unclosed=True)
    collapsed = " ".join(cleaned.split())
    anon = re.sub(r"^(?:@\[[^\]]*\]\s*)*", "", collapsed)
    anon = re.sub(r"^(?:protected\s+)?theorem\s+(?:«[^»]+»|[A-Za-z_][A-Za-z0-9_.'₀-₉]*)(?:\.\{[^}]*\})?\s*", "", anon)
    anon = " ".join(anon.split())
    return collapsed, anon


def _find_proof_split_offset(cleaned_block: str) -> int | None:
    """Find character offset inside `cleaned_block` where proof body begins (`:=` or equation `|`).

    Fixes P2-2: tracks top-level `let ... :=` bindings inside the statement type so
    `theorem foo : let x := 1; x = 1 := rfl` splits cleanly at the proof `:= rfl`!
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
        if ch.isalpha() or ch == "_":
            j = i + 1
            while j < n and (cleaned_block[j].isalnum() or cleaned_block[j] in ("_", "'")):
                j += 1
            word = cleaned_block[i:j]
            if depth == 0 and seen_top_colon and word == "let":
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
            if seen_top_colon and pending_let_assign == 0 and ch == "|":
                line_start = cleaned_block.rfind("\n", 0, i) + 1
                if cleaned_block[line_start:i].strip() == "":
                    return i
        i += 1
    return None


def _compute_module_family(repo_name: str, rel_path: str) -> str:
    """Canonical family key keeping closely related theorem files in the same split."""
    stem = Path(rel_path).stem.lower()
    if "sumorgap" in stem or "ulasstern" in stem:
        return "family:sum_or_gap"
    if "pcwsc" in stem or "smollm2" in stem:
        return "family:pc_wsc"
    if "ground0para" in stem or "ground0polytr" in stem or "ground0pcwsc" in stem:
        return "family:ground0_para_polytr"
    if "alkashi" in stem or "contractivebirkhoff" in stem:
        return "family:alkashi_birkhoff"
    if "incentre" in stem or "cwcsiliquant" in stem:
        return "family:cwc_incentre"
    if "chantless" in stem or "bf16bitpack" in stem:
        return "family:feistel_bf16"
    if "mlaspec" in stem or "ssmlambda0" in stem:
        return "family:ssm_mla"
    if "prcollapse" in stem or "orthgate" in stem:
        return "family:whitening_orth"
    if "heritage" in stem or "rawarabic" in stem or "intpoly" in stem or "intringnorm" in stem or "horology" in stem:
        return "family:bayt_heritage"
    if "openmath" in stem or "probformer" in stem or "weightspace" in stem:
        return "family:openmath_probformer"
    if "turan" in stem or "circcss" in stem or "halftie" in stem:
        return "family:turan_circcss"
    if "f1hypercar" in stem or "aeromaritime" in stem or "vehicle" in stem:
        return f"family:physical_ops:{stem}"
    return f"family:{repo_name}:{stem}"


def extract_theorems_from_lean_source(
    raw_text: str,
    *,
    repo_name: str,
    rel_path: str,
    declared_license: str,
    file_sha256: str,
) -> list[dict[str, Any]]:
    """Extract clean standalone Pure-Init public/protected theorems from one Lean file."""
    effective_license = resolve_file_spdx_license(raw_text, declared_license)
    cleaned = lex_lean_strip_comments_and_strings(raw_text, strict_unclosed=True)
    raw_lines = raw_text.splitlines(keepends=True)
    clean_lines = cleaned.splitlines(keepends=True)
    require_ok(len(raw_lines) == len(clean_lines), "ERR_LINE_COUNT_MISMATCH", f"Line count mismatch in {rel_path}")

    line_offsets: list[int] = []
    pos = 0
    for ln in raw_lines:
        line_offsets.append(pos)
        pos += len(ln)
    line_offsets.append(pos)

    top_indices: list[tuple[int, str]] = []
    for idx, cln in enumerate(clean_lines):
        if not cln or cln[0] in (" ", "\t", "\n"):
            continue
        m = _TOPLEVEL_START_RE.match(cln)
        if m is not None:
            top_indices.append((idx, m.group(1)))

    scope_stack: list[tuple[str, str]] = []
    mutual_depth = 0
    records: list[dict[str, Any]] = []
    module_name = Path(rel_path).stem
    module_id = f"{repo_name}/{rel_path}"
    module_family = _compute_module_family(repo_name, rel_path)

    for k, (line_idx, kw) in enumerate(top_indices):
        cln = clean_lines[line_idx]
        next_line_idx = top_indices[k + 1][0] if k + 1 < len(top_indices) else len(raw_lines)

        if kw == "mutual" and _MUTUAL_OPEN_RE.match(cln):
            mutual_depth += 1
            scope_stack.append(("mutual", ""))
            continue
        if kw == "namespace":
            nm = _NAMESPACE_OPEN_RE.match(cln)
            if nm is not None:
                scope_stack.append(("namespace", nm.group(1)))
            continue
        if kw == "section":
            sm = _SECTION_OPEN_RE.match(cln)
            scope_stack.append(("section", (sm.group(1) or "") if sm else ""))
            continue
        if kw == "end":
            em = _END_BLOCK_RE.match(cln)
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

        if kw != "theorem" or mutual_depth > 0:
            continue
        if re.match(r"^(?:@\[[^\]]*\]\s*)*private\b", cln):
            continue
        if cln.startswith("@["):
            continue
        prev_idx = line_idx - 1
        while prev_idx >= 0 and clean_lines[prev_idx].strip() == "":
            prev_idx -= 1
        if prev_idx >= 0 and clean_lines[prev_idx].lstrip().startswith("@["):
            continue

        tm = _THEOREM_DECL_RE.match(cln)
        if tm is None:
            continue
        local_name = tm.group(2)

        decl_start = line_offsets[line_idx]
        # Reject any theorem whose context_prefix contains `#<command>` (e.g. `#print` / `#eval`)
        clean_prefix = cleaned[:decl_start]
        if _CONTEXT_PREFIX_HASH_RE.search(clean_prefix) is not None:
            continue

        end_line_idx = next_line_idx
        while end_line_idx > line_idx + 1 and clean_lines[end_line_idx - 1].strip() == "":
            end_line_idx -= 1
        decl_end = line_offsets[end_line_idx]
        raw_block = raw_text[decl_start:decl_end]
        clean_block = cleaned[decl_start:decl_end]

        split_off = _find_proof_split_offset(clean_block)
        if split_off is None:
            continue

        statement_sig = raw_block[:split_off].rstrip()
        if raw_block[split_off : split_off + 1] == "|":
            bar_line_start = raw_block.rfind("\n", 0, split_off) + 1
            raw_eq_body = raw_block[bar_line_start:].rstrip()
            eq_lines = raw_eq_body.splitlines()
            min_indent = min(
                (len(ln) - len(ln.lstrip(" ")) for ln in eq_lines if ln.strip() != ""),
                default=0,
            )
            proof_body = "\n".join(ln[min_indent:] if len(ln) >= min_indent else ln for ln in eq_lines).rstrip()
        else:
            proof_body = raw_block[split_off:].strip()
        if not statement_sig or not proof_body or len(proof_body) < 3:
            continue
        if not (proof_body.startswith(":=") or proof_body.startswith("|")):
            continue

        active_ns = [nm for kind, nm in scope_stack if kind == "namespace" and nm]
        qualified_name = ".".join(active_ns + [local_name]) if active_ns else local_name
        context_prefix = raw_text[:decl_start]
        context_prefix_sha = sha256_text(context_prefix)

        norm_header, norm_anon = _normalize_statement_signature(statement_sig)
        if not norm_anon or ":" not in norm_anon:
            continue
        try:
            alpha_canon = canonicalize_lean_signature_alpha(statement_sig)
        except SGQ4Error:
            continue

        stmt_sha = sha256_text(norm_anon)
        alpha_sha = sha256_text(alpha_canon)
        header_sha = sha256_text(norm_header)
        record_id = sha256_text(f"{module_id}::{qualified_name}::{line_idx + 1}")[:16]

        records.append(
            {
                "record_id": record_id,
                "source_repo": repo_name,
                "license": effective_license,
                "rel_path": rel_path,
                "file_sha256": file_sha256,
                "module": module_name,
                "module_id": module_id,
                "module_family": module_family,
                "theorem_name": local_name,
                "qualified_name": qualified_name,
                "line_number": line_idx + 1,
                "lean_toolchain": REQUIRED_TOOLCHAIN,
                "decl_start_char": decl_start,
                "context_prefix_sha256": context_prefix_sha,
                "statement_signature": statement_sig,
                "proof_body": proof_body,
                "exact_header_sha256": header_sha,
                "normalized_statement_sha256": stmt_sha,
                "alpha_canonical_statement_sha256": alpha_sha,
            }
        )

    return records


def materialize_record(record: dict[str, Any], module_sources: dict[str, Any]) -> dict[str, Any]:
    """Reconstruct full record with fail-closed SHA-256 verification of `context_prefix`."""
    modules = module_sources["modules"] if "modules" in module_sources else module_sources
    mod_id = record["module_id"]
    require_ok(mod_id in modules, "ERR_MODULE_SOURCE_MISSING", f"Missing module source for {mod_id!r}")
    src_entry = modules[mod_id]
    src_text = src_entry["source_text"]
    require_ok(
        sha256_text(src_text) == record["file_sha256"],
        "ERR_MODULE_SOURCE_SHA_MISMATCH",
        f"File SHA mismatch for {mod_id!r}",
    )
    decl_start = record["decl_start_char"]
    require_ok(
        type(decl_start) is int and 0 <= decl_start <= len(src_text),
        "ERR_DECL_START_BOUNDS",
        f"Invalid decl_start_char={decl_start!r} for {mod_id!r}",
    )
    prefix = src_text[:decl_start]
    require_ok(
        sha256_text(prefix) == record["context_prefix_sha256"],
        "ERR_CONTEXT_PREFIX_SHA_MISMATCH",
        f"context_prefix SHA-256 mismatch for {record['record_id']}",
    )
    out = dict(record)
    out["context_prefix"] = prefix
    return out


def verify_split_invariants(
    splits: dict[str, list[dict[str, Any]]],
    *,
    require_nonempty: bool = True,
) -> dict[str, Any]:
    """Fail-closed verification of module-disjointness & 0 exact + 0 alpha cross-split leaks (P0-4)."""
    split_names = ("train", "val", "test_pure_init")
    for s in split_names:
        require_ok(s in splits and type(splits[s]) is list, "ERR_SPLIT_MISSING", f"Missing split {s!r}")
        if require_nonempty:
            require_ok(len(splits[s]) > 0, "ERR_SPLIT_EMPTY", f"Empty split {s!r}")

    mods: dict[str, set[str]] = {}
    fams: dict[str, set[str]] = {}
    stmts: dict[str, set[str]] = {}
    alphas: dict[str, set[str]] = {}
    hdrs: dict[str, set[str]] = {}

    for s in split_names:
        mset: set[str] = set()
        fset: set[str] = set()
        sset: set[str] = set()
        aset: set[str] = set()
        hset: set[str] = set()
        for rec in splits[s]:
            require_ok(rec["license"] in ALLOWED_LICENSES, "ERR_QUARANTINE_LICENSE", f"Disallowed license in {s}")
            for field in ("source_repo", "rel_path", "module", "module_id", "module_family", "qualified_name"):
                val = str(rec[field])
                require_ok(_HOST_HOME_NEEDLE not in val, "ERR_HOST_PATH_LEAK", f"Host path leak in {field}")
                low = unicodedata.normalize("NFKC", val).lower()
                for tok in FORBIDDEN_PATH_TOKENS:
                    require_ok(tok not in low, "ERR_QUARANTINE_META_TOS", f"Quarantined token {tok!r} in {field}")
            # Dynamically recompute alpha-canonical SHA from statement_signature so forged hashes cannot pass!
            live_alpha_sha = sha256_text(canonicalize_lean_signature_alpha(rec["statement_signature"]))
            if "alpha_canonical_statement_sha256" in rec:
                require_ok(
                    rec["alpha_canonical_statement_sha256"] == live_alpha_sha,
                    "ERR_ALPHA_SHA_MISMATCH",
                    f"alpha_canonical_statement_sha256 mismatch on {rec.get('record_id')}",
                )
            mset.add(rec["module_id"])
            fset.add(rec["module_family"])
            sset.add(rec["normalized_statement_sha256"])
            aset.add(live_alpha_sha)
            hset.add(rec["exact_header_sha256"])
        mods[s] = mset
        fams[s] = fset
        stmts[s] = sset
        alphas[s] = aset
        hdrs[s] = hset

    pairs = (("train", "val"), ("train", "test_pure_init"), ("val", "test_pure_init"))
    for a, b in pairs:
        mod_ov = mods[a] & mods[b]
        require_ok(len(mod_ov) == 0, "ERR_CROSS_SPLIT_MODULE_LEAK", f"Module overlap {a}/{b}: {sorted(mod_ov)[:3]}")
        fam_ov = fams[a] & fams[b]
        require_ok(len(fam_ov) == 0, "ERR_CROSS_SPLIT_FAMILY_LEAK", f"Family overlap {a}/{b}: {sorted(fam_ov)[:3]}")
        stmt_ov = stmts[a] & stmts[b]
        require_ok(
            len(stmt_ov) == 0,
            "ERR_CROSS_SPLIT_STATEMENT_LEAK",
            f"Normalized statement SHA-256 leak between {a} and {b}: {len(stmt_ov)} overlapping statements",
        )
        alpha_ov = alphas[a] & alphas[b]
        require_ok(
            len(alpha_ov) == 0,
            "ERR_CROSS_SPLIT_ALPHA_LEAK",
            f"Alpha-canonical statement SHA-256 leak between {a} and {b}: {len(alpha_ov)} overlapping statements",
        )
        hdr_ov = hdrs[a] & hdrs[b]
        require_ok(
            len(hdr_ov) == 0,
            "ERR_CROSS_SPLIT_HEADER_LEAK",
            f"Exact header SHA-256 leak between {a} and {b}: {len(hdr_ov)} overlapping headers",
        )

    total = sum(len(splits[s]) for s in split_names)
    return {
        "cross_split_module_overlap": 0,
        "cross_split_family_overlap": 0,
        "cross_split_statement_overlap": 0,
        "cross_split_alpha_overlap": 0,
        "cross_split_header_overlap": 0,
        "split_counts": {s: len(splits[s]) for s in split_names},
        "split_ratios_realized": {s: round(len(splits[s]) / float(total), 4) if total > 0 else 0.0 for s in split_names},
        "split_module_counts": {s: len(mods[s]) for s in split_names},
        "split_family_counts": {s: len(fams[s]) for s in split_names},
    }


def allocate_module_disjoint_splits(
    records: list[dict[str, Any]],
    *,
    seed: int = DEFAULT_SEED,
    val_ratio: float = 0.10,
    test_ratio: float = 0.15,
) -> dict[str, list[dict[str, Any]]]:
    """Deterministically assign whole module families to train/val/test_pure_init near 75/10/15 (P2-1)."""
    by_family: dict[str, list[dict[str, Any]]] = {}
    for rec in records:
        by_family.setdefault(rec["module_family"], []).append(rec)

    families = sorted(
        by_family.keys(),
        key=lambda fam: (sha256_text(f"{seed}:{fam}"), fam),
    )
    require_ok(len(families) >= 3, "ERR_TOO_FEW_FAMILIES", f"Need >=3 distinct module families, got {len(families)}")

    total = len(records)
    target_val = max(1, int(round(total * val_ratio)))
    target_test = max(1, int(round(total * test_ratio)))
    max_single_test = max(1, int(total * 0.06))
    max_single_val = max(1, int(total * 0.06))

    splits: dict[str, list[dict[str, Any]]] = {"train": [], "val": [], "test_pure_init": []}
    assigned: set[str] = set()

    # Deterministic greedy fill preferring diverse moderate families for test_pure_init (~15%) & val (~10%)
    for fam in families:
        recs = by_family[fam]
        if len(recs) <= max_single_test and len(splits["test_pure_init"]) + len(recs) <= int(round(total * (test_ratio + 0.025))):
            if len(splits["test_pure_init"]) < target_test:
                splits["test_pure_init"].extend(recs)
                assigned.add(fam)
                continue
        if len(recs) <= max_single_val and len(splits["val"]) + len(recs) <= int(round(total * (val_ratio + 0.025))):
            if len(splits["val"]) < target_val:
                splits["val"].extend(recs)
                assigned.add(fam)
                continue

    # Guarantee non-empty val and test_pure_init even on tiny synthetic corpora
    unassigned = [f for f in families if f not in assigned]
    if not splits["test_pure_init"] and unassigned:
        pick = min(unassigned, key=lambda f: (len(by_family[f]), f))
        splits["test_pure_init"].extend(by_family[pick])
        assigned.add(pick)
        unassigned.remove(pick)
    if not splits["val"] and unassigned:
        pick = min(unassigned, key=lambda f: (len(by_family[f]), f))
        splits["val"].extend(by_family[pick])
        assigned.add(pick)
        unassigned.remove(pick)

    for fam in families:
        if fam not in assigned:
            splits["train"].extend(by_family[fam])

    for s in ("train", "val", "test_pure_init"):
        splits[s].sort(key=lambda r: (r["module_id"], r["line_number"], r["qualified_name"], r["record_id"]))

    return splits


def _validate_lean_text_quarantine(
    raw_bytes: bytes,
    *,
    file_label: str,
    declared_license: str,
) -> tuple[str, str]:
    """Fail-closed quarantine & license validation on raw Lean source bytes (shared by live & locked paths)."""
    require_ok(
        type(declared_license) is str and declared_license in ALLOWED_LICENSES,
        "ERR_QUARANTINE_LICENSE",
        f"Disallowed license {declared_license!r} for {file_label}; only Apache-2.0/MIT permitted",
    )
    path_norm = unicodedata.normalize("NFKC", file_label).lower()
    for tok in FORBIDDEN_PATH_TOKENS:
        if tok in path_norm:
            raise SGQ4Error(
                "ERR_QUARANTINE_META_TOS",
                f"Quarantined path token {tok!r} detected in {file_label}",
            )
    if b"\r" in raw_bytes:
        raise SGQ4Error("ERR_CRLF_REJECTED", f"CR byte rejected in {file_label}")
    text = raw_bytes.decode("utf-8")
    for variant in (text, unicodedata.normalize("NFKC", text)):
        m = _FORBIDDEN_CONTENT_RE.search(variant)
        if m is not None:
            raise SGQ4Error(
                "ERR_QUARANTINE_CONTENT_TOS",
                f"Quarantined license/ToS marker {m.group(0)!r} detected in {file_label}",
            )
    eff_lic = resolve_file_spdx_license(text, declared_license)
    hidden = find_hidden_unicode(text)
    if hidden:
        raise SGQ4Error(
            "ERR_HIDDEN_UNICODE",
            f"Hidden Unicode codepoint U+{hidden[0][1]:04X} at offset {hidden[0][0]} in {file_label}",
        )
    return text, eff_lic


def build_source_lock_doc(
    *,
    module_sources: dict[str, Any],
    module_sources_sha256: str,
    pinned_repos: dict[str, dict[str, str]] | None = None,
) -> dict[str, Any]:
    """Construct deterministic `sgq4_source_lock.v1` manifest pinning repo commits + 44 file SHA-256s (P1-1)."""
    require_ok(HEX64_RE.match(module_sources_sha256) is not None, "ERR_SOURCE_LOCK_SHA_FMT", "Invalid module_sources_sha256")
    repos = dict(sorted((PINNED_CLEAN_SOURCE_COMMITS if pinned_repos is None else pinned_repos).items()))
    modules = module_sources.get("modules")
    require_ok(type(modules) is dict and len(modules) > 0, "ERR_SOURCE_LOCK_EMPTY", "module_sources.modules must be non-empty")

    locked_files: list[dict[str, str]] = []
    for mod_id in sorted(modules.keys()):
        entry = modules[mod_id]
        raw_sha = sha256_bytes(str(entry["source_text"]).encode("utf-8"))
        require_ok(raw_sha == str(entry["file_sha256"]), "ERR_SOURCE_LOCK_FILE_SHA", f"Hash mismatch for {mod_id}")
        repo = str(entry["source_repo"])
        require_ok(repo in repos, "ERR_SOURCE_LOCK_UNKNOWN_REPO", f"Unpinned source_repo {repo!r}")
        locked_files.append(
            {
                "file_sha256": raw_sha,
                "license": str(entry["license"]),
                "module_id": str(mod_id),
                "rel_path": str(entry["rel_path"]),
                "source_repo": repo,
            }
        )
    core: dict[str, Any] = {
        "schema": "sgq4_source_lock.v1",
        "study_id": "EXP-SGQ4-V1",
        "lean_toolchain": REQUIRED_TOOLCHAIN,
        "module_sources_sha256": module_sources_sha256,
        "locked_file_count": len(locked_files),
        "pinned_repos": repos,
        "locked_files": locked_files,
    }
    out = dict(core)
    out["payload_sha256"] = sha256_bytes(canonical_json_bytes(core))
    return out


def verify_source_lock_and_modules(
    source_lock_path: Path = DEFAULT_SOURCE_LOCK_PATH,
    module_sources_path: Path = DEFAULT_MODULE_SOURCES_PATH,
) -> tuple[dict[str, Any], dict[str, Any], str, str]:
    """Verify `source_lock.json` and vendored `module_sources.json` fail-closed against exact SHA-256 digests (P1-1)."""
    lock_bytes = read_regular_bytes(source_lock_path, allow_private_0600=True)
    lock_raw_sha = sha256_bytes(lock_bytes)
    lock = loads_strict_json(lock_bytes.decode("utf-8"))
    require_ok(type(lock) is dict and lock.get("schema") == "sgq4_source_lock.v1", "ERR_SOURCE_LOCK_SCHEMA", "Invalid source_lock.json schema")
    require_ok(lock.get("study_id") == "EXP-SGQ4-V1", "ERR_SOURCE_LOCK_STUDY_ID", "source_lock.json study_id mismatch")
    require_ok(lock.get("lean_toolchain") == REQUIRED_TOOLCHAIN, "ERR_SOURCE_LOCK_TOOLCHAIN", "source_lock.json toolchain mismatch")

    payload_sha = lock.get("payload_sha256")
    require_ok(type(payload_sha) is str and HEX64_RE.match(payload_sha) is not None, "ERR_SOURCE_LOCK_PAYLOAD_SHA", "Missing source_lock payload_sha256")
    core = {k: v for k, v in lock.items() if k != "payload_sha256"}
    require_ok(sha256_bytes(canonical_json_bytes(core)) == payload_sha, "ERR_SOURCE_LOCK_PAYLOAD_SHA", "source_lock payload_sha256 mismatch")

    pinned_repos = lock.get("pinned_repos")
    require_ok(type(pinned_repos) is dict and len(pinned_repos) > 0, "ERR_SOURCE_LOCK_REPOS", "Missing pinned_repos in source_lock")
    for rname, rmeta in pinned_repos.items():
        require_ok(type(rmeta) is dict, "ERR_SOURCE_LOCK_REPO_META", f"Invalid pinned_repos[{rname!r}]")
        require_ok(rmeta.get("license") in ALLOWED_LICENSES, "ERR_QUARANTINE_LICENSE", f"Disallowed pinned repo license for {rname!r}")
        require_ok(type(rmeta.get("git_commit")) is str and HEX40_RE.match(rmeta["git_commit"]) is not None, "ERR_SOURCE_LOCK_COMMIT", f"Invalid git_commit for {rname!r}")
        require_ok(type(rmeta.get("license_sha256")) is str and HEX64_RE.match(rmeta["license_sha256"]) is not None, "ERR_SOURCE_LOCK_LIC_SHA", f"Invalid license_sha256 for {rname!r}")

    ms_bytes = read_regular_bytes(module_sources_path, allow_private_0600=True)
    ms_sha = sha256_bytes(ms_bytes)
    require_ok(
        ms_sha == lock.get("module_sources_sha256"),
        "ERR_SOURCE_LOCK_MODULE_SOURCES_SHA",
        f"module_sources.json SHA {ms_sha[:16]} != source_lock {str(lock.get('module_sources_sha256', ''))[:16]}",
    )
    ms = loads_strict_json(ms_bytes.decode("utf-8"))
    require_ok(type(ms) is dict and ms.get("schema") == "sgq4_module_sources.v1", "ERR_MODULE_SOURCES_SCHEMA", "Invalid module_sources.json schema")
    modules = ms.get("modules")
    locked_files = lock.get("locked_files")
    require_ok(
        type(modules) is dict and type(locked_files) is list
        and is_strict_int(lock.get("locked_file_count"))
        and len(locked_files) == lock["locked_file_count"]
        and len(modules) == len(locked_files),
        "ERR_SOURCE_LOCK_MODULE_SET",
        "Locked file count mismatch between source_lock.json and module_sources.json",
    )
    locked_ids = [str(e["module_id"]) for e in locked_files]
    require_ok(
        len(set(locked_ids)) == len(locked_ids) and set(locked_ids) == set(modules.keys()),
        "ERR_SOURCE_LOCK_MODULE_SET",
        "Locked module_id set mismatch between source_lock.json and module_sources.json",
    )
    for entry in locked_files:
        mid = str(entry["module_id"])
        mod = modules[mid]
        require_ok(
            str(mod.get("source_repo")) == str(entry["source_repo"])
            and str(mod.get("rel_path")) == str(entry["rel_path"])
            and str(mod.get("license")) == str(entry["license"])
            and str(entry["source_repo"]) in pinned_repos,
            "ERR_SOURCE_LOCK_METADATA",
            f"Locked metadata mismatch for {mid}",
        )
        text_bytes = str(mod.get("source_text", "")).encode("utf-8")
        actual_sha = sha256_bytes(text_bytes)
        require_ok(
            actual_sha == str(entry["file_sha256"]) and actual_sha == str(mod.get("file_sha256")),
            "ERR_SOURCE_LOCK_FILE_SHA",
            f"Locked file SHA mismatch for {mid}",
        )
    return lock, ms, lock_raw_sha, ms_sha


def build_dataset_from_locked_snapshot(
    *,
    source_lock_path: Path = DEFAULT_SOURCE_LOCK_PATH,
    module_sources_path: Path = DEFAULT_MODULE_SOURCES_PATH,
    out_dir: Path | None = None,
    seed: int = DEFAULT_SEED,
    write_outputs: bool = False,
) -> dict[str, Any]:
    """Hermetically rebuild & verify the Pure-Init Lean 4.36.0 dataset from pinned `source_lock.json` + `module_sources.json` (P1-1).

    Decouples deterministic offline verification and `test_sgq4_stage0.py` from mutable working-tree branch
    switches in external `$HOME/Projects/*` repos while still executing the FULL quarantine, Pure-Init,
    theorem extraction, de Bruijn alpha-deduplication, split allocation, and invariant verification pipeline!
    """
    lock, ms, lock_raw_sha, _ms_sha = verify_source_lock_and_modules(source_lock_path, module_sources_path)
    pinned_repos = lock["pinned_repos"]
    modules = ms["modules"]

    raw_records: list[dict[str, Any]] = []
    admitted_file_manifest: list[dict[str, Any]] = []
    module_sources_map: dict[str, dict[str, Any]] = {}
    verified_root_licenses: dict[str, dict[str, str]] = {
        rname: {
            "declared_license": str(rmeta["license"]),
            "license_file": str(rmeta["license_file"]),
            "license_sha256": str(rmeta["license_sha256"]),
            "git_commit": str(rmeta["git_commit"]),
        }
        for rname, rmeta in sorted(pinned_repos.items())
    }

    for entry in sorted(lock["locked_files"], key=lambda e: (e["source_repo"], e["rel_path"])):
        mid = str(entry["module_id"])
        repo_name = str(entry["source_repo"])
        rel_path = str(entry["rel_path"])
        repo_lic = str(pinned_repos[repo_name]["license"])
        raw_text_in = str(modules[mid]["source_text"])
        raw_bytes = raw_text_in.encode("utf-8")
        fsha = sha256_bytes(raw_bytes)
        require_ok(fsha == str(entry["file_sha256"]), "ERR_SOURCE_LOCK_FILE_SHA", f"SHA mismatch on {mid}")

        raw_text, eff_lic = _validate_lean_text_quarantine(
            raw_bytes,
            file_label=mid,
            declared_license=repo_lic,
        )
        require_ok(eff_lic == str(entry["license"]), "ERR_SOURCE_LOCK_LICENSE_DRIFT", f"Effective license mismatch on {mid}")

        cleaned = lex_lean_strip_comments_and_strings(raw_text, strict_unclosed=True)
        imports = _IMPORT_LINE_RE.findall(cleaned)
        require_ok(
            all(imp == "Init" or imp.startswith("Init.") for imp in imports),
            "ERR_LOCKED_NON_PURE_INIT",
            f"Locked module {mid} contains non-Init import",
        )
        unwrapped = cleaned.replace("«", " ").replace("»", " ")
        require_ok(
            _CORPUS_BANNED_CONSTRUCT_RE.search(cleaned) is None
            and _CORPUS_BANNED_CONSTRUCT_RE.search(unwrapped) is None
            and _CORPUS_BANNED_CONSTRUCT_RE.search(unicodedata.normalize("NFKC", unwrapped)) is None,
            "ERR_LOCKED_BANNED_CONSTRUCT",
            f"Locked module {mid} contains banned construct",
        )

        recs = extract_theorems_from_lean_source(
            raw_text,
            repo_name=repo_name,
            rel_path=rel_path,
            declared_license=eff_lic,
            file_sha256=fsha,
        )
        require_ok(len(recs) > 0, "ERR_LOCKED_ZERO_THEOREMS", f"Locked module {mid} extracted 0 theorems")

        module_sources_map[mid] = {
            "file_sha256": fsha,
            "license": eff_lic,
            "rel_path": rel_path,
            "source_repo": repo_name,
            "source_text": raw_text,
        }
        admitted_file_manifest.append(
            {
                "file_sha256": fsha,
                "license": eff_lic,
                "module": Path(rel_path).stem,
                "rel_path": rel_path,
                "source_repo": repo_name,
                "theorem_count": len(recs),
            }
        )
        raw_records.extend(recs)

    raw_records.sort(key=lambda r: (r["source_repo"], r["rel_path"], r["line_number"], r["qualified_name"]))

    dedup_records: list[dict[str, Any]] = []
    seen_stmt_shas: set[str] = set()
    seen_alpha_shas: set[str] = set()
    exact_dups_removed = 0
    alpha_dups_removed = 0
    for rec in raw_records:
        ssha = rec["normalized_statement_sha256"]
        asha = rec["alpha_canonical_statement_sha256"]
        if ssha in seen_stmt_shas:
            exact_dups_removed += 1
            continue
        if asha in seen_alpha_shas:
            alpha_dups_removed += 1
            continue
        seen_stmt_shas.add(ssha)
        seen_alpha_shas.add(asha)
        dedup_records.append(rec)

    splits = allocate_module_disjoint_splits(dedup_records, seed=seed)
    invariant_report = verify_split_invariants(splits, require_nonempty=True)

    active_mod_ids = {rec["module_id"] for rec in dedup_records}
    module_sources_map = {k: v for k, v in module_sources_map.items() if k in active_mod_ids}
    admitted_file_manifest = [
        x for x in admitted_file_manifest if f"{x['source_repo']}/{x['rel_path']}" in active_mod_ids
    ]
    admitted_file_manifest.sort(key=lambda x: (x["source_repo"], x["rel_path"]))

    split_sha256s: dict[str, str] = {}
    split_bytes: dict[str, bytes] = {}
    for s in ("train", "val", "test_pure_init"):
        lines = [canonical_json_bytes(rec).decode("utf-8") for rec in splits[s]]
        payload = ("\n".join(lines) + ("\n" if lines else "")).encode("utf-8")
        require_ok(_HOST_HOME_NEEDLE.encode("utf-8") not in payload, "ERR_HOST_PATH_LEAK", f"Host path in {s}.jsonl")
        split_bytes[s] = payload
        split_sha256s[s] = sha256_bytes(payload)

    repo_counts: dict[str, int] = {}
    license_counts: dict[str, int] = {}
    for rec in dedup_records:
        repo_counts[rec["source_repo"]] = repo_counts.get(rec["source_repo"], 0) + 1
        license_counts[rec["license"]] = license_counts.get(rec["license"], 0) + 1

    module_sources_obj: dict[str, Any] = {
        "schema": "sgq4_module_sources.v1",
        "study_id": "EXP-SGQ4-V1",
        "module_count": len(module_sources_map),
        "modules": dict(sorted(module_sources_map.items())),
    }
    module_sources_bytes = canonical_json_bytes(module_sources_obj) + b"\n"
    require_ok(
        _HOST_HOME_NEEDLE.encode("utf-8") not in module_sources_bytes,
        "ERR_HOST_PATH_LEAK",
        "Host path detected in module_sources.json",
    )
    module_sources_sha256 = sha256_bytes(module_sources_bytes)
    require_ok(
        module_sources_sha256 == lock["module_sources_sha256"],
        "ERR_SOURCE_LOCK_REBUILD_DRIFT",
        "Rebuilt module_sources_sha256 drifted from source_lock.json",
    )

    summary_core: dict[str, Any] = {
        "schema": "sgq4_dataset_summary.v3",
        "study_id": "EXP-SGQ4-V1",
        "source_mode": "locked_snapshot",
        "source_lock_sha256": lock_raw_sha,
        "source_lock_payload_sha256": str(lock["payload_sha256"]),
        "lean_toolchain": REQUIRED_TOOLCHAIN,
        "seed": seed,
        "quarantine_policy": {
            "allowed_licenses": sorted(ALLOWED_LICENSES),
            "require_explicit_root_license": True,
            "verified_root_licenses": verified_root_licenses,
            "forbidden_path_tokens_count": len(FORBIDDEN_PATH_TOKENS),
            "meta_or_private_taint_admitted": 0,
            "non_apache_mit_admitted": 0,
            "private_0600_files_admitted": 0,
        },
        "harvest_stats": {
            "locked_snapshot_files": len(lock["locked_files"]),
            "admitted_pure_init_files": len(admitted_file_manifest),
            "raw_extracted_theorems": len(raw_records),
            "exact_duplicate_statements_removed": exact_dups_removed,
            "alpha_duplicate_statements_removed": alpha_dups_removed,
            "duplicate_statements_removed": exact_dups_removed + alpha_dups_removed,
            "unique_theorems_total": len(dedup_records),
        },
        "source_repo_theorem_counts": dict(sorted(repo_counts.items())),
        "license_theorem_counts": dict(sorted(license_counts.items())),
        "split_invariants": invariant_report,
        "split_jsonl_sha256": split_sha256s,
        "module_sources_sha256": module_sources_sha256,
        "admitted_files": admitted_file_manifest,
    }
    payload_sha256 = sha256_bytes(canonical_json_bytes(summary_core))
    summary = dict(summary_core)
    summary["payload_sha256"] = payload_sha256

    if write_outputs:
        target_dir = (STUDY_DIR / "data") if out_dir is None else out_dir
        target_dir.mkdir(parents=True, exist_ok=True)
        for s in ("train", "val", "test_pure_init"):
            write_atomic_text_lf(target_dir / f"{s}.jsonl", split_bytes[s].decode("utf-8"))
        write_atomic_text_lf(target_dir / "module_sources.json", module_sources_bytes.decode("utf-8"))
        summary_text = dumps_pretty_json_lf(summary)
        require_ok(_HOST_HOME_NEEDLE not in summary_text, "ERR_HOST_PATH_LEAK", "Host path in dataset_summary.json")
        write_atomic_text_lf(target_dir / "dataset_summary.json", summary_text)

    return summary


def build_clean_pure_init_dataset(
    *,
    sources: list[dict[str, str]] | None = None,
    extra_files: list[dict[str, str]] | None = None,
    out_dir: Path | None = None,
    seed: int = DEFAULT_SEED,
    write_outputs: bool = True,
    source_mode: str = "auto",
    source_lock_path: Path | None = None,
    module_sources_path: Path | None = None,
) -> dict[str, Any]:
    """Harvest, quarantine-filter, alpha-deduplicate, split, and emit Pure-Init Lean 4.36.0 corpus."""
    require_ok(source_mode in ("auto", "locked", "live"), "ERR_SOURCE_MODE", f"Invalid source_mode: {source_mode!r}")
    lock_p = DEFAULT_SOURCE_LOCK_PATH if source_lock_path is None else source_lock_path
    ms_p = DEFAULT_MODULE_SOURCES_PATH if module_sources_path is None else module_sources_path
    if source_mode == "locked" or (source_mode == "auto" and sources is None and extra_files is None and lock_p.is_file()):
        return build_dataset_from_locked_snapshot(
            source_lock_path=lock_p,
            module_sources_path=ms_p,
            out_dir=out_dir,
            seed=seed,
            write_outputs=write_outputs,
        )
    src_list = default_clean_sources() if sources is None else sources
    extra_list = [] if extra_files is None else extra_files

    seen_file_shas: dict[str, str] = {}
    scanned_lean_files = 0
    admitted_files = 0
    skipped_verify_axioms = 0
    skipped_non_pure_init = 0
    skipped_non_436_toolchain = 0
    skipped_banned_construct = 0
    skipped_duplicate_file = 0

    raw_records: list[dict[str, Any]] = []
    admitted_file_manifest: list[dict[str, Any]] = []
    module_sources_map: dict[str, dict[str, Any]] = {}
    skipped_duplicate_files_list: list[dict[str, str]] = []
    verified_root_licenses: dict[str, dict[str, str]] = {}

    def _process_one_file(fp: Path, repo_name: str, rel_path: str, lic: str, root_dir: Path, *, is_extra: bool) -> None:
        nonlocal scanned_lean_files, admitted_files, skipped_verify_axioms
        nonlocal skipped_non_pure_init, skipped_non_436_toolchain, skipped_banned_construct, skipped_duplicate_file

        scanned_lean_files += 1
        # FAIL-CLOSED quarantine check (P2-5: ALWAYS pass root_dir boundary even for extra_files!)
        raw_bytes = check_quarantine_or_raise(
            fp,
            declared_license=lic,
            root_dir=root_dir,
        )
        raw_text = raw_bytes.decode("utf-8")
        eff_lic = resolve_file_spdx_license(raw_text, lic)

        if fp.name.lower().startswith("verifyaxioms"):
            skipped_verify_axioms += 1
            return

        fsha = sha256_bytes(raw_bytes)
        if fsha in seen_file_shas:
            skipped_duplicate_file += 1
            skipped_duplicate_files_list.append(
                {
                    "duplicate": f"{repo_name}/{rel_path}",
                    "canonical": seen_file_shas[fsha],
                    "file_sha256": fsha,
                }
            )
            return

        cleaned = lex_lean_strip_comments_and_strings(raw_text, strict_unclosed=True)
        imports = _IMPORT_LINE_RE.findall(cleaned)
        if any(not (imp == "Init" or imp.startswith("Init.")) for imp in imports):
            skipped_non_pure_init += 1
            return

        if not is_extra:
            tc = find_nearest_toolchain(fp, root_dir)
            if tc != REQUIRED_TOOLCHAIN:
                skipped_non_436_toolchain += 1
                return

        # Check both cleaned and NFKC-unwrapped text against extended corpus ban scanner (P1-3)
        unwrapped = cleaned.replace("«", " ").replace("»", " ")
        if (
            _CORPUS_BANNED_CONSTRUCT_RE.search(cleaned) is not None
            or _CORPUS_BANNED_CONSTRUCT_RE.search(unwrapped) is not None
            or _CORPUS_BANNED_CONSTRUCT_RE.search(unicodedata.normalize("NFKC", unwrapped)) is not None
        ):
            skipped_banned_construct += 1
            return

        seen_file_shas[fsha] = f"{repo_name}/{rel_path}"
        recs = extract_theorems_from_lean_source(
            raw_text,
            repo_name=repo_name,
            rel_path=rel_path,
            declared_license=eff_lic,
            file_sha256=fsha,
        )
        if not recs:
            return

        admitted_files += 1
        mod_id = f"{repo_name}/{rel_path}"
        module_sources_map[mod_id] = {
            "file_sha256": fsha,
            "license": eff_lic,
            "rel_path": rel_path,
            "source_repo": repo_name,
            "source_text": raw_text,
        }
        admitted_file_manifest.append(
            {
                "file_sha256": fsha,
                "license": eff_lic,
                "module": Path(rel_path).stem,
                "rel_path": rel_path,
                "source_repo": repo_name,
                "theorem_count": len(recs),
            }
        )
        raw_records.extend(recs)

    for src in src_list:
        repo_name = src["name"]
        lic = src["license"]
        root_dir = Path(src["root"])
        lic_file_name = verify_root_license(root_dir, lic)
        verified_root_licenses[repo_name] = {"declared_license": lic, "license_file": lic_file_name}
        for dp, dns, fns in os.walk(root_dir, followlinks=False):
            dns[:] = sorted(d for d in dns if d not in (".git", ".lake", "__pycache__", "node_modules"))
            dp_lower = unicodedata.normalize("NFKC", dp).lower()
            for tok in FORBIDDEN_PATH_TOKENS:
                if tok in dp_lower:
                    raise SGQ4Error("ERR_QUARANTINE_META_TOS", f"Quarantined directory {tok!r} inside {repo_name}")
            for fn in sorted(fns):
                if not fn.endswith(".lean"):
                    continue
                fp = Path(dp) / fn
                if fp.is_symlink():
                    raise SGQ4Error("ERR_SYMLINK_REJECTED", f"Symlinked .lean file rejected: {fp.name}")
                rel_path = fp.relative_to(root_dir).as_posix()
                _process_one_file(fp, repo_name, rel_path, lic, root_dir, is_extra=False)

    for extra in extra_list:
        fp = Path(extra["path"])
        repo_name = extra["name"]
        lic = extra["license"]
        _process_one_file(fp, repo_name, fp.name, lic, fp.parent, is_extra=True)

    # Sort deterministically before global exact + alpha-equivalence deduplication (P0-4)
    raw_records.sort(key=lambda r: (r["source_repo"], r["rel_path"], r["line_number"], r["qualified_name"]))

    dedup_records: list[dict[str, Any]] = []
    seen_stmt_shas: set[str] = set()
    seen_alpha_shas: set[str] = set()
    exact_dups_removed = 0
    alpha_dups_removed = 0
    for rec in raw_records:
        ssha = rec["normalized_statement_sha256"]
        asha = rec["alpha_canonical_statement_sha256"]
        if ssha in seen_stmt_shas:
            exact_dups_removed += 1
            continue
        if asha in seen_alpha_shas:
            alpha_dups_removed += 1
            continue
        seen_stmt_shas.add(ssha)
        seen_alpha_shas.add(asha)
        dedup_records.append(rec)

    splits = allocate_module_disjoint_splits(dedup_records, seed=seed)
    invariant_report = verify_split_invariants(splits, require_nonempty=True)

    # Prune module_sources_map and admitted_file_manifest to modules retaining >=1 deduplicated theorem
    active_mod_ids = {rec["module_id"] for rec in dedup_records}
    module_sources_map = {k: v for k, v in module_sources_map.items() if k in active_mod_ids}
    admitted_file_manifest = [
        x for x in admitted_file_manifest if f"{x['source_repo']}/{x['rel_path']}" in active_mod_ids
    ]
    admitted_files = len(admitted_file_manifest)

    split_sha256s: dict[str, str] = {}
    split_bytes: dict[str, bytes] = {}
    for s in ("train", "val", "test_pure_init"):
        lines = [canonical_json_bytes(rec).decode("utf-8") for rec in splits[s]]
        payload = ("\n".join(lines) + ("\n" if lines else "")).encode("utf-8")
        require_ok(_HOST_HOME_NEEDLE.encode("utf-8") not in payload, "ERR_HOST_PATH_LEAK", f"Host path in {s}.jsonl")
        split_bytes[s] = payload
        split_sha256s[s] = sha256_bytes(payload)

    repo_counts: dict[str, int] = {}
    license_counts: dict[str, int] = {}
    for rec in dedup_records:
        repo_counts[rec["source_repo"]] = repo_counts.get(rec["source_repo"], 0) + 1
        license_counts[rec["license"]] = license_counts.get(rec["license"], 0) + 1

    admitted_file_manifest.sort(key=lambda x: (x["source_repo"], x["rel_path"]))
    skipped_duplicate_files_list.sort(key=lambda x: (x["duplicate"], x["canonical"]))

    module_sources_obj: dict[str, Any] = {
        "schema": "sgq4_module_sources.v1",
        "study_id": "EXP-SGQ4-V1",
        "module_count": len(module_sources_map),
        "modules": dict(sorted(module_sources_map.items())),
    }
    module_sources_bytes = canonical_json_bytes(module_sources_obj) + b"\n"
    require_ok(
        _HOST_HOME_NEEDLE.encode("utf-8") not in module_sources_bytes,
        "ERR_HOST_PATH_LEAK",
        "Host path detected in module_sources.json",
    )
    module_sources_sha256 = sha256_bytes(module_sources_bytes)

    summary_core: dict[str, Any] = {
        "schema": "sgq4_dataset_summary.v2",
        "study_id": "EXP-SGQ4-V1",
        "lean_toolchain": REQUIRED_TOOLCHAIN,
        "seed": seed,
        "quarantine_policy": {
            "allowed_licenses": sorted(ALLOWED_LICENSES),
            "require_explicit_root_license": True,
            "verified_root_licenses": dict(sorted(verified_root_licenses.items())),
            "forbidden_path_tokens_count": len(FORBIDDEN_PATH_TOKENS),
            "meta_or_private_taint_admitted": 0,
            "non_apache_mit_admitted": 0,
            "private_0600_files_admitted": 0,
        },
        "harvest_stats": {
            "scanned_lean_files": scanned_lean_files,
            "admitted_pure_init_files": admitted_files,
            "skipped_verify_axioms": skipped_verify_axioms,
            "skipped_non_pure_init": skipped_non_pure_init,
            "skipped_non_436_toolchain": skipped_non_436_toolchain,
            "skipped_banned_construct": skipped_banned_construct,
            "skipped_duplicate_file": skipped_duplicate_file,
            "raw_extracted_theorems": len(raw_records),
            "exact_duplicate_statements_removed": exact_dups_removed,
            "alpha_duplicate_statements_removed": alpha_dups_removed,
            "duplicate_statements_removed": exact_dups_removed + alpha_dups_removed,
            "unique_theorems_total": len(dedup_records),
        },
        "source_repo_theorem_counts": dict(sorted(repo_counts.items())),
        "license_theorem_counts": dict(sorted(license_counts.items())),
        "split_invariants": invariant_report,
        "split_jsonl_sha256": split_sha256s,
        "module_sources_sha256": module_sources_sha256,
        "skipped_duplicate_files": skipped_duplicate_files_list,
        "admitted_files": admitted_file_manifest,
    }
    payload_sha256 = sha256_bytes(canonical_json_bytes(summary_core))
    summary = dict(summary_core)
    summary["payload_sha256"] = payload_sha256

    if write_outputs:
        target_dir = (STUDY_DIR / "data") if out_dir is None else out_dir
        target_dir.mkdir(parents=True, exist_ok=True)
        for s in ("train", "val", "test_pure_init"):
            write_atomic_text_lf(target_dir / f"{s}.jsonl", split_bytes[s].decode("utf-8"))
        write_atomic_text_lf(target_dir / "module_sources.json", module_sources_bytes.decode("utf-8"))
        summary_text = dumps_pretty_json_lf(summary)
        require_ok(_HOST_HOME_NEEDLE not in summary_text, "ERR_HOST_PATH_LEAK", "Host path in dataset_summary.json")
        write_atomic_text_lf(target_dir / "dataset_summary.json", summary_text)

    return summary


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="EXP-SGQ4-V1 Clean Apache-2.0/MIT Pure-Init Lean 4.36.0 Dataset Builder")
    parser.add_argument("--out-dir", type=str, default=str(STUDY_DIR / "data"), help="Output directory for JSONL manifests and dataset_summary.json")
    parser.add_argument("--seed", type=int, default=DEFAULT_SEED, help="Deterministic split seed")
    parser.add_argument("--source-mode", type=str, default="locked", choices=("locked", "live"), help="Hermetic locked snapshot (default, P1-1) or live upstream repo reharvest")
    parser.add_argument("--source-lock", type=str, default=str(DEFAULT_SOURCE_LOCK_PATH), help="Path to pinned source_lock.json manifest")
    parser.add_argument("--dry-run", action="store_true", help="Run harvest & split verification without writing files")
    args = parser.parse_args(argv)

    summary = build_clean_pure_init_dataset(
        out_dir=Path(args.out_dir),
        seed=args.seed,
        write_outputs=not args.dry_run,
        source_mode=args.source_mode,
        source_lock_path=Path(args.source_lock),
    )
    compact = {
        "study_id": summary["study_id"],
        "source_mode": summary.get("source_mode", args.source_mode),
        "admitted_pure_init_files": summary["harvest_stats"]["admitted_pure_init_files"],
        "unique_theorems_total": summary["harvest_stats"]["unique_theorems_total"],
        "exact_duplicate_statements_removed": summary["harvest_stats"]["exact_duplicate_statements_removed"],
        "alpha_duplicate_statements_removed": summary["harvest_stats"]["alpha_duplicate_statements_removed"],
        "duplicate_statements_removed": summary["harvest_stats"]["duplicate_statements_removed"],
        "split_counts": summary["split_invariants"]["split_counts"],
        "split_ratios_realized": summary["split_invariants"]["split_ratios_realized"],
        "split_module_counts": summary["split_invariants"]["split_module_counts"],
        "split_family_counts": summary["split_invariants"]["split_family_counts"],
        "cross_split_statement_overlap": summary["split_invariants"]["cross_split_statement_overlap"],
        "cross_split_alpha_overlap": summary["split_invariants"]["cross_split_alpha_overlap"],
        "meta_or_private_taint_admitted": summary["quarantine_policy"]["meta_or_private_taint_admitted"],
        "payload_sha256": summary["payload_sha256"],
    }
    sys.stdout.write(dumps_pretty_json_lf(compact))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
