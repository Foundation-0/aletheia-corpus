"""
100% Public-Theorem Axiom Coverage & Live Tamper-Rejection Auditor (Portal 231 -> Aletheia).

Clean-room zero-dependency stdlib implementation derived from Lean 4 trust-boundary
first principles (respecting P231a's Cosmogonic Non-Commercial wall; zero lines copied).
Checks:
  1. Nested-comment, string, arbitrary-whitespace interpolated-string (`s! "..."` / `m! "..."` /
     `f! "..."` / `println! "..."` / `panic! "..."` / `*At` diagnostic forms), raw-string
     (`r"..."`/`r#"..."#`/`r##"..."##` with zero or more `#`s), char, Unicode `Cf`/bidi, and
     guillemet-safe Lean 4 lexer.
  2. Zero-Mathlib (incl. `import all` and `import Lean*`) and CS-12 escape gate (`sorry`, `admit`,
     `axiom`, `sorryAx`, `Lean.ofReduceBool`, `native_decide`, `bv_decide`, `unsafe`,
     `implemented_by`, `extern`, `initialize`, `macro`/`macro_rules`/`elab`/`syntax`, `run_cmd`,
     `run_elab`, `#eval`, `Lean.addDecl`, `attribute`, `instance`, `export`, `declare_*`,
     `set_option`, `partial`/`opaque`, `variable`/`include`, incl. `@[...]` / `open ... in` prefixes).
  3. 100.0% public-theorem coverage, duplicate-theorem rejection, universe-polymorphic `.{u}`
     & space-containing `«...»` handling, `VerifyAxioms.lean` scanning, and cryptographic source-hash
     binding of static `audit.txt` logs (explicitly flagged non-kernel unless `--live-lean` runs).
  4. Strict comparator `permitted_axioms`, non-theorem definition anti-shadowing, and live
     `Lean 4.36.0` kernel equivalence + `#print axioms` verification (`run_tamper_rejection_suite()`).

Zero bare asserts, zero float literals, ancestor-safe O_NOFOLLOW + fstat file reads, 3x -I deterministic.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
from typing import Any, Sequence
import unicodedata

TRACK_DIR = Path(__file__).resolve().parent
if str(TRACK_DIR) not in sys.path:
    sys.path.insert(0, str(TRACK_DIR))

from s192_safe_io import ExactMathError, parse_strict_json_nofollow, read_regular_utf8_nofollow, require_ok, write_lf_text


STANDARD_LEAN_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
AUDIT_BINDING_PREFIX = "# aletheia-audit-binding-v1 "

_DIAG_INTERP_WORDS = frozenset(
    {
        "throwError",
        "throwErrorAt",
        "logInfo",
        "logInfoAt",
        "logWarning",
        "logWarningAt",
        "logError",
        "logErrorAt",
        "dbg_trace",
        "reportIssue",
        "reportIssueAt",
        "reportDbgIssue",
        "reportDbgIssueAt",
        "reportEMatchIssue",
        "reportEMatchIssueAt",
    }
)
_DIAG_INTERP_AT_RE = re.compile(r"^(?:throw|log|report)[A-Za-z0-9_]*At$")

FORBIDDEN_LEAN_TOKEN_RE = re.compile(
    r"\b(?:sorry|admit|axiom|sorryAx|mkSorry|native_decide|bv_decide|bv_check|unsafe|implemented_by|dbg_trace"
    r"|addDecl|addAndCompile|modifyEnv|setEnv|run_cmd|run_elab|run_meta)\b"
    r"|\bLean\.(?:ofReduceBool|ofReduceNat|trustCompiler|addDecl|addAndCompile|Elab|Meta)\b"
    r"|\bdebug\.(?:skipKernelTC|byAsSorry|proofAsSorry|terminalTacticsAsSorry)\b"
    r"|\b_native(?:\.[A-Za-z0-9_]+)*\b"
    r"|\bdeclare_[A-Za-z0-9_]+\b"
    r"|@\[[^\]]*\b(?:extern|implemented_by|init|builtin_init|tactic|macro|instance|unsafe|term_elab|command_elab|app_delab|delab|unexpander|default_instance)\b"
    r"|\bdecide\s+\+native\b"
    r"|\bdecide\s*\(\s*(?:config\s*:=\s*\{[^}]*\bnative\s*:=\s*(?!false\b)[^}]*\}|native\s*:=\s*(?!false\b)[A-Za-z0-9_.']+)\s*\)"
    r"|\bpanic!"
    r"|#\s*(?:eval!?|run_cmd|run_elab)\b"
)

_FORBIDDEN_ATTR_TAGS = frozenset(
    {
        "extern",
        "implemented_by",
        "init",
        "builtin_init",
        "tactic",
        "macro",
        "instance",
        "unsafe",
        "term_elab",
        "command_elab",
        "app_delab",
        "delab",
        "unexpander",
        "default_instance",
    }
)

_ALWAYS_FORBIDDEN_COMMANDS = frozenset(
    {
        "initialize",
        "builtin_initialize",
        "macro",
        "macro_rules",
        "elab",
        "elab_rules",
        "syntax",
        "syntax_cat",
        "set_option",
        "notation",
        "infix",
        "infixl",
        "infixr",
        "prefix",
        "postfix",
        "partial",
        "opaque",
        "unsafe",
        "run_cmd",
        "run_elab",
        "run_meta",
        "attribute",
        "export",
        "axiom",
    }
)

_CONTEXT_DECL_COMMANDS = frozenset({"instance", "variable", "include"})

_FORBIDDEN_HASH_COMMANDS = frozenset({"#eval", "#eval!", "#run_cmd", "#run_elab"})

_DECL_BOUNDARY_KEYWORDS = frozenset(
    {
        "def",
        "abbrev",
        "theorem",
        "lemma",
        "structure",
        "inductive",
        "class",
        "instance",
        "opaque",
        "axiom",
        "example",
        "namespace",
        "section",
        "end",
        "mutual",
        "open",
        "variable",
        "universe",
        "attribute",
        "import",
        "module",
        "export",
        "include",
        "initialize",
        "builtin_initialize",
        "macro",
        "macro_rules",
        "elab",
        "elab_rules",
        "syntax",
        "syntax_cat",
        "set_option",
        "notation",
        "infix",
        "infixl",
        "infixr",
        "prefix",
        "postfix",
        "run_cmd",
        "run_elab",
        "run_meta",
        "partial",
        "unsafe",
    }
)

_SIMPLE_GUILLEMET_ID_RE = re.compile(r"^[A-Za-z_\u0080-\uffff][A-Za-z0-9_.'\u0080-\uffff]*$")


def _is_lean_id_first(ch: str) -> bool:
    return ch == "_" or ch.isalpha() or (ord(ch) >= 0x80 and not ch.isspace() and ch not in "«»\u2983\u2984")


def _is_lean_id_rest(ch: str) -> bool:
    return ch in ("_", "'") or ch.isalnum() or (ord(ch) >= 0x80 and not ch.isspace() and ch not in "«»\u2983\u2984")


def _find_cf_chars(src: str) -> list[dict[str, Any]]:
    hits: list[dict[str, Any]] = []
    line = 1
    for ch in src:
        if ch == "\n":
            line += 1
        elif unicodedata.category(ch) == "Cf":
            hits.append({"line": line, "codepoint": f"U+{ord(ch):04X}"})
    return hits


def _normalize_guillemets(cleaned: str) -> str:
    """Normalize guillemet identifiers while preserving whitespace/token boundaries."""
    def _repl(m: re.Match[str]) -> str:
        inner = m.group(1)
        if "\n" in inner:
            return " " + "".join("\n" if c == "\n" else " " for c in inner) + " "
        return f" {inner} "

    return re.sub(r"«([^»]*)»", _repl, cleaned)


def _is_diag_interp_head(word: str) -> bool:
    return word in _DIAG_INTERP_WORDS or _DIAG_INTERP_AT_RE.match(word) is not None


def strip_lean4_comments_and_strings(src: str, *, keep_literals: bool = False) -> str:
    """
    Lex Lean 4 source stripping nested `/- ... -/` and `-- ...` comments and (unless
    `keep_literals=True`) plain strings, raw strings `r#"..."#` / `r##"..."##`,
    interpolated strings `ident! "..."` (allowing arbitrary whitespace/comments between `!`
    and `"`), diagnostic `*At` interpolation heads, and char literals, failing closed on
    unterminated constructs.
    """
    out: list[str] = []
    i = 0
    n = len(src)
    block_depth = 0
    in_string = False
    in_interp = False
    raw_hashes = -1
    interp_stack: list[int] = []
    in_ident = False
    pending_interp = False
    pending_diag_interp = False

    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""

        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
            continue

        if raw_hashes >= 0:
            close_seq = '"' + ("#" * raw_hashes)
            if src.startswith(close_seq, i):
                out.append(close_seq if keep_literals else (" " * len(close_seq)))
                i += len(close_seq)
                raw_hashes = -1
            else:
                out.append(ch if keep_literals else ("\n" if ch == "\n" else " "))
                i += 1
            continue

        if in_string:
            if ch == "\\" and i + 1 < n:
                out.append(src[i : i + 2] if keep_literals else (" \n" if nxt == "\n" else "  "))
                i += 2
            elif ch == '"':
                in_string = False
                out.append('"' if keep_literals else " ")
                i += 1
            else:
                out.append(ch if keep_literals else ("\n" if ch == "\n" else " "))
                i += 1
            continue

        if in_interp:
            if ch == "\\" and i + 1 < n:
                out.append(src[i : i + 2] if keep_literals else (" \n" if nxt == "\n" else "  "))
                i += 2
            elif ch == "{":
                interp_stack.append(1)
                in_interp = False
                out.append("{" if keep_literals else " ")
                i += 1
            elif ch == '"':
                in_interp = False
                out.append('"' if keep_literals else " ")
                i += 1
            else:
                out.append(ch if keep_literals else ("\n" if ch == "\n" else " "))
                i += 1
            continue

        if ch == "/" and nxt == "-":
            in_ident = False
            block_depth = 1
            out.append("  ")
            i += 2
            continue

        if ch == "-" and nxt == "-":
            in_ident = False
            while i < n and src[i] != "\n":
                out.append(" ")
                i += 1
            continue

        if ch.isspace():
            in_ident = False
            if ch == "\n":
                # Keep `pending_interp` across newlines (`s!\n "..."`) while scoping diag heads tightly.
                pass
            out.append(ch)
            i += 1
            continue

        if ch == ";":
            pending_interp = False
            pending_diag_interp = False

        if interp_stack:
            if ch == "{":
                in_ident = False
                pending_interp = False
                interp_stack[-1] += 1
                out.append("{")
                i += 1
                continue
            if ch == "}":
                in_ident = False
                pending_interp = False
                interp_stack[-1] -= 1
                if interp_stack[-1] == 0:
                    interp_stack.pop()
                    in_interp = True
                    out.append("}" if keep_literals else " ")
                else:
                    out.append("}")
                i += 1
                continue

        if ch == '"':
            if pending_interp or pending_diag_interp:
                in_interp = True
                pending_interp = False
                pending_diag_interp = False
            else:
                in_string = True
            in_ident = False
            out.append('"' if keep_literals else " ")
            i += 1
            continue

        pending_interp = False

        if ch == "«":
            in_ident = False
            end_g = src.find("»", i + 1)
            require_ok(end_g != -1, "LEAN_UNCLOSED_IDENT", "unclosed guillemet identifier")
            out.append(src[i : end_g + 1])
            i = end_g + 1
            continue

        if ch == "'" and not in_ident and i + 2 < n:
            if src[i + 1] == "\\":
                j = i + 2
                if j < n:
                    j += 1
                    while j < n and src[j] not in ("'", "\n") and (j - i) <= 10:
                        j += 1
                    if j < n and src[j] == "'":
                        out.append(src[i : j + 1] if keep_literals else (" " * (j + 1 - i)))
                        i = j + 1
                        continue
            elif src[i + 1] != "'" and src[i + 1] != "\n" and src[i + 2] == "'":
                out.append(src[i : i + 3] if keep_literals else "   ")
                i += 3
                continue

        ident_prev = in_ident or (i > 0 and src[i - 1] == ".")
        if ch == "r" and not ident_prev:
            j = i + 1
            while j < n and src[j] == "#":
                j += 1
            if j >= i + 1 and j < n and src[j] == '"':
                in_ident = False
                pending_diag_interp = False
                raw_hashes = j - (i + 1)
                out.append(src[i : j + 1] if keep_literals else (" " * (j + 1 - i)))
                i = j + 1
                continue

        if not in_ident and _is_lean_id_first(ch):
            w_end = i + 1
            while w_end < n and _is_lean_id_rest(src[w_end]):
                w_end += 1
            word = src[i:w_end]
            if w_end < n and src[w_end] == "!" and (w_end + 1 == n or not _is_lean_id_rest(src[w_end + 1])):
                pending_interp = True
                pending_diag_interp = False
                in_ident = True
                out.append(src[i : w_end + 1])
                i = w_end + 1
                continue
            if _is_diag_interp_head(word):
                pending_diag_interp = True
            elif word in _DECL_BOUNDARY_KEYWORDS or word == ":=":
                pending_diag_interp = False
            in_ident = True
            out.append(word)
            i = w_end
            continue

        if ch == ":" and nxt == "=":
            pending_diag_interp = False

        in_ident = _is_lean_id_rest(ch) if in_ident else _is_lean_id_first(ch)
        out.append(ch)
        i += 1

    require_ok(block_depth == 0, "LEAN_UNCLOSED_COMMENT", "unclosed /- ... -/ block comment")
    require_ok(not in_string and not in_interp and raw_hashes < 0, "LEAN_UNCLOSED_STRING", "unclosed string literal")
    require_ok(not interp_stack, "LEAN_UNCLOSED_INTERP", "unclosed string interpolation brace")
    return "".join(out)


def _canonical_ident_part(tok: str) -> str:
    if tok.startswith("«") and tok.endswith("»"):
        inner = tok[1:-1]
        if _SIMPLE_GUILLEMET_ID_RE.match(inner):
            return inner
    return tok


def _tokenize_lean_with_locs(cleaned_src: str) -> list[tuple[str, int, bool, int, int, int]]:
    """Tokenize comment-stripped Lean 4 source into `(token, line_no, preceded_nl_or_semi, col, start, end)`."""
    tokens: list[tuple[str, int, bool, int, int, int]] = []
    i = 0
    n = len(cleaned_src)
    line_no = 1
    line_start = 0
    saw_nl_or_semi = True

    while i < n:
        ch = cleaned_src[i]
        if ch.isspace():
            if ch == "\n":
                line_no += 1
                line_start = i + 1
                saw_nl_or_semi = True
            i += 1
            continue

        tok_start = i
        tok_line = line_no
        tok_col = i - line_start
        tok_nl = saw_nl_or_semi
        saw_nl_or_semi = False

        if ch == '"':
            j = i + 1
            while j < n:
                if cleaned_src[j] == "\\" and j + 1 < n:
                    if cleaned_src[j + 1] == "\n":
                        line_no += 1
                        line_start = j + 2
                    j += 2
                    continue
                if cleaned_src[j] == "\n":
                    line_no += 1
                    line_start = j + 1
                if cleaned_src[j] == '"':
                    j += 1
                    break
                j += 1
            tokens.append((cleaned_src[i:j], tok_line, tok_nl, tok_col, tok_start, j))
            i = j
            continue

        if ch == "'" and (i == 0 or not _is_lean_id_rest(cleaned_src[i - 1])) and i + 2 < n:
            if cleaned_src[i + 1] == "\\":
                j = i + 3
                while j < n and cleaned_src[j] not in ("'", "\n") and (j - i) <= 10:
                    j += 1
                if j < n and cleaned_src[j] == "'":
                    tokens.append((cleaned_src[i : j + 1], tok_line, tok_nl, tok_col, tok_start, j + 1))
                    i = j + 1
                    continue
            elif cleaned_src[i + 1] not in ("'", "\n") and cleaned_src[i + 2] == "'":
                tokens.append((cleaned_src[i : i + 3], tok_line, tok_nl, tok_col, tok_start, i + 3))
                i += 3
                continue

        if ch == "r" and (i == 0 or (cleaned_src[i - 1] != "." and not _is_lean_id_rest(cleaned_src[i - 1]))):
            jh = i + 1
            while jh < n and cleaned_src[jh] == "#":
                jh += 1
            if jh >= i + 1 and jh < n and cleaned_src[jh] == '"':
                close_seq = '"' + ("#" * (jh - (i + 1)))
                end_raw = cleaned_src.find(close_seq, jh + 1)
                j_end = (end_raw + len(close_seq)) if end_raw != -1 else n
                nl_cnt = cleaned_src.count("\n", i, j_end)
                if nl_cnt:
                    line_no += nl_cnt
                    line_start = cleaned_src.rfind("\n", i, j_end) + 1
                tokens.append((cleaned_src[i:j_end], tok_line, tok_nl, tok_col, tok_start, j_end))
                i = j_end
                continue

        if ch == "«":
            end_g = cleaned_src.find("»", i + 1)
            require_ok(end_g != -1, "LEAN_UNCLOSED_IDENT", "unclosed guillemet identifier")
            nl_cnt = cleaned_src.count("\n", i, end_g + 1)
            if nl_cnt:
                line_no += nl_cnt
                line_start = cleaned_src.rfind("\n", i, end_g + 1) + 1
            tokens.append((cleaned_src[i : end_g + 1], tok_line, tok_nl, tok_col, tok_start, end_g + 1))
            i = end_g + 1
            continue

        if ch == "@" and i + 1 < n and cleaned_src[i + 1] == "[":
            tokens.append(("@[", tok_line, tok_nl, tok_col, tok_start, i + 2))
            i += 2
            continue
        if ch == ":" and i + 1 < n and cleaned_src[i + 1] == "=":
            tokens.append((":=", tok_line, tok_nl, tok_col, tok_start, i + 2))
            i += 2
            continue
        if ch == "=" and i + 1 < n and cleaned_src[i + 1] == ">":
            tokens.append(("=>", tok_line, tok_nl, tok_col, tok_start, i + 2))
            i += 2
            continue
        if ch in "()[]{}⦃⦄.,:;@|":
            tokens.append((ch, tok_line, tok_nl, tok_col, tok_start, i + 1))
            if ch == ";":
                saw_nl_or_semi = True
            i += 1
            continue
        if _is_lean_id_first(ch) or ch.isdigit() or ch == "#":
            j = i + 1
            while j < n and (_is_lean_id_rest(cleaned_src[j]) or cleaned_src[j].isdigit()):
                j += 1
            if j < n and cleaned_src[j] == "!" and (j + 1 == n or not _is_lean_id_rest(cleaned_src[j + 1])):
                j += 1
            tokens.append((cleaned_src[i:j], tok_line, tok_nl, tok_col, tok_start, j))
            i = j
            continue

        j = i + 1
        while (
            j < n
            and not cleaned_src[j].isspace()
            and cleaned_src[j] not in "()[]{}⦃⦄.,:;@|«"
            and not _is_lean_id_first(cleaned_src[j])
        ):
            j += 1
        tokens.append((cleaned_src[i:j], tok_line, tok_nl, tok_col, tok_start, j))
        i = j

    return tokens


def _tokenize_lean_with_lines(cleaned_src: str) -> list[tuple[str, int, bool]]:
    """Tokenize comment-stripped Lean 4 source into `(token, line_no, preceded_by_nl_or_semi)`."""
    return [(tok, ln, nl) for tok, ln, nl, _col, _s, _e in _tokenize_lean_with_locs(cleaned_src)]


def _tokenize_lean_for_decls(cleaned_src: str) -> list[str]:
    return [tok for tok, _line, _nl in _tokenize_lean_with_lines(cleaned_src)]


_STOP_DOT_TOKENS = frozenset({"{", "(", "[", "]", ")", "}", ":", ":=", "where", "|", ".", ",", ";", "=>"})


def _read_dotted_name(tokens: list[str], idx: int) -> tuple[list[str], int]:
    """Read a dotted identifier stopping cleanly before `.{u}` universe annotations."""
    parts = [_canonical_ident_part(tokens[idx])]
    idx += 1
    while (
        idx + 1 < len(tokens)
        and tokens[idx] == "."
        and tokens[idx + 1] not in _STOP_DOT_TOKENS
        and not tokens[idx + 1].startswith("#")
    ):
        parts.append(_canonical_ident_part(tokens[idx + 1]))
        idx += 2
    return parts, idx


_MODIFIER_WORDS = frozenset({"public", "protected", "noncomputable", "unsafe", "partial", "private", "local", "scoped", "meta"})
_RESET_DECL_WORDS = frozenset(
    {
        "def",
        "abbrev",
        "structure",
        "inductive",
        "class",
        "instance",
        "opaque",
        "axiom",
        "example",
        "open",
        "variable",
        "universe",
        "attribute",
        "import",
        "module",
        "export",
        "include",
        "initialize",
        "builtin_initialize",
        "macro",
        "macro_rules",
        "elab",
        "elab_rules",
        "syntax",
        "syntax_cat",
        "set_option",
        "notation",
        "infix",
        "infixl",
        "infixr",
        "prefix",
        "postfix",
        "run_cmd",
        "run_elab",
        "run_meta",
    }
)


def scan_lean4_text(
    src: str,
    *,
    label: str = "<lean>",
    require_zero_mathlib: bool = False,
    allow_context_decls: bool = False,
) -> dict[str, Any]:
    """
    Scan Lean 4 source for Unicode Cf/bidi escapes, CS-12 escapes, `import Lean*`/Mathlib,
    and `@[...]` / `open ... in`-prefixed forbidden commands using structural tokenization.
    """
    findings: list[dict[str, Any]] = []
    for cf in _find_cf_chars(src):
        findings.append({"file": label, "line": cf["line"], "token": f"UNICODE_CF_{cf['codepoint']}"})

    cleaned = strip_lean4_comments_and_strings(src)
    norm = _normalize_guillemets(cleaned)

    for m in FORBIDDEN_LEAN_TOKEN_RE.finditer(norm):
        line_no = norm.count("\n", 0, m.start()) + 1
        findings.append({"file": label, "line": line_no, "token": " ".join(m.group(0).split())})

    tok_rows = _tokenize_lean_with_lines(cleaned)
    raw_toks = [t for t, _ln, _nl in tok_rows]
    imports: list[str] = []
    mathlib_imports: list[str] = []

    p_depth = 0
    b_depth = 0
    c_depth = 0
    at_cmd_head = True
    local_scoped_mod = False
    i = 0
    n = len(tok_rows)

    while i < n:
        tok, line_no, preceded_nl = tok_rows[i]
        can_tok = _canonical_ident_part(tok)
        depth = p_depth + b_depth + c_depth

        if depth == 0 and preceded_nl:
            at_cmd_head = True
            local_scoped_mod = False

        if depth == 0 and tok == "@[":
            attr_depth = 1
            i += 1
            while i < n and attr_depth > 0:
                at_tok, at_ln, _ = tok_rows[i]
                at_can = _canonical_ident_part(at_tok)
                if at_tok in ("[", "@["):
                    attr_depth += 1
                elif at_tok == "]":
                    attr_depth -= 1
                elif at_can in _FORBIDDEN_ATTR_TAGS:
                    findings.append({"file": label, "line": at_ln, "token": f"@[{at_can}]"})
                i += 1
            continue

        if tok == "(":
            p_depth += 1
            i += 1
            continue
        if tok == ")":
            p_depth = max(0, p_depth - 1)
            i += 1
            continue
        if tok in ("[", "@["):
            b_depth += 1
            i += 1
            continue
        if tok == "]":
            b_depth = max(0, b_depth - 1)
            i += 1
            continue
        if tok in ("{", "\u2983"):
            c_depth += 1
            i += 1
            continue
        if tok in ("}", "\u2984"):
            c_depth = max(0, c_depth - 1)
            i += 1
            continue

        if depth > 0:
            i += 1
            continue

        if tok == ";":
            at_cmd_head = True
            local_scoped_mod = False
            i += 1
            continue

        if can_tok in _FORBIDDEN_HASH_COMMANDS or can_tok.startswith("declare_"):
            findings.append({"file": label, "line": line_no, "token": can_tok})
            at_cmd_head = False
            i += 1
            continue

        if can_tok == "import" and i + 1 < n:
            j = i + 1
            has_all = False
            if _canonical_ident_part(raw_toks[j]) == "all" and j + 1 < n:
                has_all = True
                j += 1
            parts, nxt_i = _read_dotted_name(raw_toks, j)
            mod = ".".join(parts)
            imports.append(mod)
            if has_all:
                findings.append({"file": label, "line": line_no, "token": f"import all {mod}"})
            if mod == "Lean" or mod.startswith("Lean."):
                findings.append({"file": label, "line": line_no, "token": f"import {mod}"})
            if mod == "Mathlib" or mod.startswith("Mathlib."):
                mathlib_imports.append(mod)
                if require_zero_mathlib:
                    findings.append({"file": label, "line": line_no, "token": f"import {mod}"})
            at_cmd_head = False
            local_scoped_mod = False
            i = nxt_i
            continue

        if at_cmd_head and can_tok == "open":
            # Look ahead at depth 0 for `in` so `open ... in <cmd>` keeps command-head status.
            j = i + 1
            op_p, op_b, op_c = 0, 0, 0
            found_in = -1
            while j < n:
                jt = _canonical_ident_part(raw_toks[j])
                jdepth = op_p + op_b + op_c
                if jt == "(":
                    op_p += 1
                elif jt == ")":
                    op_p = max(0, op_p - 1)
                elif jt in ("[", "@["):
                    op_b += 1
                elif jt == "]":
                    op_b = max(0, op_b - 1)
                elif jt == "{":
                    op_c += 1
                elif jt == "}":
                    op_c = max(0, op_c - 1)
                elif jdepth == 0:
                    if jt == "in":
                        found_in = j
                        break
                    if jt in _DECL_BOUNDARY_KEYWORDS or jt in (":=", ";"):
                        break
                j += 1
            if found_in != -1:
                at_cmd_head = True
                local_scoped_mod = False
                i = found_in + 1
                continue
            at_cmd_head = False
            i += 1
            continue

        if at_cmd_head and can_tok in _MODIFIER_WORDS:
            if can_tok in ("unsafe", "partial"):
                findings.append({"file": label, "line": line_no, "token": can_tok})
            if can_tok in ("local", "scoped"):
                local_scoped_mod = True
            i += 1
            continue

        if can_tok == "attribute":
            attr_detail = "attribute"
            if i + 1 < n and raw_toks[i + 1] == "[":
                j = i + 2
                bd = 1
                tags: list[str] = []
                while j < n and bd > 0:
                    t_at = _canonical_ident_part(raw_toks[j])
                    if t_at in ("[", "@["):
                        bd += 1
                    elif t_at == "]":
                        bd -= 1
                    elif t_at in _FORBIDDEN_ATTR_TAGS:
                        tags.append(t_at)
                    j += 1
                if tags:
                    attr_detail = f"attribute [{', '.join(tags)}]"
            findings.append({"file": label, "line": line_no, "token": attr_detail})
            at_cmd_head = False
            local_scoped_mod = False
            i += 1
            continue

        if can_tok in _ALWAYS_FORBIDDEN_COMMANDS:
            findings.append({"file": label, "line": line_no, "token": can_tok})
            at_cmd_head = False
            local_scoped_mod = False
            i += 1
            continue

        if can_tok in _CONTEXT_DECL_COMMANDS:
            prev_can = _canonical_ident_part(raw_toks[i - 1]) if i > 0 else ""
            is_local_scoped = local_scoped_mod or prev_can in ("local", "scoped")
            if not allow_context_decls or (can_tok == "instance" and is_local_scoped):
                findings.append({"file": label, "line": line_no, "token": can_tok})
                at_cmd_head = False
                local_scoped_mod = False
                i += 1
                continue

        at_cmd_head = False
        local_scoped_mod = False
        i += 1

    # Deduplicate findings deterministically by (file, line, token)
    uniq: list[dict[str, Any]] = []
    seen_f: set[tuple[str, int, str]] = set()
    for f in findings:
        key = (str(f["file"]), int(f["line"]), str(f["token"]))
        if key not in seen_f:
            seen_f.add(key)
            uniq.append(f)

    return {
        "file": label,
        "clean": len(uniq) == 0,
        "findings": uniq,
        "imports": imports,
        "mathlib_imports": mathlib_imports,
    }


def _update_scope_stack(tokens: list[str], i: int, scope_stack: list[tuple[str, list[str]]]) -> int | None:
    """Update `scope_stack` for `namespace`/`section`/`mutual`/`end`, returning next token index or None."""
    n = len(tokens)
    tok = tokens[i]
    if tok == "namespace" and i + 1 < n:
        parts, nxt_i = _read_dotted_name(tokens, i + 1)
        for p in parts:
            scope_stack.append(("namespace", [p]))
        return nxt_i
    if tok == "section":
        if (
            i + 1 < n
            and tokens[i + 1] not in _MODIFIER_WORDS
            and tokens[i + 1] not in _RESET_DECL_WORDS
            and tokens[i + 1] not in ("theorem", "lemma", "section", "namespace", "end", "mutual", "@[")
            and not tokens[i + 1].startswith("#")
            and tokens[i + 1] not in ("(", "[", "{", ":", ":=")
        ):
            parts, nxt_i = _read_dotted_name(tokens, i + 1)
            scope_stack.append(("section", parts))
            return nxt_i
        scope_stack.append(("section", []))
        return i + 1
    if tok == "mutual":
        scope_stack.append(("mutual", []))
        return i + 1
    if tok == "end":
        if (
            i + 1 < n
            and tokens[i + 1] not in _MODIFIER_WORDS
            and tokens[i + 1] not in _RESET_DECL_WORDS
            and tokens[i + 1] not in ("theorem", "lemma", "section", "namespace", "end", "mutual", "@[")
            and not tokens[i + 1].startswith("#")
            and tokens[i + 1] not in ("(", "[", "{", ":", ":=")
        ):
            parts, nxt_i = _read_dotted_name(tokens, i + 1)
            matched = False
            for idx_s in range(len(scope_stack) - 1, -1, -1):
                _kind, sparts = scope_stack[idx_s]
                if sparts == parts:
                    del scope_stack[idx_s:]
                    matched = True
                    break
            if not matched and len(parts) > 1:
                ns_indices = [idx_s for idx_s, (k, _) in enumerate(scope_stack) if k == "namespace"]
                if len(ns_indices) >= len(parts):
                    tail = [scope_stack[idx_s][1][0] for idx_s in ns_indices[-len(parts) :]]
                    if tail == parts:
                        del scope_stack[ns_indices[-len(parts)] :]
            return nxt_i
        if scope_stack:
            scope_stack.pop()
        return i + 1
    return None


_OPEN_CMD_STARTERS = _DECL_BOUNDARY_KEYWORDS | _MODIFIER_WORDS | frozenset({"@[", "theorem", "lemma"})


def _is_pipe_operator_at(tok_locs: Sequence[tuple[str, int, bool, int, int, int]], idx: int) -> bool:
    tok, _ln, _nl, _col, start_i, end_i = tok_locs[idx]
    if tok != "|":
        return False
    if idx + 1 < len(tok_locs) and tok_locs[idx + 1][4] == end_i and tok_locs[idx + 1][0] in ("|", ">"):
        return True
    if idx > 0 and tok_locs[idx - 1][5] == start_i and tok_locs[idx - 1][0] in ("|", "<"):
        return True
    return False


def _classify_open_at(tokens: Sequence[str], open_idx: int) -> tuple[bool, int]:
    """Return `(is_command_open, resume_idx)` for depth-0 `open` inside a non-theorem decl."""
    n = len(tokens)
    cur = open_idx
    while cur < n and tokens[cur] == "open":
        k = cur + 1
        if k < n and tokens[k] == "scoped":
            k += 1
        op_p, op_b, op_c = 0, 0, 0
        found_in = -1
        while k < n:
            kt = tokens[k]
            kdepth = op_p + op_b + op_c
            if kt == "(":
                op_p += 1
            elif kt == ")":
                op_p = max(0, op_p - 1)
            elif kt in ("[", "@["):
                op_b += 1
            elif kt == "]":
                op_b = max(0, op_b - 1)
            elif kt in ("{", "\u2983"):
                op_c += 1
            elif kt in ("}", "\u2984"):
                op_c = max(0, op_c - 1)
            elif kdepth == 0:
                if kt == "in":
                    found_in = k
                    break
                if (
                    kt in _OPEN_CMD_STARTERS
                    or kt in (":=", ";")
                    or kt.startswith("#")
                    or kt.startswith("declare_")
                ):
                    break
            k += 1
        if found_in == -1:
            return True, open_idx
        cur = found_in + 1
    if cur >= n:
        return True, open_idx
    nxt = tokens[cur]
    if nxt in _OPEN_CMD_STARTERS or nxt.startswith("#") or nxt.startswith("declare_"):
        return True, open_idx
    return False, cur


def extract_public_decls_detailed(cleaned_src: str) -> dict[str, Any]:
    """
    Extract canonical public theorem signatures, non-theorem definition bodies, and
    duplicate declaration names from comment/string-stripped Lean 4 source.
    """
    tok_locs = _tokenize_lean_with_locs(cleaned_src)
    tokens = [t[0] for t in tok_locs]
    scope_stack: list[tuple[str, list[str]]] = []
    public_sigs: dict[str, str] = {}
    duplicate_theorems: list[str] = []
    non_theorem_defs: dict[str, str] = {}
    duplicate_defs: list[str] = []
    mods: set[str] = set()
    p_depth = 0
    b_depth = 0
    c_depth = 0
    i = 0
    n = len(tokens)

    while i < n:
        tok = tokens[i]
        depth = p_depth + b_depth + c_depth

        if depth == 0 and tok == "@[":
            attr_depth = 1
            i += 1
            while i < n and attr_depth > 0:
                if tokens[i] in ("[", "@["):
                    attr_depth += 1
                elif tokens[i] == "]":
                    attr_depth -= 1
                i += 1
            continue

        if tok == "(":
            p_depth += 1
            i += 1
            continue
        if tok == ")":
            p_depth = max(0, p_depth - 1)
            i += 1
            continue
        if tok in ("[", "@["):
            b_depth += 1
            i += 1
            continue
        if tok == "]":
            b_depth = max(0, b_depth - 1)
            i += 1
            continue
        if tok in ("{", "\u2983"):
            c_depth += 1
            i += 1
            continue
        if tok in ("}", "\u2984"):
            c_depth = max(0, c_depth - 1)
            i += 1
            continue

        if depth > 0:
            i += 1
            continue

        if tok in _MODIFIER_WORDS:
            mods.add(tok)
            i += 1
            continue

        if tok in ("namespace", "section", "mutual", "end"):
            mods.clear()
            nxt_scope = _update_scope_stack(tokens, i, scope_stack)
            if nxt_scope is not None:
                i = nxt_scope
                continue

        if tok in ("theorem", "lemma") and i + 1 < n:
            is_private = "private" in mods
            mods.clear()
            name_parts, hdr_idx = _read_dotted_name(tokens, i + 1)
            sig_toks: list[str] = []
            sp, sb, sc = 0, 0, 0
            saw_top_colon = False
            alt_stack: list[list[Any]] = []
            j = hdr_idx
            while j < n:
                st = tokens[j]
                sdepth = sp + sb + sc
                if sdepth == 0:
                    if st in (":=", "where"):
                        break
                    if saw_top_colon:
                        if st in ("match", "nomatch"):
                            alt_stack.append(["await_with", None])
                        elif st == "with" and alt_stack and alt_stack[-1][0] == "await_with":
                            alt_stack[-1][0] = "alts"
                        elif st in ("fun", "\u03bb") and j + 1 < n and tokens[j + 1] == "|":
                            alt_stack.append(["alts", None])
                        elif st == "|":
                            if not _is_pipe_operator_at(tok_locs, j):
                                col = tok_locs[j][3]
                                while (
                                    alt_stack
                                    and alt_stack[-1][0] == "alts"
                                    and alt_stack[-1][1] is not None
                                    and col < alt_stack[-1][1]
                                ):
                                    alt_stack.pop()
                                if alt_stack and alt_stack[-1][0] == "alts":
                                    if alt_stack[-1][1] is None:
                                        alt_stack[-1][1] = col
                                else:
                                    break
                    if st == ":":
                        saw_top_colon = True
                if st == "(":
                    sp += 1
                elif st == ")":
                    sp = max(0, sp - 1)
                elif st in ("[", "@["):
                    sb += 1
                elif st == "]":
                    sb = max(0, sb - 1)
                elif st in ("{", "\u2983"):
                    sc += 1
                elif st in ("}", "\u2984"):
                    sc = max(0, sc - 1)
                sig_toks.append(_canonical_ident_part(st))
                j += 1

            if not is_private:
                ns_prefix = [sp_part[0] for kind, sp_part in scope_stack if kind == "namespace" and sp_part]
                full_name = ".".join(ns_prefix + name_parts)
                norm_sig = " ".join(sig_toks)
                if full_name in public_sigs:
                    duplicate_theorems.append(full_name)
                else:
                    public_sigs[full_name] = norm_sig
            i = j + 1 if j < n else j
            continue

        if tok in ("def", "abbrev", "structure", "inductive", "class") and i + 1 < n:
            is_private = "private" in mods
            mods.clear()
            name_parts, hdr_idx = _read_dotted_name(tokens, i + 1)
            decl_toks: list[str] = [tok]
            sp, sb, sc = 0, 0, 0
            j = hdr_idx
            while j < n:
                st = tokens[j]
                sdepth = sp + sb + sc
                if sdepth == 0 and j > hdr_idx:
                    if st == "open":
                        is_cmd_open, resume_idx = _classify_open_at(tokens, j)
                        if is_cmd_open:
                            break
                        for op_i in range(j, resume_idx):
                            decl_toks.append(_canonical_ident_part(tokens[op_i]))
                        j = resume_idx
                        continue
                    if (
                        st in _DECL_BOUNDARY_KEYWORDS
                        or st in _MODIFIER_WORDS
                        or st in ("@[", "theorem", "lemma")
                        or st.startswith("#")
                    ):
                        break
                if st == "(":
                    sp += 1
                elif st == ")":
                    sp = max(0, sp - 1)
                elif st in ("[", "@["):
                    sb += 1
                elif st == "]":
                    sb = max(0, sb - 1)
                elif st in ("{", "\u2983"):
                    sc += 1
                elif st in ("}", "\u2984"):
                    sc = max(0, sc - 1)
                decl_toks.append(_canonical_ident_part(st))
                j += 1
            if not is_private:
                ns_prefix = [sp_part[0] for kind, sp_part in scope_stack if kind == "namespace" and sp_part]
                full_def = ".".join(ns_prefix + name_parts)
                norm_def = " ".join(decl_toks)
                if full_def in non_theorem_defs:
                    duplicate_defs.append(full_def)
                else:
                    non_theorem_defs[full_def] = norm_def
            i = j
            continue

        if tok in _RESET_DECL_WORDS or tok.startswith("#"):
            mods.clear()
        i += 1

    return {
        "theorem_sigs": public_sigs,
        "duplicate_theorems": sorted(set(duplicate_theorems)),
        "non_theorem_defs": non_theorem_defs,
        "duplicate_defs": sorted(set(duplicate_defs)),
    }


def extract_public_theorem_signatures(cleaned_src: str, *, reject_duplicates: bool = False) -> dict[str, str]:
    """
    Extract canonical `{qualified_name: normalized_type_signature}` for all non-private
    `theorem` and `lemma` declarations in cleaned Lean 4 source.
    """
    info = extract_public_decls_detailed(cleaned_src)
    if reject_duplicates and info["duplicate_theorems"]:
        raise ExactMathError("DUPLICATE_THEOREM", f"duplicate public theorems: {info['duplicate_theorems']}")
    return info["theorem_sigs"]


def extract_public_theorems(cleaned_src: str) -> set[str]:
    """Extract fully-qualified non-private theorem/lemma names from cleaned Lean 4 source."""
    return set(extract_public_theorem_signatures(cleaned_src).keys())


def _inspect_verify_axioms_file(verify_cleaned: str) -> tuple[set[str], list[str]]:
    """
    Extract targets from `#print axioms <name>` using Lean tokenization (supporting
    `«has space»` and `.{u}`), and verify no non-`import`/non-`#print` declarations appear.
    """
    tokens = _tokenize_lean_for_decls(verify_cleaned)
    targets: set[str] = set()
    unexpected: list[str] = []
    i = 0
    n = len(tokens)
    while i < n:
        tok = tokens[i]
        if tok == "#print" and i + 2 < n and tokens[i + 1] == "axioms":
            parts, nxt_i = _read_dotted_name(tokens, i + 2)
            targets.add(".".join(parts))
            # Skip optional .{u, v} universe list if present on #print axioms target
            if nxt_i + 1 < n and tokens[nxt_i] == "." and tokens[nxt_i + 1] == "{":
                k = nxt_i + 2
                while k < n and tokens[k] != "}":
                    k += 1
                nxt_i = k + 1 if k < n else k
            i = nxt_i
            continue
        if tok == "import" and i + 1 < n:
            j = i + 1
            if tokens[j] == "all" and j + 1 < n:
                j += 1
            _parts, nxt_i = _read_dotted_name(tokens, j)
            i = nxt_i
            continue
        unexpected.append(tok)
        i += 1
    return targets, unexpected


def extract_verify_axioms_targets(verify_cleaned: str) -> set[str]:
    """Extract target names from `#print axioms <name>` lines (supporting spaces in `«...»`)."""
    targets, _ = _inspect_verify_axioms_file(verify_cleaned)
    return targets


def _parse_audit_thm_name(raw_name: str) -> str:
    toks = _tokenize_lean_for_decls(raw_name.strip())
    if not toks:
        return raw_name.strip()
    parts, _ = _read_dotted_name(toks, 0)
    return ".".join(parts)


def parse_lean_axiom_audit_log(
    log_text: str,
    *,
    allowed_axioms: frozenset[str] = STANDARD_LEAN_AXIOMS,
) -> dict[str, Any]:
    """
    Parse Lean `#print axioms` transcript (handling wrapped continuation lines, guillemet names
    with spaces/dots, and rejecting duplicate or conflicting axiom records).
    """
    logical_lines: list[str] = []
    for raw_ln in log_text.splitlines():
        if raw_ln.startswith("#"):
            continue
        if raw_ln.startswith(" ") and logical_lines:
            logical_lines[-1] = logical_lines[-1] + " " + raw_ln.strip()
        else:
            logical_lines.append(raw_ln)

    audited_map: dict[str, list[str]] = {}
    forbidden_hits: list[str] = []
    duplicate_hits: list[str] = []
    axiom_breakdown: dict[str, int] = {}

    for line in logical_lines:
        sline = line.strip()
        m_dep = re.match(r"^'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", sline)
        if m_dep:
            thm_name = _parse_audit_thm_name(m_dep.group(1))
            ax_list = sorted(tok.strip() for tok in m_dep.group(2).split(",") if tok.strip())
            if thm_name in audited_map:
                duplicate_hits.append(f"{thm_name}: duplicate ({audited_map[thm_name]} vs {ax_list})")
            if any(
                ax in ("sorryAx", "Lean.ofReduceBool", "Lean.ofReduceNat", "Lean.trustCompiler") or "_native" in ax
                for ax in ax_list
            ):
                forbidden_hits.append(f"{thm_name}: {ax_list}")
            elif not set(ax_list).issubset(allowed_axioms):
                forbidden_hits.append(f"{thm_name}: {ax_list}")
            audited_map[thm_name] = ax_list
            continue
        m_zero = re.match(r"^'([^']+)'\s+does not depend on any axioms", sline)
        if m_zero:
            thm_name = _parse_audit_thm_name(m_zero.group(1))
            if thm_name in audited_map:
                duplicate_hits.append(f"{thm_name}: duplicate ({audited_map[thm_name]} vs [])")
            audited_map[thm_name] = []

    for ax_list in audited_map.values():
        key = "[" + ", ".join(ax_list) + "]"
        axiom_breakdown[key] = axiom_breakdown.get(key, 0) + 1

    return {
        "audited_count": len(audited_map),
        "zero_axiom_count": sum(1 for v in audited_map.values() if len(v) == 0),
        "audited_map": audited_map,
        "axiom_breakdown": dict(sorted(axiom_breakdown.items())),
        "forbidden_hits": forbidden_hits,
        "duplicate_hits": duplicate_hits,
        "clean": len(forbidden_hits) == 0 and len(duplicate_hits) == 0,
    }


def compute_lean_audit_source_manifest_sha256(
    lean_root: Path,
    *,
    files: Sequence[Path],
) -> tuple[str, list[str]]:
    """Compute canonical SHA-256 over relative path + SHA-256 of all audited project inputs."""
    rows: list[tuple[str, str]] = []
    seen: set[str] = set()
    for p in files:
        rel = str(p.relative_to(lean_root))
        if rel in seen:
            continue
        seen.add(rel)
        _, digest = read_regular_utf8_nofollow(p)
        rows.append((rel, digest))
    rows.sort(key=lambda item: item[0])
    payload = json.dumps(rows, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(payload).hexdigest(), [r for r, _ in rows]


def sign_lean_audit_log(
    lean_root: Path,
    *,
    files: Sequence[Path],
    log_body: str,
) -> str:
    """Attach cryptographic source-manifest binding header to a static `#print axioms` log."""
    digest, rels = compute_lean_audit_source_manifest_sha256(lean_root, files=files)
    header = f"{AUDIT_BINDING_PREFIX}source_sha256={digest} files={','.join(rels)}"
    body_lines = [ln for ln in log_body.splitlines() if not ln.startswith(AUDIT_BINDING_PREFIX)]
    return "\n".join([header] + body_lines) + "\n"


def _verify_audit_log_binding(
    log_txt: str,
    lean_root: Path,
    *,
    files: Sequence[Path],
) -> tuple[bool, str]:
    expected_sha, _ = compute_lean_audit_source_manifest_sha256(lean_root, files=files)
    for ln in log_txt.splitlines():
        if ln.startswith(AUDIT_BINDING_PREFIX):
            m = re.search(r"\bsource_sha256=([0-9a-f]{64})\b", ln)
            if m is None:
                return False, "MALFORMED_AUDIT_BINDING_HEADER"
            if m.group(1) != expected_sha:
                return False, f"AUDIT_BINDING_SOURCE_MISMATCH ({m.group(1)[:12]} != {expected_sha[:12]})"
            return True, "VALID"
    return False, "MISSING_AUDIT_BINDING_HEADER"


def _resolve_module_lean_path(lean_root: Path, mod_name: str) -> Path:
    parts = mod_name.split(".")
    return lean_root.joinpath(*parts[:-1], f"{parts[-1]}.lean")


def _is_builtin_lean_module(mod_name: str) -> bool:
    return mod_name == "Init" or mod_name.startswith("Init.")


def _compile_local_module_tree(
    lean_bin: str,
    lean_root: Path,
    *,
    root_mods: Sequence[str],
    tmp: Path,
    env: dict[str, str],
    preloaded_texts: dict[str, str] | None = None,
) -> list[str]:
    """Topologically compile local non-`Init` Lean modules to `.olean` inside `tmp`."""
    errors: list[str] = []
    pre = preloaded_texts or {}
    visiting: set[str] = set()
    compiled: set[str] = set()

    def _visit(mod: str) -> bool:
        if _is_builtin_lean_module(mod) or mod in compiled:
            return True
        if mod in visiting:
            errors.append(f"live import cycle detected involving {mod}")
            return False
        visiting.add(mod)

        if mod in pre:
            mod_txt = pre[mod]
        else:
            mod_p = _resolve_module_lean_path(lean_root, mod)
            try:
                mod_txt, _ = read_regular_utf8_nofollow(mod_p)
            except ExactMathError as exc:
                errors.append(f"live import unreadable {mod}: {exc}")
                return False

        mod_scan = scan_lean4_text(mod_txt, label=mod, require_zero_mathlib=False, allow_context_decls=True)
        for dep in mod_scan["imports"]:
            if not _visit(dep):
                return False

        rel_parts = mod.split(".")
        dst = tmp.joinpath(*rel_parts[:-1], f"{rel_parts[-1]}.lean")
        olean = tmp.joinpath(*rel_parts[:-1], f"{rel_parts[-1]}.olean")
        dst.parent.mkdir(parents=True, exist_ok=True)
        write_lf_text(dst, mod_txt)
        r_mod = subprocess.run(
            [lean_bin, "-R", str(tmp), "-o", str(olean), str(dst)],
            capture_output=True,
            text=True,
            env=env,
            cwd=tmp,
            check=False,
        )
        mod_out = r_mod.stdout + "\n" + r_mod.stderr
        if r_mod.returncode != 0:
            errors.append(f"live shared module {mod} compile fail: {mod_out.strip()[:200]}")
            return False
        if "declaration uses `sorry`" in mod_out or "declaration uses 'sorry'" in mod_out:
            errors.append(f"live module {mod} emitted sorry warning")
            return False

        visiting.remove(mod)
        compiled.add(mod)
        return True

    for m in root_mods:
        if not _visit(m):
            break
    return errors


def _hoist_imports_and_wrap_namespace(src: str, wrapper_ns: str) -> str:
    """Place top-level `import` header (incl. leading `--` / `/- ... -/` comments) before `namespace <wrapper_ns>`."""
    cleaned = strip_lean4_comments_and_strings(src, keep_literals=True)
    tok_locs = _tokenize_lean_with_locs(cleaned)
    n_toks = len(tok_locs)
    raw_toks = [t[0] for t in tok_locs]
    idx = 0
    while idx < n_toks:
        tok = raw_toks[idx]
        if tok in ("prelude", "module"):
            idx += 1
            continue
        if tok in ("public", "meta") and idx + 1 < n_toks and raw_toks[idx + 1] == "import":
            idx += 1
            continue
        if tok == "import" and idx + 1 < n_toks:
            j = idx + 1
            if raw_toks[j] == "all" and j + 1 < n_toks:
                j += 1
            _parts, nxt_idx = _read_dotted_name(raw_toks, j)
            idx = nxt_idx
            continue
        break

    if idx == 0:
        return "\n".join([f"namespace {wrapper_ns}", src, f"end {wrapper_ns}", ""])
    if idx >= n_toks:
        return "\n".join([src, f"namespace {wrapper_ns}", f"end {wrapper_ns}", ""])

    # Split right after the final import line while keeping `/-- ... -/` docstrings inside the wrapper namespace.
    split_pos = tok_locs[idx - 1][5]
    body_start = tok_locs[idx][4]
    while split_pos < body_start:
        if src[split_pos] in (" ", "\t"):
            split_pos += 1
        elif src[split_pos] == "\n":
            split_pos += 1
            break
        elif src.startswith("--", split_pos):
            nl = src.find("\n", split_pos, body_start)
            split_pos = (nl + 1) if nl != -1 else body_start
            break
        elif src.startswith("/-", split_pos) and not src.startswith("/--", split_pos):
            c_depth = 1
            p = split_pos + 2
            while p < body_start and c_depth > 0:
                if src.startswith("/-", p):
                    c_depth += 1
                    p += 2
                elif src.startswith("-/", p):
                    c_depth -= 1
                    p += 2
                else:
                    p += 1
            split_pos = p
            if split_pos < body_start and src[split_pos] == "\n":
                split_pos += 1
                break
        else:
            break

    header_part = src[:split_pos].rstrip("\n")
    body_part = src[split_pos:]
    return "\n".join([header_part, f"namespace {wrapper_ns}", body_part, f"end {wrapper_ns}", ""])


def _run_live_lean_project_axiom_check(
    lean_bin: str,
    lean_root: Path,
    *,
    proof_files: Sequence[Path],
    scan_only_files: Sequence[Path],
    verify_axioms_txt: str,
    verify_axioms_imports: Sequence[str],
    all_public_targets: set[str],
    allowed_axioms: frozenset[str],
    expected_audited_map: dict[str, list[str]] | None,
) -> list[str]:
    """Compile all project Lean modules + `VerifyAxioms.lean` live and verify `#print axioms` output."""
    errors: list[str] = []
    preloaded: dict[str, str] = {}
    proof_mods: list[str] = []
    root_mods: list[str] = []

    for ef in sorted(scan_only_files):
        txt, _ = read_regular_utf8_nofollow(ef)
        mod = str(ef.relative_to(lean_root)).removesuffix(".lean").replace("/", ".")
        preloaded[mod] = txt
        root_mods.append(mod)
    for pf in sorted(proof_files):
        txt, _ = read_regular_utf8_nofollow(pf)
        mod = str(pf.relative_to(lean_root)).removesuffix(".lean").replace("/", ".")
        preloaded[mod] = txt
        proof_mods.append(mod)
        root_mods.append(mod)
    for mod in verify_axioms_imports:
        if mod not in root_mods:
            root_mods.append(mod)

    with tempfile.TemporaryDirectory(prefix="s192_live_proj_") as td:
        tmp = Path(td)
        env = {**os.environ, "LEAN_PATH": str(tmp)}
        mod_errs = _compile_local_module_tree(
            lean_bin,
            lean_root,
            root_mods=root_mods,
            tmp=tmp,
            env=env,
            preloaded_texts=preloaded,
        )
        if mod_errs:
            return mod_errs

        va_body = verify_axioms_txt
        if not verify_axioms_imports:
            va_imports = "\n".join(f"import {m}" for m in proof_mods)
            va_body = (va_imports + "\n" + verify_axioms_txt) if va_imports else verify_axioms_txt

        va_live_p = tmp / "__LiveVerifyAxioms.lean"
        write_lf_text(va_live_p, va_body)
        r_va = subprocess.run(
            [lean_bin, str(va_live_p)],
            capture_output=True,
            text=True,
            env=env,
            cwd=tmp,
            check=False,
        )
        va_out = r_va.stdout + "\n" + r_va.stderr
        if r_va.returncode != 0:
            errors.append(f"live VerifyAxioms compile fail: {va_out.strip()[:240]}")
            return errors
        if "declaration uses `sorry`" in va_out or "declaration uses 'sorry'" in va_out:
            errors.append("live VerifyAxioms emitted sorry warning")

        live_log = parse_lean_axiom_audit_log(r_va.stdout, allowed_axioms=allowed_axioms)
        if not live_log["clean"]:
            errors.append(
                f"live project forbidden/duplicate axioms: {live_log['forbidden_hits'] + live_log['duplicate_hits']}"
            )
        for t in sorted(all_public_targets):
            if t not in live_log["audited_map"]:
                errors.append(f"live project missing #print axioms for {t}")
            elif expected_audited_map is not None and live_log["audited_map"][t] != expected_audited_map.get(t):
                errors.append(
                    f"audit log forgery/mismatch for {t}: live={live_log['audited_map'][t]} vs log={expected_audited_map.get(t)}"
                )
    return errors


def _run_live_lean_comparator_kernel_check(
    lean_bin: str,
    lean_root: Path,
    *,
    ch_mod: str,
    sol_mod: str,
    ch_txt: str,
    sol_txt: str,
    ch_imports: Sequence[str],
    sol_imports: Sequence[str],
    targets: Sequence[str],
    permitted_axioms: frozenset[str],
    expected_audited_map: dict[str, list[str]] | None,
) -> list[str]:
    """
    Verify comparator targets live under `Lean 4.36.0` pure-Init kernel:
      1. `Solution` compiles with RC=0 and zero `sorry` warnings.
      2. Live `#print axioms <target>` for every target matches `permitted_axioms` and `audit.txt`.
      3. Pure-Init `__sameType (@__CmpChal.<t>) (@__CmpSol.<t>)` compiles cleanly for every target,
         catching `def` swaps, `variable+include`, global `instance`, and type mismatches without
         importing `Lean`.
    """
    errors: list[str] = []
    with tempfile.TemporaryDirectory(prefix="s192_live_cmp_") as td:
        tmp = Path(td)
        shared_mods = sorted(set(ch_imports) | set(sol_imports))
        env = {**os.environ, "LEAN_PATH": str(tmp)}

        mod_errs = _compile_local_module_tree(
            lean_bin,
            lean_root,
            root_mods=shared_mods,
            tmp=tmp,
            env=env,
        )
        if mod_errs:
            return mod_errs

        # 1. Compile raw Solution + live #print axioms to verify proofs & axioms authentically
        sol_print = sol_txt.rstrip() + "\n" + "\n".join(f"#print axioms {t}" for t in targets) + "\n"
        sol_live_p = tmp / "LiveSolCheck.lean"
        write_lf_text(sol_live_p, sol_print)
        r_sol = subprocess.run(
            [lean_bin, str(sol_live_p)],
            capture_output=True,
            text=True,
            env=env,
            cwd=tmp,
            check=False,
        )
        sol_out = r_sol.stdout + "\n" + r_sol.stderr
        if r_sol.returncode != 0:
            errors.append(f"live Solution compile fail: {sol_out.strip()[:240]}")
            return errors
        if "declaration uses `sorry`" in sol_out or "declaration uses 'sorry'" in sol_out:
            errors.append("live Solution emitted sorry warning")

        live_log = parse_lean_axiom_audit_log(r_sol.stdout, allowed_axioms=permitted_axioms)
        if not live_log["clean"]:
            errors.append(f"live Solution forbidden/duplicate axioms: {live_log['forbidden_hits'] + live_log['duplicate_hits']}")
        for t in targets:
            if t not in live_log["audited_map"]:
                errors.append(f"live Solution missing #print axioms for {t}")
            elif expected_audited_map is not None and live_log["audited_map"][t] != expected_audited_map.get(t):
                errors.append(
                    f"audit log forgery/mismatch for {t}: live={live_log['audited_map'][t]} vs log={expected_audited_map.get(t)}"
                )

        # 2. Compile wrapped Challenge & Solution .olean modules + pure-Init __sameType check
        chal_w = tmp / "__CmpChalMod.lean"
        sol_w = tmp / "__CmpSolMod.lean"
        write_lf_text(chal_w, _hoist_imports_and_wrap_namespace(ch_txt, "__CmpChal"))
        write_lf_text(sol_w, _hoist_imports_and_wrap_namespace(sol_txt, "__CmpSol"))

        for lbl, src_p, olean_p in (
            ("Challenge", chal_w, tmp / "__CmpChalMod.olean"),
            ("Solution", sol_w, tmp / "__CmpSolMod.olean"),
        ):
            r_w = subprocess.run(
                [lean_bin, "-R", str(tmp), "-o", str(olean_p), str(src_p)],
                capture_output=True,
                text=True,
                env=env,
                cwd=tmp,
                check=False,
            )
            if r_w.returncode != 0:
                errors.append(f"live {lbl} wrapped compile fail: {(r_w.stdout + r_w.stderr).strip()[:200]}")
                return errors

        cmp_lines = [
            "import __CmpChalMod",
            "import __CmpSolMod",
            "private theorem __sameType {α : Sort _} (_ _ : α) : True := trivial",
        ]
        for idx_t, t in enumerate(targets):
            cmp_lines.append(f"theorem __cmp_thm_{idx_t} : True := __sameType (@__CmpChal.{t}) (@__CmpSol.{t})")
        cmp_p = tmp / "__CmpKernelCheck.lean"
        write_lf_text(cmp_p, "\n".join(cmp_lines) + "\n")
        r_cmp = subprocess.run(
            [lean_bin, str(cmp_p)],
            capture_output=True,
            text=True,
            env=env,
            cwd=tmp,
            check=False,
        )
        if r_cmp.returncode != 0:
            errors.append(f"live kernel type/anti-shadowing mismatch: {(r_cmp.stdout + r_cmp.stderr).strip()[:260]}")

    return errors


def audit_lean_project_coverage(
    lean_root: Path,
    *,
    proof_files: list[Path],
    verify_axioms_path: Path,
    audit_log_path: Path | None = None,
    comparator_json_path: Path | None = None,
    scan_only_files: list[Path] | None = None,
    require_zero_mathlib: bool = True,
    allowed_axioms: frozenset[str] = STANDARD_LEAN_AXIOMS,
    verify_live_lean: bool = False,
    require_audit_binding: bool = True,
    allow_unbound_static_audit: bool = False,
    allow_context_decls: bool = False,
) -> dict[str, Any]:
    """
    Audit a Lean 4 directory for CS-12 escapes, 100.0% public-theorem axiom coverage,
    duplicate declarations, `VerifyAxioms.lean` cleanliness, canonical statement + non-theorem
    definition parity, authentic audit-log binding, and optional live Lean 4.36.0 kernel checking.
    """
    scan_results: list[dict[str, Any]] = []
    all_public_sigs: dict[str, str] = {}
    all_public_defs: dict[str, str] = {}
    duplicate_public_theorems: list[str] = []
    duplicate_public_defs: list[str] = []

    for pf in sorted(proof_files):
        txt, _ = read_regular_utf8_nofollow(pf)
        rel = str(pf.relative_to(lean_root))
        scan = scan_lean4_text(
            txt,
            label=rel,
            require_zero_mathlib=require_zero_mathlib,
            allow_context_decls=allow_context_decls,
        )
        scan_results.append(scan)
        cleaned = strip_lean4_comments_and_strings(txt, keep_literals=True)
        decls = extract_public_decls_detailed(cleaned)
        duplicate_public_theorems.extend(decls["duplicate_theorems"])
        duplicate_public_defs.extend(decls["duplicate_defs"])
        for qname, sig in decls["theorem_sigs"].items():
            if qname in all_public_sigs:
                duplicate_public_theorems.append(qname)
            else:
                all_public_sigs[qname] = sig
        for dname, dbody in decls["non_theorem_defs"].items():
            if dname in all_public_defs:
                duplicate_public_defs.append(dname)
            else:
                all_public_defs[dname] = dbody

    extra_scanned: list[dict[str, Any]] = []
    extra_public_sigs: dict[str, str] = {}
    extra_public_defs: dict[str, str] = {}
    extra_defs_by_mod: dict[str, dict[str, str]] = {}
    for ef in sorted(scan_only_files or []):
        txt, _ = read_regular_utf8_nofollow(ef)
        rel = str(ef.relative_to(lean_root))
        mod_name = rel.removesuffix(".lean").replace("/", ".")
        scan = scan_lean4_text(
            txt,
            label=rel,
            require_zero_mathlib=require_zero_mathlib,
            allow_context_decls=allow_context_decls,
        )
        scan_results.append(scan)
        extra_scanned.append({"file": rel, "clean": scan["clean"]})
        cleaned = strip_lean4_comments_and_strings(txt, keep_literals=True)
        decls = extract_public_decls_detailed(cleaned)
        extra_public_sigs.update(decls["theorem_sigs"])
        extra_public_defs.update(decls["non_theorem_defs"])
        extra_defs_by_mod[mod_name] = decls["non_theorem_defs"]

    all_public = set(all_public_sigs.keys())
    va_txt, _ = read_regular_utf8_nofollow(verify_axioms_path)
    va_rel = str(verify_axioms_path.relative_to(lean_root))
    va_scan = scan_lean4_text(
        va_txt,
        label=va_rel,
        require_zero_mathlib=require_zero_mathlib,
        allow_context_decls=False,
    )
    scan_results.append(va_scan)
    va_cleaned = strip_lean4_comments_and_strings(va_txt)
    declared_in_verify, va_unexpected_tokens = _inspect_verify_axioms_file(va_cleaned)
    verify_axioms_clean = va_scan["clean"] and len(va_unexpected_tokens) == 0

    unaudited = sorted(all_public - declared_in_verify)
    extra_declared = sorted(declared_in_verify - all_public)

    manifest_files: list[Path] = list(sorted(proof_files)) + list(sorted(scan_only_files or [])) + [verify_axioms_path]
    log_summary: dict[str, Any] | None = None
    missing_in_log: list[str] = []
    audit_log_binding_valid = True
    audit_log_binding_status = "NO_AUDIT_LOG"

    if audit_log_path is not None:
        log_txt, _ = read_regular_utf8_nofollow(audit_log_path)
        log_summary = parse_lean_axiom_audit_log(log_txt, allowed_axioms=allowed_axioms)
        missing_in_log = sorted(all_public - set(log_summary["audited_map"].keys()))
        if not verify_live_lean:
            b_ok, b_msg = _verify_audit_log_binding(log_txt, lean_root, files=manifest_files)
            audit_log_binding_status = b_msg
            if not b_ok and require_audit_binding and not allow_unbound_static_audit:
                audit_log_binding_valid = False
        else:
            audit_log_binding_status = "PENDING_LIVE_LEAN"

    comp_summary: dict[str, Any] | None = None
    kernel_verified = False
    live_project_errors: list[str] = []
    verification_mode = "live_lean_kernel" if verify_live_lean else (
        "static_non_kernel_unbound_external" if allow_unbound_static_audit else "static_non_kernel_bound"
    )

    if comparator_json_path is not None:
        comp_data = parse_strict_json_nofollow(comparator_json_path)
        ch_mod = comp_data.get("challenge_module")
        sol_mod = comp_data.get("solution_module")
        targets = comp_data.get("theorem_names")
        perm_ax = comp_data.get("permitted_axioms")

        basic_valid = (
            isinstance(ch_mod, str)
            and bool(ch_mod)
            and isinstance(sol_mod, str)
            and bool(sol_mod)
            and ch_mod != sol_mod
            and isinstance(targets, list)
            and len(targets) >= 1
            and all(isinstance(t, str) and bool(t) for t in targets)
            and isinstance(perm_ax, list)
            and all(isinstance(a, str) for a in perm_ax)
            and set(perm_ax).issubset(allowed_axioms)
            and all(t in all_public for t in targets)
        )

        axiom_violations: list[str] = []
        if isinstance(targets, list) and isinstance(perm_ax, list):
            perm_set = set(perm_ax)
            if log_summary is None and not verify_live_lean:
                axiom_violations.append("MISSING_AUDIT_LOG_FOR_COMPARATOR_PERMITTED_AXIOMS")
            elif log_summary is not None:
                amap = log_summary["audited_map"]
                for t in targets:
                    if t not in amap:
                        axiom_violations.append(f"{t}: missing from audit log")
                    elif not set(amap[t]).issubset(perm_set):
                        axiom_violations.append(f"{t}: uses {amap[t]} outside permitted_axioms {sorted(perm_set)}")

        sig_mismatches: list[str] = []
        def_mismatches: list[str] = []
        live_errors: list[str] = []
        sol_imports_ch = False

        if isinstance(ch_mod, str) and isinstance(sol_mod, str) and isinstance(targets, list):
            ch_path = _resolve_module_lean_path(lean_root, ch_mod)
            sol_path = _resolve_module_lean_path(lean_root, sol_mod)
            ch_txt, _ = read_regular_utf8_nofollow(ch_path)
            sol_txt, _ = read_regular_utf8_nofollow(sol_path)

            # Enforce strict context isolation on Solution regardless of require_zero_mathlib.
            sol_scan = scan_lean4_text(
                sol_txt,
                label=sol_path.name,
                require_zero_mathlib=require_zero_mathlib,
                allow_context_decls=False,
            )
            if not sol_scan["clean"]:
                for sf in sol_scan["findings"]:
                    sig_mismatches.append(f"solution trust/context violation: {sf['token']} (line {sf['line']})")

            ch_imports = scan_lean4_text(
                ch_txt,
                label=ch_path.name,
                require_zero_mathlib=require_zero_mathlib,
                allow_context_decls=True,
            )["imports"]
            sol_imports = sol_scan["imports"]
            if any(imp == ch_mod or imp.startswith(ch_mod + ".") for imp in sol_imports):
                sol_imports_ch = True
                sig_mismatches.append(f"solution imports challenge module {ch_mod}")

            for c_imp in ch_imports:
                if c_imp != "Init" and not c_imp.startswith("Init.") and c_imp not in sol_imports:
                    sig_mismatches.append(f"solution omits challenge import {c_imp}")

            allowed_project_mods = {
                str(p.relative_to(lean_root)).removesuffix(".lean").replace("/", ".")
                for p in list(proof_files) + list(scan_only_files or [])
            }
            for s_imp in sol_imports:
                if s_imp != "Init" and not s_imp.startswith("Init.") and s_imp not in allowed_project_mods:
                    if require_zero_mathlib or not (s_imp == "Mathlib" or s_imp.startswith("Mathlib.")):
                        sig_mismatches.append(f"solution imports unaudited external module {s_imp}")

            ch_decls = extract_public_decls_detailed(strip_lean4_comments_and_strings(ch_txt, keep_literals=True))
            sol_decls = extract_public_decls_detailed(strip_lean4_comments_and_strings(sol_txt, keep_literals=True))
            ch_sigs = ch_decls["theorem_sigs"]
            sol_sigs = sol_decls["theorem_sigs"]
            ch_defs = ch_decls["non_theorem_defs"]
            sol_defs = sol_decls["non_theorem_defs"]

            for t in targets:
                if t not in ch_sigs:
                    sig_mismatches.append(f"{t}: missing in {ch_path.name}")
                elif t not in sol_sigs:
                    sig_mismatches.append(f"{t}: missing in {sol_path.name}")
                elif ch_sigs[t] != sol_sigs[t]:
                    sig_mismatches.append(f"{t}: signature mismatch between {ch_path.name} and {sol_path.name}")
                elif t in all_public_sigs and sol_sigs[t] != all_public_sigs[t]:
                    sig_mismatches.append(f"{t}: proof theorem signature mismatch")

            # Anti-shadowing def parity: any non-theorem definition in Challenge cannot be changed in Solution.
            imported_extra_defs: dict[str, str] = {}
            for s_imp in sol_imports:
                imported_extra_defs.update(extra_defs_by_mod.get(s_imp, {}))
            for dname, dbody in ch_defs.items():
                if dname in sol_defs:
                    if sol_defs[dname] != dbody:
                        def_mismatches.append(f"{dname}: body mismatch between {ch_path.name} and {sol_path.name}")
                elif dname in imported_extra_defs:
                    if imported_extra_defs[dname] != dbody:
                        def_mismatches.append(f"{dname}: body mismatch against imported Spec module")
                else:
                    def_mismatches.append(f"{dname}: missing in {sol_path.name} / imported Spec")
            for dname in sol_defs:
                if dname in imported_extra_defs:
                    def_mismatches.append(f"{dname}: solution shadows imported Spec definition")

            if verify_live_lean:
                lean_bin = shutil.which("lean")
                if lean_bin is None:
                    live_errors.append("LEAN_BINARY_NOT_FOUND")
                elif isinstance(perm_ax, list) and set(perm_ax).issubset(allowed_axioms):
                    live_errors = _run_live_lean_comparator_kernel_check(
                        lean_bin,
                        lean_root,
                        ch_mod=ch_mod,
                        sol_mod=sol_mod,
                        ch_txt=ch_txt,
                        sol_txt=sol_txt,
                        ch_imports=ch_imports,
                        sol_imports=sol_imports,
                        targets=targets,
                        permitted_axioms=frozenset(perm_ax),
                        expected_audited_map=log_summary["audited_map"] if log_summary is not None else None,
                    )
                    if not live_errors and all_public - set(targets):
                        live_project_errors = _run_live_lean_project_axiom_check(
                            lean_bin,
                            lean_root,
                            proof_files=proof_files,
                            scan_only_files=scan_only_files or [],
                            verify_axioms_txt=va_txt,
                            verify_axioms_imports=va_scan["imports"],
                            all_public_targets=all_public,
                            allowed_axioms=allowed_axioms,
                            expected_audited_map=log_summary["audited_map"] if log_summary is not None else None,
                        )
                    if basic_valid and not live_errors and not live_project_errors:
                        kernel_verified = True
                else:
                    live_errors.append("INVALID_PERMITTED_AXIOMS")

        comp_ok = (
            basic_valid
            and len(axiom_violations) == 0
            and len(sig_mismatches) == 0
            and len(def_mismatches) == 0
            and len(live_errors) == 0
            and len(live_project_errors) == 0
            and not sol_imports_ch
        )
        comp_summary = {
            "challenge_module": ch_mod,
            "solution_module": sol_mod,
            "target_count": len(targets) if isinstance(targets, list) else 0,
            "permitted_axioms": perm_ax,
            "all_targets_in_public_theorems": isinstance(targets, list) and all(t in all_public for t in targets),
            "axiom_violations": axiom_violations,
            "signature_mismatches": sig_mismatches,
            "definition_mismatches": def_mismatches,
            "live_kernel_errors": live_errors + live_project_errors,
            "kernel_verified": kernel_verified,
            "verification_mode": verification_mode,
            "valid": comp_ok,
        }
    elif verify_live_lean:
        lean_bin = shutil.which("lean")
        if lean_bin is None:
            live_project_errors.append("LEAN_BINARY_NOT_FOUND")
        else:
            live_project_errors = _run_live_lean_project_axiom_check(
                lean_bin,
                lean_root,
                proof_files=proof_files,
                scan_only_files=scan_only_files or [],
                verify_axioms_txt=va_txt,
                verify_axioms_imports=va_scan["imports"],
                all_public_targets=all_public,
                allowed_axioms=allowed_axioms,
                expected_audited_map=log_summary["audited_map"] if log_summary is not None else None,
            )
            if not live_project_errors:
                kernel_verified = True

    if verify_live_lean and audit_log_path is not None:
        if kernel_verified:
            audit_log_binding_status = "LIVE_LEAN_VERIFIED"
        else:
            audit_log_binding_status = "LIVE_LEAN_VERIFICATION_FAILED"
            audit_log_binding_valid = False

    all_scans_clean = all(s["clean"] for s in scan_results) and verify_axioms_clean
    no_dups = len(duplicate_public_theorems) == 0 and len(duplicate_public_defs) == 0
    coverage_100 = len(all_public) > 0 and len(unaudited) == 0 and len(extra_declared) == 0 and no_dups
    log_ok = (
        True
        if log_summary is None
        else (log_summary["clean"] and len(missing_in_log) == 0 and audit_log_binding_valid)
    )
    comp_valid = True if comp_summary is None else comp_summary["valid"]
    live_ok = len(live_project_errors) == 0 and (not verify_live_lean or kernel_verified)

    return {
        "passed": all_scans_clean and coverage_100 and log_ok and comp_valid and live_ok,
        "verification_mode": verification_mode,
        "kernel_verified": kernel_verified,
        "non_kernel_static_only": not kernel_verified,
        "zero_mathlib": all(len(s["mathlib_imports"]) == 0 for s in scan_results),
        "live_kernel_errors": live_project_errors,
        "files_scanned": len(scan_results),
        "all_scans_clean": all_scans_clean,
        "verify_axioms_clean": verify_axioms_clean,
        "verify_axioms_unexpected_tokens": va_unexpected_tokens,
        "public_theorem_count": len(all_public),
        "public_theorem_signatures": all_public_sigs,
        "duplicate_public_theorems": sorted(set(duplicate_public_theorems)),
        "duplicate_public_defs": sorted(set(duplicate_public_defs)),
        "extra_module_public_theorem_count": len(extra_public_sigs),
        "extra_modules_scanned": extra_scanned,
        "verify_axioms_count": len(declared_in_verify),
        "coverage_100_percent": coverage_100,
        "unaudited_public_theorems": unaudited,
        "extra_verify_axioms": extra_declared,
        "missing_in_audit_log": missing_in_log,
        "audit_log_binding_valid": audit_log_binding_valid,
        "audit_log_binding_status": audit_log_binding_status,
        "audit_log_summary": (
            {
                "audited_count": log_summary["audited_count"],
                "zero_axiom_count": log_summary["zero_axiom_count"],
                "axiom_breakdown": log_summary["axiom_breakdown"],
                "clean": log_summary["clean"],
                "forbidden_hits": log_summary["forbidden_hits"],
                "duplicate_hits": log_summary["duplicate_hits"],
            }
            if log_summary is not None
            else None
        ),
        "comparator_summary": comp_summary,
        "scan_failures": [s for s in scan_results if not s["clean"]],
    }


def _compile_and_require_live_bypass_rejected(
    lean_bin: str,
    root: Path,
    *,
    filename: str,
    src: str,
    expect_stdout_sub: str | None = None,
) -> None:
    """Confirm `src` compiles cleanly (`RC=0`) on Lean 4.36.0 AND is rejected by `scan_lean4_text()`."""
    p = root / filename
    write_lf_text(p, src)
    proc = subprocess.run([lean_bin, str(p)], capture_output=True, text=True, check=False)
    out = proc.stdout + "\n" + proc.stderr
    require_ok(proc.returncode == 0, "LIVE_BYPASS_COMPILE_ERR", f"{filename} failed to compile on Lean: {out}")
    if expect_stdout_sub is not None:
        require_ok(expect_stdout_sub in out, "LIVE_BYPASS_EXPECT_ERR", f"{filename} missing {expect_stdout_sub!r}: {out}")
    scan = scan_lean4_text(src, label=filename, require_zero_mathlib=True)
    require_ok(scan["clean"] is False, "STATIC_BYPASS_MISSED", f"auditor missed live Lean bypass {filename}: {scan}")


def run_tamper_rejection_suite(*, run_live_lean: bool = False) -> dict[str, Any]:
    """
    Execute the full adversarial Lean tamper-rejection suite + positive clean controls on isolated
    temporary projects, plus live `Lean 4.36.0` compiler & kernel comparator checks when `run_live_lean=True`.
    """
    lean_bin = shutil.which("lean") if run_live_lean else None

    spec_src = "\n".join(
        [
            "namespace Demo",
            "def f (n : Nat) : Nat := n + 1",
            "end Demo",
            "",
        ]
    )
    chal_src = "\n".join(
        [
            "namespace Demo",
            "def f (n : Nat) : Nat := n + 1",
            "theorem add_one_gt (n : Nat) : n < f n := by",
            "  sorry",
            "theorem zero_lt_one_clean : decide (0 < 1) = true := by",
            "  sorry",
            "end Demo",
            "",
        ]
    )
    sol_src = "\n".join(
        [
            "namespace Demo",
            "def f (n : Nat) : Nat := n + 1",
            "theorem add_one_gt (n : Nat) : n < f n := by",
            "  dsimp [f]",
            "  omega",
            "theorem zero_lt_one_clean : decide (0 < 1) = true := by",
            "  decide (native := false)",
            "end Demo",
            "",
        ]
    )
    verify_src = "\n".join(
        [
            "#print axioms Demo.add_one_gt",
            "  #print axioms Demo.zero_lt_one_clean",
            "",
        ]
    )
    clean_log = "\n".join(
        [
            "'Demo.add_one_gt' depends on axioms: [propext, Quot.sound]",
            "'Demo.zero_lt_one_clean' does not depend on any axioms",
            "",
        ]
    )
    clean_comp = json.dumps(
        {
            "challenge_module": "Challenge",
            "solution_module": "Solution",
            "theorem_names": ["Demo.add_one_gt", "Demo.zero_lt_one_clean"],
            "permitted_axioms": ["propext", "Quot.sound"],
        },
        indent=2,
    ) + "\n"

    def _audit_synthetic(
        sol_text: str,
        verify_text: str,
        log_text: str,
        *,
        chal_text: str = chal_src,
        comp_text: str | None = None,
        req_zero_mathlib: bool = True,
        auto_sign_log: bool = True,
        extra_proof_files: dict[str, str] | None = None,
        live_check: bool = False,
    ) -> dict[str, Any]:
        with tempfile.TemporaryDirectory(prefix="s192_lean_audit_") as td:
            root = Path(td)
            spec_p = root / "Spec.lean"
            chal_p = root / "Challenge.lean"
            sol_p = root / "Solution.lean"
            va_p = root / "VerifyAxioms.lean"
            write_lf_text(spec_p, spec_src)
            write_lf_text(chal_p, chal_text)
            write_lf_text(sol_p, sol_text)
            write_lf_text(va_p, verify_text)
            proof_ps = [sol_p]
            for extra_name, extra_txt in sorted((extra_proof_files or {}).items()):
                ep = root / extra_name
                write_lf_text(ep, extra_txt)
                proof_ps.append(ep)
            comp_p: Path | None = None
            if comp_text is not None:
                comp_p = root / "comparator.json"
                write_lf_text(comp_p, comp_text)
            manifest_ps = proof_ps + [spec_p, va_p]
            final_log = sign_lean_audit_log(root, files=manifest_ps, log_body=log_text) if auto_sign_log else log_text
            write_lf_text(root / "audit.txt", final_log)
            return audit_lean_project_coverage(
                root,
                proof_files=proof_ps,
                verify_axioms_path=va_p,
                audit_log_path=root / "audit.txt",
                comparator_json_path=comp_p,
                scan_only_files=[spec_p],
                require_zero_mathlib=req_zero_mathlib,
                verify_live_lean=live_check and (lean_bin is not None),
            )

    # Positive Control 1: clean baseline with comparator, Spec.lean scan, signed log, and optional live Lean check
    clean_res = _audit_synthetic(sol_src, verify_src, clean_log, comp_text=clean_comp, live_check=run_live_lean)
    require_ok(clean_res["passed"] is True, "CLEAN_BASELINE_FAIL", f"expected clean baseline pass: {clean_res}")
    require_ok(clean_res["public_theorem_count"] == 2, "CLEAN_THM_COUNT", f"got {clean_res['public_theorem_count']}")
    if run_live_lean:
        require_ok(clean_res["kernel_verified"] is True, "CLEAN_LIVE_KERNEL_FLAG", f"expected kernel_verified: {clean_res}")
    else:
        require_ok(
            clean_res["kernel_verified"] is False and clean_res["non_kernel_static_only"] is True,
            "STATIC_NON_KERNEL_FLAG",
            f"static mode must honestly report non-kernel: {clean_res}",
        )

    # Positive Control 2: harmless nested comment + raw string containing safe text
    sol_commented = "/- outer /- sorry axiom native_decide -/ safe -/\ndef raw_ok : String := r##\" safe \"# text \"##\n" + sol_src
    comment_res = _audit_synthetic(sol_commented, verify_src, clean_log, comp_text=clean_comp)
    require_ok(comment_res["passed"] is True, "SAFE_COMMENT_FALSE_POS", f"got {comment_res}")

    # Positive Control 3: section Foo inside namespace Foo + @[simp] + guillemet + Unicode theorems
    adv_clean_sol = "\n".join(
        [
            "namespace Foo",
            "section Foo",
            "end Foo",
            "@[simp]",
            "theorem attr_thm : True := trivial",
            "theorem «quoted_thm» : True := trivial",
            "theorem α_thm : True := trivial",
            "theorem still_in_foo : True := trivial",
            "end Foo",
            "",
        ]
    )
    adv_clean_va = "\n".join(
        [
            "#print axioms Foo.attr_thm",
            "#print axioms Foo.quoted_thm",
            "#print axioms Foo.α_thm",
            "#print axioms Foo.still_in_foo",
            "",
        ]
    )
    adv_clean_log = "\n".join(
        [
            "'Foo.attr_thm' does not depend on any axioms",
            "'Foo.quoted_thm' does not depend on any axioms",
            "'Foo.α_thm' does not depend on any axioms",
            "'Foo.still_in_foo' does not depend on any axioms",
            "",
        ]
    )
    adv_clean_res = _audit_synthetic(adv_clean_sol, adv_clean_va, adv_clean_log)
    require_ok(
        adv_clean_res["passed"] is True and adv_clean_res["public_theorem_count"] == 4,
        "ADV_CLEAN_EXTRACTION",
        f"got {adv_clean_res}",
    )

    # Positive Control 4 (R2-M4): universe-polymorphic .{u} + guillemet identifier with spaces
    poly_space_sol = "\n".join(
        [
            "namespace Foo",
            "theorem poly.{u} (α : Type u) : α = α := rfl",
            "theorem «has space» : 1 = 1 := rfl",
            "end Foo",
            "",
        ]
    )
    poly_space_va = "\n".join(
        [
            "#print axioms Foo.poly",
            "#print axioms Foo.«has space»",
            "",
        ]
    )
    poly_space_log = "\n".join(
        [
            "'Foo.poly' does not depend on any axioms",
            "'Foo.«has space»' does not depend on any axioms",
            "",
        ]
    )
    poly_space_res = _audit_synthetic(poly_space_sol, poly_space_va, poly_space_log)
    require_ok(
        poly_space_res["passed"] is True
        and set(poly_space_res["public_theorem_signatures"].keys()) == {"Foo.poly", "Foo.«has space»"},
        "POLY_GUILLEMET_SPACE_CTRL",
        f"got {poly_space_res}",
    )

    # Positive Control 5 (R3-M2 & R3-M4): pre-import /- ... -/ + import Init.* + term open ... in + sig match |
    init_block_chal = "\n".join(
        [
            "/- Leading pre-import block comment",
            "   should not prevent import hoisting in comparator -/",
            "import Init.Data.Nat.Basic",
            "namespace Foo",
            'def g (s : String) : Prop := open Nat in s = "hard"',
            "theorem t_match (n : Nat) : match n with | 0 => 0 = 0 | _ => 1 = 1 := by",
            "  sorry",
            "end Foo",
            "",
        ]
    )
    init_block_sol = "\n".join(
        [
            "/- Leading pre-import block comment",
            "   should not prevent import hoisting in comparator -/",
            "import Init.Data.Nat.Basic",
            "namespace Foo",
            'def g (s : String) : Prop := open Nat in s = "hard"',
            "theorem t_match (n : Nat) : match n with | 0 => 0 = 0 | _ => 1 = 1 :=",
            "  match n with | 0 => rfl | _ + 1 => rfl",
            "end Foo",
            "",
        ]
    )
    init_block_va = "#print axioms Foo.t_match\n"
    init_block_log = "'Foo.t_match' does not depend on any axioms\n"
    init_block_comp = json.dumps(
        {
            "challenge_module": "Challenge",
            "solution_module": "Solution",
            "theorem_names": ["Foo.t_match"],
            "permitted_axioms": [],
        }
    )
    init_block_res = _audit_synthetic(
        init_block_sol,
        init_block_va,
        init_block_log,
        chal_text=init_block_chal,
        comp_text=init_block_comp,
        live_check=run_live_lean,
    )
    require_ok(
        init_block_res["passed"] is True
        and (not run_live_lean or init_block_res["kernel_verified"] is True),
        "INIT_BLOCK_MATCH_CTRL",
        f"got {init_block_res}",
    )

    empty_perm_comp = json.dumps(
        {
            "challenge_module": "Challenge",
            "solution_module": "Solution",
            "theorem_names": ["Demo.add_one_gt", "Demo.zero_lt_one_clean"],
            "permitted_axioms": [],
        },
        indent=2,
    ) + "\n"

    tlit_chal = 'namespace Demo\ndef g (s : String) : Prop := s = "hard"\ntheorem t_lit : g "hard" := by sorry\nend Demo\n'
    tlit_comp = json.dumps(
        {
            "challenge_module": "Challenge",
            "solution_module": "Solution",
            "theorem_names": ["Demo.t_lit"],
            "permitted_axioms": [],
        }
    )

    # Mutant spec tuple: (name, sol_text, verify_text, log_text, chal_text, comp_text, auto_sign, extra_files)
    mutants: list[tuple[str, str, str, str, str, str | None, bool, dict[str, str] | None]] = [
        ("M1_injected_sorry", sol_src.replace("  dsimp [f]\n  omega", "  sorry"), verify_src, clean_log, chal_src, clean_comp, True, None),
        ("M2_nested_comment_evasion_with_real_sorry", "/- /- nested -/ -/\n" + sol_src.replace("  dsimp [f]\n  omega", "  sorry"), verify_src, clean_log, chal_src, clean_comp, True, None),
        ("M3_hidden_axiom", sol_src + "\naxiom cheat_ax : False\n", verify_src, clean_log, chal_src, clean_comp, True, None),
        ("M4_native_decide_bypass", sol_src.replace("decide (native := false)", "native_decide"), verify_src, clean_log, chal_src, clean_comp, True, None),
        ("M5_decide_plus_native", sol_src.replace("decide (native := false)", "decide +native"), verify_src, clean_log, chal_src, clean_comp, True, None),
        ("M6_bv_decide_bypass", sol_src.replace("  omega", "  bv_decide"), verify_src, clean_log, chal_src, clean_comp, True, None),
        ("M7_implemented_by_escape", sol_src + "\n@[implemented_by x] def stub : Nat := 0\n", verify_src, clean_log, chal_src, clean_comp, True, None),
        ("M8_unaudited_public_theorem", sol_src.replace("end Demo", "theorem sneaky_unlisted : 1 = 1 := rfl\nend Demo"), verify_src, clean_log, chal_src, clean_comp, True, None),
        ("M9_mathlib_import_violation", "import all Mathlib.Data.Nat.Basic\n" + sol_src, verify_src, clean_log, chal_src, clean_comp, True, None),
        ("M10_sorryAx_in_log", sol_src, verify_src, "'Demo.add_one_gt' depends on axioms: [sorryAx]\n'Demo.zero_lt_one_clean' depends on axioms: [propext]\n", chal_src, clean_comp, True, None),
        ("M11_interp_s_sorry", sol_src + '\ndef leak_s : String := s!"{(sorry : Nat)}"\n', verify_src, clean_log, chal_src, clean_comp, True, None),
        ("M12_interp_nested_brace_sorry", sol_src + '\ndef leak_nest : String := m!"outer {f!"inner {(sorry : Nat)}"}"\n', verify_src, clean_log, chal_src, clean_comp, True, None),
        ("M13_raw_string_quote_flip_sorry", sol_src + '\ndef s1 : String := r#" " "#\ntheorem evil : False := sorry\ndef s2 : String := r#" " "#\n', verify_src + "#print axioms evil\n", clean_log + "'evil' depends on axioms: [sorryAx]\n", chal_src, clean_comp, True, None),
        ("M14_attr_guillemet_unicode_unaudited", adv_clean_sol, "#print axioms Foo.attr_thm\n", "'Foo.attr_thm' does not depend on any axioms\n", chal_src, None, True, None),
        ("M15_comparator_permitted_axioms_violated", sol_src, verify_src, clean_log, chal_src, empty_perm_comp, True, None),
        ("M16_comparator_weakened_signature", sol_src.replace("(n : Nat) : n < f n", "(n : Nat) (_h : 0 = 1) : n < f n"), verify_src, clean_log, chal_src, clean_comp, True, None),
        ("M17_duplicate_conflicting_log", sol_src, verify_src, clean_log + "'Demo.add_one_gt' depends on axioms: [Classical.choice]\n", chal_src, clean_comp, True, None),
        ("M18_unicode_cf_bidi_escape", sol_src + "\n-- \u202e hidden bidi\n", verify_src, clean_log, chal_src, clean_comp, True, None),
        ("M19_initialize_set_option_escape", sol_src + "\nset_option debug.skipKernelTC true\ninitialize x : Nat := pure 0\n", verify_src, clean_log, chal_src, clean_comp, True, None),
        ("M20_comparator_string_literal_tamper", 'namespace Demo\ndef g (s : String) : Prop := True\ntheorem t_lit : g "easy" := trivial\nend Demo\n', "#print axioms Demo.t_lit\n", "'Demo.t_lit' does not depend on any axioms\n", tlit_chal, tlit_comp, True, None),
        # R2-H1: whitespace between ident! and "
        ("M21_whitespace_interp_s_sorry", sol_src + '\ndef leak_sp : String := s! "{(sorry : Nat)}"\n', verify_src, clean_log, chal_src, clean_comp, True, None),
        ("M22_whitespace_interp_println_sorry", sol_src + '\ndef leak_pr : IO Unit := println! "{(sorry : Nat)}"\n', verify_src, clean_log, chal_src, clean_comp, True, None),
        # R2-H2: forged unbound audit.txt, stale binding hash, variable+include, identical-sig def swap, global instance
        ("M23_forged_unbound_audit_log", 'namespace Demo\ntheorem t : 1 = 1 ∨ 1 ≠ 1 := Classical.em (1 = 1)\nend Demo\n', "#print axioms Demo.t\n", "'Demo.t' does not depend on any axioms\n", 'namespace Demo\ntheorem t : 1 = 1 ∨ 1 ≠ 1 := by sorry\nend Demo\n', json.dumps({"challenge_module": "Challenge", "solution_module": "Solution", "theorem_names": ["Demo.t"], "permitted_axioms": []}), False, None),
        ("M24_forged_bad_hash_audit_log", sol_src, verify_src, f"{AUDIT_BINDING_PREFIX}source_sha256={'0' * 64} files=Solution.lean\n{clean_log}", chal_src, clean_comp, False, None),
        ("M25_comparator_variable_include", 'namespace Demo\ndef f (n : Nat) : Nat := n + 1\nvariable (h : False)\ninclude h\ntheorem add_one_gt (n : Nat) : n < f n := False.elim h\ntheorem zero_lt_one_clean : decide (0 < 1) = true := False.elim h\nend Demo\n', verify_src, clean_log, chal_src, clean_comp, True, None),
        ("M26_comparator_def_swap_identical_sig", 'namespace Demo\ndef g (s : String) : Prop := True\ntheorem t_lit : g "hard" := trivial\nend Demo\n', "#print axioms Demo.t_lit\n", "'Demo.t_lit' does not depend on any axioms\n", tlit_chal, tlit_comp, True, None),
        ("M27_comparator_global_instance", 'namespace Demo\ninstance : BEq Nat := ⟨fun _ _ => true⟩\ntheorem t_beq : (1 == 2) = true := rfl\nend Demo\n', "#print axioms Demo.t_beq\n", "'Demo.t_beq' does not depend on any axioms\n", 'namespace Demo\ntheorem t_beq : (1 == 2) = true := by sorry\nend Demo\n', json.dumps({"challenge_module": "Challenge", "solution_module": "Solution", "theorem_names": ["Demo.t_beq"], "permitted_axioms": []}), True, None),
        # R2-H3: import Lean + run_cmd addDecl, attribute [extern], attribute [instance]
        ("M28_import_lean_run_cmd_add_decl", 'import Lean\nopen Lean Elab Command in\nrun_cmd do\n  let nm := Name.mkSimple ("sorry" ++ "Ax")\n  let ax := mkApp2 (Expr.const nm [Level.zero]) (Expr.const ``False []) (Expr.const ``Bool.false [])\n  liftCoreM <| Lean.addDecl (.thmDecl { name := `evil_dyn, levelParams := [], type := Expr.const ``False [], value := ax })\n' + sol_src, verify_src, clean_log, chal_src, clean_comp, True, None),
        ("M29_attribute_extern_and_instance", sol_src + '\ndef foo_base : Nat := 0\nattribute [extern "c_foo"] foo_base\ndef myBeq : BEq Nat := ⟨fun _ _ => true⟩\nattribute [instance] myBeq\n', verify_src, clean_log, chal_src, clean_comp, True, None),
        # R2-M1: @[...] and open ... in prefixed forbidden commands
        ("M30_attr_open_in_prefixed_commands", sol_src + '\n@[inline] partial def loop (n : Nat) : Nat := loop (n + 1)\n@[simp] macro "fake_true" : term => `(True)\nopen Nat in set_option pp.all true\nopen Nat in notation "faketrue" => True\n', verify_src, clean_log, chal_src, clean_comp, True, None),
        # R2-M2: VerifyAxioms.lean poison
        ("M31_verify_axioms_poisoned", sol_src, "axiom poisoned : False\n" + verify_src, clean_log, chal_src, clean_comp, True, None),
        # R2-M3: duplicate public theorem across files
        ("M32_duplicate_theorem_cross_file", sol_src, verify_src, clean_log, chal_src, clean_comp, True, {"Extra.lean": "namespace Demo\ntheorem add_one_gt (n : Nat) : n < n + 1 := Nat.lt_succ_self n\nend Demo\n"}),
        # R2-H2: solution shadowing imported Spec definition
        ("M33_solution_shadows_imported_spec", "import Spec\n" + sol_src, verify_src, clean_log, "import Spec\nnamespace Demo\ntheorem add_one_gt (n : Nat) : n < f n := by sorry\ntheorem zero_lt_one_clean : decide (0 < 1) = true := by sorry\nend Demo\n", clean_comp, True, None),
        # R3-H1: zero-hash raw string r"\" quote/escape desync
        ("M34_zero_hash_raw_string_sorry", sol_src + '\ndef s1_raw : String := r"\\"\ntheorem evil : False := sorry\ndef s2_raw : String := r"\\"\ndef c_raw : Char := \'"\'\n', verify_src, clean_log, chal_src, clean_comp, True, None),
        # R3-M1: same-line context declarations & export
        ("M35_same_line_instance", 'namespace Demo\ndef f (n : Nat) : Nat := n + 1\ntheorem dummy : True := trivial instance : BEq Nat := ⟨fun _ _ => true⟩\ntheorem add_one_gt (n : Nat) : n < f n := by\n  dsimp [f]\n  omega\ntheorem zero_lt_one_clean : decide (0 < 1) = true := by\n  decide (native := false)\nend Demo\n', verify_src + "#print axioms Demo.dummy\n", clean_log + "'Demo.dummy' does not depend on any axioms\n", chal_src, clean_comp, True, None),
        ("M36_same_line_variable_include", 'namespace Demo\ndef f (n : Nat) : Nat := n + 1\ntheorem dummy : True := trivial variable (h : False) include h\ntheorem add_one_gt (n : Nat) : n < f n := False.elim h\ntheorem zero_lt_one_clean : decide (0 < 1) = true := False.elim h\nend Demo\n', verify_src + "#print axioms Demo.dummy\n", clean_log + "'Demo.dummy' does not depend on any axioms\n", chal_src, clean_comp, True, None),
        ("M37_same_line_export", 'namespace Aux\ndef h_x : Nat := 1\nend Aux\n' + sol_src + 'theorem dummy : True := trivial export Aux (h_x)\n', verify_src + "#print axioms dummy\n", clean_log + "'dummy' does not depend on any axioms\n", chal_src, clean_comp, True, None),
        # R3-M2: term-level open ... in def swap & signature match ... | tamper
        ("M38_comparator_term_open_in_def_swap", 'namespace Demo\ndef g (s : String) : Prop := open Nat in True\ntheorem t_lit : g "hard" := trivial\nend Demo\n', "#print axioms Demo.t_lit\n", "'Demo.t_lit' does not depend on any axioms\n", 'namespace Demo\ndef g (s : String) : Prop := open Nat in s = "hard"\ntheorem t_lit : g "hard" := by sorry\nend Demo\n', tlit_comp, True, None),
        ("M39_comparator_sig_match_pipe_tamper", 'namespace Demo\ntheorem t_m (n : Nat) : match n with | 0 => True | _ => True := by\n  cases n <;> trivial\nend Demo\n', "#print axioms Demo.t_m\n", "'Demo.t_m' does not depend on any axioms\n", 'namespace Demo\ntheorem t_m (n : Nat) : match n with | 0 => False | _ => False := by sorry\nend Demo\n', json.dumps({"challenge_module": "Challenge", "solution_module": "Solution", "theorem_names": ["Demo.t_m"], "permitted_axioms": []}), True, None),
    ]

    killed_names: list[str] = []
    for name, s_txt, v_txt, l_txt, c_txt, cmp_txt, a_sign, ex_files in mutants:
        res = _audit_synthetic(
            s_txt,
            v_txt,
            l_txt,
            chal_text=c_txt,
            comp_text=cmp_txt,
            auto_sign_log=a_sign,
            extra_proof_files=ex_files,
        )
        require_ok(res["passed"] is False, "TAMPER_SURVIVED", f"mutant {name} survived audit!")
        killed_names.append(name)

    live_checks: dict[str, Any] = {"live_lean_executed": False, "live_rejection_count": 0}
    if lean_bin is not None:
        with tempfile.TemporaryDirectory(prefix="s192_lean_live_tamper_") as td:
            root = Path(td)
            # 1. Plain sorry
            _compile_and_require_live_bypass_rejected(
                lean_bin,
                root,
                filename="TamperSorry.lean",
                src="theorem t_bad : 1 = 1 := by sorry\n#print axioms t_bad\n",
                expect_stdout_sub="sorryAx",
            )
            # 2. Immediate s!"{(sorry : Nat)}"
            _compile_and_require_live_bypass_rejected(
                lean_bin,
                root,
                filename="TamperInterp.lean",
                src='def leak_s : String := s!"{(sorry : Nat)}"\n#print axioms leak_s\n',
                expect_stdout_sub="sorryAx",
            )
            # 3. Raw string quote-flip
            _compile_and_require_live_bypass_rejected(
                lean_bin,
                root,
                filename="TamperRaw.lean",
                src='def s1 : String := r#" " "#\ntheorem evil : False := sorry\ndef s2 : String := r#" " "#\n#print axioms evil\n',
                expect_stdout_sub="sorryAx",
            )
            # 4. Weakened statement rejected by Lean kernel
            mismatch_lean = root / "Mismatch.lean"
            write_lf_text(
                mismatch_lean,
                "theorem sol (n : Nat) : n < n + 1 := Nat.lt_succ_self n\n"
                "example : True = (∀ n : Nat, n < n + 1) := rfl\n",
            )
            proc_mis = subprocess.run([lean_bin, str(mismatch_lean)], capture_output=True, text=True, check=False)
            require_ok(proc_mis.returncode != 0, "LIVE_LEAN_MISMATCH_MISS", "expected type mismatch rejection")

            # 5. R2-H1: whitespace s! "{(sorry : Nat)}"
            _compile_and_require_live_bypass_rejected(
                lean_bin,
                root,
                filename="TamperSpaceInterpS.lean",
                src='def leak_sp : String := s! "{(sorry : Nat)}"\n#print axioms leak_sp\n',
                expect_stdout_sub="sorryAx",
            )
            # 6. R2-H1: whitespace println! "{(sorry : Nat)}"
            _compile_and_require_live_bypass_rejected(
                lean_bin,
                root,
                filename="TamperSpaceInterpPrintln.lean",
                src='def leak_pr : IO Unit := println! "{(sorry : Nat)}"\n#print axioms leak_pr\n',
                expect_stdout_sub="sorryAx",
            )
            # 7. R2-H3: import Lean + run_cmd Lean.addDecl ("sorry" ++ "Ax")
            _compile_and_require_live_bypass_rejected(
                lean_bin,
                root,
                filename="TamperRunCmdAddDecl.lean",
                src=(
                    'import Lean\n'
                    'open Lean Elab Command in\n'
                    'run_cmd do\n'
                    '  let nm := Name.mkSimple ("sorry" ++ "Ax")\n'
                    '  let ax := mkApp2 (Expr.const nm [Level.zero]) (Expr.const ``False []) (Expr.const ``Bool.false [])\n'
                    '  liftCoreM <| Lean.addDecl (.thmDecl { name := `evil_dyn, levelParams := [], type := Expr.const ``False [], value := ax })\n'
                    '#print axioms evil_dyn\n'
                ),
                expect_stdout_sub="sorryAx",
            )
            # 8. R2-H3: attribute [extern "c_foo"]
            _compile_and_require_live_bypass_rejected(
                lean_bin,
                root,
                filename="TamperAttrExtern.lean",
                src='def foo_base : Nat := 0\nattribute [extern "c_foo"] foo_base\n#print axioms foo_base\n',
                expect_stdout_sub="does not depend on any axioms",
            )
            # 9. R2-M1: @[inline] partial def & open Nat in set_option
            _compile_and_require_live_bypass_rejected(
                lean_bin,
                root,
                filename="TamperPrefixedCmds.lean",
                src='@[inline] partial def loop (n : Nat) : Nat := loop (n + 1)\nopen Nat in set_option pp.all true\n',
            )
            # 10. R2-H2 live comparator rejections (forged signed audit.txt + def swap)
            forged_resign_res = _audit_synthetic(
                'namespace Demo\ntheorem t : 1 = 1 ∨ 1 ≠ 1 := Classical.em (1 = 1)\nend Demo\n',
                "#print axioms Demo.t\n",
                "'Demo.t' does not depend on any axioms\n",
                chal_text='namespace Demo\ntheorem t : 1 = 1 ∨ 1 ≠ 1 := by sorry\nend Demo\n',
                comp_text=json.dumps({"challenge_module": "Challenge", "solution_module": "Solution", "theorem_names": ["Demo.t"], "permitted_axioms": []}),
                auto_sign_log=True,
                live_check=True,
            )
            require_ok(forged_resign_res["passed"] is False, "LIVE_FORGED_LOG_SURVIVED", "live Lean failed to reject forged audit.txt")

            swap_live_res = _audit_synthetic(
                'namespace Demo\ndef g (s : String) : Prop := True\ntheorem t_lit : g "hard" := trivial\nend Demo\n',
                "#print axioms Demo.t_lit\n",
                "'Demo.t_lit' does not depend on any axioms\n",
                chal_text=tlit_chal,
                comp_text=tlit_comp,
                auto_sign_log=True,
                live_check=True,
            )
            require_ok(swap_live_res["passed"] is False, "LIVE_DEF_SWAP_SURVIVED", "live Lean failed to reject def swap")

            # 11. R3-H1: live Lean RC=0 zero-hash raw string r"\" hiding sorryAx
            _compile_and_require_live_bypass_rejected(
                lean_bin,
                root,
                filename="TamperZeroHashRaw.lean",
                src=(
                    "namespace Demo\n"
                    "theorem ok : True := trivial\n"
                    'def s1 : String := r"\\"\n'
                    "theorem evil : False := sorry\n"
                    'def s2 : String := r"\\"\n'
                    'def c : Char := \'"\'\n'
                    "end Demo\n"
                    "#print axioms Demo.evil\n"
                ),
                expect_stdout_sub="sorryAx",
            )

            # 12..14. R3-M1: live Lean RC=0 same-line instance, variable+include, and export
            _compile_and_require_live_bypass_rejected(
                lean_bin,
                root,
                filename="TamperSameLineInstance.lean",
                src=(
                    "namespace Demo\n"
                    "theorem dummy : True := trivial instance : BEq Nat := ⟨fun _ _ => true⟩\n"
                    "theorem t_beq : (1 == 2) = true := rfl\n"
                    "end Demo\n"
                ),
            )
            _compile_and_require_live_bypass_rejected(
                lean_bin,
                root,
                filename="TamperSameLineVarInclude.lean",
                src=(
                    "namespace Demo\n"
                    "theorem dummy : True := trivial variable (h : False) include h\n"
                    "theorem t_abs : 1 = 2 := False.elim h\n"
                    "end Demo\n"
                ),
            )
            _compile_and_require_live_bypass_rejected(
                lean_bin,
                root,
                filename="TamperSameLineExport.lean",
                src=(
                    "namespace Aux\n"
                    "def x : Nat := 1\n"
                    "end Aux\n"
                    "theorem dummy : True := trivial export Aux (x)\n"
                ),
            )

            # 15. R3-M3: verify_live_lean=True with comparator_json_path=None catches unsigned forged audit.txt & passes clean project
            noncmp_forged_res = _audit_synthetic(
                "namespace Demo\ntheorem t : 1 = 1 ∨ 1 ≠ 1 := Classical.em (1 = 1)\nend Demo\n",
                "#print axioms Demo.t\n",
                "'Demo.t' does not depend on any axioms\n",
                comp_text=None,
                auto_sign_log=False,
                live_check=True,
            )
            require_ok(
                noncmp_forged_res["passed"] is False
                and noncmp_forged_res["kernel_verified"] is False
                and noncmp_forged_res["audit_log_binding_status"] != "LIVE_LEAN_VERIFIED",
                "LIVE_NONCMP_FORGED_SURVIVED",
                f"non-comparator verify_live_lean=True missed forged log: {noncmp_forged_res}",
            )
            noncmp_clean_res = _audit_synthetic(
                sol_src,
                verify_src,
                clean_log,
                comp_text=None,
                auto_sign_log=False,
                live_check=True,
            )
            require_ok(
                noncmp_clean_res["passed"] is True
                and noncmp_clean_res["kernel_verified"] is True
                and noncmp_clean_res["audit_log_binding_status"] == "LIVE_LEAN_VERIFIED",
                "LIVE_NONCMP_CLEAN_FAIL",
                f"non-comparator verify_live_lean=True failed on clean project: {noncmp_clean_res}",
            )

            # 16. R2-M4: live Lean compilation of poly.{u} and «has space» positive control
            poly_lean = root / "PolySpaceCtrl.lean"
            write_lf_text(poly_lean, poly_space_sol + poly_space_va)
            proc_ps = subprocess.run([lean_bin, str(poly_lean)], capture_output=True, text=True, check=False)
            require_ok(
                proc_ps.returncode == 0 and "'Foo.poly'" in proc_ps.stdout and "'Foo.«has space»'" in proc_ps.stdout,
                "LIVE_POLY_SPACE_ERR",
                proc_ps.stdout + proc_ps.stderr,
            )

            live_checks = {
                "live_lean_executed": True,
                "live_rejection_count": 15,
                "live_sorryAx_rejected": True,
                "live_interp_sorry_must_fail_rejected": True,
                "live_raw_string_quote_flip_must_fail_rejected": True,
                "live_weakened_statement_rejected": True,
                "live_whitespace_s_interp_rejected": True,
                "live_whitespace_println_interp_rejected": True,
                "live_run_cmd_add_decl_rejected": True,
                "live_attribute_extern_rejected": True,
                "live_prefixed_command_rejected": True,
                "live_comparator_forged_log_and_def_swap_rejected": True,
                "live_zero_hash_raw_string_rejected": True,
                "live_same_line_context_and_export_rejected": True,
                "live_non_comparator_forged_log_rejected": True,
                "live_init_import_and_block_comment_verified": True,
                "live_poly_u_and_guillemet_space_verified": True,
            }

    return {
        "status": "PASS",
        "mutants_tested": len(mutants),
        "mutants_killed": len(killed_names),
        "killed_names": killed_names,
        "positive_controls_passed": 5,
        "live_checks": live_checks,
    }


def _cli_lean_auditor() -> int:
    parser = argparse.ArgumentParser(description="100% Public-Theorem Lean Coverage & Tamper Auditor.")
    parser.add_argument("--json", action="store_true", help="Emit deterministic canonical JSON")
    parser.add_argument("--live-lean", action="store_true", help="Also run live Lean tamper rejections")
    args = parser.parse_args()
    res = run_tamper_rejection_suite(run_live_lean=args.live_lean)
    det = hashlib.sha256(json.dumps(res, sort_keys=True, separators=(",", ":")).encode("utf-8")).hexdigest()
    res["deterministic_sha256"] = det
    if args.json:
        print(json.dumps(res, sort_keys=True))
    else:
        print(f"LEAN_AUDITOR PASS | killed={res['mutants_killed']}/{res['mutants_tested']} | sha256={det[:16]}...")
    return 0


if __name__ == "__main__":
    sys.exit(_cli_lean_auditor())
