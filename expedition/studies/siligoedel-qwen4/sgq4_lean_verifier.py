#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""EXP-SGQ4-V1 Hardened Anti-RCE & Anti-Reward-Hack Lean 4.36.0 Verifier & GRPO Reward Server.

Used identically for:
  - Stage-0 / Stage-1 / Stage-2 / Stage-3 benchmark evaluation
  - TRL `AsyncGRPOTrainer` closed-loop RL reward scoring

Defense-in-depth layers (all fail-closed, 0 bare `assert`s, P0-2 / P1-4 / P2-3 / P2-4 / P2-9 / P3-4):
  1. Strict input hygiene (LF-only UTF-8, zero hidden Unicode `Cf`/`Zl`/`Zp`/`Mn`/`Mc`/`Me`/bidi,
     balanced comments/strings/raw-strings/interpolated-strings).
  2. Statement-immutability lock: parses submitted theorem declarations with top-level
     `let ... :=`-aware balanced delimiter tracking and enforces exact SHA-256 equality against
     the locked `expected_statement_signature`; compiles EXCLUSIVELY against `locked_sig`.
  3. Unanchored static anti-RCE & anti-reward-hack pre-filter (co-designed with `qwen4-max` peer)
     applied to BOTH `context_prefix` AND `proof_body` across 4 variants (`cleaned`, guillemet-
     unwrapped, `NFKC(cleaned)`, `NFKC(unwrapped)`) BEFORE invoking `lean`:
       - Kills `open System in #eval ...` and ANY `#<cmd>` (`#eval`, `#reduce`, `#check`,
         `#print`, `#exit`, `#guard*`, `#synth`, `#align`, `#where`) anywhere (zero anchor loopholes!)
       - Kills `open System`, `IO`, `System`, `set_option`, `macro*`, `elab*`, `run_cmd`, `run_elab`,
         `syntax*`, `notation`, `infix*`, `prefix`, `postfix`, `unsafe`, `extern`, `implemented_by`,
         `meta`, `partial`, `axiom`, `opaque`, `sorry`, `admit`, `sorryAx`, `native_decide`,
         `bv_decide`, `ofReduceBool`, `trustCompiler`, `local/scoped instance`, `attribute`,
         `Lean.Elab`/`Lean.Meta`/`addDecl`, and `Classical` (in Pure-Init modes)
       - Kills `@[` and unanchored secondary declarations (`theorem`/`lemma`/`def`/`end`/`open`/...)
         anywhere inside `proof_body`.
  4. Strict isolated temp-dir sandbox (`HOME=tmp_dir`, `XDG_*=tmp_dir`, `TMPDIR=tmp_dir`, minimal
     `PATH` to resolved Lean 4.36.0 toolchain binary, ZERO real `$HOME`, ZERO `ELAN_HOME`, ZERO
     proxies/secrets) with `prlimit` (`CPU`/`FSIZE`/`NOFILE`/`AS`) + `start_new_session=True`
     (zero `preexec_fn` deadlock hazard in `ThreadPoolExecutor`) + `os.killpg` on timeout.
  5. Live `#print axioms` exact-line single-match verification bound to the immutable theorem
     statement + live `leanchecker --fresh` `.olean` kernel verification (`RC=0`, `0 B` stderr).
  6. Strict binary basis-points reward (`10000` iff verified else `0`; zero `500bp` loophole).
  7. Authenticated (per-process Bearer token, `hmac.compare_digest`), socket-timeout-hardened,
     record-indexed loopback-only HTTP `/verify` server.
"""

from __future__ import annotations

import argparse
from concurrent.futures import FIRST_COMPLETED, Future, ThreadPoolExecutor, wait as cf_wait
import hmac
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import os
from pathlib import Path
import re
import secrets
import shutil
import signal
import subprocess
import sys
import tempfile
import threading
import time
import unicodedata
from typing import Any, Callable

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
    loads_strict_json,
    require_ok,
    sha256_text,
)
from sgq4_dataset import _find_proof_split_offset, _normalize_statement_signature

REWARD_BP_MAX = 10000
REWARD_BP_ZERO = 0

AXIOM_ALLOWLISTS: dict[str, frozenset[str]] = {
    "pure_init_strict": frozenset(),
    "pure_init": frozenset({"propext", "Quot.sound"}),
    "mathlib": frozenset({"propext", "Classical.choice", "Quot.sound"}),
}

ALWAYS_FORBIDDEN_AXIOMS = frozenset({
    "sorryAx",
    "Lean.ofReduceBool",
    "Lean.trustCompiler",
})

# ---------------------------------------------------------------------------
# Unanchored Anti-RCE & Anti-Reward-Hack Static Rules (P0-2, peer-hardened)
# ---------------------------------------------------------------------------

# Dangerous terms/constants matched ANYWHERE (including after `_root_.` or `open ... in`)
_SHARED_TERM_BANS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("ERR_BANNED_SORRY", re.compile(r"\b(?:sorry|admit|sorryAx)\b")),
    ("ERR_BANNED_AXIOM", re.compile(r"\baxiom\b")),
    (
        "ERR_BANNED_NATIVE_DECIDE",
        re.compile(
            r"\b(?:native_decide|bv_decide|Lean\.ofReduceBool|Lean\.trustCompiler|"
            r"ofReduceBool|trustCompiler|Grind\.BVDecide)\b"
        ),
    ),
    ("ERR_BANNED_UNSAFE_EXT", re.compile(r"\b(?:unsafe|implemented_by|extern|opaque|partial|meta)\b")),
    ("ERR_BANNED_SYSTEM_IO", re.compile(r"\b(?:System|IO)\b")),
    (
        "ERR_BANNED_META_ELAB",
        re.compile(r"\b(?:addDecl|Lean\.Elab|Lean\.Meta|Lean\.Environment|Lean\.addDecl)\b"),
    ),
)

# Command/metaprogramming/option keywords matched unanchored anywhere (not dotted projections)
_SHARED_COMMAND_BANS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("ERR_BANNED_SET_OPTION", re.compile(r"(?<![.\w])set_option\b")),
    (
        "ERR_BANNED_META_ELAB",
        re.compile(
            r"(?<![.\w])(?:macro_rules|macro|elab_rules|elab|run_cmd|run_elab|"
            r"syntax_rules|syntax|declare_syntax_cat|attribute|notation|"
            r"infixl|infixr|infix|prefix|postfix)\b"
        ),
    ),
    ("ERR_BANNED_LOCAL_INSTANCE", re.compile(r"(?<![.\w])(?:local|scoped)\s+instance\b")),
    ("ERR_BANNED_OPEN_SYSTEM", re.compile(r"\bopen\s+(?:scoped\s+)?System\b")),
    ("ERR_BANNED_DECIDE_CONFIG", re.compile(r"\bdecide\s*\(\s*config\s*:=")),
)

# ANY Lean `#<command>` anywhere — ZERO line-start or semicolon anchor loophole!
# Note: array literals `#[1, 2]` do not start with `[A-Za-z_]` so they are unaffected.
_SHARED_HASH_BANS: tuple[tuple[str, re.Pattern[str]], ...] = (
    (
        "ERR_BANNED_COMMAND_OR_IMPORT",
        re.compile(r"#\s*[A-Za-z_][A-Za-z0-9_]*"),
    ),
)

# Classical forbidden in pure_init / pure_init_strict BEFORE invoking `lean` (allowed in mathlib)
_CLASSICAL_BAN: tuple[str, re.Pattern[str]] = ("ERR_BANNED_CLASSICAL", re.compile(r"\bClassical\b"))

# Proof-body-only unanchored bans (attributes + secondary declarations/commands/opens/imports)
_PROOF_ONLY_BANS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("ERR_BANNED_ATTRIBUTE_SYNTAX", re.compile(r"@\[")),
    (
        "ERR_BANNED_COMMAND_OR_IMPORT",
        re.compile(r"(?<![.\w])(?:import|export|open_locale|variable|universe|deriving|open)\b"),
    ),
    (
        "ERR_BANNED_SECONDARY_DECL",
        re.compile(
            r"(?<![.\w])(?:theorem|lemma|def|abbrev|inductive|structure|class|instance|"
            r"example|namespace|section|end|mutual)\b"
        ),
    ),
)

_PRINT_AXIOMS_NONE_RE = re.compile(r"^'([^']+)' does not depend on any axioms\s*$")
_PRINT_AXIOMS_LIST_RE = re.compile(r"^'([^']+)' depends on axioms:\s*\[([^\]]*)\]\s*$")
# P3-4: case-insensitive fence tag so ```Lean / ```LEAN unwrap cleanly
_FENCE_RE = re.compile(r"^\s*```(?:lean4?|)\s*\n(.*?)\n```\s*$", re.DOTALL | re.IGNORECASE)

_CACHED_LEAN_BINS: tuple[str, str] | None = None


def _resolve_elan_real_bin(tool_name: str) -> str | None:
    """Resolve actual Lean 4.36.0 toolchain binary via `elan which` so sandbox needs ZERO real $HOME."""
    elan = shutil.which("elan")
    if not elan:
        home = os.environ.get("HOME", "")
        cand = Path(home) / ".elan" / "bin" / "elan"
        if cand.is_file() and os.access(str(cand), os.X_OK):
            elan = str(cand)
    if elan:
        try:
            cp = subprocess.run([elan, "which", tool_name], capture_output=True, text=True, timeout=10, check=False)
            if cp.returncode == 0:
                resolved = cp.stdout.strip()
                if resolved and os.path.isfile(resolved) and os.access(resolved, os.X_OK):
                    return resolved
        except (OSError, subprocess.SubprocessError):
            pass
    return None


def resolve_lean_binaries(
    lean_bin: str | None = None,
    leanchecker_bin: str | None = None,
) -> tuple[str, str]:
    """Resolve real `lean` and `leanchecker` binaries fail-closed (preferring direct toolchain binaries)."""
    global _CACHED_LEAN_BINS
    if lean_bin is None and leanchecker_bin is None and _CACHED_LEAN_BINS is not None:
        return _CACHED_LEAN_BINS

    lb = lean_bin or _resolve_elan_real_bin("lean") or shutil.which("lean")
    if not lb:
        home = os.environ.get("HOME", "")
        cand = Path(home) / ".local" / "bin" / "lean"
        if cand.exists():
            lb = str(cand)
    require_ok(
        bool(lb) and os.path.isfile(str(lb)) and os.access(str(lb), os.X_OK),
        "ERR_LEAN_BIN_MISSING",
        f"lean binary not executable: {lb!r}",
    )

    lcb = leanchecker_bin or _resolve_elan_real_bin("leanchecker")
    if not lcb:
        sibling = Path(str(lb)).parent / "leanchecker"
        if sibling.is_file() and os.access(str(sibling), os.X_OK):
            lcb = str(sibling)
    if not lcb:
        home = os.environ.get("HOME", "")
        cand_lc = Path(home) / ".local" / "bin" / "leanchecker"
        if cand_lc.exists():
            lcb = str(cand_lc)
        else:
            lcb = shutil.which("leanchecker")
    require_ok(
        bool(lcb) and os.path.isfile(str(lcb)) and os.access(str(lcb), os.X_OK),
        "ERR_LEANCHECKER_BIN_MISSING",
        f"leanchecker binary not executable: {lcb!r}",
    )

    res = (str(lb), str(lcb))
    if lean_bin is None and leanchecker_bin is None:
        _CACHED_LEAN_BINS = res
    return res


def unwrap_optional_markdown_fence(text: str) -> str:
    m = _FENCE_RE.match(text)
    return m.group(1) if m is not None else text


def extract_and_check_immutability(
    expected_statement_signature: str,
    candidate_text: str,
    *,
    submission_mode: str = "auto",
    unwrap_markdown: bool = False,
) -> tuple[str, str]:
    """Verify statement immutability and return (locked_statement_sig, clean_proof_body)."""
    require_ok(type(expected_statement_signature) is str and expected_statement_signature.strip() != "", "ERR_EMPTY_EXPECTED_STMT", "Empty expected_statement_signature")
    require_ok(type(candidate_text) is str, "ERR_CANDIDATE_TYPE", "candidate_text must be str")

    raw_cand = unwrap_optional_markdown_fence(candidate_text) if unwrap_markdown else candidate_text
    require_ok("\r" not in raw_cand, "ERR_CRLF_REJECTED", "CR byte rejected in candidate proof")
    hidden = find_hidden_unicode(raw_cand)
    if hidden:
        raise SGQ4Error(
            "ERR_HIDDEN_UNICODE",
            f"Hidden Unicode U+{hidden[0][1]:04X} at offset {hidden[0][0]} in candidate proof",
        )

    stripped_cand = raw_cand.strip()
    require_ok(stripped_cand != "", "ERR_EMPTY_PROOF", "Candidate proof is empty")

    cleaned_cand = lex_lean_strip_comments_and_strings(stripped_cand, strict_unclosed=True)
    lead_clean = cleaned_cand.lstrip()

    is_proof_body_lead = lead_clean.startswith(":=") or lead_clean.startswith("|")
    if submission_mode == "proof_body":
        require_ok(is_proof_body_lead, "ERR_PROOF_START", "proof_body submission must start with ':=' or '|'")
        return expected_statement_signature.rstrip(), stripped_cand

    if submission_mode == "auto" and is_proof_body_lead:
        return expected_statement_signature.rstrip(), stripped_cand

    split_off = _find_proof_split_offset(cleaned_cand)
    require_ok(
        split_off is not None,
        "ERR_STATEMENT_TAMPERED",
        "Full declaration missing valid theorem header or top-level ':='/'|' proof delimiter",
    )
    assert_off = int(split_off)  # type: ignore[arg-type]
    submitted_header = stripped_cand[:assert_off].rstrip()
    if stripped_cand[assert_off : assert_off + 1] == "|":
        bar_line_start = stripped_cand.rfind("\n", 0, assert_off) + 1
        raw_eq_body = stripped_cand[bar_line_start:].rstrip()
        eq_lines = raw_eq_body.splitlines()
        min_indent = min(
            (len(ln) - len(ln.lstrip(" ")) for ln in eq_lines if ln.strip() != ""),
            default=0,
        )
        submitted_body = "\n".join(ln[min_indent:] if len(ln) >= min_indent else ln for ln in eq_lines).rstrip()
    else:
        submitted_body = stripped_cand[assert_off:].strip()
    require_ok(submitted_body != "", "ERR_EMPTY_PROOF", "Submitted declaration has empty proof body")

    exp_norm_hdr, _ = _normalize_statement_signature(expected_statement_signature)
    sub_norm_hdr, _ = _normalize_statement_signature(submitted_header)
    if sha256_text(sub_norm_hdr) != sha256_text(exp_norm_hdr):
        raise SGQ4Error(
            "ERR_STATEMENT_TAMPERED",
            f"Statement header mismatch: expected_sha={sha256_text(exp_norm_hdr)[:16]} got_sha={sha256_text(sub_norm_hdr)[:16]}",
        )
    return expected_statement_signature.rstrip(), submitted_body


def _audit_text_variants(text: str) -> tuple[str, list[str]]:
    cleaned = lex_lean_strip_comments_and_strings(text, strict_unclosed=True)
    unwrapped = cleaned.replace("«", " ").replace("»", " ")
    nfkc_cleaned = unicodedata.normalize("NFKC", cleaned)
    nfkc_unwrapped = unicodedata.normalize("NFKC", unwrapped)
    return cleaned, [cleaned, unwrapped, nfkc_cleaned, nfkc_unwrapped]


def _scan_ban_rules(
    variants: list[str],
    rules: tuple[tuple[str, re.Pattern[str]], ...],
    *,
    where: str,
) -> None:
    for code, pat in rules:
        for variant in variants:
            m = pat.search(variant)
            if m is not None:
                raise SGQ4Error(code, f"Forbidden construct {m.group(0).strip()!r} detected in {where}")


def _static_audit_shared(text: str, *, axiom_mode: str, where: str) -> tuple[str, list[str]]:
    require_ok(type(text) is str, "ERR_AUDIT_TYPE", f"{where} must be str")
    require_ok(axiom_mode in AXIOM_ALLOWLISTS, "ERR_INVALID_AXIOM_MODE", f"Unknown axiom_mode: {axiom_mode!r}")
    require_ok("\r" not in text, "ERR_CRLF_REJECTED", f"CR byte rejected in {where}")
    hidden = find_hidden_unicode(text)
    if hidden:
        raise SGQ4Error(
            "ERR_HIDDEN_UNICODE",
            f"Hidden Unicode U+{hidden[0][1]:04X} ({hidden[0][2]}) at offset {hidden[0][0]} in {where}",
        )
    cleaned, variants = _audit_text_variants(text)
    _scan_ban_rules(variants, _SHARED_TERM_BANS, where=where)
    _scan_ban_rules(variants, _SHARED_COMMAND_BANS, where=where)
    _scan_ban_rules(variants, _SHARED_HASH_BANS, where=where)
    if axiom_mode in ("pure_init", "pure_init_strict"):
        _scan_ban_rules(variants, (_CLASSICAL_BAN,), where=where)
    return cleaned, variants


def static_audit_context_prefix(context_prefix: str, *, axiom_mode: str = "pure_init") -> dict[str, Any]:
    """Hardened unanchored static anti-RCE scan on `context_prefix` BEFORE invoking `lean` (P0-2)."""
    cleaned, _ = _static_audit_shared(context_prefix, axiom_mode=axiom_mode, where="context_prefix")
    return {
        "static_ok": True,
        "cleaned_length": len(cleaned),
        "context_sha256": sha256_text(context_prefix),
        "axiom_mode": axiom_mode,
    }


def static_audit_proof_body(proof_body: str, *, axiom_mode: str = "pure_init") -> dict[str, Any]:
    """Hardened unanchored static anti-RCE & anti-reward-hack scan on `proof_body` (P0-2)."""
    cleaned, variants = _static_audit_shared(proof_body, axiom_mode=axiom_mode, where="proof_body")
    lead = cleaned.lstrip()
    require_ok(lead.startswith(":=") or lead.startswith("|"), "ERR_PROOF_START", "Proof body must start with ':=' or '|'")
    _scan_ban_rules(variants, _PROOF_ONLY_BANS, where="proof_body")
    return {
        "static_ok": True,
        "cleaned_length": len(cleaned),
        "proof_sha256": sha256_text(proof_body),
        "axiom_mode": axiom_mode,
    }


def parse_print_axioms_output(
    stdout_text: str,
    *,
    expected_theorem_name: str,
    expected_qualified_name: str | None,
    axiom_mode: str,
) -> dict[str, Any]:
    """Fail-closed single-match parser for live `lean` `#print axioms` output."""
    require_ok(axiom_mode in AXIOM_ALLOWLISTS, "ERR_INVALID_AXIOM_MODE", f"Unknown axiom_mode: {axiom_mode!r}")
    allowed = AXIOM_ALLOWLISTS[axiom_mode]

    matches: list[tuple[str, list[str]]] = []
    for raw_line in stdout_text.splitlines():
        line = raw_line.strip()
        m_none = _PRINT_AXIOMS_NONE_RE.match(line)
        if m_none is not None:
            nm = m_none.group(1)
            if _theorem_name_matches(nm, expected_theorem_name, expected_qualified_name):
                matches.append((nm, []))
            continue
        m_list = _PRINT_AXIOMS_LIST_RE.match(line)
        if m_list is not None:
            nm = m_list.group(1)
            if _theorem_name_matches(nm, expected_theorem_name, expected_qualified_name):
                raw_items = m_list.group(2).strip()
                ax_list = [x.strip() for x in raw_items.split(",") if x.strip()] if raw_items else []
                matches.append((nm, ax_list))
            continue

    if len(matches) == 0:
        raise SGQ4Error(
            "ERR_AXIOM_LINE_MISSING",
            f"Missing live '#print axioms' line for theorem {expected_qualified_name or expected_theorem_name!r}",
        )
    require_ok(
        len(matches) == 1,
        "ERR_AXIOM_LINE_DUPLICATE",
        f"Expected exactly 1 '#print axioms' line for {expected_qualified_name or expected_theorem_name!r}, got {len(matches)}",
    )
    matched_name, axioms = matches[0]
    axioms_sorted = sorted(set(axioms))
    for ax in axioms_sorted:
        if ax in ALWAYS_FORBIDDEN_AXIOMS:
            raise SGQ4Error("ERR_FORBIDDEN_AXIOM", f"Forbidden cheat axiom {ax!r} used by {matched_name!r}")
        if ax not in allowed:
            raise SGQ4Error(
                "ERR_DISALLOWED_AXIOM",
                f"Disallowed axiom {ax!r} for mode {axiom_mode!r} (allowed={sorted(allowed)}) in {matched_name!r}",
            )

    return {
        "axiom_ok": True,
        "printed_theorem_name": matched_name,
        "axioms_used": axioms_sorted,
        "zero_axioms": len(axioms_sorted) == 0,
        "axiom_mode": axiom_mode,
    }


def _theorem_name_matches(printed: str, local_name: str, qualified_name: str | None) -> bool:
    clean_local = local_name.replace("«", "").replace("»", "")
    clean_printed = printed.replace("«", "").replace("»", "")
    if qualified_name:
        clean_qual = qualified_name.replace("«", "").replace("»", "")
        if clean_printed == clean_qual:
            return True
    if clean_printed == clean_local:
        return True
    if clean_printed.endswith("." + clean_local):
        return True
    return False


def _build_sandbox_env(
    tmp_dir: str,
    *,
    lean_bin_dir: str | None = None,
    extra_lean_paths: list[str] | tuple[str, ...] | None = None,
) -> dict[str, str]:
    """Strict isolated sandbox environment: HOME=tmp_dir, XDG_*=tmp_dir, ZERO real $HOME or secrets (P0-2)."""
    path_parts = []
    if lean_bin_dir:
        path_parts.append(lean_bin_dir)
    path_parts.extend(["/usr/local/bin", "/usr/bin", "/bin"])
    lean_paths = [tmp_dir]
    if extra_lean_paths:
        for p in extra_lean_paths:
            ps = str(p).strip()
            if ps and ps not in lean_paths:
                lean_paths.append(ps)
    return {
        "PATH": ":".join(path_parts),
        "HOME": tmp_dir,
        "XDG_CONFIG_HOME": tmp_dir,
        "XDG_CACHE_HOME": tmp_dir,
        "XDG_DATA_HOME": tmp_dir,
        "TMPDIR": tmp_dir,
        "LEAN_PATH": ":".join(lean_paths),
        "LC_ALL": "C.UTF-8",
        "LANG": "C.UTF-8",
    }


def _run_sandboxed_process(
    cmd: list[str],
    *,
    cwd: str,
    env: dict[str, str],
    wall_timeout_s: float,
    cpu_timeout_s: int,
    max_fsize_bytes: int = 128 * 1024 * 1024,
    max_nofile: int = 512,
    as_limit_bytes: int = 16 * 1024 * 1024 * 1024,
) -> tuple[int, str, str, bool]:
    """Execute subprocess in isolated session with POSIX `prlimit` & hard `killpg` (P2-4: ZERO `preexec_fn`)."""
    cpu_lim = max(1, int(cpu_timeout_s))
    prlimit_bin = shutil.which("prlimit")
    if prlimit_bin:
        exec_cmd = [
            prlimit_bin,
            f"--cpu={cpu_lim}:{cpu_lim}",
            f"--fsize={int(max_fsize_bytes)}:{int(max_fsize_bytes)}",
            f"--nofile={int(max_nofile)}:{int(max_nofile)}",
            f"--as={int(as_limit_bytes)}:{int(as_limit_bytes)}",
            "--",
            *cmd,
        ]
    else:
        exec_cmd = list(cmd)

    proc = subprocess.Popen(
        exec_cmd,
        cwd=cwd,
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        start_new_session=True,
    )
    try:
        out, err = proc.communicate(timeout=wall_timeout_s)
        return proc.returncode, out, err, False
    except subprocess.TimeoutExpired:
        try:
            os.killpg(proc.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        except OSError:
            proc.kill()
        out, err = proc.communicate()
        return -9, out, err, True


def _is_lean_syntax_error(output_text: str) -> bool:
    low = output_text.lower()
    markers = (
        "expected token",
        "unexpected token",
        "unexpected end of input",
        "invalid syntax",
        "unterminated comment",
        "unterminated string",
    )
    return any(m in low for m in markers)


def _is_lean_resource_exhausted(output_text: str) -> bool:
    low = output_text.lower()
    markers = (
        "deterministic timeout",
        "maximum recursion depth",
        "deep recursion",
        "heartbeats",
        "out of memory",
    )
    return any(m in low for m in markers)


# ---------------------------------------------------------------------------
# Read-Only Shared Precompiled `.olean` Prefix Cache (R4 Warm-Cache Fix 1)
# ---------------------------------------------------------------------------

_OLEAN_INELIGIBLE_RE = re.compile(
    r"(?<![.\w])(?:private|local|scoped|section|variable|universe|set_option|"
    r"open_locale|export|notation|infixl|infixr|infix|prefix|postfix|"
    r"macro_rules|macro|syntax_rules|syntax|declare_syntax_cat|"
    r"elab_rules|elab|attribute|mutual)\b"
)
_OLEAN_IMPORT_LINE_RE = re.compile(r"^\s*import\b", re.MULTILINE)
_OLEAN_IMPORT_INIT_ONLY_RE = re.compile(r"^import\s+Init\s*$")
_OLEAN_NS_LINE_RE = re.compile(r"^namespace\s+([A-Za-z0-9_.'`]+)\s*$")
_OLEAN_END_LINE_RE = re.compile(r"^end(?:\s+([A-Za-z0-9_.'`]+))?\s*$")
_OLEAN_SIMPLE_OPEN_RE = re.compile(r"^open\s+([A-Za-z0-9_.'`\s]+)$")
_MIN_CACHEABLE_PREFIX_CHARS = 80


def _extract_olean_cache_scope(context_prefix: str) -> tuple[bool, str, tuple[str, ...]]:
    """Return `(cacheable, active_scope_footer, namespace_signature)` for a `context_prefix`.

    Conservative fail-closed check: only prefixes with clean top-level Pure-Init declarations,
    balanced `namespace`/`end` blocks, simple `open` commands, and zero module-local constructs
    (`private`/`local`/`scoped`/`section`/`variable`/`universe`/etc.) are marked cacheable.
    Any ineligible prefix seamlessly falls back to direct inline `context_prefix` compilation.
    """
    if type(context_prefix) is not str or "\r" in context_prefix:
        return False, "", ("<INVALID>",)
    if len(context_prefix.strip()) < _MIN_CACHEABLE_PREFIX_CHARS:
        return False, "", ("<SHORT>",)
    try:
        cleaned = lex_lean_strip_comments_and_strings(context_prefix, strict_unclosed=True)
    except SGQ4Error:
        return False, "", ("<UNPARSEABLE>",)

    if _OLEAN_INELIGIBLE_RE.search(cleaned) is not None:
        return False, "", ("<INELIGIBLE>",)

    stack: list[dict[str, Any]] = [{"kind": "root", "name": "", "opens": []}]
    seen_ns: set[str] = set()
    for raw_line in cleaned.splitlines():
        line = raw_line.strip()
        if not line:
            continue
        if line.startswith("import ") or line == "import":
            if _OLEAN_IMPORT_INIT_ONLY_RE.match(line) is None:
                return False, "", ("<NON_INIT_IMPORT>",)
            continue
        if line.startswith("namespace ") or line == "namespace":
            m_ns = _OLEAN_NS_LINE_RE.match(line)
            if m_ns is None:
                return False, "", ("<COMPLEX_NS>",)
            ns_name = m_ns.group(1)
            stack.append({"kind": "namespace", "name": ns_name, "opens": []})
            seen_ns.add(ns_name)
            continue
        if line == "end" or line.startswith("end "):
            m_end = _OLEAN_END_LINE_RE.match(line)
            if m_end is None or len(stack) <= 1:
                return False, "", ("<UNBALANCED_END>",)
            end_name = m_end.group(1)
            if end_name is not None and stack[-1]["name"] != end_name:
                return False, "", ("<MISMATCHED_END>",)
            stack.pop()
            continue
        if line.startswith("open "):
            if " in " in f" {line} ":
                continue
            if any(tok in line for tok in ("hiding", "renaming", "(", ")")):
                return False, "", ("<COMPLEX_OPEN>",)
            if _OLEAN_SIMPLE_OPEN_RE.match(line) is None:
                return False, "", ("<COMPLEX_OPEN>",)
            stack[-1]["opens"].append(line)

    footer_lines: list[str] = []
    for frame in stack:
        if frame["kind"] == "namespace":
            footer_lines.append(f"namespace {frame['name']}")
        footer_lines.extend(frame["opens"])
    ns_key = tuple(sorted(seen_ns)) if seen_ns else ("<ROOT>",)
    return True, "\n".join(footer_lines), ns_key


def _extract_namespace_signature_best_effort(context_prefix: str) -> tuple[str, ...]:
    """Best-effort top-level namespace signature for collision-free batch umbrella partitioning."""
    if type(context_prefix) is not str or not context_prefix.strip():
        return ("<ROOT>",)
    try:
        cleaned = lex_lean_strip_comments_and_strings(context_prefix, strict_unclosed=True)
    except SGQ4Error:
        cleaned = context_prefix
    nss = sorted(set(re.findall(r"^\s*namespace\s+([A-Za-z0-9_.'`]+)", cleaned, re.MULTILINE)))
    return tuple(nss) if nss else ("<ROOT>",)


class SharedOleanPrefixCache:
    """Thread-safe, sealed read-only `.olean` prefix cache for `verify_proof` / `verify_proofs_batch`.

    Security invariants:
      - Every `context_prefix` passes `static_audit_context_prefix` BEFORE `lean` is ever invoked.
      - Precompilation runs in isolated per-prefix `mkdtemp` sandboxes (`HOME=tmp`, `prlimit`).
      - Once built, every `.olean` is `chmod 0o444` and `cache_dir` is `chmod 0o555` (read-only),
        preventing any candidate worker from mutating shared `.olean` artifacts.
      - Every accepted candidate proof is still compiled in its own isolated temp dir AND verified
        by `leanchecker --fresh`!
    """

    def __init__(
        self,
        *,
        axiom_mode: str = "pure_init",
        lean_bin: str | None = None,
        leanchecker_bin: str | None = None,
    ) -> None:
        require_ok(axiom_mode in AXIOM_ALLOWLISTS, "ERR_INVALID_AXIOM_MODE", f"Unknown axiom_mode: {axiom_mode!r}")
        self.axiom_mode = axiom_mode
        self._lean_bin = lean_bin
        self._leanchecker_bin = leanchecker_bin
        self._cache_dir = Path(tempfile.mkdtemp(prefix="sgq4_olean_pfx_"))
        self._entries: dict[str, dict[str, Any]] = {}
        self._sealed = False
        self._closed = False
        self._lock = threading.Lock()
        self._stats: dict[str, Any] = {
            "axiom_mode": axiom_mode,
            "unique_prefixes_total": 0,
            "eligible_prefixes": 0,
            "compiled_ok": 0,
            "compiled_chained": 0,
            "compiled_standalone": 0,
            "skipped_ineligible": 0,
            "failed_compile": 0,
            "deadline_stopped": False,
            "build_wall_s": 0.0,
            "sealed_readonly": False,
        }

    @property
    def cache_dir(self) -> Path:
        return self._cache_dir

    @property
    def is_sealed(self) -> bool:
        return self._sealed and (not self._closed)

    def __enter__(self) -> "SharedOleanPrefixCache":
        return self

    def __exit__(self, _exc_type: Any, _exc: Any, _tb: Any) -> None:
        self.cleanup()

    def build_from_records(
        self,
        records: list[dict[str, Any]],
        *,
        workers: int = 4,
        lean_timeout_s: float = 20.0,
        lean_memory_mb: int = 2048,
        deadline_monotonic: float | None = None,
    ) -> dict[str, Any]:
        """Precompile all eligible unique `context_prefix` headers once into read-only `.olean`s."""
        require_ok(not self._closed, "ERR_PREFIX_CACHE_CLOSED", "Prefix cache is already closed")
        require_ok(not self._sealed, "ERR_PREFIX_CACHE_SEALED", "Prefix cache is already sealed read-only")
        t0 = time.monotonic()
        lb, _lcb = resolve_lean_binaries(lean_bin=self._lean_bin, leanchecker_bin=self._leanchecker_bin)
        lean_bin_dir = str(Path(lb).parent)

        unique_by_sha: dict[str, tuple[str, str]] = {}
        for rec in records:
            pfx = str(rec.get("context_prefix", ""))
            pfx_sha = sha256_text(pfx)
            if pfx_sha not in unique_by_sha:
                mod_id = str(rec.get("module_id") or rec.get("module") or "__default__")
                unique_by_sha[pfx_sha] = (mod_id, pfx)

        by_module: dict[str, list[tuple[str, str, str, tuple[str, ...]]]] = {}
        skipped_ineligible = 0
        for pfx_sha, (mod_id, pfx) in sorted(unique_by_sha.items()):
            try:
                static_audit_context_prefix(pfx, axiom_mode=self.axiom_mode)
            except SGQ4Error:
                skipped_ineligible += 1
                continue
            cacheable, footer, ns_key = _extract_olean_cache_scope(pfx)
            if not cacheable:
                skipped_ineligible += 1
                continue
            by_module.setdefault(mod_id, []).append((pfx_sha, pfx, footer, ns_key))

        eligible_count = sum(len(v) for v in by_module.values())
        for mod_id in by_module:
            by_module[mod_id].sort(key=lambda item: (len(item[1]), item[0]))

        compiled_chained = 0
        compiled_standalone = 0
        failed_compile = 0
        deadline_stopped = False

        def _compile_one_source(mod_name: str, source_text: str, timeout_s: float) -> bool:
            build_tmp = tempfile.mkdtemp(prefix="sgq4_pfx_bld_")
            try:
                src_path = Path(build_tmp) / f"{mod_name}.lean"
                tmp_olean = Path(build_tmp) / f"{mod_name}.olean"
                src_path.write_text(source_text, encoding="utf-8")
                env = _build_sandbox_env(
                    build_tmp,
                    lean_bin_dir=lean_bin_dir,
                    extra_lean_paths=[str(self._cache_dir)],
                )
                cmd = [
                    lb,
                    "-j",
                    "1",
                    "-M",
                    str(lean_memory_mb),
                    "-R",
                    build_tmp,
                    "-o",
                    str(tmp_olean),
                    str(src_path),
                ]
                rc, _out, _err, to = _run_sandboxed_process(
                    cmd,
                    cwd=build_tmp,
                    env=env,
                    wall_timeout_s=max(2.0, float(timeout_s)),
                    cpu_timeout_s=max(4, int(timeout_s) * 2),
                )
                if (not to) and rc == 0 and tmp_olean.is_file():
                    dest = self._cache_dir / f"{mod_name}.olean"
                    staging = self._cache_dir / f".{mod_name}.{os.getpid()}.{threading.get_ident()}.tmp"
                    shutil.copyfile(tmp_olean, staging)
                    os.replace(staging, dest)
                    return True
                return False
            finally:
                shutil.rmtree(build_tmp, ignore_errors=True)

        def _compile_module_chain(items: list[tuple[str, str, str, tuple[str, ...]]]) -> tuple[int, int, int, bool]:
            c_chain = 0
            c_stand = 0
            c_fail = 0
            hit_dl = False
            prev_mod: str | None = None
            prev_pfx = ""
            prev_footer = ""
            chain_root: str | None = None
            for pfx_sha, pfx, footer, ns_key in items:
                if deadline_monotonic is not None and time.monotonic() >= deadline_monotonic:
                    hit_dl = True
                    break
                rem_t = float(lean_timeout_s)
                if deadline_monotonic is not None:
                    rem_t = min(rem_t, max(2.0, deadline_monotonic - time.monotonic()))
                mod_name = f"SGQ4Pfx_{pfx_sha[:16]}"
                ok = False
                used_chain = False
                if prev_mod is not None and pfx.startswith(prev_pfx):
                    delta = pfx[len(prev_pfx) :]
                    if delta.strip() and _OLEAN_IMPORT_LINE_RE.search(delta) is None:
                        chained_src = f"import {prev_mod}\n{prev_footer}\n{delta}\n"
                        ok = _compile_one_source(mod_name, chained_src, rem_t)
                        if ok:
                            used_chain = True
                if not ok:
                    if deadline_monotonic is not None and time.monotonic() >= deadline_monotonic:
                        hit_dl = True
                        break
                    ok = _compile_one_source(mod_name, f"{pfx}\n", rem_t)
                if ok:
                    if not used_chain or chain_root is None:
                        chain_root = mod_name
                    with self._lock:
                        self._entries[pfx_sha] = {
                            "module_name": mod_name,
                            "scope_footer": footer,
                            "namespace_signature": ns_key,
                            "cache_dir": str(self._cache_dir),
                            "prefix_sha256": pfx_sha,
                            "chained": used_chain,
                            "chain_root": chain_root,
                        }
                    if used_chain:
                        c_chain += 1
                    else:
                        c_stand += 1
                    prev_mod = mod_name
                    prev_pfx = pfx
                    prev_footer = footer
                else:
                    c_fail += 1
            return c_chain, c_stand, c_fail, hit_dl

        n_workers = max(1, min(16, int(workers)))
        chains = [by_module[k] for k in sorted(by_module.keys())]
        if n_workers == 1 or len(chains) <= 1:
            for ch in chains:
                cc, cs, cf, dl = _compile_module_chain(ch)
                compiled_chained += cc
                compiled_standalone += cs
                failed_compile += cf
                deadline_stopped = deadline_stopped or dl
        else:
            pool = ThreadPoolExecutor(max_workers=min(n_workers, len(chains)))
            try:
                futs = [pool.submit(_compile_module_chain, ch) for ch in chains]
                for fut in futs:
                    cc, cs, cf, dl = fut.result()
                    compiled_chained += cc
                    compiled_standalone += cs
                    failed_compile += cf
                    deadline_stopped = deadline_stopped or dl
            finally:
                pool.shutdown(wait=True, cancel_futures=True)

        # Seal every `.olean` strictly read-only (`0o444`) and lock `cache_dir` (`0o555`)!
        for child in self._cache_dir.iterdir():
            if child.is_file():
                if child.suffix == ".olean":
                    os.chmod(child, 0o444)
                else:
                    child.unlink(missing_ok=True)
        os.chmod(self._cache_dir, 0o555)
        self._sealed = True

        self._stats = {
            "axiom_mode": self.axiom_mode,
            "unique_prefixes_total": len(unique_by_sha),
            "eligible_prefixes": eligible_count,
            "compiled_ok": len(self._entries),
            "compiled_chained": compiled_chained,
            "compiled_standalone": compiled_standalone,
            "skipped_ineligible": skipped_ineligible,
            "failed_compile": failed_compile,
            "deadline_stopped": deadline_stopped,
            "build_wall_s": round(time.monotonic() - t0, 3),
            "sealed_readonly": True,
        }
        return dict(self._stats)

    def lookup(self, context_prefix: str, *, axiom_mode: str) -> dict[str, Any] | None:
        """Return immutable read-only `.olean` metadata for `context_prefix`, or `None` on miss."""
        if (not self._sealed) or self._closed or axiom_mode != self.axiom_mode:
            return None
        pfx_sha = sha256_text(context_prefix)
        entry = self._entries.get(pfx_sha)
        if entry is None:
            return None
        olean_file = self._cache_dir / f"{entry['module_name']}.olean"
        if not olean_file.is_file():
            return None
        return dict(entry)

    def stats(self) -> dict[str, Any]:
        return dict(self._stats)

    def cleanup(self) -> None:
        if self._closed:
            return
        self._sealed = False
        self._closed = True
        if self._cache_dir.exists():
            try:
                os.chmod(self._cache_dir, 0o700)
                for child in self._cache_dir.iterdir():
                    try:
                        os.chmod(child, 0o600)
                    except OSError:
                        pass
            except OSError:
                pass
            shutil.rmtree(self._cache_dir, ignore_errors=True)


def _make_fail_result(
    t0: float,
    code: str,
    detail: str,
    *,
    axiom_mode: str,
    use_leanchecker_fresh: bool,
    immutability_ok: bool = False,
    static_ok: bool = False,
    lean_ok: bool = False,
    axiom_ok: bool = False,
    leanchecker_ok: bool = False,
    timed_out: bool = False,
    axioms_used: list[str] | None = None,
    compiler_feedback: str = "",
    prefix_cache_hit: bool = False,
) -> dict[str, Any]:
    wall_ms = int(round((time.monotonic() - t0) * 1000.0))
    return {
        "schema": "sgq4_verify_result.v2",
        "verified": False,
        "error_code": code,
        "error_detail": detail[:1000],
        "reward_bp": REWARD_BP_ZERO,
        "reward_rational": f"0/{REWARD_BP_MAX}",
        "reward_score": 0.0,
        "immutability_ok": immutability_ok,
        "static_ok": static_ok,
        "lean_compile_ok": lean_ok,
        "axiom_ok": axiom_ok,
        "leanchecker_fresh_ran": bool(use_leanchecker_fresh and lean_ok and axiom_ok),
        "leanchecker_fresh_ok": leanchecker_ok,
        "timed_out": timed_out,
        "axiom_mode": axiom_mode,
        "axioms_used": [] if axioms_used is None else axioms_used,
        "zero_axioms": False,
        "prefix_cache_hit": bool(prefix_cache_hit),
        "compiler_feedback": compiler_feedback[:2000],
        "wall_ms": wall_ms,
    }


def _scope_footer_to_opens(scope_footer: str) -> str:
    """Convert active `namespace X` lines in `scope_footer` into `open X` for isolated-namespace checking."""
    out: list[str] = []
    for raw_ln in scope_footer.splitlines():
        s = raw_ln.strip()
        if not s:
            continue
        if s.startswith("namespace "):
            out.append("open " + s[len("namespace ") :].strip())
        else:
            out.append(s)
    return "\n".join(out)


def _verify_proof_compile_stage(
    *,
    context_prefix: str,
    expected_statement_signature: str,
    theorem_name: str,
    candidate_text: str,
    qualified_name: str | None = None,
    axiom_mode: str = "pure_init",
    submission_mode: str = "auto",
    unwrap_markdown: bool = False,
    use_leanchecker_fresh: bool = True,
    lean_timeout_s: float = 20.0,
    lean_memory_mb: int = 2048,
    lean_threads: int = 2,
    lean_bin: str | None = None,
    leanchecker_bin: str | None = None,
    prefix_cache: SharedOleanPrefixCache | None = None,
    module_name: str = "SGQ4VerifyTarget",
    preserve_olean_dir: Path | None = None,
    isolate_namespace: str | None = None,
) -> dict[str, Any]:
    """Internal Layers 0-4 compile & `#print axioms` check (NEVER marks `verified=True`!)."""
    t0 = time.monotonic()

    # Layer 0 (P0-2): Static anti-RCE audit on `context_prefix` BEFORE touching `lean`!
    try:
        static_audit_context_prefix(context_prefix, axiom_mode=axiom_mode)
    except SGQ4Error as exc:
        return {
            "ready_for_fresh": False,
            "result": _make_fail_result(
                t0, exc.code, exc.message, axiom_mode=axiom_mode, use_leanchecker_fresh=use_leanchecker_fresh
            ),
        }

    # Layer 1: Statement immutability & input hygiene
    try:
        locked_sig, proof_body = extract_and_check_immutability(
            expected_statement_signature,
            candidate_text,
            submission_mode=submission_mode,
            unwrap_markdown=unwrap_markdown,
        )
    except SGQ4Error as exc:
        return {
            "ready_for_fresh": False,
            "result": _make_fail_result(
                t0, exc.code, exc.message, axiom_mode=axiom_mode, use_leanchecker_fresh=use_leanchecker_fresh
            ),
        }

    # Layer 2 (P0-2): Unanchored static anti-RCE & anti-reward-hack pre-filter on `proof_body`
    try:
        static_audit_proof_body(proof_body, axiom_mode=axiom_mode)
    except SGQ4Error as exc:
        return {
            "ready_for_fresh": False,
            "result": _make_fail_result(
                t0,
                exc.code,
                exc.message,
                axiom_mode=axiom_mode,
                use_leanchecker_fresh=use_leanchecker_fresh,
                immutability_ok=True,
            ),
        }

    # Layer 3: Isolated temp-dir sandbox `lean` compilation (HOME=tmp_dir, prlimit, 0 preexec_fn)
    try:
        lb, lcb = resolve_lean_binaries(lean_bin=lean_bin, leanchecker_bin=leanchecker_bin)
    except SGQ4Error as exc:
        return {
            "ready_for_fresh": False,
            "result": _make_fail_result(
                t0,
                exc.code,
                exc.message,
                axiom_mode=axiom_mode,
                use_leanchecker_fresh=use_leanchecker_fresh,
                immutability_ok=True,
                static_ok=True,
            ),
        }

    sep = "\n" if proof_body.lstrip().startswith("|") else " "
    cache_entry = prefix_cache.lookup(context_prefix, axiom_mode=axiom_mode) if prefix_cache is not None else None
    prefix_cache_hit = cache_entry is not None
    extra_lean_paths: list[str] = []
    used_isolated_ns = False
    fallback_unisolated_source: str | None = None
    expected_qual_for_print = qualified_name
    chain_root = str(cache_entry.get("chain_root", "")) if cache_entry is not None else ""
    if cache_entry is not None:
        extra_lean_paths.append(str(cache_entry["cache_dir"]))
        scope_footer = str(cache_entry["scope_footer"])
        uniso_header = f"import {cache_entry['module_name']}\n"
        if scope_footer:
            uniso_header += f"{scope_footer}\n"
        uniso_source = (
            f"{uniso_header}"
            f"{locked_sig}{sep}{proof_body}\n\n"
            f"#print axioms {theorem_name}\n"
        )
        if isolate_namespace and ("." not in theorem_name):
            opens_footer = _scope_footer_to_opens(scope_footer)
            iso_header = f"import {cache_entry['module_name']}\n"
            if opens_footer:
                iso_header += f"{opens_footer}\n"
            full_source = (
                f"{iso_header}"
                f"namespace {isolate_namespace}\n"
                f"{locked_sig}{sep}{proof_body}\n"
                f"end {isolate_namespace}\n\n"
                f"#print axioms {isolate_namespace}.{theorem_name}\n"
            )
            used_isolated_ns = True
            expected_qual_for_print = f"{isolate_namespace}.{theorem_name}"
            fallback_unisolated_source = uniso_source
        else:
            full_source = uniso_source
    else:
        full_source = (
            f"{context_prefix}\n"
            f"{locked_sig}{sep}{proof_body}\n\n"
            f"#print axioms {theorem_name}\n"
        )
    if "\r" in full_source:
        return {
            "ready_for_fresh": False,
            "result": _make_fail_result(
                t0,
                "ERR_CRLF_REJECTED",
                "CR byte in assembled Lean source",
                axiom_mode=axiom_mode,
                use_leanchecker_fresh=use_leanchecker_fresh,
                immutability_ok=True,
                static_ok=True,
                prefix_cache_hit=prefix_cache_hit,
            ),
        }

    tmp_dir = tempfile.mkdtemp(prefix="sgq4_ver_")
    keep_tmp_dir = False
    try:
        src_path = Path(tmp_dir) / f"{module_name}.lean"
        olean_path = Path(tmp_dir) / f"{module_name}.olean"
        src_path.write_text(full_source, encoding="utf-8")
        env = _build_sandbox_env(
            tmp_dir,
            lean_bin_dir=str(Path(lb).parent),
            extra_lean_paths=extra_lean_paths,
        )

        lean_cmd = [
            lb,
            "-j",
            str(lean_threads),
            "-M",
            str(lean_memory_mb),
            "-R",
            tmp_dir,
            "-o",
            str(olean_path),
            str(src_path),
        ]
        rc, out, err, timed_out = _run_sandboxed_process(
            lean_cmd,
            cwd=tmp_dir,
            env=env,
            wall_timeout_s=float(lean_timeout_s),
            cpu_timeout_s=max(4, int(lean_timeout_s) * max(2, lean_threads)),
        )
        combined_fb = (out + "\n" + err).strip()

        # Lossless fallback if `open <ns>` hid a `protected` symbol that unmodified `namespace <ns>` exposes
        if (
            used_isolated_ns
            and (not timed_out)
            and rc != 0
            and fallback_unisolated_source is not None
            and any(m in combined_fb.lower() for m in ("unknown identifier", "unknown constant", "protected", "invalid field"))
        ):
            used_isolated_ns = False
            expected_qual_for_print = qualified_name
            if olean_path.exists():
                olean_path.unlink(missing_ok=True)
            src_path.write_text(fallback_unisolated_source, encoding="utf-8")
            rc, out, err, timed_out = _run_sandboxed_process(
                lean_cmd,
                cwd=tmp_dir,
                env=env,
                wall_timeout_s=float(lean_timeout_s),
                cpu_timeout_s=max(4, int(lean_timeout_s) * max(2, lean_threads)),
            )
            combined_fb = (out + "\n" + err).strip()

        if timed_out:
            return {
                "ready_for_fresh": False,
                "result": _make_fail_result(
                    t0,
                    "ERR_LEAN_TIMEOUT",
                    f"lean exceeded wall timeout ({lean_timeout_s}s)",
                    axiom_mode=axiom_mode,
                    use_leanchecker_fresh=use_leanchecker_fresh,
                    immutability_ok=True,
                    static_ok=True,
                    timed_out=True,
                    compiler_feedback=combined_fb,
                    prefix_cache_hit=prefix_cache_hit,
                ),
            }

        if rc != 0:
            if _is_lean_resource_exhausted(combined_fb):
                return {
                    "ready_for_fresh": False,
                    "result": _make_fail_result(
                        t0,
                        "ERR_LEAN_RESOURCE_LIMIT",
                        f"lean hit resource/heartbeat/recursion limit (RC={rc})",
                        axiom_mode=axiom_mode,
                        use_leanchecker_fresh=use_leanchecker_fresh,
                        immutability_ok=True,
                        static_ok=True,
                        compiler_feedback=combined_fb,
                        prefix_cache_hit=prefix_cache_hit,
                    ),
                }
            is_syn = _is_lean_syntax_error(combined_fb)
            return {
                "ready_for_fresh": False,
                "result": _make_fail_result(
                    t0,
                    "ERR_LEAN_SYNTAX" if is_syn else "ERR_LEAN_TYPECHECK",
                    f"lean exited with RC={rc}",
                    axiom_mode=axiom_mode,
                    use_leanchecker_fresh=use_leanchecker_fresh,
                    immutability_ok=True,
                    static_ok=True,
                    compiler_feedback=combined_fb,
                    prefix_cache_hit=prefix_cache_hit,
                ),
            }

        # Layer 4: Live `#print axioms` exact single-match verification
        try:
            ax_info = parse_print_axioms_output(
                out,
                expected_theorem_name=theorem_name,
                expected_qualified_name=expected_qual_for_print,
                axiom_mode=axiom_mode,
            )
        except SGQ4Error as exc:
            return {
                "ready_for_fresh": False,
                "result": _make_fail_result(
                    t0,
                    exc.code,
                    exc.message,
                    axiom_mode=axiom_mode,
                    use_leanchecker_fresh=use_leanchecker_fresh,
                    immutability_ok=True,
                    static_ok=True,
                    lean_ok=True,
                    compiler_feedback=combined_fb,
                    prefix_cache_hit=prefix_cache_hit,
                ),
            }

        if not use_leanchecker_fresh:
            wall_ms = int(round((time.monotonic() - t0) * 1000.0))
            return {
                "ready_for_fresh": False,
                "result": {
                    "schema": "sgq4_verify_result.v2",
                    "verified": False,
                    "lean_only_verified": True,
                    "error_code": "ERR_LEANCHECKER_SKIPPED",
                    "error_detail": "leanchecker --fresh was disabled; verified=False fail-closed",
                    "reward_bp": REWARD_BP_ZERO,
                    "reward_rational": f"0/{REWARD_BP_MAX}",
                    "reward_score": 0.0,
                    "immutability_ok": True,
                    "static_ok": True,
                    "lean_compile_ok": True,
                    "axiom_ok": True,
                    "leanchecker_fresh_ran": False,
                    "leanchecker_fresh_ok": False,
                    "timed_out": False,
                    "axiom_mode": axiom_mode,
                    "axioms_used": ax_info["axioms_used"],
                    "zero_axioms": ax_info["zero_axioms"],
                    "prefix_cache_hit": prefix_cache_hit,
                    "compiler_feedback": combined_fb[:2000],
                    "wall_ms": wall_ms,
                },
            }

        if not olean_path.is_file():
            return {
                "ready_for_fresh": False,
                "result": _make_fail_result(
                    t0,
                    "ERR_OLEAN_MISSING",
                    "lean did not produce .olean artifact",
                    axiom_mode=axiom_mode,
                    use_leanchecker_fresh=use_leanchecker_fresh,
                    immutability_ok=True,
                    static_ok=True,
                    lean_ok=True,
                    axiom_ok=True,
                    axioms_used=ax_info["axioms_used"],
                    compiler_feedback=combined_fb,
                    prefix_cache_hit=prefix_cache_hit,
                ),
            }

        if preserve_olean_dir is not None:
            dest_olean = preserve_olean_dir / f"{module_name}.olean"
            shutil.copyfile(olean_path, dest_olean)
            os.chmod(dest_olean, 0o444)
            return {
                "ready_for_fresh": True,
                "t0": t0,
                "module_name": module_name,
                "olean_path": str(dest_olean),
                "ax_info": ax_info,
                "locked_sig": locked_sig,
                "prefix_cache_hit": prefix_cache_hit,
                "isolated_namespace": used_isolated_ns,
                "chain_root": chain_root,
                "extra_lean_paths": extra_lean_paths,
                "lb": lb,
                "lcb": lcb,
            }

        # Direct in-place `leanchecker --fresh` (never leaks tmp_dir)
        keep_tmp_dir = True
        return {
            "ready_for_fresh": True,
            "t0": t0,
            "tmp_dir": tmp_dir,
            "env": env,
            "module_name": module_name,
            "ax_info": ax_info,
            "locked_sig": locked_sig,
            "prefix_cache_hit": prefix_cache_hit,
            "lb": lb,
            "lcb": lcb,
            "keep_tmp_dir": True,
        }
    finally:
        if not keep_tmp_dir:
            shutil.rmtree(tmp_dir, ignore_errors=True)


def verify_proof(
    *,
    context_prefix: str,
    expected_statement_signature: str,
    theorem_name: str,
    candidate_text: str,
    qualified_name: str | None = None,
    axiom_mode: str = "pure_init",
    submission_mode: str = "auto",
    unwrap_markdown: bool = False,
    use_leanchecker_fresh: bool = True,
    allow_shaped_partial: bool = False,
    lean_timeout_s: float = 20.0,
    leanchecker_timeout_s: float = 180.0,
    lean_memory_mb: int = 2048,
    lean_threads: int = 2,
    lean_bin: str | None = None,
    leanchecker_bin: str | None = None,
    prefix_cache: SharedOleanPrefixCache | None = None,
) -> dict[str, Any]:
    """End-to-end hardened verification + strict binary basis-points reward (`10000` iff verified else `0`).

    Closes P0-2, P1-4, P2-3, P2-4 & R4 Fix 1:
      - Audits BOTH `context_prefix` AND `proof_body` statically BEFORE invoking `lean`
      - Optional sealed read-only `prefix_cache` eliminates redundant per-proof prefix recompilation
      - Runs `lean` & `leanchecker --fresh` with isolated `HOME=tmp_dir` + `prlimit` (0 `preexec_fn`)
      - Zero partial-reward loophole (`allow_shaped_partial` defaults False; broken proofs score `0bp`)
      - Catches missing `.olean` cleanly via `_make_fail_result`
    """
    require_ok(axiom_mode in AXIOM_ALLOWLISTS, "ERR_INVALID_AXIOM_MODE", f"Unknown axiom_mode: {axiom_mode!r}")
    require_ok(type(lean_memory_mb) is int and 128 <= lean_memory_mb <= 16384, "ERR_INVALID_MEM_MB", "Invalid lean_memory_mb")
    require_ok(type(lean_threads) is int and 1 <= lean_threads <= 8, "ERR_INVALID_THREADS", "Invalid lean_threads")
    # P1-4: Strictly refuse the undocumented 500bp partial-reward loophole!
    require_ok(
        allow_shaped_partial is False,
        "ERR_SHAPED_PARTIAL_FORBIDDEN",
        "Undocumented partial-reward loophole is disabled; broken proofs MUST score 0bp",
    )

    stage1 = _verify_proof_compile_stage(
        context_prefix=context_prefix,
        expected_statement_signature=expected_statement_signature,
        theorem_name=theorem_name,
        candidate_text=candidate_text,
        qualified_name=qualified_name,
        axiom_mode=axiom_mode,
        submission_mode=submission_mode,
        unwrap_markdown=unwrap_markdown,
        use_leanchecker_fresh=use_leanchecker_fresh,
        lean_timeout_s=lean_timeout_s,
        lean_memory_mb=lean_memory_mb,
        lean_threads=lean_threads,
        lean_bin=lean_bin,
        leanchecker_bin=leanchecker_bin,
        prefix_cache=prefix_cache,
        module_name="SGQ4VerifyTarget",
        preserve_olean_dir=None,
    )
    if not stage1.get("ready_for_fresh"):
        return stage1["result"]

    tmp_dir = str(stage1["tmp_dir"])
    t0 = float(stage1["t0"])
    ax_info = stage1["ax_info"]
    locked_sig = str(stage1["locked_sig"])
    prefix_cache_hit = bool(stage1["prefix_cache_hit"])
    try:
        lc_cmd = [str(stage1["lcb"]), "--fresh", str(stage1["module_name"])]
        lc_rc, lc_out, lc_err, lc_to = _run_sandboxed_process(
            lc_cmd,
            cwd=tmp_dir,
            env=stage1["env"],
            wall_timeout_s=float(leanchecker_timeout_s),
            cpu_timeout_s=max(300, int(leanchecker_timeout_s) * 4),
        )
        if lc_to:
            return _make_fail_result(
                t0,
                "ERR_LEANCHECKER_TIMEOUT",
                f"leanchecker --fresh exceeded timeout ({leanchecker_timeout_s}s)",
                axiom_mode=axiom_mode,
                use_leanchecker_fresh=True,
                immutability_ok=True,
                static_ok=True,
                lean_ok=True,
                axiom_ok=True,
                timed_out=True,
                axioms_used=ax_info["axioms_used"],
                compiler_feedback=(lc_out + "\n" + lc_err).strip(),
                prefix_cache_hit=prefix_cache_hit,
            )
        if lc_rc != 0 or lc_err.strip() != "":
            return _make_fail_result(
                t0,
                "ERR_LEANCHECKER_FAIL",
                f"leanchecker --fresh failed: rc={lc_rc} err={lc_err.strip()[:200]}",
                axiom_mode=axiom_mode,
                use_leanchecker_fresh=True,
                immutability_ok=True,
                static_ok=True,
                lean_ok=True,
                axiom_ok=True,
                axioms_used=ax_info["axioms_used"],
                compiler_feedback=(lc_out + "\n" + lc_err).strip(),
                prefix_cache_hit=prefix_cache_hit,
            )

        wall_ms = int(round((time.monotonic() - t0) * 1000.0))
        return {
            "schema": "sgq4_verify_result.v2",
            "verified": True,
            "error_code": "OK",
            "error_detail": "",
            "reward_bp": REWARD_BP_MAX,
            "reward_rational": f"{REWARD_BP_MAX}/{REWARD_BP_MAX}",
            "reward_score": 1.0,
            "immutability_ok": True,
            "static_ok": True,
            "lean_compile_ok": True,
            "axiom_ok": True,
            "leanchecker_fresh_ran": True,
            "leanchecker_fresh_ok": True,
            "timed_out": False,
            "axiom_mode": axiom_mode,
            "axioms_used": ax_info["axioms_used"],
            "zero_axioms": ax_info["zero_axioms"],
            "printed_theorem_name": ax_info["printed_theorem_name"],
            "statement_header_sha256": sha256_text(_normalize_statement_signature(locked_sig)[0]),
            "prefix_cache_hit": prefix_cache_hit,
            "leanchecker_batched": False,
            "compiler_feedback": "",
            "wall_ms": wall_ms,
        }
    finally:
        shutil.rmtree(tmp_dir, ignore_errors=True)


def verify_proofs_batch(
    items: list[tuple[dict[str, Any], str]],
    *,
    axiom_mode: str = "pure_init",
    submission_mode: str = "auto",
    unwrap_markdown: bool = True,
    use_leanchecker_fresh: bool = True,
    allow_shaped_partial: bool = False,
    prefix_cache: SharedOleanPrefixCache | None = None,
    verify_workers: int = 1,
    lean_threads: int = 2,
    lean_timeout_s: float = 12.0,
    leanchecker_timeout_s: float = 90.0,
    lean_memory_mb: int = 2048,
    deadline_monotonic: float | None = None,
    lean_bin: str | None = None,
    leanchecker_bin: str | None = None,
) -> tuple[list[dict[str, Any]], bool]:
    """Verify a batch of `(record, candidate_text)` with `.olean` caching, batched `leanchecker --fresh`,
    and strict intra-batch `deadline_monotonic` enforcement.

    Security & equivalence invariants:
      - Zero weakening: EVERY accepted candidate passes Layers 0-4 in its own isolated temp sandbox
        AND has its exact unmodified `.olean` checked by `leanchecker --fresh` (`RC=0`, `0 B` stderr).
      - Collision-free umbrella batching packs at most 1 candidate per `(module_id, namespace_key, theorem)`
        into each `SGQ4Umb_<L>` so `Init` is kernel-replayed once per layer instead of once per proof.
      - Fail-closed fallback: any umbrella compile or `leanchecker --fresh` failure isolates every
        candidate in that layer individually via `leanchecker --fresh` (zero false accepts or blames!).
      - Intra-batch `deadline_monotonic`: cancels unstarted work immediately and marks unverified items
        `ERR_BATCH_DEADLINE_EXCEEDED` (`verified=False`, `reward_bp=0`).
    """
    require_ok(axiom_mode in AXIOM_ALLOWLISTS, "ERR_INVALID_AXIOM_MODE", f"Unknown axiom_mode: {axiom_mode!r}")
    require_ok(type(lean_memory_mb) is int and 128 <= lean_memory_mb <= 16384, "ERR_INVALID_MEM_MB", "Invalid lean_memory_mb")
    require_ok(type(lean_threads) is int and 1 <= lean_threads <= 8, "ERR_INVALID_THREADS", "Invalid lean_threads")
    require_ok(
        allow_shaped_partial is False,
        "ERR_SHAPED_PARTIAL_FORBIDDEN",
        "Undocumented partial-reward loophole is disabled; broken proofs MUST score 0bp",
    )
    if not items:
        return [], False

    workers = max(1, min(16, int(verify_workers)))
    threads_per_lean = 1 if workers > 1 else max(1, int(lean_threads))

    def _deadline_fail(t_ref: float, detail: str = "Intra-batch deadline_monotonic exceeded") -> dict[str, Any]:
        return _make_fail_result(
            t_ref,
            "ERR_BATCH_DEADLINE_EXCEEDED",
            detail,
            axiom_mode=axiom_mode,
            use_leanchecker_fresh=use_leanchecker_fresh,
            timed_out=True,
        )

    # 1. Exact deterministic deduplication of identical `(record, candidate_text)` pairs in this batch
    key_to_uid: dict[tuple[str, str, str, str, str], int] = {}
    unique_items: list[tuple[dict[str, Any], str]] = []
    item_uids: list[int] = []
    for rec, cand in items:
        dedup_key = (
            sha256_text(str(rec["context_prefix"])),
            sha256_text(str(rec["statement_signature"])),
            str(rec["theorem_name"]),
            str(rec.get("qualified_name") or ""),
            str(cand),
        )
        uid = key_to_uid.get(dedup_key)
        if uid is None:
            uid = len(unique_items)
            key_to_uid[dedup_key] = uid
            unique_items.append((rec, cand))
        item_uids.append(uid)

    unique_results: list[dict[str, Any] | None] = [None] * len(unique_items)
    deadline_hit = False
    stage_dir = Path(tempfile.mkdtemp(prefix="sgq4_lc_stage_"))
    try:
        # Phase 1: Isolated per-candidate Layers 0-4 compile + `#print axioms`
        ready_map: dict[int, dict[str, Any]] = {}

        def _compile_uid(uid: int) -> tuple[int, dict[str, Any]]:
            rec, cand = unique_items[uid]
            t_start = time.monotonic()
            if deadline_monotonic is not None and t_start >= deadline_monotonic:
                return uid, {"ready_for_fresh": False, "deadline_hit": True, "result": _deadline_fail(t_start)}
            eff_lean_t = float(lean_timeout_s)
            if deadline_monotonic is not None:
                eff_lean_t = min(eff_lean_t, max(2.0, deadline_monotonic - t_start))
            st = _verify_proof_compile_stage(
                context_prefix=rec["context_prefix"],
                expected_statement_signature=rec["statement_signature"],
                theorem_name=rec["theorem_name"],
                candidate_text=cand,
                qualified_name=rec.get("qualified_name"),
                axiom_mode=axiom_mode,
                submission_mode=submission_mode,
                unwrap_markdown=unwrap_markdown,
                use_leanchecker_fresh=use_leanchecker_fresh,
                lean_timeout_s=eff_lean_t,
                lean_memory_mb=lean_memory_mb,
                lean_threads=threads_per_lean,
                lean_bin=lean_bin,
                leanchecker_bin=leanchecker_bin,
                prefix_cache=prefix_cache,
                module_name=f"SGQ4Cand_{uid}",
                preserve_olean_dir=stage_dir if use_leanchecker_fresh else None,
                isolate_namespace=f"_SGQ4Fresh_{uid}" if (use_leanchecker_fresh and prefix_cache is not None) else None,
            )
            return uid, st

        if workers == 1 or len(unique_items) <= 1:
            for uid in range(len(unique_items)):
                if deadline_monotonic is not None and time.monotonic() >= deadline_monotonic:
                    deadline_hit = True
                    unique_results[uid] = _deadline_fail(time.monotonic())
                    continue
                _, st = _compile_uid(uid)
                if st.get("deadline_hit"):
                    deadline_hit = True
                if st.get("ready_for_fresh"):
                    ready_map[uid] = st
                else:
                    unique_results[uid] = st["result"]
        else:
            pool = ThreadPoolExecutor(max_workers=min(workers, len(unique_items)))
            try:
                fut_to_uid: dict[Future[tuple[int, dict[str, Any]]], int] = {}
                for uid in range(len(unique_items)):
                    if deadline_monotonic is not None and time.monotonic() >= deadline_monotonic:
                        deadline_hit = True
                        unique_results[uid] = _deadline_fail(time.monotonic())
                        continue
                    fut_to_uid[pool.submit(_compile_uid, uid)] = uid
                pending: set[Future[tuple[int, dict[str, Any]]]] = set(fut_to_uid.keys())
                while pending:
                    if deadline_monotonic is not None and time.monotonic() >= deadline_monotonic:
                        deadline_hit = True
                        for pf in list(pending):
                            if pf.cancel():
                                pending.discard(pf)
                                u = fut_to_uid[pf]
                                unique_results[u] = _deadline_fail(time.monotonic())
                        if not pending:
                            break
                        # Wait bounded window for already-running lean subprocesses to finish/exit cleanly
                        done_set, pending = cf_wait(pending, timeout=max(2.0, float(lean_timeout_s) + 2.0))
                        for df in done_set:
                            u, st = df.result()
                            if st.get("ready_for_fresh"):
                                ready_map[u] = st
                            else:
                                unique_results[u] = st["result"]
                        for pf in list(pending):
                            u = fut_to_uid[pf]
                            unique_results[u] = _deadline_fail(time.monotonic())
                        break
                    done_set, pending = cf_wait(pending, timeout=0.5, return_when=FIRST_COMPLETED)
                    for df in done_set:
                        u, st = df.result()
                        if st.get("deadline_hit"):
                            deadline_hit = True
                        if st.get("ready_for_fresh"):
                            ready_map[u] = st
                        else:
                            unique_results[u] = st["result"]
            finally:
                pool.shutdown(wait=True, cancel_futures=True)

        # Phase 2: Collision-free batched `leanchecker --fresh` umbrella verification
        if use_leanchecker_fresh and ready_map:
            # Lock stage_dir read-only during `leanchecker --fresh`
            os.chmod(stage_dir, 0o555)
            sorted_ready_uids = sorted(ready_map.keys())
            layers: list[list[int]] = []
            layer_iso_mod_roots: list[dict[str, str]] = []
            layer_noniso_mods: list[set[str]] = []
            layer_mod_ns_tokens: list[dict[str, set[str]]] = []
            layer_used_thms: list[set[str]] = []

            for uid in sorted_ready_uids:
                rec, _cand = unique_items[uid]
                st_u = ready_map[uid]
                mod_key = str(rec.get("module_id") or rec.get("module") or sha256_text(rec["context_prefix"])[:16])
                ns_tokens = set(_extract_namespace_signature_best_effort(rec["context_prefix"]))
                thm_key = str(rec.get("qualified_name") or rec["theorem_name"])
                is_iso = bool(st_u.get("isolated_namespace"))
                c_root = str(st_u.get("chain_root") or "")
                placed = False
                for l_idx in range(len(layers)):
                    other_ns_tokens: set[str] = set()
                    for m_k, tok_set in layer_mod_ns_tokens[l_idx].items():
                        if m_k != mod_key:
                            other_ns_tokens.update(tok_set)
                    if is_iso and c_root:
                        # Diamond-safe isolated-namespace packing: all chained proofs from same module share `c_root`
                        # and declare distinct `_SGQ4Fresh_<uid>.<thm>` constants -> ZERO collisions -> 1 umbrella pass!
                        existing_root = layer_iso_mod_roots[l_idx].get(mod_key)
                        can_join = (
                            mod_key not in layer_noniso_mods[l_idx]
                            and ns_tokens.isdisjoint(other_ns_tokens)
                            and (existing_root is None or existing_root == c_root)
                        )
                        if can_join:
                            layers[l_idx].append(uid)
                            layer_iso_mod_roots[l_idx][mod_key] = c_root
                            layer_mod_ns_tokens[l_idx].setdefault(mod_key, set()).update(ns_tokens)
                            placed = True
                            break
                    else:
                        all_ns_tokens = set(other_ns_tokens)
                        all_ns_tokens.update(layer_mod_ns_tokens[l_idx].get(mod_key, set()))
                        can_join = (
                            mod_key not in layer_noniso_mods[l_idx]
                            and mod_key not in layer_iso_mod_roots[l_idx]
                            and ns_tokens.isdisjoint(all_ns_tokens)
                            and thm_key not in layer_used_thms[l_idx]
                        )
                        if can_join:
                            layers[l_idx].append(uid)
                            layer_noniso_mods[l_idx].add(mod_key)
                            layer_mod_ns_tokens[l_idx].setdefault(mod_key, set()).update(ns_tokens)
                            layer_used_thms[l_idx].add(thm_key)
                            placed = True
                            break
                if not placed:
                    layers.append([uid])
                    if is_iso and c_root:
                        layer_iso_mod_roots.append({mod_key: c_root})
                        layer_noniso_mods.append(set())
                        layer_used_thms.append(set())
                    else:
                        layer_iso_mod_roots.append({})
                        layer_noniso_mods.append({mod_key})
                        layer_used_thms.append({thm_key})
                    layer_mod_ns_tokens.append({mod_key: set(ns_tokens)})

            def _build_ok_result(uid: int, *, batched: bool) -> dict[str, Any]:
                st = ready_map[uid]
                ax_info = st["ax_info"]
                locked_sig = str(st["locked_sig"])
                wall_ms = int(round((time.monotonic() - float(st["t0"])) * 1000.0))
                return {
                    "schema": "sgq4_verify_result.v2",
                    "verified": True,
                    "error_code": "OK",
                    "error_detail": "",
                    "reward_bp": REWARD_BP_MAX,
                    "reward_rational": f"{REWARD_BP_MAX}/{REWARD_BP_MAX}",
                    "reward_score": 1.0,
                    "immutability_ok": True,
                    "static_ok": True,
                    "lean_compile_ok": True,
                    "axiom_ok": True,
                    "leanchecker_fresh_ran": True,
                    "leanchecker_fresh_ok": True,
                    "timed_out": False,
                    "axiom_mode": axiom_mode,
                    "axioms_used": ax_info["axioms_used"],
                    "zero_axioms": ax_info["zero_axioms"],
                    "printed_theorem_name": ax_info["printed_theorem_name"],
                    "statement_header_sha256": sha256_text(_normalize_statement_signature(locked_sig)[0]),
                    "prefix_cache_hit": bool(st["prefix_cache_hit"]),
                    "leanchecker_batched": bool(batched),
                    "compiler_feedback": "",
                    "wall_ms": wall_ms,
                }

            def _check_single_fresh(uid: int) -> tuple[int, dict[str, Any], bool]:
                st = ready_map[uid]
                t_now = time.monotonic()
                if deadline_monotonic is not None and t_now >= deadline_monotonic:
                    return uid, _deadline_fail(float(st["t0"]), "Deadline exceeded prior to leanchecker --fresh"), True
                eff_lc_t = float(leanchecker_timeout_s)
                if deadline_monotonic is not None:
                    eff_lc_t = min(eff_lc_t, max(5.0, deadline_monotonic - t_now))
                extra_paths = [str(stage_dir)]
                if prefix_cache is not None and prefix_cache.is_sealed:
                    extra_paths.append(str(prefix_cache.cache_dir))
                lc_tmp = tempfile.mkdtemp(prefix="sgq4_lc_one_")
                try:
                    env = _build_sandbox_env(
                        lc_tmp,
                        lean_bin_dir=str(Path(str(st["lb"])).parent),
                        extra_lean_paths=extra_paths,
                    )
                    lc_cmd = [str(st["lcb"]), "--fresh", str(st["module_name"])]
                    lc_rc, lc_out, lc_err, lc_to = _run_sandboxed_process(
                        lc_cmd,
                        cwd=lc_tmp,
                        env=env,
                        wall_timeout_s=eff_lc_t,
                        cpu_timeout_s=max(300, int(eff_lc_t) * 4),
                    )
                finally:
                    shutil.rmtree(lc_tmp, ignore_errors=True)
                ax_info = st["ax_info"]
                if lc_to:
                    return (
                        uid,
                        _make_fail_result(
                            float(st["t0"]),
                            "ERR_LEANCHECKER_TIMEOUT",
                            f"leanchecker --fresh exceeded timeout ({eff_lc_t:.1f}s)",
                            axiom_mode=axiom_mode,
                            use_leanchecker_fresh=True,
                            immutability_ok=True,
                            static_ok=True,
                            lean_ok=True,
                            axiom_ok=True,
                            timed_out=True,
                            axioms_used=ax_info["axioms_used"],
                            compiler_feedback=(lc_out + "\n" + lc_err).strip(),
                            prefix_cache_hit=bool(st["prefix_cache_hit"]),
                        ),
                        deadline_monotonic is not None and time.monotonic() >= deadline_monotonic,
                    )
                if lc_rc != 0 or lc_err.strip() != "":
                    return (
                        uid,
                        _make_fail_result(
                            float(st["t0"]),
                            "ERR_LEANCHECKER_FAIL",
                            f"leanchecker --fresh failed: rc={lc_rc} err={lc_err.strip()[:200]}",
                            axiom_mode=axiom_mode,
                            use_leanchecker_fresh=True,
                            immutability_ok=True,
                            static_ok=True,
                            lean_ok=True,
                            axiom_ok=True,
                            axioms_used=ax_info["axioms_used"],
                            compiler_feedback=(lc_out + "\n" + lc_err).strip(),
                            prefix_cache_hit=bool(st["prefix_cache_hit"]),
                        ),
                        False,
                    )
                return uid, _build_ok_result(uid, batched=False), False

            def _check_layer(layer_idx: int, layer_uids: list[int]) -> tuple[dict[int, dict[str, Any]], bool]:
                out_map: dict[int, dict[str, Any]] = {}
                hit_dl = False
                if len(layer_uids) == 1:
                    u, res, dl = _check_single_fresh(layer_uids[0])
                    out_map[u] = res
                    return out_map, dl

                t_now = time.monotonic()
                if deadline_monotonic is not None and t_now >= deadline_monotonic:
                    for u in layer_uids:
                        out_map[u] = _deadline_fail(float(ready_map[u]["t0"]), "Deadline exceeded prior to batch leanchecker --fresh")
                    return out_map, True

                first_st = ready_map[layer_uids[0]]
                lb_bin = str(first_st["lb"])
                lcb_bin = str(first_st["lcb"])
                extra_paths = [str(stage_dir)]
                if prefix_cache is not None and prefix_cache.is_sealed:
                    extra_paths.append(str(prefix_cache.cache_dir))

                umb_name = f"SGQ4Umb_{layer_idx}"
                umb_tmp = tempfile.mkdtemp(prefix="sgq4_lc_umb_")
                umb_ok = False
                try:
                    umb_src = Path(umb_tmp) / f"{umb_name}.lean"
                    umb_ol = Path(umb_tmp) / f"{umb_name}.olean"
                    imports_txt = "\n".join(f"import {ready_map[u]['module_name']}" for u in layer_uids) + "\n"
                    umb_src.write_text(imports_txt, encoding="utf-8")
                    env = _build_sandbox_env(
                        umb_tmp,
                        lean_bin_dir=str(Path(lb_bin).parent),
                        extra_lean_paths=extra_paths,
                    )
                    rem_comp = min(float(lean_timeout_s), max(3.0, deadline_monotonic - time.monotonic())) if deadline_monotonic is not None else float(lean_timeout_s)
                    c_rc, _c_out, _c_err, c_to = _run_sandboxed_process(
                        [lb_bin, "-j", "1", "-M", str(lean_memory_mb), "-R", umb_tmp, "-o", str(umb_ol), str(umb_src)],
                        cwd=umb_tmp,
                        env=env,
                        wall_timeout_s=rem_comp,
                        cpu_timeout_s=max(4, int(rem_comp) * 2),
                    )
                    if (not c_to) and c_rc == 0 and umb_ol.is_file():
                        t_lc0 = time.monotonic()
                        if deadline_monotonic is not None and t_lc0 >= deadline_monotonic:
                            hit_dl = True
                        else:
                            eff_lc_t = float(leanchecker_timeout_s)
                            if deadline_monotonic is not None:
                                eff_lc_t = min(eff_lc_t, max(5.0, deadline_monotonic - t_lc0))
                            lc_rc, _lc_out, lc_err, lc_to = _run_sandboxed_process(
                                [lcb_bin, "--fresh", umb_name],
                                cwd=umb_tmp,
                                env=env,
                                wall_timeout_s=eff_lc_t,
                                cpu_timeout_s=max(300, int(eff_lc_t) * 4),
                            )
                            if (not lc_to) and lc_rc == 0 and lc_err.strip() == "":
                                umb_ok = True
                            elif lc_to and deadline_monotonic is not None and time.monotonic() >= deadline_monotonic:
                                hit_dl = True
                finally:
                    shutil.rmtree(umb_tmp, ignore_errors=True)

                if umb_ok:
                    for u in layer_uids:
                        out_map[u] = _build_ok_result(u, batched=True)
                    return out_map, False

                # Fail-closed isolation fallback: verify every candidate in this layer individually!
                for u in layer_uids:
                    if hit_dl or (deadline_monotonic is not None and time.monotonic() >= deadline_monotonic):
                        hit_dl = True
                        out_map[u] = _deadline_fail(float(ready_map[u]["t0"]), "Deadline exceeded during leanchecker isolation fallback")
                        continue
                    _u, res, dl = _check_single_fresh(u)
                    out_map[u] = res
                    hit_dl = hit_dl or dl
                return out_map, hit_dl

            if workers == 1 or len(layers) <= 1:
                for l_idx, l_uids in enumerate(layers):
                    l_res, l_dl = _check_layer(l_idx, l_uids)
                    deadline_hit = deadline_hit or l_dl
                    for u, v in l_res.items():
                        unique_results[u] = v
            else:
                lc_pool = ThreadPoolExecutor(max_workers=min(workers, len(layers)))
                try:
                    lfut_map: dict[Future[tuple[dict[int, dict[str, Any]], bool]], list[int]] = {}
                    for l_idx, l_uids in enumerate(layers):
                        if deadline_monotonic is not None and time.monotonic() >= deadline_monotonic:
                            deadline_hit = True
                            for u in l_uids:
                                unique_results[u] = _deadline_fail(float(ready_map[u]["t0"]))
                            continue
                        lfut_map[lc_pool.submit(_check_layer, l_idx, l_uids)] = l_uids
                    lpending: set[Future[tuple[dict[int, dict[str, Any]], bool]]] = set(lfut_map.keys())
                    while lpending:
                        if deadline_monotonic is not None and time.monotonic() >= deadline_monotonic:
                            deadline_hit = True
                            for pf in list(lpending):
                                if pf.cancel():
                                    lpending.discard(pf)
                                    for u in lfut_map[pf]:
                                        unique_results[u] = _deadline_fail(float(ready_map[u]["t0"]))
                            if not lpending:
                                break
                            done_l, lpending = cf_wait(lpending, timeout=10.0)
                            for df in done_l:
                                l_res, l_dl = df.result()
                                deadline_hit = deadline_hit or l_dl
                                for u, v in l_res.items():
                                    unique_results[u] = v
                            for pf in list(lpending):
                                for u in lfut_map[pf]:
                                    unique_results[u] = _deadline_fail(float(ready_map[u]["t0"]))
                            break
                        done_l, lpending = cf_wait(lpending, timeout=0.5, return_when=FIRST_COMPLETED)
                        for df in done_l:
                            l_res, l_dl = df.result()
                            deadline_hit = deadline_hit or l_dl
                            for u, v in l_res.items():
                                unique_results[u] = v
                finally:
                    lc_pool.shutdown(wait=True, cancel_futures=True)

        # Fill any missing slot fail-closed
        for uid in range(len(unique_items)):
            if unique_results[uid] is None:
                deadline_hit = True
                unique_results[uid] = _deadline_fail(time.monotonic(), "Unfinished verification slot")
    finally:
        try:
            os.chmod(stage_dir, 0o700)
            for child in stage_dir.iterdir():
                try:
                    os.chmod(child, 0o600)
                except OSError:
                    pass
        except OSError:
            pass
        shutil.rmtree(stage_dir, ignore_errors=True)

    # Expand deduplicated verdicts back to full batch length (fresh dict copies!)
    out_verdicts: list[dict[str, Any]] = []
    for uid in item_uids:
        ver = unique_results[uid]
        require_ok(ver is not None, "ERR_BATCH_RESULT_MISSING", f"Missing verdict for uid={uid}")
        if ver is not None:
            copied = dict(ver)
            copied["axioms_used"] = list(ver.get("axioms_used", []))
            out_verdicts.append(copied)
    return out_verdicts, deadline_hit


# ---------------------------------------------------------------------------
# Deterministic TRL AsyncGRPOTrainer Reward Engine & Hardened Loopback Server
# ---------------------------------------------------------------------------


class SGQ4GRPORewardEngine:
    """Identical verifier engine exposed for TRL AsyncGRPOTrainer & evaluation."""

    def __init__(
        self,
        *,
        axiom_mode: str = "pure_init",
        use_leanchecker_fresh: bool = True,
        allow_shaped_partial: bool = False,
        lean_timeout_s: float = 20.0,
        leanchecker_timeout_s: float = 180.0,
        lean_memory_mb: int = 2048,
        max_workers: int = 1,
    ) -> None:
        require_ok(axiom_mode in AXIOM_ALLOWLISTS, "ERR_INVALID_AXIOM_MODE", f"Unknown axiom_mode: {axiom_mode!r}")
        require_ok(is_strict_int(max_workers) and 1 <= max_workers <= 16, "ERR_INVALID_WORKERS", "Invalid max_workers")
        require_ok(allow_shaped_partial is False, "ERR_SHAPED_PARTIAL_FORBIDDEN", "Partial-reward loophole disabled")
        self.axiom_mode = axiom_mode
        self.use_leanchecker_fresh = use_leanchecker_fresh
        self.allow_shaped_partial = False
        self.lean_timeout_s = lean_timeout_s
        self.leanchecker_timeout_s = leanchecker_timeout_s
        self.lean_memory_mb = lean_memory_mb
        self.max_workers = max_workers

    def score_record(self, record: dict[str, Any], completion: str, *, unwrap_markdown: bool = True) -> dict[str, Any]:
        return verify_proof(
            context_prefix=record["context_prefix"],
            expected_statement_signature=record["statement_signature"],
            theorem_name=record["theorem_name"],
            qualified_name=record.get("qualified_name"),
            candidate_text=completion,
            axiom_mode=self.axiom_mode,
            submission_mode="auto",
            unwrap_markdown=unwrap_markdown,
            use_leanchecker_fresh=self.use_leanchecker_fresh,
            allow_shaped_partial=False,
            lean_timeout_s=self.lean_timeout_s,
            leanchecker_timeout_s=self.leanchecker_timeout_s,
            lean_memory_mb=self.lean_memory_mb,
        )

    def score_batch(
        self,
        records: list[dict[str, Any]],
        completions: list[str],
        *,
        unwrap_markdown: bool = True,
    ) -> list[dict[str, Any]]:
        require_ok(len(records) == len(completions), "ERR_BATCH_LEN_MISMATCH", "records and completions length mismatch")
        if len(records) <= 1 or self.max_workers == 1:
            return [self.score_record(r, c, unwrap_markdown=unwrap_markdown) for r, c in zip(records, completions, strict=True)]
        with ThreadPoolExecutor(max_workers=min(self.max_workers, len(records))) as pool:
            futs = [
                pool.submit(self.score_record, r, c, unwrap_markdown=unwrap_markdown)
                for r, c in zip(records, completions, strict=True)
            ]
            return [f.result() for f in futs]

    def make_trl_reward_func(self) -> Callable[..., list[float]]:
        """Drop-in TRL `AsyncGRPOTrainer` reward callable derived from integer basis points."""

        def _trl_reward(
            prompts: list[str],
            completions: list[str],
            *,
            records: list[dict[str, Any]],
            **_kwargs: Any,
        ) -> list[float]:
            require_ok(len(prompts) == len(completions) == len(records), "ERR_TRL_BATCH_LEN", "Mismatched TRL batch sizes")
            verdicts = self.score_batch(records, completions, unwrap_markdown=True)
            return [float(v["reward_bp"]) / float(REWARD_BP_MAX) for v in verdicts]

        return _trl_reward


def create_loopback_reward_server(
    engine: SGQ4GRPORewardEngine,
    *,
    record_index: dict[str, dict[str, Any]],
    host: str = "127.0.0.1",
    port: int = 0,
    auth_token: str | None = None,
    socket_timeout_s: float = 10.0,
) -> ThreadingHTTPServer:
    """Create authenticated, record-indexed loopback-only HTTP JSON GRPO reward server (P0-2 + P2-9).

    Security invariants:
      - Refuses non-loopback bind (`host` MUST be `127.0.0.1` or `localhost`).
      - Requires `Authorization: Bearer <token>` on every request (constant-time `hmac.compare_digest`).
      - Resolves verification targets strictly by `req["record_id"]` against server-side frozen
        `record_index` (wire-supplied `context_prefix` / `record` is REJECTED fail-closed!).
      - Enforces per-connection socket read timeout (`socket_timeout_s`).
    """
    require_ok(host in ("127.0.0.1", "localhost"), "ERR_NON_LOOPBACK_BIND", f"Refusing non-loopback host {host!r}")
    require_ok(type(record_index) is dict and len(record_index) > 0, "ERR_RECORD_INDEX_EMPTY", "record_index must be a non-empty dict")
    token = auth_token if (type(auth_token) is str and len(auth_token) >= 16) else secrets.token_hex(32)
    frozen_index = {str(k): dict(v) for k, v in record_index.items()}

    class _Handler(BaseHTTPRequestHandler):
        def setup(self) -> None:
            super().setup()
            self.connection.settimeout(float(socket_timeout_s))

        def log_message(self, _fmt: str, *_args: Any) -> None:
            return

        def _send_json(self, status: int, obj: dict[str, Any]) -> None:
            payload = canonical_json_bytes(obj)
            self.send_response(status)
            self.send_header("Content-Type", "application/json")
            self.send_header("Content-Length", str(len(payload)))
            self.end_headers()
            self.wfile.write(payload)

        def do_POST(self) -> None:  # noqa: N802
            if self.path != "/verify":
                self._send_json(404, {"verified": False, "reward_bp": 0, "error_code": "ERR_NOT_FOUND"})
                return
            auth_hdr = self.headers.get("Authorization", "")
            expected_hdr = f"Bearer {token}"
            if not hmac.compare_digest(auth_hdr, expected_hdr):
                self._send_json(401, {"verified": False, "reward_bp": 0, "error_code": "ERR_UNAUTHORIZED"})
                return
            try:
                length = int(self.headers.get("Content-Length", "0"))
                require_ok(0 < length <= 8 * 1024 * 1024, "ERR_BODY_SIZE", f"Invalid request body size {length}")
                raw = self.rfile.read(length).decode("utf-8")
                req = loads_strict_json(raw)
                require_ok(type(req) is dict, "ERR_REQ_TYPE", "Request JSON must be object")
                require_ok(
                    "record" not in req and "context_prefix" not in req,
                    "ERR_RAW_CONTEXT_FORBIDDEN",
                    "Raw wire record/context_prefix is forbidden; supply immutable record_id only",
                )
                rec_id = req.get("record_id")
                require_ok(type(rec_id) is str and rec_id in frozen_index, "ERR_UNKNOWN_RECORD_ID", f"Unknown record_id: {rec_id!r}")
                comp = req.get("completion")
                require_ok(type(comp) is str, "ERR_COMPLETION_TYPE", "completion must be str")
                res = engine.score_record(
                    frozen_index[rec_id],
                    comp,
                    unwrap_markdown=bool(req.get("unwrap_markdown", True)),
                )
                self._send_json(200, res)
            except (SGQ4Error, KeyError, TypeError, ValueError, TimeoutError, OSError) as exc:
                code = exc.code if isinstance(exc, SGQ4Error) else "ERR_BAD_REQUEST"
                self._send_json(400, {"verified": False, "reward_bp": 0, "error_code": code, "error": str(exc)})

    server = ThreadingHTTPServer((host, port), _Handler)
    setattr(server, "auth_token", token)
    return server


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="EXP-SGQ4-V1 Hardened Anti-RCE Lean 4.36.0 Verifier")
    parser.add_argument("--selftest", action="store_true", help="Run fast built-in smoke check (including live leanchecker --fresh)")
    parser.add_argument("--axiom-mode", type=str, default="pure_init_strict", choices=sorted(AXIOM_ALLOWLISTS.keys()))
    args = parser.parse_args(argv)

    if args.selftest:
        res = verify_proof(
            context_prefix="",
            expected_statement_signature="theorem sgq4_smoke_add_comm (a b : Nat) : a + b = b + a",
            theorem_name="sgq4_smoke_add_comm",
            candidate_text=":= Nat.add_comm a b",
            axiom_mode=args.axiom_mode,
            use_leanchecker_fresh=True,
        )
        sys.stdout.write(dumps_pretty_json_lf(res))
        return 0 if res["verified"] is True else 1

    parser.print_help()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
