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
from concurrent.futures import ThreadPoolExecutor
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


def _build_sandbox_env(tmp_dir: str, *, lean_bin_dir: str | None = None) -> dict[str, str]:
    """Strict isolated sandbox environment: HOME=tmp_dir, XDG_*=tmp_dir, ZERO real $HOME or secrets (P0-2)."""
    path_parts = []
    if lean_bin_dir:
        path_parts.append(lean_bin_dir)
    path_parts.extend(["/usr/local/bin", "/usr/bin", "/bin"])
    return {
        "PATH": ":".join(path_parts),
        "HOME": tmp_dir,
        "XDG_CONFIG_HOME": tmp_dir,
        "XDG_CACHE_HOME": tmp_dir,
        "XDG_DATA_HOME": tmp_dir,
        "TMPDIR": tmp_dir,
        "LEAN_PATH": tmp_dir,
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
) -> dict[str, Any]:
    """End-to-end hardened verification + strict binary basis-points reward (`10000` iff verified else `0`).

    Closes P0-2, P1-4, P2-3, P2-4:
      - Audits BOTH `context_prefix` AND `proof_body` statically BEFORE invoking `lean`
      - Runs `lean` & `leanchecker --fresh` with isolated `HOME=tmp_dir` + `prlimit` (0 `preexec_fn`)
      - Zero partial-reward loophole (`allow_shaped_partial` defaults False; broken proofs score `0bp`)
      - Catches missing `.olean` cleanly via `_fail_result`
    """
    t0 = time.monotonic()
    require_ok(axiom_mode in AXIOM_ALLOWLISTS, "ERR_INVALID_AXIOM_MODE", f"Unknown axiom_mode: {axiom_mode!r}")
    require_ok(type(lean_memory_mb) is int and 128 <= lean_memory_mb <= 16384, "ERR_INVALID_MEM_MB", "Invalid lean_memory_mb")
    require_ok(type(lean_threads) is int and 1 <= lean_threads <= 8, "ERR_INVALID_THREADS", "Invalid lean_threads")
    # P1-4: Strictly refuse the undocumented 500bp partial-reward loophole!
    require_ok(
        allow_shaped_partial is False,
        "ERR_SHAPED_PARTIAL_FORBIDDEN",
        "Undocumented partial-reward loophole is disabled; broken proofs MUST score 0bp",
    )

    def _fail_result(
        code: str,
        detail: str,
        *,
        immutability_ok: bool = False,
        static_ok: bool = False,
        lean_ok: bool = False,
        axiom_ok: bool = False,
        leanchecker_ok: bool = False,
        timed_out: bool = False,
        axioms_used: list[str] | None = None,
        compiler_feedback: str = "",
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
            "compiler_feedback": compiler_feedback[:2000],
            "wall_ms": wall_ms,
        }

    # Layer 0 (P0-2): Static anti-RCE audit on `context_prefix` BEFORE touching `lean`!
    try:
        static_audit_context_prefix(context_prefix, axiom_mode=axiom_mode)
    except SGQ4Error as exc:
        return _fail_result(exc.code, exc.message)

    # Layer 1: Statement immutability & input hygiene
    try:
        locked_sig, proof_body = extract_and_check_immutability(
            expected_statement_signature,
            candidate_text,
            submission_mode=submission_mode,
            unwrap_markdown=unwrap_markdown,
        )
    except SGQ4Error as exc:
        return _fail_result(exc.code, exc.message)

    # Layer 2 (P0-2): Unanchored static anti-RCE & anti-reward-hack pre-filter on `proof_body`
    try:
        static_audit_proof_body(proof_body, axiom_mode=axiom_mode)
    except SGQ4Error as exc:
        return _fail_result(exc.code, exc.message, immutability_ok=True)

    # Layer 3: Isolated temp-dir sandbox `lean` compilation (HOME=tmp_dir, prlimit, 0 preexec_fn)
    try:
        lb, lcb = resolve_lean_binaries(lean_bin=lean_bin, leanchecker_bin=leanchecker_bin)
    except SGQ4Error as exc:
        return _fail_result(exc.code, exc.message, immutability_ok=True, static_ok=True)

    mod_name = "SGQ4VerifyTarget"
    sep = "\n" if proof_body.lstrip().startswith("|") else " "
    full_source = (
        f"{context_prefix}\n"
        f"{locked_sig}{sep}{proof_body}\n\n"
        f"#print axioms {theorem_name}\n"
    )
    if "\r" in full_source:
        return _fail_result("ERR_CRLF_REJECTED", "CR byte in assembled Lean source", immutability_ok=True, static_ok=True)

    tmp_dir = tempfile.mkdtemp(prefix="sgq4_ver_")
    try:
        src_path = Path(tmp_dir) / f"{mod_name}.lean"
        olean_path = Path(tmp_dir) / f"{mod_name}.olean"
        src_path.write_text(full_source, encoding="utf-8")
        env = _build_sandbox_env(tmp_dir, lean_bin_dir=str(Path(lb).parent))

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

        if timed_out:
            return _fail_result(
                "ERR_LEAN_TIMEOUT",
                f"lean exceeded wall timeout ({lean_timeout_s}s)",
                immutability_ok=True,
                static_ok=True,
                timed_out=True,
                compiler_feedback=combined_fb,
            )

        if rc != 0:
            if _is_lean_resource_exhausted(combined_fb):
                return _fail_result(
                    "ERR_LEAN_RESOURCE_LIMIT",
                    f"lean hit resource/heartbeat/recursion limit (RC={rc})",
                    immutability_ok=True,
                    static_ok=True,
                    compiler_feedback=combined_fb,
                )
            is_syn = _is_lean_syntax_error(combined_fb)
            return _fail_result(
                "ERR_LEAN_SYNTAX" if is_syn else "ERR_LEAN_TYPECHECK",
                f"lean exited with RC={rc}",
                immutability_ok=True,
                static_ok=True,
                compiler_feedback=combined_fb,
            )

        # Layer 4: Live `#print axioms` exact single-match verification
        try:
            ax_info = parse_print_axioms_output(
                out,
                expected_theorem_name=theorem_name,
                expected_qualified_name=qualified_name,
                axiom_mode=axiom_mode,
            )
        except SGQ4Error as exc:
            return _fail_result(
                exc.code,
                exc.message,
                immutability_ok=True,
                static_ok=True,
                lean_ok=True,
                compiler_feedback=combined_fb,
            )

        # Layer 5: Live `leanchecker --fresh` kernel check on `.olean`
        if not use_leanchecker_fresh:
            wall_ms = int(round((time.monotonic() - t0) * 1000.0))
            return {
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
                "compiler_feedback": combined_fb[:2000],
                "wall_ms": wall_ms,
            }

        # P2-3: Handle missing .olean cleanly via _fail_result (never uncaught exception)
        if not olean_path.is_file():
            return _fail_result(
                "ERR_OLEAN_MISSING",
                "lean did not produce .olean artifact",
                immutability_ok=True,
                static_ok=True,
                lean_ok=True,
                axiom_ok=True,
                axioms_used=ax_info["axioms_used"],
                compiler_feedback=combined_fb,
            )

        lc_cmd = [lcb, "--fresh", mod_name]
        lc_rc, lc_out, lc_err, lc_to = _run_sandboxed_process(
            lc_cmd,
            cwd=tmp_dir,
            env=env,
            wall_timeout_s=float(leanchecker_timeout_s),
            cpu_timeout_s=max(300, int(leanchecker_timeout_s) * 4),
        )
        if lc_to:
            return _fail_result(
                "ERR_LEANCHECKER_TIMEOUT",
                f"leanchecker --fresh exceeded timeout ({leanchecker_timeout_s}s)",
                immutability_ok=True,
                static_ok=True,
                lean_ok=True,
                axiom_ok=True,
                timed_out=True,
                axioms_used=ax_info["axioms_used"],
                compiler_feedback=(lc_out + "\n" + lc_err).strip(),
            )
        if lc_rc != 0 or lc_err.strip() != "":
            return _fail_result(
                "ERR_LEANCHECKER_FAIL",
                f"leanchecker --fresh failed: rc={lc_rc} err={lc_err.strip()[:200]}",
                immutability_ok=True,
                static_ok=True,
                lean_ok=True,
                axiom_ok=True,
                axioms_used=ax_info["axioms_used"],
                compiler_feedback=(lc_out + "\n" + lc_err).strip(),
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
            "compiler_feedback": "",
            "wall_ms": wall_ms,
        }
    finally:
        shutil.rmtree(tmp_dir, ignore_errors=True)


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
