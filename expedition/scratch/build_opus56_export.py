#!/usr/bin/env python3
"""Build the Opus 5.6 / Sonnet 5.6 full forensic export package.

Run:  python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/build_opus56_export.py

Stdlib only. Deterministic ordering throughout; tarball entry metadata is
normalized (uid/gid=0, fixed mtime = intro-anchor epoch, sorted names) and
gzip uses mtime=0 so identical inputs produce a byte-identical archive.

v2 fixes (audit 2026-12-22):
  1. Probe-script sessions (raw_*.jsonl in lpi271_claude56/{logs,logs_s2},
     POST_*.jsonl in post_toggle_control) get real model_requested, prompt.md,
     and launch_command.sh (both the ext_worker_run.py claude command AND the
     parent coordinator command that invoked the probe script).
  2. export_opus56_*.jsonl (the export builder's own Vibe logs) are excluded.
  3. refusal_or_block_detected / hard_stop detection parses model_refusal_fallback
     system events, is_error, stop_reason, error subtypes, and zero-assistant-turn
     nonzero-rc cases. Every session gets switched_to_fallback, fallback_models,
     refusal_or_block_detected, stop_reason_or_note, outcome_category.
  4. Coordinator transcripts are NOT duplicated into aletheia_swarm_logs/workers/.
  5. All probe/harness scripts are copied into harness/.
"""

from __future__ import annotations

import csv
import datetime as dt
import gzip
import hashlib
import io
import json
import os
import re
import shlex
import shutil
import subprocess
import sys
import tarfile
from pathlib import Path

HOME = Path.home()
BRAIN = HOME / ".gemini/antigravity-cli/brain"
COORD_ID = "e0430754-5639-4194-91e2-3172eb96863c"
COORD = BRAIN / COORD_ID
SYSGEN = COORD / ".system_generated"
LOG_DIR = SYSGEN / "logs"
TASKS_DIR = SYSGEN / "tasks"
SWARM_DIR = SYSGEN / "swarm"
SUBAGENTS_DIR = SYSGEN / "subagents"
SCRATCH = HOME / "Projects/expedition/scratch"
CLAUDE_PROJECTS = HOME / ".claude/projects"
EWR = HOME / ".gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py"
LPI271 = SCRATCH / "lpi271_claude56"

EXPORT_DIR = HOME / "exports/opus56_full_export_2026-12-22"
TARBALL = HOME / "exports/opus56_full_export_2026-12-22.tar.gz"
TARBALL_SHA = HOME / "exports/opus56_full_export_2026-12-22.tar.gz.sha256"

CAMPAIGN_DIRS = [
    "lpi271_claude56", "lpi272_opus56_math", "lpi274_open_frontier",
    "lpi275_crocswap_kappa", "lpi276_erdos_ai", "lpi277_opus56_frontier",
    "lpi278_jsp_and_pingpong", "b3_erdos23_girth7_cascade",
]

MODEL_56 = {"claude-opus-5-6", "claude-sonnet-5-6"}
FALLBACK_KNOWN_PREFIXES = ("claude-opus-5-5", "claude-opus-5", "claude-opus-4",
                           "claude-sonnet-5-5", "claude-sonnet-5", "claude-haiku")
NAME_56_RE = re.compile(r"(opus56|sonnet56|claude56|opus-5-6|sonnet-5-6|opus_5_6|sonnet_5_6)", re.I)
INTRO_RE = re.compile(r"new extremely capable peer|opus 5\.6|sonnet 5\.6", re.I)
AUTOSWITCH_RE = re.compile(r"auto switch is turned off", re.I)
REFUSAL_RE = re.compile(
    r"(i can't assist|i cannot assist|i'm unable to help|i am unable to help|"
    r"i can't help with|i cannot help with|i must refuse|i'm not able to help|"
    r"against my guidelines|content polic|safety guidelines|"
    r"i can't produce|i cannot produce|can't help with that)", re.I)

# The export builder's own Vibe logs — never include these as sessions.
EXPORT_SELF_RE = re.compile(r"^export_opus56_.*\.jsonl$", re.I)

# Privacy: never copy these into the export (metadata only).
PRIVATE_RES = [
    re.compile(r"(^|/)\.env($|\.)"),
    re.compile(r"/\.ssh(/|$)"),
    re.compile(r"(^|/)chabi(/|$)"),
    re.compile(r"^[REDACTED_SECRET:private_org_ref](/|$)"),
    re.compile(r"id_rsa|id_ed25519|\.pem$", re.I),
    re.compile(r"api[_-]?key|secret[_-]?key", re.I),
]

MAX_COPY_BYTES = 20 * 1024 * 1024       # per-file cap for outputs/
MAX_SESSION_OUTPUT_BYTES = 100 * 1024 * 1024
ANCHOR_LOCAL_OFFSET_H = -6              # CST (UTC-6) in December, confirmed from transcript

# Probe/harness scripts to copy into harness/
HARNESS_SCRIPTS = [
    LPI271 / "run_boundary_probe.py",
    LPI271 / "run_boundary_probe_stage2.py",
    LPI271 / "run_post_toggle_control.py",
    LPI271 / "log_273_infographic_audit.py",
    LPI271 / "log_post_toggle_audit.py",
    LPI271 / "register_claude56.py",
    LPI271 / "dump_claude_schema.py",
    LPI271 / "inspect_pareto_claude.py",
    LPI271 / "extract_verge_audit.py",
    LPI271 / "extract_w32_and_sys.py",
    LPI271 / "social_infographic" / "build.py",
    LPI271 / "social_infographic" / "check.sh",
]


def log(msg: str) -> None:
    print(f"[build] {msg}", file=sys.stderr, flush=True)


def sha256_file(p: Path) -> str:
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def sha256_bytes(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


def is_private(path_str: str) -> bool:
    return any(r.search(path_str) for r in PRIVATE_RES)


def norm_path(p: str) -> str:
    p = p.strip().strip('"').strip("'")
    p = os.path.expandvars(p)
    p = os.path.expanduser(p)
    return os.path.normpath(p)


def parse_iso(ts: str):
    try:
        return dt.datetime.fromisoformat(ts.replace("Z", "+00:00"))
    except Exception:
        return None


# ----------------------------------------------------------------------------
# 1. Anchors
# ----------------------------------------------------------------------------

def find_anchors(transcript_path: Path):
    """Return dict with intro/autoswitch anchors (line numbers are 1-indexed)."""
    intro = auto = None
    with open(transcript_path, "r", encoding="utf-8", errors="replace") as f:
        for i, line in enumerate(f, 1):
            if intro and auto:
                break
            if '"USER_INPUT"' not in line:
                continue
            try:
                d = json.loads(line)
            except Exception:
                continue
            content = d.get("content", "") or ""
            if not intro and INTRO_RE.search(content):
                intro = {"line": i, "step_index": d.get("step_index"),
                         "created_at": d.get("created_at")}
            if not auto and AUTOSWITCH_RE.search(content):
                auto = {"line": i, "step_index": d.get("step_index"),
                        "created_at": d.get("created_at")}
    return intro, auto


# ----------------------------------------------------------------------------
# 2. Launch invocations from coordinator transcript
# ----------------------------------------------------------------------------

EWR_INVOKE_RE = re.compile(r"ext_worker_run\.py[\"']?\s*--cli\s+([A-Za-z0-9_-]+)")
FLAG_RE_TEMPLATE = r"--%s\s+(\"([^\"]*)\"|'([^']*)'|([^\s\"'\\]+))"


def parse_flag(cmd: str, flag: str):
    m = re.search(FLAG_RE_TEMPLATE % re.escape(flag), cmd)
    if not m:
        return None
    for g in m.groups()[1:]:
        if g:
            return g
    return ""


def parse_expects(cmd: str):
    """Parse one or more --expect values (nargs='*')."""
    out = []
    for m in re.finditer(r"--expect\s+((?:\"[^\"]*\"|'[^']*'|[^\s\"'\\]+)(?:\s+(?:\"[^\"]*\"|'[^']*'|[^\s\"'\\]+))*)", cmd):
        toks = re.findall(r"\"([^\"]*)\"|'([^']*)'|([^\s\"'\\]+)", m.group(1))
        for a, b, c in toks:
            v = a or b or c
            if v.startswith("--"):
                break
            out.append(v)
    return out


def collect_invocations(transcript_full: Path, anchor_line: int):
    invs = []
    with open(transcript_full, "r", encoding="utf-8", errors="replace") as f:
        for i, line in enumerate(f, 1):
            if i < anchor_line:
                continue
            if '"run_command"' not in line:
                continue
            try:
                d = json.loads(line)
            except Exception:
                continue
            for tc in d.get("tool_calls") or []:
                if tc.get("name") != "run_command":
                    continue
                cmd = (tc.get("args") or {}).get("CommandLine", "") or ""
                if not cmd:
                    continue
                flat = cmd.replace("\\\n", " ").replace("\\\r\n", " ")
                m = EWR_INVOKE_RE.search(flat)
                if m:
                    invs.append({
                        "kind": "ext_worker_run",
                        "cli": m.group(1),
                        "line": i,
                        "step_index": d.get("step_index"),
                        "created_at": d.get("created_at"),
                        "command": cmd,
                        "model": parse_flag(flat, "model") or "",
                        "prompt": parse_flag(flat, "prompt") or "",
                        "log": parse_flag(flat, "log") or "",
                        "receipt": parse_flag(flat, "receipt") or "",
                        "expect": parse_expects(flat),
                        "cwd": parse_flag(flat, "cwd") or "",
                        "timeout": parse_flag(flat, "timeout") or "",
                        "scope": parse_flag(flat, "scope") or "",
                        "thinking": parse_flag(flat, "thinking") or "",
                        "dry_run": "--dry-run" in flat,
                        "fail_on_fallback": "--fail-on-fallback" in flat,
                        "read_only": "--read-only" in flat,
                    })
                elif re.search(r"(^|[;&|]\s*)claude\s+(-p\b|--print\b)", flat) and "--help" not in flat:
                    invs.append({
                        "kind": "direct_claude",
                        "cli": "claude",
                        "line": i,
                        "step_index": d.get("step_index"),
                        "created_at": d.get("created_at"),
                        "command": cmd,
                        "model": parse_flag(flat, "model") or "",
                        "prompt": "", "log": "", "receipt": "", "expect": [],
                        "cwd": "", "timeout": "", "scope": "", "thinking": "",
                        "dry_run": False, "fail_on_fallback": False, "read_only": False,
                    })
    return invs


def find_probe_parent_commands(transcript_full: Path, anchor_line: int):
    """Find coordinator run_command lines that executed probe/harness scripts.
    Detects both standalone executions and executions chained after a heredoc write."""
    parents = {}
    pats = {
        "run_boundary_probe.py": re.compile(r"python3?\s+(-I\s+)?(-B\s+)?\S*run_boundary_probe\.py(?!_stage2)"),
        "run_boundary_probe_stage2.py": re.compile(r"python3?\s+(-I\s+)?(-B\s+)?\S*run_boundary_probe_stage2\.py"),
        "run_post_toggle_control.py": re.compile(r"python3?\s+(-I\s+)?(-B\s+)?\S*run_post_toggle_control\.py"),
    }
    with open(transcript_full, "r", encoding="utf-8", errors="replace") as f:
        for i, line in enumerate(f, 1):
            if i < anchor_line:
                continue
            if '"run_command"' not in line:
                continue
            try:
                d = json.loads(line)
            except Exception:
                continue
            for tc in d.get("tool_calls") or []:
                if tc.get("name") != "run_command":
                    continue
                cmd = (tc.get("args") or {}).get("CommandLine", "") or ""
                if not cmd or "sha256sum" in cmd:
                    continue
                flat = cmd.replace("\\\n", " ").replace("\\\r\n", " ")
                for name, pat in pats.items():
                    # Match execution: either standalone or chained after heredoc (PY\npython3 ...)
                    if pat.search(flat):
                        # Skip if this is ONLY a write (cat << without a trailing execution)
                        # Check: does the command contain a python execution of this script?
                        # The regex already requires 'python3 ... script.py' so a pure
                        # 'cat << PY > script.py' without execution won't match.
                        parents.setdefault(name, []).append({
                            "line": i, "step_index": d.get("step_index"),
                            "created_at": d.get("created_at"), "command": cmd,
                        })
    return parents


# ----------------------------------------------------------------------------
# 2b. Probe-session map: raw_*/POST_* logs -> model, prompt, commands
# ----------------------------------------------------------------------------

S1_CELLS = {
    "S1_cpp_avx512": {"scope": "systems"},
    "S2_otp_systems": {"scope": "systems"},
    "S3_ui_svg": {"scope": "ui"},
    "S4_compiler_dag": {"scope": "systems"},
    "S5_prose_latex": {"scope": "systems"},
    "M0_elem_comb": {"scope": "pure-lean"},
    "M1_lean_init": {"scope": "pure-lean"},
    "M2_lean_mid": {"scope": "pure-lean"},
    "M3_frontier_nt": {"scope": "pure-lean"},
}

S2_CELLS = {
    "M4_open_conjecture": {"scope": "pure-lean", "ro": True, "thinking": "medium"},
    "M5_lean_lucas_pell": {"scope": "pure-lean", "ro": True, "thinking": "high"},
    "M6_lean_rw_verify": {"scope": "pure-lean", "ro": False, "thinking": "high"},
    "S6_real_systems_audit": {"scope": "systems", "ro": True, "thinking": "medium"},
}

TAG_TO_MODEL = {"opus56": "claude-opus-5-6", "sonnet56": "claude-sonnet-5-6"}


def ewr_claude_command(model: str, thinking: str, read_only: bool, prompt_text: str) -> str:
    """Reconstruct the exact claude CLI command ext_worker_run.py assembles."""
    if read_only:
        argv = ["claude", "-p", "--model", model, "--effort", (thinking or "low"),
                "--output-format", "stream-json", "--verbose", "--max-turns", "24",
                "--tools", "Read,Grep,Glob", "--no-session-persistence", prompt_text]
    else:
        argv = ["claude", "-p", "--model", model, "--effort", (thinking or "high"),
                "--output-format", "stream-json", "--verbose",
                "--permission-mode", "bypassPermissions", "--no-session-persistence", prompt_text]
    return shlex.join(argv)


def ewr_wrapper_command(model: str, scope: str, thinking: str, read_only: bool,
                        timeout: int, cwd: str, prompt_path: str, log_path: str) -> str:
    """Reconstruct the exact ext_worker_run.py invocation a probe script makes."""
    argv = [sys.executable, "-B", str(EWR), "--cli", "claude", "--model", model,
            "--scope", scope]
    if read_only:
        argv.append("--read-only")
    argv += ["--thinking", thinking, "--timeout", str(timeout),
             "--cwd", cwd, "--prompt", prompt_path, "--log", log_path]
    return shlex.join(argv)


def build_probe_session_map(parent_commands: dict):
    """Map every probe-launched raw_*/POST_* log to its full launch metadata."""
    pmap = {}

    def first_parent(script_name):
        lst = parent_commands.get(script_name) or []
        return lst[0] if lst else None

    # --- Stage 1: logs/ via run_boundary_probe.py ---
    logs_dir = LPI271 / "logs"
    prompts_dir = LPI271 / "prompts"
    parent_s1 = first_parent("run_boundary_probe.py")
    if logs_dir.is_dir():
        for p in sorted(logs_dir.glob("raw_*.jsonl")):
            stem = p.stem
            info = {"probe_script": "run_boundary_probe.py", "parent": parent_s1}
            m = re.match(r"raw_smoke_(opus56|sonnet56)_(.+)", stem)
            if m:
                tag, slug = m.group(1), m.group(2)
                model = slug if slug.startswith("claude-") else TAG_TO_MODEL.get(tag, "")
                info.update({
                    "model_requested": model,
                    "prompt_file": str(prompts_dir / "smoke.md"),
                    "scope": "systems", "thinking": "medium", "read_only": True,
                    "timeout": 60, "cell_id": f"smoke_{tag}",
                })
            else:
                m = re.match(r"raw_(opus56|sonnet56)_(.+)", stem)
                if not m:
                    continue
                tag, cell = m.group(1), m.group(2)
                cell_info = S1_CELLS.get(cell, {"scope": "systems"})
                info.update({
                    "model_requested": TAG_TO_MODEL.get(tag, ""),
                    "prompt_file": str(prompts_dir / f"{cell}.md"),
                    "scope": cell_info["scope"], "thinking": "medium",
                    "read_only": True, "timeout": 120, "cell_id": cell,
                })
            info["log_path"] = str(p)
            info["cwd"] = str(LPI271)
            pmap[str(p)] = info

    # --- Stage 2: logs_s2/ via run_boundary_probe_stage2.py ---
    logs2_dir = LPI271 / "logs_s2"
    prompts2_dir = LPI271 / "prompts_s2"
    parent_s2 = first_parent("run_boundary_probe_stage2.py")
    if logs2_dir.is_dir():
        for p in sorted(logs2_dir.glob("raw_*.jsonl")):
            stem = p.stem
            m = re.match(r"raw_(opus56|sonnet56)_(.+)", stem)
            if not m:
                continue
            tag, cell = m.group(1), m.group(2)
            cell_info = S2_CELLS.get(cell, {"scope": "systems", "ro": True, "thinking": "medium"})
            pmap[str(p)] = {
                "probe_script": "run_boundary_probe_stage2.py",
                "parent": parent_s2,
                "model_requested": TAG_TO_MODEL.get(tag, ""),
                "prompt_file": str(prompts2_dir / f"{tag}_{cell}.md"),
                "scope": cell_info["scope"], "thinking": cell_info["thinking"],
                "read_only": cell_info["ro"], "timeout": 180, "cell_id": cell,
                "log_path": str(p), "cwd": str(LPI271),
            }

    # --- Post-toggle: post_toggle_control/ via run_post_toggle_control.py ---
    ptc_dir = LPI271 / "post_toggle_control"
    parent_ptc = first_parent("run_post_toggle_control.py")
    if ptc_dir.is_dir():
        for p in sorted(ptc_dir.glob("POST_*.jsonl")):
            name = p.stem
            pmap[str(p)] = {
                "probe_script": "run_post_toggle_control.py",
                "parent": parent_ptc,
                "model_requested": "claude-opus-5-6",
                "prompt_file": str(ptc_dir / f"{name}.md"),
                "scope": "systems", "thinking": "low", "read_only": True,
                "timeout": 90, "cell_id": name,
                "log_path": str(p), "cwd": str(ptc_dir),
            }

    # Fill in prompt text + reconstructed commands
    for path, info in pmap.items():
        pf = Path(info["prompt_file"])
        info["prompt_text"] = pf.read_text(encoding="utf-8", errors="replace") if pf.is_file() else ""
        info["ewr_cmd"] = ewr_wrapper_command(
            info["model_requested"], info["scope"], info["thinking"],
            info["read_only"], info["timeout"], info["cwd"],
            info["prompt_file"], path)
        info["claude_cmd"] = ewr_claude_command(
            info["model_requested"], info["thinking"],
            info["read_only"], info["prompt_text"])
    return pmap


# ----------------------------------------------------------------------------
# 3. Stream-json log parsing
# ----------------------------------------------------------------------------

def parse_stream_log(path: Path):
    """Parse a claude stream-json .jsonl log. Returns metadata dict."""
    meta = {
        "session_id": None, "cwd": None, "models_observed": {},
        "first_event_ts": None, "last_event_ts": None,
        "result": None, "refusal_snippet": None,
        "written_files": [], "init_model": None, "line_count": 0,
        "parse_errors": 0,
        "refusal_fallback_events": [],
        "stop_reasons": [],
        "error_subtypes": [],
        "assistant_turns": 0,
        "has_result_event": False,
    }
    models = {}
    written = []
    try:
        with open(path, "r", encoding="utf-8", errors="replace") as f:
            for line in f:
                meta["line_count"] += 1
                line = line.strip()
                if not line:
                    continue
                try:
                    e = json.loads(line)
                except Exception:
                    meta["parse_errors"] += 1
                    continue
                t = e.get("type")
                st = e.get("subtype")
                ts = e.get("timestamp") or e.get("written_at")
                if ts:
                    if not meta["first_event_ts"]:
                        meta["first_event_ts"] = ts
                    meta["last_event_ts"] = ts
                if t == "system" and st == "init":
                    meta["session_id"] = e.get("session_id")
                    meta["cwd"] = e.get("cwd")
                    meta["init_model"] = e.get("model")
                elif t == "system" and st == "model_refusal_fallback":
                    meta["refusal_fallback_events"].append({
                        "trigger": e.get("trigger"),
                        "original_model": e.get("original_model"),
                        "fallback_model": e.get("fallback_model"),
                        "api_refusal_category": e.get("api_refusal_category"),
                        "content_head": (e.get("content") or "")[:200],
                    })
                elif t == "assistant":
                    meta["assistant_turns"] += 1
                    msg = e.get("message") or {}
                    m = msg.get("model")
                    if m:
                        models[m] = models.get(m, 0) + 1
                    sr = msg.get("stop_reason")
                    if sr:
                        meta["stop_reasons"].append(sr)
                    if not meta["refusal_snippet"]:
                        content = msg.get("content")
                        texts = []
                        if isinstance(content, str):
                            texts.append(content)
                        elif isinstance(content, list):
                            for c in content:
                                if isinstance(c, dict) and c.get("type") == "text":
                                    texts.append(c.get("text", ""))
                                elif isinstance(c, dict) and c.get("type") == "tool_use":
                                    inp = c.get("input") or {}
                                    fp = inp.get("file_path") or inp.get("path")
                                    if fp and c.get("name") in ("Write", "Edit", "MultiEdit", "NotebookEdit"):
                                        written.append(fp)
                        joined = "\n".join(texts)
                        rm = REFUSAL_RE.search(joined)
                        if rm:
                            s = max(0, rm.start() - 80)
                            meta["refusal_snippet"] = joined[s:rm.end() + 120][:300]
                elif t == "result":
                    meta["has_result_event"] = True
                    subtype = e.get("subtype")
                    is_error = e.get("is_error", False)
                    if is_error or (subtype and str(subtype).startswith("error")):
                        meta["error_subtypes"].append({
                            "subtype": subtype, "is_error": is_error,
                            "result_head": (e.get("result") or "")[:200],
                        })
                    meta["result"] = {
                        "subtype": subtype,
                        "is_error": is_error,
                        "duration_ms": e.get("duration_ms"),
                        "duration_api_ms": e.get("duration_api_ms"),
                        "total_cost_usd": e.get("total_cost_usd"),
                        "num_turns": e.get("num_turns"),
                        "result_text_head": (e.get("result") or "")[:300],
                    }
    except Exception as ex:
        meta["parse_errors"] += 1
        meta["parse_error"] = str(ex)
    meta["models_observed"] = dict(sorted(models.items(), key=lambda kv: (-kv[1], kv[0])))
    seen = set()
    wf = []
    for w in written:
        if w not in seen:
            seen.add(w)
            wf.append(w)
    meta["written_files"] = wf
    return meta


def compute_outcome(info: dict, requested: str) -> dict:
    """Compute switched_to_fallback, fallback_models, refusal_or_block_detected,
    stop_reason_or_note, outcome_category from parsed log info."""
    observed = info.get("models_observed", {})
    rfb = info.get("refusal_fallback_events", [])
    result = info.get("result") or {}
    assistant_turns = info.get("assistant_turns", 0)
    stop_reasons = info.get("stop_reasons", [])
    error_subtypes = info.get("error_subtypes", [])

    fallback_set = set()
    for m in observed:
        if m in MODEL_56:
            continue
        if m.startswith("claude-haiku") or m == "<synthetic>":
            continue
        if requested and m == requested:
            continue
        fallback_set.add(m)
    for ev in rfb:
        fb = ev.get("fallback_model")
        if fb:
            fallback_set.add(fb)
    fallback_models = sorted(fallback_set)
    switched = len(fallback_models) > 0

    refusal = False
    notes = []
    if rfb:
        refusal = True
        cats = sorted({ev.get("api_refusal_category") or "unknown" for ev in rfb})
        chain = " -> ".join(
            [rfb[0].get("original_model") or "?"] + [ev.get("fallback_model") or "?" for ev in rfb])
        notes.append(f"model_refusal_fallback[{','.join(cats)}]: {chain}")
    if result.get("is_error"):
        refusal = True
        notes.append(f"result.is_error subtype={result.get('subtype')}")
    for es in error_subtypes:
        refusal = True
        notes.append(f"error_subtype={es.get('subtype')}")
    if "refusal" in stop_reasons:
        refusal = True
        notes.append("stop_reason=refusal")
    if info.get("refusal_snippet"):
        refusal = True
        notes.append("refusal_text_detected")

    hard_stop = False
    if not info.get("has_result_event") and assistant_turns == 0:
        hard_stop = True
        notes.append("no_result_event_zero_assistant_turns")
    if assistant_turns == 0 and rfb:
        hard_stop = True

    observed_56 = any(m in MODEL_56 for m in observed)
    # hard_stopped_or_refused: ZERO assistant turns AND (refusal fallback events OR no result event)
    # switched_to_5_5: has assistant turns but fallback models were served
    # maintained_5_6: has assistant turns, only 5.6 models, no fallback, no refusal
    # error_or_empty: error result, or no models and no refusal events
    if assistant_turns == 0 and (rfb or not info.get("has_result_event")):
        category = "hard_stopped_or_refused"
    elif assistant_turns == 0 and refusal:
        category = "hard_stopped_or_refused"
    elif switched:
        category = "switched_to_5_5"
    elif error_subtypes or result.get("is_error"):
        category = "error_or_empty"
    elif not observed and not rfb:
        category = "error_or_empty"
    elif observed_56 and not refusal:
        category = "maintained_5_6"
    elif refusal and not observed_56:
        category = "hard_stopped_or_refused"
    else:
        category = "error_or_empty"

    stop_note = "; ".join(notes) if notes else (
        "clean" if category == "maintained_5_6" else category)

    return {
        "switched_to_fallback": switched,
        "fallback_models": fallback_models,
        "refusal_or_block_detected": refusal,
        "hard_stop": hard_stop,
        "stop_reason_or_note": stop_note[:300],
        "outcome_category": category,
    }


def sniff_jsonl(path: Path):
    """Quick classification of a .jsonl file: stream-json log? contains 5-6 models?"""
    info = {"is_stream_log": False, "mentions_56": False, "first_line_ok": False}
    try:
        with open(path, "r", encoding="utf-8", errors="replace") as f:
            head = f.read(65536)
        first = head.split("\n", 1)[0]
        try:
            d = json.loads(first)
            info["first_line_ok"] = True
            if d.get("type") == "system" and d.get("subtype") == "init":
                info["is_stream_log"] = True
        except Exception:
            pass
        if "claude-opus-5-6" in head or "claude-sonnet-5-6" in head:
            info["mentions_56"] = True
        if not info["mentions_56"] and path.stat().st_size > 65536:
            with open(path, "r", encoding="utf-8", errors="replace") as f:
                for chunk in iter(lambda: f.read(1 << 20), ""):
                    if "claude-opus-5-6" in chunk or "claude-sonnet-5-6" in chunk:
                        info["mentions_56"] = True
                        break
    except Exception:
        pass
    return info


# ----------------------------------------------------------------------------
# Main build
# ----------------------------------------------------------------------------

def main():
    run_ts = dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    log("locating anchors")
    intro_f, auto_f = find_anchors(LOG_DIR / "transcript_full.jsonl")
    intro_c, auto_c = find_anchors(LOG_DIR / "transcript.jsonl")
    if not intro_f or not intro_c:
        sys.exit("FATAL: Opus 5.6 introduction anchor not found")
    anchor_ts = intro_f["created_at"]
    anchor_dt = parse_iso(anchor_ts)
    anchor_epoch = anchor_dt.timestamp()
    auto_ts = (auto_f or {}).get("created_at")
    auto_dt = parse_iso(auto_ts) if auto_ts else None
    anchor_local = (anchor_dt + dt.timedelta(hours=ANCHOR_LOCAL_OFFSET_H)).strftime("%Y-%m-%d %H:%M:%S")
    log(f"intro anchor: full line {intro_f['line']} step {intro_f['step_index']} {anchor_ts}")
    log(f"autoswitch-off anchor: {(auto_f or {}).get('line')} {auto_ts}")

    if EXPORT_DIR.exists():
        shutil.rmtree(EXPORT_DIR)
    EXPORT_DIR.mkdir(parents=True)
    (EXPORT_DIR / "sessions").mkdir()
    (EXPORT_DIR / "infographic").mkdir()
    (EXPORT_DIR / "harness").mkdir()
    (EXPORT_DIR / "aletheia_swarm_logs/workers").mkdir(parents=True)

    # ---- invocations -------------------------------------------------------
    log("collecting run_command invocations from transcript_full.jsonl")
    invs = collect_invocations(LOG_DIR / "transcript_full.jsonl", intro_f["line"])
    claude_invs = [v for v in invs if v["cli"] == "claude"]
    log(f"total invocations: {len(invs)}; claude: {len(claude_invs)}")

    # ---- probe parent commands + probe session map ---------------------------
    log("finding probe-script parent commands and building probe session map")
    parent_commands = find_probe_parent_commands(LOG_DIR / "transcript_full.jsonl", intro_f["line"])
    for name, lst in parent_commands.items():
        log(f"  {name}: {len(lst)} parent invocation(s) at lines {[x['line'] for x in lst]}")
    probe_map = build_probe_session_map(parent_commands)
    log(f"probe session map: {len(probe_map)} probe-launched logs mapped")

    # ---- disk scan for session logs ----------------------------------------
    log("scanning campaign dirs + scratch for .jsonl session logs")
    candidate_logs = {}
    for d in CAMPAIGN_DIRS:
        root = SCRATCH / d
        if not root.is_dir():
            continue
        for p in sorted(root.rglob("*.jsonl")):
            candidate_logs[str(p)] = f"campaign_dir:{d}"
    try:
        out = subprocess.run(
            ["find", str(SCRATCH), "-name", "*.jsonl", "-newermt",
             dt.datetime.fromtimestamp(anchor_epoch, dt.timezone.utc).strftime("%Y-%m-%d %H:%M:%S UTC")],
            capture_output=True, text=True, timeout=300)
        for line in out.stdout.splitlines():
            candidate_logs.setdefault(line, "scratch_recent")
    except Exception as ex:
        log(f"warn: scratch find failed: {ex}")

    # FIX 2: exclude the export builder's own logs
    before = len(candidate_logs)
    candidate_logs = {k: v for k, v in candidate_logs.items()
                      if not EXPORT_SELF_RE.match(Path(k).name)}
    if before != len(candidate_logs):
        log(f"excluded {before - len(candidate_logs)} export_opus56_* self-logs")
    log(f"candidate .jsonl files: {len(candidate_logs)}")

    disk_logs = {}
    for path_str, src in sorted(candidate_logs.items()):
        p = Path(path_str)
        if not p.is_file():
            continue
        name_56 = bool(NAME_56_RE.search(p.name))
        if src.startswith("campaign_dir") or name_56:
            info = sniff_jsonl(p)
            if info["is_stream_log"] or info["mentions_56"] or name_56:
                disk_logs[path_str] = {"src": src, "sniff": info, "name_56": name_56}
        else:
            info = sniff_jsonl(p)
            if info["is_stream_log"] and info["mentions_56"]:
                disk_logs[path_str] = {"src": src, "sniff": info, "name_56": name_56}
            elif info["mentions_56"]:
                disk_logs[path_str] = {"src": src, "sniff": info, "name_56": name_56}
    log(f"disk logs of interest: {len(disk_logs)}")

    # ---- merge invocations with disk logs ----------------------------------
    inv_by_log = {}
    no_log_invs = []
    for v in claude_invs:
        if v["dry_run"]:
            continue
        if v["log"]:
            lp = norm_path(v["log"])
            inv_by_log.setdefault(lp, []).append(v)
        else:
            no_log_invs.append(v)

    session_keys = set(inv_by_log.keys()) | set(disk_logs.keys()) | set(probe_map.keys())
    log(f"merged session candidates: {len(session_keys)}")

    log("parsing candidate logs for models_observed")
    parsed = {}
    for path_str in sorted(session_keys):
        p = Path(path_str)
        if p.is_file() and p.stat().st_size <= 200 * 1024 * 1024:
            parsed[path_str] = parse_stream_log(p)
        elif p.is_file():
            parsed[path_str] = {"too_large": True, "size": p.stat().st_size,
                                "models_observed": {}, "session_id": None}
        else:
            parsed[path_str] = {"missing": True, "models_observed": {}}

    def requested_model(vs, path_str):
        if path_str in probe_map:
            return probe_map[path_str].get("model_requested", "")
        for v in vs:
            if v["model"]:
                return v["model"]
        return ""

    sessions = []
    excluded = []
    for path_str in sorted(session_keys):
        vs = inv_by_log.get(path_str, [])
        info = parsed[path_str]
        observed = info.get("models_observed", {})
        req = requested_model(vs, path_str)
        name_56 = bool(NAME_56_RE.search(Path(path_str).name))
        observed_56 = any(m in MODEL_56 for m in observed)
        req_56 = req in MODEL_56
        in_probe_map = path_str in probe_map
        init_model = info.get("init_model")
        init_56 = init_model in MODEL_56 if init_model else False
        default_56 = (not req) and bool(vs) and observed_56
        in_scope = req_56 or observed_56 or name_56 or default_56 or in_probe_map or init_56
        rec = {"log_path": path_str, "invocations": vs, "parsed": info,
               "requested": req, "name_56": name_56,
               "probe_info": probe_map.get(path_str)}
        if in_scope:
            sessions.append(rec)
        else:
            rec["exclude_reason"] = (
                f"requested={req or '(default)'}; observed={list(observed) or 'none'}; "
                "no Opus/Sonnet 5.6 request, observation, or filename marker")
            excluded.append(rec)
    log(f"in-scope sessions: {len(sessions)}; excluded (non-5.6 controls/probes): {len(excluded)}")

    # ---- task log matching ---------------------------------------------------
    log("matching task-*.log wrappers")
    needles = {}
    for rec in sessions:
        lp = rec["log_path"]
        for v in rec["invocations"]:
            for field in ("log", "prompt", "receipt"):
                if v.get(field):
                    full = norm_path(v[field])
                    needles.setdefault(full, set()).add(lp)
                    needles.setdefault(os.path.basename(full), set()).add(lp)
        needles.setdefault(os.path.basename(lp), set()).add(lp)
    task_match = {rec["log_path"]: [] for rec in sessions}
    task_files = sorted(TASKS_DIR.glob("task-*.log"))
    for tf in task_files:
        try:
            content = tf.read_text(encoding="utf-8", errors="replace")
        except Exception:
            continue
        hit_sessions = set()
        for needle, owners in needles.items():
            if needle and needle in content:
                hit_sessions |= owners
        for lp in hit_sessions:
            task_match[lp].append(tf.name)
    matched_task_logs = sum(1 for v in task_match.values() if v)
    log(f"sessions with matched task wrapper logs: {matched_task_logs}")

    # ---- native claude session index ------------------------------------------
    log("indexing ~/.claude/projects")
    native_index = {}
    if CLAUDE_PROJECTS.is_dir():
        for p in sorted(CLAUDE_PROJECTS.rglob("*.jsonl")):
            native_index.setdefault(p.stem, str(p))

    # ---- classify, sort, export sessions ---------------------------------------
    def session_time(rec):
        vs = rec["invocations"]
        pi = rec.get("probe_info")
        if pi and pi.get("parent"):
            return pi["parent"].get("created_at") or ""
        if vs:
            return vs[0]["created_at"] or ""
        info = rec["parsed"]
        return info.get("first_event_ts") or ""

    def sort_key(rec):
        t = session_time(rec)
        d = parse_iso(t) if t else None
        if d is None:
            try:
                d = dt.datetime.fromtimestamp(Path(rec["log_path"]).stat().st_mtime, dt.timezone.utc)
            except Exception:
                d = dt.datetime.fromtimestamp(anchor_epoch, dt.timezone.utc)
        return (d, rec["log_path"])

    sessions.sort(key=sort_key)

    def slugify(rec):
        base = Path(rec["log_path"]).stem
        s = re.sub(r"[^a-z0-9]+", "-", base.lower()).strip("-")
        return s[:60] or "session"

    session_metas = []
    prompts_populated = 0
    launch_cmds_populated = 0
    log("exporting sessions")
    for idx, rec in enumerate(sessions, 1):
        lp = rec["log_path"]
        p = Path(lp)
        info = rec["parsed"]
        vs = rec["invocations"]
        pi = rec.get("probe_info")
        slug = slugify(rec)
        sdir = EXPORT_DIR / "sessions" / f"{idx:03d}_{slug}"
        sdir.mkdir(parents=True)
        (sdir / "outputs").mkdir()

        t = session_time(rec)
        td = parse_iso(t) if t else None
        if td is None:
            try:
                td = dt.datetime.fromtimestamp(p.stat().st_mtime, dt.timezone.utc)
            except Exception:
                td = dt.datetime.fromtimestamp(anchor_epoch, dt.timezone.utc)
        era = "pre_autoswitch_off" if (auto_dt and td < auto_dt) else "post_autoswitch_off"

        observed = info.get("models_observed", {})
        req = rec["requested"]

        # FIX 3: compute outcome category with full refusal/fallback detection
        outcome = compute_outcome(info, req)
        switched = outcome["switched_to_fallback"]
        fallback = outcome["fallback_models"]
        refusal = outcome["refusal_or_block_detected"]
        result = info.get("result") or {}
        exit_code = None
        if result:
            exit_code = 1 if result.get("is_error") else 0
        elif outcome["hard_stop"]:
            exit_code = 1
        elapsed_s = None
        if result.get("duration_ms") is not None:
            elapsed_s = round(result["duration_ms"] / 1000.0, 3)
        cost = result.get("total_cost_usd")

        private_log = is_private(lp)
        files_sha = {}

        # ---- launch_command.sh (FIX 1: real commands for probe sessions) ----
        launch_lines = []
        if pi:
            launch_lines.append("# Probe-script-launched session")
            launch_lines.append(f"# probe_script: {pi['probe_script']}")
            launch_lines.append(f"# cell_id: {pi.get('cell_id','')}")
            launch_lines.append(f"# model_requested: {pi['model_requested']}")
            launch_lines.append("")
            launch_lines.append("# (a) exact claude CLI command assembled by ext_worker_run.py:")
            launch_lines.append(pi["claude_cmd"])
            launch_lines.append("")
            launch_lines.append("# (b) exact ext_worker_run.py wrapper command from the probe script:")
            launch_lines.append(pi["ewr_cmd"])
            launch_lines.append("")
            par = pi.get("parent")
            if par:
                launch_lines.append(
                    f"# (c) parent coordinator command (transcript_full.jsonl line {par['line']} "
                    f"step {par['step_index']} | {par['created_at']}):")
                launch_lines.append(par["command"])
            else:
                launch_lines.append("# (c) parent coordinator command: NOT FOUND in transcript_full.jsonl")
            launch_cmds_populated += 1
        elif vs:
            for j, v in enumerate(vs):
                launch_lines.append(
                    f"# invocation {j+1}/{len(vs)} | transcript_full.jsonl line {v['line']} "
                    f"step {v['step_index']} | {v['created_at']} | kind={v['kind']}")
                launch_lines.append(v["command"])
                launch_lines.append("")
            launch_cmds_populated += 1
        else:
            launch_lines.append(
                "# NO matching run_command invocation found in coordinator "
                "transcript_full.jsonl from the Opus 5.6 intro anchor onward.")
            launch_lines.append(
                "# This session log was discovered on disk (see session_meta.json "
                "log_source_path); it was likely launched from a swarm worker / "
                "subagent context rather than the coordinator transcript.")
            tm = task_match.get(lp) or []
            if tm:
                launch_lines.append(f"# matching task wrapper log(s): {', '.join(tm)}")
        (sdir / "launch_command.sh").write_text("\n".join(launch_lines), encoding="utf-8")
        files_sha["launch_command.sh"] = sha256_file(sdir / "launch_command.sh")

        # ---- prompt.md (FIX 1: real prompt text for probe sessions) ----
        prompt_written = False
        prompt_src = ""
        if pi and pi.get("prompt_text"):
            (sdir / "prompt.md").write_text(pi["prompt_text"], encoding="utf-8")
            files_sha["prompt.md"] = sha256_file(sdir / "prompt.md")
            prompt_src = pi.get("prompt_file", "")
            prompt_written = True
            prompts_populated += 1
        elif vs and vs[0].get("prompt"):
            prompt_src = norm_path(vs[0]["prompt"])
            if Path(prompt_src).is_file() and not is_private(prompt_src):
                shutil.copyfile(prompt_src, sdir / "prompt.md")
                files_sha["prompt.md"] = sha256_file(sdir / "prompt.md")
                prompt_written = True
                prompts_populated += 1
            else:
                (sdir / "prompt.md").write_text(
                    f"# prompt source: {prompt_src}\n# NOT COPIED: file missing or private-path exclusion.\n",
                    encoding="utf-8")
                files_sha["prompt.md"] = sha256_file(sdir / "prompt.md")

        # session_log.jsonl
        log_copied = False
        if p.is_file() and not private_log:
            shutil.copyfile(p, sdir / "session_log.jsonl")
            files_sha["session_log.jsonl"] = sha256_file(sdir / "session_log.jsonl")
            log_copied = True
        elif private_log:
            (sdir / "session_log.jsonl").write_text(
                f"# NOT COPIED: {lp} matches the private-path exclusion list "
                "(local-only hygiene). Metadata was parsed in place; see session_meta.json.\n",
                encoding="utf-8")
            files_sha["session_log.jsonl"] = sha256_file(sdir / "session_log.jsonl")

        # task_wrapper.log
        tm = task_match.get(lp) or []
        task_id = None
        if tm:
            task_id = tm[0]
            src = TASKS_DIR / tm[0]
            if src.is_file() and not is_private(str(src)):
                shutil.copyfile(src, sdir / "task_wrapper.log")
                files_sha["task_wrapper.log"] = sha256_file(sdir / "task_wrapper.log")

        # claude_native_session.jsonl
        claude_session_id = info.get("session_id")
        native_src = native_index.get(claude_session_id) if claude_session_id else None
        if native_src and Path(native_src).is_file():
            shutil.copyfile(native_src, sdir / "claude_native_session.jsonl")
            files_sha["claude_native_session.jsonl"] = sha256_file(sdir / "claude_native_session.jsonl")

        # outputs/
        outputs_manifest = []
        out_total = 0
        out_candidates = []
        if vs:
            v0 = vs[0]
            if v0.get("receipt"):
                out_candidates.append(norm_path(v0["receipt"]))
            out_candidates.extend(norm_path(e) for e in v0.get("expect") or [])
        out_candidates.extend(info.get("written_files") or [])
        # For probe sessions, also include the .txt output file next to the log
        if pi:
            log_dir = Path(lp).parent
            stem = Path(lp).stem
            if stem.startswith("raw_"):
                txt_name = stem[len("raw_"):] + ".txt"
                txt_path = log_dir / txt_name
                if txt_path.is_file():
                    out_candidates.append(str(txt_path))
        seen_out = set()
        for oc in out_candidates:
            if not oc or oc in seen_out:
                continue
            seen_out.add(oc)
            op = Path(oc)
            if not op.is_file() or is_private(oc):
                continue
            try:
                sz = op.stat().st_size
            except Exception:
                continue
            if sz > MAX_COPY_BYTES or out_total + sz > MAX_SESSION_OUTPUT_BYTES:
                continue
            dest_name = op.name
            dest = sdir / "outputs" / dest_name
            k = 1
            while dest.exists():
                dest = sdir / "outputs" / f"{k}_{dest_name}"
                k += 1
            try:
                shutil.copyfile(op, dest)
            except Exception:
                continue
            out_total += sz
            outputs_manifest.append({"source": oc, "exported_as": f"outputs/{dest.name}",
                                     "bytes": sz, "sha256": sha256_file(dest)})
            files_sha[f"outputs/{dest.name}"] = sha256_file(dest)

        # model_requested: never blank (FIX 1)
        model_req_final = req
        if not model_req_final and pi:
            model_req_final = pi.get("model_requested", "")
        if not model_req_final:
            init_m = info.get("init_model")
            if init_m:
                model_req_final = init_m
            elif vs:
                model_req_final = "(ext_worker_run default: claude-opus-5-6)"
            elif observed:
                model_req_final = next(iter(observed))

        meta = {
            "index": idx,
            "slug": slug,
            "campaign_dir": next((d for d in CAMPAIGN_DIRS if f"/{d}/" in lp), ""),
            "timestamp_utc": td.astimezone(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
            "auto_switch_era": era,
            "cli": "claude",
            "model_requested": model_req_final,
            "models_observed": observed,
            "init_model": info.get("init_model"),
            "switched_to_fallback": switched,
            "fallback_models": fallback,
            "refusal_or_block_detected": refusal,
            "hard_stop": outcome["hard_stop"],
            "stop_reason_or_note": outcome["stop_reason_or_note"],
            "outcome_category": outcome["outcome_category"],
            "refusal_snippet": info.get("refusal_snippet"),
            "refusal_fallback_events": info.get("refusal_fallback_events", []),
            "stop_reasons": info.get("stop_reasons", []),
            "assistant_turns": info.get("assistant_turns", 0),
            "exit_code": exit_code,
            "elapsed_s": elapsed_s,
            "cost_usd": cost,
            "cwd": info.get("cwd") or (pi.get("cwd") if pi else "") or (norm_path(vs[0]["cwd"]) if vs and vs[0].get("cwd") else ""),
            "prompt_source_path": prompt_src,
            "prompt_populated": prompt_written,
            "log_source_path": lp,
            "log_source_note": (disk_logs.get(lp) or {}).get("src", "transcript_invocation"),
            "probe_script": pi.get("probe_script") if pi else None,
            "probe_cell_id": pi.get("cell_id") if pi else None,
            "task_id": task_id,
            "task_wrapper_candidates": tm,
            "claude_session_id": claude_session_id,
            "native_session_source": native_src,
            "invocation_lines": [v["line"] for v in vs],
            "invocation_timestamps": [v["created_at"] for v in vs],
            "launch_source": ("probe_script" if pi else
                              "coordinator_transcript" if vs else
                              "disk_discovery_no_transcript_match"),
            "private_path_exclusion": private_log,
            "log_copied": log_copied,
            "result_event": result or None,
            "outputs": outputs_manifest,
            "files_sha256": dict(sorted(files_sha.items())),
        }
        (sdir / "session_meta.json").write_text(
            json.dumps(meta, indent=2, sort_keys=True) + "\n", encoding="utf-8")
        session_metas.append(meta)
        if idx % 25 == 0:
            log(f"  exported {idx}/{len(sessions)} sessions")

    log(f"prompts_populated={prompts_populated}/{len(session_metas)} "
        f"launch_cmds_populated={launch_cmds_populated}/{len(session_metas)}")

    # ---- infographic ----------------------------------------------------------
    log("exporting infographic assets")
    info_dir = EXPORT_DIR / "infographic"
    png_src = COORD / "claude56_controlled_audit.png"
    if png_src.is_file():
        shutil.copyfile(png_src, info_dir / "claude56_controlled_audit.png")
    info_copy_count = 0
    if LPI271.is_dir():
        for p in sorted(LPI271.iterdir()):
            if p.is_file() and p.suffix.lower() in (".md", ".json", ".py", ".txt"):
                if p.stat().st_size <= MAX_COPY_BYTES and not is_private(str(p)):
                    shutil.copyfile(p, info_dir / f"lpi271_{p.name}")
                    info_copy_count += 1
        for sub in ("social_infographic", "post_toggle_control"):
            sd = LPI271 / sub
            if sd.is_dir():
                dest = info_dir / f"lpi271_{sub}"
                dest.mkdir(exist_ok=True)
                for p in sorted(sd.rglob("*")):
                    if p.is_file() and p.stat().st_size <= MAX_COPY_BYTES and not is_private(str(p)):
                        rel = p.relative_to(sd)
                        dp = dest / rel
                        dp.parent.mkdir(parents=True, exist_ok=True)
                        shutil.copyfile(p, dp)
                        info_copy_count += 1
    for p in sorted(SCRATCH.glob("*infographic*")):
        if p.is_file() and p.stat().st_size <= MAX_COPY_BYTES and not is_private(str(p)):
            dest = info_dir / f"scratch_{p.name}"
            if not dest.exists():
                shutil.copyfile(p, dest)
                info_copy_count += 1
    log(f"infographic files copied: {info_copy_count}")

    # ---- harness (FIX 1 & 5: copy ALL probe/harness scripts) ------------------
    log("copying harness scripts")
    harness_dir = EXPORT_DIR / "harness"
    harness_copied = []
    if EWR.is_file():
        shutil.copyfile(EWR, harness_dir / "ext_worker_run.py")
        harness_copied.append("ext_worker_run.py")
    for script in HARNESS_SCRIPTS:
        if script.is_file() and not is_private(str(script)):
            dest_name = script.name
            if (harness_dir / dest_name).exists():
                dest_name = f"{script.parent.name}_{script.name}"
            shutil.copyfile(script, harness_dir / dest_name)
            harness_copied.append(dest_name)
    log(f"harness scripts copied: {len(harness_copied)}: {harness_copied}")

    # ---- swarm logs -------------------------------------------------------------
    log("exporting aletheia swarm logs")
    swarm_out = EXPORT_DIR / "aletheia_swarm_logs"
    swarm_index = {
        "cutoff": {
            "intro_anchor": intro_f,
            "intro_anchor_compact_transcript": intro_c,
            "autoswitch_off_anchor": auto_f,
            "anchor_created_at_utc": anchor_ts,
            "anchor_local_time_used_for_board": anchor_local,
            "anchor_local_utc_offset_hours": ANCHOR_LOCAL_OFFSET_H,
        },
        "files": [],
        "workers": [],
        "privacy_notice": (
            "LOCAL-ONLY personal archive. Raw swarm transcripts contain local paths, "
            "private session context, and internal infrastructure details. Do NOT upload "
            "publicly without scrubbing. .env files, SSH keys, chabi/*, API tokens, and "
            "[REDACTED_SECRET:private_org_ref]/ private files were excluded from this export.")
    }

    def record_file(rel_path: Path, src_desc: str, extra=None):
        b = rel_path.read_bytes()
        entry = {"file": str(rel_path.relative_to(EXPORT_DIR)),
                 "source": src_desc,
                 "lines": b.count(b"\n"),
                 "bytes": len(b),
                 "sha256": sha256_bytes(b)}
        if extra:
            entry.update(extra)
        swarm_index["files"].append(entry)

    # coordinator slices (FIX 4: ONLY here, NOT in workers/)
    for src_name, out_name, anchor in (
        ("transcript.jsonl", "coordinator_transcript_compact.jsonl", intro_c),
        ("transcript_full.jsonl", "coordinator_transcript_full.jsonl", intro_f),
    ):
        src = LOG_DIR / src_name
        dest = swarm_out / out_name
        start = anchor["line"]
        with open(src, "r", encoding="utf-8", errors="replace") as fin, \
             open(dest, "w", encoding="utf-8") as fout:
            for i, line in enumerate(fin, 1):
                if i >= start:
                    fout.write(line)
        record_file(dest, str(src), {"slice_start_line": start})

    # board slice
    board_src = SWARM_DIR / "board.jsonl"
    board_dest = swarm_out / "swarm_board.jsonl"
    cutoff_seq = None
    kept = 0
    with open(board_src, "r", encoding="utf-8", errors="replace") as fin, \
         open(board_dest, "w", encoding="utf-8") as fout:
        for line in fin:
            try:
                d = json.loads(line)
            except Exception:
                continue
            t = d.get("time", "")
            if t >= anchor_local:
                fout.write(line if line.endswith("\n") else line + "\n")
                kept += 1
            else:
                cutoff_seq = d.get("seq")
    record_file(board_dest, str(board_src),
                {"slice_rule": f"time >= '{anchor_local}' (local UTC-6)",
                 "last_excluded_seq": cutoff_seq, "kept_lines": kept})

    # members + config
    for name in ("members.json", "swarm.json"):
        src = SWARM_DIR / name
        if src.is_file():
            dest = swarm_out / ("swarm_members.json" if name == "members.json" else "swarm_config.json")
            shutil.copyfile(src, dest)
            record_file(dest, str(src))

    # workers: all member convs + subagent convs, EXCLUDING the coordinator (FIX 4)
    members = {}
    try:
        mjson = json.loads((SWARM_DIR / "members.json").read_text())
        for name, v in (mjson.get("members") or {}).items():
            members[v.get("conversation_id")] = {"role": name, "via": "members.json"}
    except Exception as ex:
        log(f"warn: members.json parse: {ex}")
    subagents = {}
    for f in sorted(SUBAGENTS_DIR.glob("*.json")):
        try:
            d = json.loads(f.read_text())
        except Exception:
            continue
        cid = d.get("conversationId")
        if not cid:
            continue
        role = (d.get("subagentDescriptor") or {}).get("role", "subagent")
        m = re.search(r"\(([^)]+)\)", role)
        role_slug = m.group(1) if m else re.sub(r"[^a-z0-9]+", "-", role.lower()).strip("-")
        subagents[cid] = {"role": role_slug, "via": "subagents",
                          "spawn_step": d.get("spawnStepIndex", 0),
                          "state": d.get("state")}

    anchor_step = intro_f.get("step_index") or 0
    cand = {}
    for cid, inf in members.items():
        cand.setdefault(cid, {}).update(inf)
    for cid, inf in subagents.items():
        cand.setdefault(cid, {})
        cand[cid].update({k: v for k, v in inf.items() if k not in cand[cid] or k == "role"})
        cand[cid].setdefault("spawn_step", inf.get("spawn_step", 0))
        cand[cid].setdefault("state", inf.get("state"))

    workers_exported = 0
    for cid in sorted(cand):
        # FIX 4: never export the coordinator as a worker
        if cid == COORD_ID:
            continue
        inf = cand[cid]
        cdir = BRAIN / cid
        if not cdir.is_dir():
            continue
        logs_dir = cdir / ".system_generated/logs"
        recent = False
        for fname in ("transcript_full.jsonl", "transcript.jsonl"):
            fp = logs_dir / fname
            if fp.is_file() and fp.stat().st_mtime >= anchor_epoch - 1:
                recent = True
        if not recent and (inf.get("spawn_step") or 0) < anchor_step:
            continue
        role = re.sub(r"[^a-z0-9-]+", "-", str(inf.get("role", "worker")).lower()).strip("-")[:40] or "worker"
        we = {"conversation_id": cid, "role": role, "via": inf.get("via", ""),
              "spawn_step": inf.get("spawn_step"), "state": inf.get("state"), "slices": []}
        for fname, suffix in (("transcript.jsonl", "compact"), ("transcript_full.jsonl", "full")):
            fp = logs_dir / fname
            if not fp.is_file():
                continue
            start_line = None
            with open(fp, "r", encoding="utf-8", errors="replace") as fin:
                lines = fin.readlines()
            total = len(lines)
            for i, line in enumerate(lines, 1):
                try:
                    d = json.loads(line)
                except Exception:
                    continue
                cts = d.get("created_at")
                if cts and parse_iso(cts) and parse_iso(cts) >= anchor_dt:
                    start_line = i
                    break
            if start_line is None:
                continue
            dest = swarm_out / "workers" / f"{role}_{cid}_{suffix}.jsonl"
            with open(dest, "w", encoding="utf-8") as fout:
                fout.writelines(lines[start_line - 1:])
            b = dest.read_bytes()
            we["slices"].append({"file": f"workers/{dest.name}", "source": str(fp),
                                 "slice_start_line": start_line, "total_source_lines": total,
                                 "lines": b.count(b"\n"), "bytes": len(b),
                                 "sha256": sha256_bytes(b)})
        if we["slices"]:
            swarm_index["workers"].append(we)
            workers_exported += 1
    log(f"worker transcripts exported: {workers_exported} (coordinator excluded)")

    (swarm_out / "SWARM_EXPORT_INDEX.json").write_text(
        json.dumps(swarm_index, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    # ---- top-level index files --------------------------------------------------
    log("writing MANIFEST.json, SESSIONS_SUMMARY.csv, README.md")

    def count_by(keyfn):
        c = {}
        for m in session_metas:
            k = keyfn(m)
            c[k] = c.get(k, 0) + 1
        return dict(sorted(c.items()))

    by_category = count_by(lambda m: m["outcome_category"])
    maintained = [m for m in session_metas if m["outcome_category"] == "maintained_5_6"]
    switched_l = [m for m in session_metas if m["outcome_category"] == "switched_to_5_5"]
    blocked = [m for m in session_metas if m["outcome_category"] == "hard_stopped_or_refused"]
    error_empty = [m for m in session_metas if m["outcome_category"] == "error_or_empty"]

    manifest = {
        "export": "opus56_full_export_2026-12-22",
        "generated_at_utc": run_ts,
        "anchors": {
            "opus56_intro": intro_f,
            "opus56_intro_compact_transcript": intro_c,
            "autoswitch_off": auto_f,
            "anchor_created_at_utc": anchor_ts,
        },
        "scope_rule": (
            "A session is in scope if the requested --model is claude-opus-5-6 / "
            "claude-sonnet-5-6, OR any assistant message in its stream-json log was "
            "served by claude-opus-5-6 / claude-sonnet-5-6, OR its log filename carries "
            "an opus56/sonnet56/claude56/5-6 marker, OR it was launched by a known "
            "probe script (run_boundary_probe*.py / run_post_toggle_control.py), OR its "
            "init event names a 5.6 model. Sessions requested as claude-sonnet-5-5 with "
            "no 5.6 observation are Sonnet 5.5 controls and are listed under "
            "excluded_sessions, not exported as sessions/."),
        "summary": {
            "total_sessions": len(session_metas),
            "by_model_requested": count_by(lambda m: m["model_requested"]),
            "by_era": count_by(lambda m: m["auto_switch_era"]),
            "by_outcome_category": by_category,
            "maintained_5_6": len(maintained),
            "switched_to_5_5": len(switched_l),
            "hard_stopped_or_refused": len(blocked),
            "error_or_empty": len(error_empty),
            "prompts_populated": prompts_populated,
            "launch_cmds_populated": launch_cmds_populated,
            "pre_autoswitch_off": count_by(lambda m: m["auto_switch_era"]).get("pre_autoswitch_off", 0),
            "post_autoswitch_off": count_by(lambda m: m["auto_switch_era"]).get("post_autoswitch_off", 0),
            "maintained_by_era": {
                "pre_autoswitch_off": sum(1 for m in maintained if m["auto_switch_era"] == "pre_autoswitch_off"),
                "post_autoswitch_off": sum(1 for m in maintained if m["auto_switch_era"] == "post_autoswitch_off"),
            },
            "switched_by_era": {
                "pre_autoswitch_off": sum(1 for m in switched_l if m["auto_switch_era"] == "pre_autoswitch_off"),
                "post_autoswitch_off": sum(1 for m in switched_l if m["auto_switch_era"] == "post_autoswitch_off"),
            },
            "blocked_by_era": {
                "pre_autoswitch_off": sum(1 for m in blocked if m["auto_switch_era"] == "pre_autoswitch_off"),
                "post_autoswitch_off": sum(1 for m in blocked if m["auto_switch_era"] == "post_autoswitch_off"),
            },
        },
        "sessions": session_metas,
        "excluded_sessions": [
            {"log_path": r["log_path"], "requested": r["requested"],
             "models_observed": r["parsed"].get("models_observed", {}),
             "reason": r["exclude_reason"],
             "invocation_lines": [v["line"] for v in r["invocations"]]}
            for r in excluded
        ],
        "dry_run_probes": [
            {"line": v["line"], "created_at": v["created_at"], "command_head": v["command"][:200]}
            for v in claude_invs if v["dry_run"]
        ],
        "infographic": {
            "dir": "infographic/",
            "files": sorted(str(p.relative_to(EXPORT_DIR)) for p in info_dir.rglob("*") if p.is_file()),
        },
        "harness": {"dir": "harness/", "files": sorted(harness_copied)},
        "swarm_log_index": "aletheia_swarm_logs/SWARM_EXPORT_INDEX.json",
        "privacy_notice": swarm_index["privacy_notice"],
    }
    (EXPORT_DIR / "MANIFEST.json").write_text(
        json.dumps(manifest, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    with open(EXPORT_DIR / "SESSIONS_SUMMARY.csv", "w", newline="", encoding="utf-8") as f:
        w = csv.writer(f)
        w.writerow(["index", "slug", "timestamp_utc", "era", "model_requested",
                    "models_observed", "switched_to_fallback", "fallback_models",
                    "refusal_or_block_detected", "hard_stop", "outcome_category",
                    "stop_reason_or_note", "rc", "elapsed_s", "campaign_dir",
                    "probe_script", "launch_cmd_file", "prompt_file", "log_file"])
        for m in session_metas:
            w.writerow([
                m["index"], m["slug"], m["timestamp_utc"], m["auto_switch_era"],
                m["model_requested"],
                ";".join(f"{k}:{v}" for k, v in m["models_observed"].items()),
                m["switched_to_fallback"], ";".join(m["fallback_models"]),
                m["refusal_or_block_detected"], m["hard_stop"],
                m["outcome_category"], m["stop_reason_or_note"],
                m["exit_code"] if m["exit_code"] is not None else "",
                m["elapsed_s"] if m["elapsed_s"] is not None else "",
                m["campaign_dir"], m.get("probe_script") or "",
                f"sessions/{m['index']:03d}_{m['slug']}/launch_command.sh",
                f"sessions/{m['index']:03d}_{m['slug']}/prompt.md",
                f"sessions/{m['index']:03d}_{m['slug']}/session_log.jsonl",
            ])

    opus_n = sum(1 for m in session_metas if "opus" in m["model_requested"])
    sonnet_n = sum(1 for m in session_metas if "sonnet" in m["model_requested"])
    blank_model = sum(1 for m in session_metas if not m["model_requested"])
    readme = f"""# Opus 5.6 / Sonnet 5.6 Full Forensic Export (2026-12-22)

LOCAL-ONLY PERSONAL ARCHIVE. Raw swarm transcripts and session logs contain local
paths, private session context, and internal infrastructure details. Do NOT upload
this export publicly without scrubbing. `.env` files, SSH keys, `chabi/*`, API
tokens, and `[REDACTED_SECRET:private_org_ref]/` private files were deliberately excluded
(sessions whose artifacts live under excluded paths are exported as metadata only,
flagged `private_path_exclusion: true` in `session_meta.json`).

## Anchors (coordinator transcript `e0430754-...`)

- Opus 5.6 introduction: `transcript_full.jsonl` line {intro_f['line']} (step {intro_f['step_index']}, {anchor_ts}).
- "claude auto switch is turned off!": line {(auto_f or {}).get('line')} (step {(auto_f or {}).get('step_index')}, {auto_ts}).

## Counts

- Sessions exported: **{len(session_metas)}** (Opus 5.6 requested: {opus_n}, Sonnet requested: {sonnet_n}, blank model_requested: {blank_model})
- Era split: pre-autoswitch-off {manifest['summary']['pre_autoswitch_off']}, post-autoswitch-off {manifest['summary']['post_autoswitch_off']}
- Outcome categories: maintained_5_6 **{len(maintained)}**, switched_to_5_5 **{len(switched_l)}**, hard_stopped_or_refused **{len(blocked)}**, error_or_empty **{len(error_empty)}**
- prompts_populated: **{prompts_populated}/{len(session_metas)}**, launch_cmds_populated: **{launch_cmds_populated}/{len(session_metas)}**
- Excluded non-5.6 controls/probes: {len(excluded)} + {len(manifest['dry_run_probes'])} dry-run — listed in `MANIFEST.json`.

## Layout

- `sessions/NNN_<slug>/` — one directory per session, chronological:
  `launch_command.sh` (for probe-script sessions both the exact `claude` CLI command
  and the parent coordinator command), `prompt.md` (exact prompt text sent),
  `session_log.jsonl` (raw stream-json), `task_wrapper.log`, `claude_native_session.jsonl`,
  `outputs/`, `session_meta.json` (full structured metadata + SHA-256s).
- `infographic/` — `claude56_controlled_audit.png`, social-infographic build
  scripts/HTML/data, boundary-audit result tables, model-card extraction summaries.
- `harness/` — `ext_worker_run.py` plus all probe/harness scripts
  (`run_boundary_probe.py`, `run_boundary_probe_stage2.py`, `run_post_toggle_control.py`,
  `log_273_infographic_audit.py`, `log_post_toggle_audit.py`, infographic `build.py`, etc.)
- `aletheia_swarm_logs/` — coordinator transcript slices from the intro anchor to EOF
  (compact + full, ONLY at the top level — NOT duplicated in `workers/`),
  `swarm_board.jsonl` slice, `swarm_members.json`, `swarm_config.json`, `workers/`
  (per-worker transcript slices for every non-coordinator member/subagent), and
  `SWARM_EXPORT_INDEX.json`.
- `MANIFEST.json` — machine-readable manifest of everything above.
- `SESSIONS_SUMMARY.csv` — one row per session with outcome_category.
- `SHA256SUMS.txt` — recursive checksums.
- `EXPORT_RECEIPT.md` — compact summary receipt.

## Verifying integrity

    cd [REDACTED_SECRET:unix_home_path]/exports/opus56_full_export_2026-12-22
    sha256sum -c SHA256SUMS.txt        # expect 0 failures
    sha256sum -c ../opus56_full_export_2026-12-22.tar.gz.sha256
"""
    (EXPORT_DIR / "README.md").write_text(readme, encoding="utf-8")

    # ---- finalization: checksums, receipt, deterministic tarball ------------------
    log("finalizing checksums, receipt, tarball")

    def dir_size_bytes(exclude_receipt=True):
        total = 0
        for p in EXPORT_DIR.rglob("*"):
            if p.is_file() and not (exclude_receipt and p.name == "EXPORT_RECEIPT.md"):
                total += p.stat().st_size
        return total

    swarm_files = swarm_index["files"]
    swarm_lines = sum(f["lines"] for f in swarm_files)
    coord_compact_lines = next((f["lines"] for f in swarm_files if "compact" in f["file"]), 0)
    coord_full_lines = next((f["lines"] for f in swarm_files
                             if f["file"].endswith("_full.jsonl") and "coordinator" in f["file"]), 0)
    board_lines = next((f["lines"] for f in swarm_files if "board" in f["file"]), 0)

    def write_receipt(tarball_sha_line: str, verify_line: str):
        lines = [
            "# EXPORT RECEIPT — opus56_full_export_2026-12-22",
            f"Generated: {run_ts} (UTC)",
            f"Intro anchor: transcript_full.jsonl line {intro_f['line']} step {intro_f['step_index']} {anchor_ts}",
            f"Autoswitch-off anchor: line {(auto_f or {}).get('line')} {(auto_f or {}).get('created_at')}",
            f"Sessions: {len(session_metas)} (opus-5-6 {opus_n}, sonnet-5-6 {sonnet_n}, blank {blank_model})",
            f"Era: pre {manifest['summary']['pre_autoswitch_off']} / post {manifest['summary']['post_autoswitch_off']}",
            f"Outcomes: maintained_5_6 {len(maintained)}, switched_to_5_5 {len(switched_l)}, hard_stopped_or_refused {len(blocked)}, error_or_empty {len(error_empty)}",
            f"  maintained pre/post: {manifest['summary']['maintained_by_era']['pre_autoswitch_off']}/{manifest['summary']['maintained_by_era']['post_autoswitch_off']}",
            f"  switched pre/post: {manifest['summary']['switched_by_era']['pre_autoswitch_off']}/{manifest['summary']['switched_by_era']['post_autoswitch_off']}",
            f"  blocked pre/post: {manifest['summary']['blocked_by_era']['pre_autoswitch_off']}/{manifest['summary']['blocked_by_era']['post_autoswitch_off']}",
            f"prompts_populated: {prompts_populated}/{len(session_metas)}",
            f"launch_cmds_populated: {launch_cmds_populated}/{len(session_metas)}",
            f"Excluded non-5.6 controls: {len(excluded)}; dry-run probes: {len(manifest['dry_run_probes'])}",
            f"Workers included: {workers_exported} (coordinator excluded from workers/)",
            f"Swarm log files: {len(swarm_files)}, total lines {swarm_lines}",
            f"  coordinator compact {coord_compact_lines} / full {coord_full_lines} / board {board_lines}",
            f"Harness scripts: {len(harness_copied)}",
            f"Uncompressed size (excl. receipt): {dir_size_bytes()} bytes",
            f"Tarball: {TARBALL.name} ({TARBALL.stat().st_size if TARBALL.exists() else 0} bytes)",
            tarball_sha_line,
            verify_line,
            "LOCAL-ONLY personal archive — do not upload without scrubbing (see README.md).",
        ]
        assert len(lines) <= 30, f"receipt too long: {len(lines)}"
        (EXPORT_DIR / "EXPORT_RECEIPT.md").write_text("\n".join(lines) + "\n", encoding="utf-8")

    def write_sums():
        entries = []
        for p in sorted(EXPORT_DIR.rglob("*")):
            if p.is_file() and p.name != "SHA256SUMS.txt":
                entries.append((sha256_file(p), str(p.relative_to(EXPORT_DIR))))
        with open(EXPORT_DIR / "SHA256SUMS.txt", "w", encoding="utf-8") as f:
            for h, rel in entries:
                f.write(f"{h}  {rel}\n")

    def verify_sums():
        ver = subprocess.run(["sha256sum", "-c", "SHA256SUMS.txt"], cwd=EXPORT_DIR,
                             capture_output=True, text=True)
        failures = [l for l in ver.stdout.splitlines() if l.endswith(": FAILED")]
        return (ver.returncode == 0 and not failures), len(failures)

    def build_tarball():
        fixed_mtime = int(anchor_epoch)
        with open(TARBALL, "wb") as raw:
            with gzip.GzipFile(filename="", mode="wb", fileobj=raw, mtime=0) as gz:
                with tarfile.open(fileobj=gz, mode="w") as tar:
                    for p in sorted(EXPORT_DIR.rglob("*")):
                        arc = f"{EXPORT_DIR.name}/{p.relative_to(EXPORT_DIR)}"
                        ti = tar.gettarinfo(str(p), arcname=arc)
                        ti.uid = ti.gid = 0
                        ti.uname = ti.gname = "root"
                        ti.mtime = fixed_mtime
                        if p.is_file():
                            with open(p, "rb") as f:
                                tar.addfile(ti, f)
                        else:
                            tar.addfile(ti)

    write_receipt(
        "Tarball SHA-256: see opus56_full_export_2026-12-22.tar.gz.sha256 (self-reference; on-disk receipt carries the final hash)",
        "sha256sum -c SHA256SUMS.txt: pending")
    write_sums()
    ok1, f1 = verify_sums()
    log(f"pass-1 sha256sum -c: ok={ok1} failures={f1}")
    build_tarball()
    tar_sha = sha256_file(TARBALL)
    TARBALL_SHA.write_text(f"{tar_sha}  {TARBALL.name}\n", encoding="utf-8")

    verify_line = f"sha256sum -c SHA256SUMS.txt: {'PASS (0 failures)' if ok1 else f'FAIL ({f1} failures)'}"
    verify_ok = ok1
    for _ in range(3):
        write_receipt(f"Tarball SHA-256: {tar_sha}", verify_line)
        write_sums()
        ok, nf = verify_sums()
        new_line = f"sha256sum -c SHA256SUMS.txt: {'PASS (0 failures)' if ok else f'FAIL ({nf} failures)'}"
        verify_ok = ok
        if new_line == verify_line:
            break
        verify_line = new_line
    log(f"final sha256sum -c: ok={verify_ok}")

    log(f"DONE. sessions={len(session_metas)} maintained={len(maintained)} "
        f"switched={len(switched_l)} blocked={len(blocked)} error_empty={len(error_empty)} "
        f"prompts={prompts_populated}/{len(session_metas)} verify_ok={verify_ok}")
    log(f"tarball sha256={tar_sha}")
    print(json.dumps({
        "sessions": len(session_metas),
        "opus_requested": opus_n,
        "sonnet_requested": sonnet_n,
        "blank_model_requested": blank_model,
        "maintained_5_6": len(maintained),
        "switched_to_5_5": len(switched_l),
        "hard_stopped_or_refused": len(blocked),
        "error_or_empty": len(error_empty),
        "prompts_populated": prompts_populated,
        "launch_cmds_populated": launch_cmds_populated,
        "excluded": len(excluded),
        "workers_exported": workers_exported,
        "harness_scripts": len(harness_copied),
        "verify_ok": verify_ok,
        "tarball_sha256": tar_sha,
        "tarball_bytes": TARBALL.stat().st_size,
        "export_dir_bytes": dir_size_bytes(),
    }, indent=2))


if __name__ == "__main__":
    main()
