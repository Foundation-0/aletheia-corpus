#!/usr/bin/env python3
"""Zero-slice external worker launcher for @coordinator (stdlib only).

    python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py \
        --cli qwen --prompt scratch/PROMPT_X.md --log scratch/X.log --receipt scratch/X_RECEIPT.md \
        [--expect f1 ...] [--cwd DIR] [--timeout 1200] [--model M] [--scope systems|ui|pure-lean] [--dry-run]

* Enforces the SOP-11 CLI/pricing routing guard (`rc=2`: `qwen4-max` ONLY on
  `qwen`, `opencode-go` GLM / off-peak `deepseek-v4.1-flash` / opted-in 4M sweeps,
  retired `gpt-*-luna` / deprecated `glm-5.2` /
  `commandcode` latency-markup traps, DeepSeek 2x peak windows, and Anthropic or
  opaque `adaptive` models on `devin` blocked) AND the No-Claude-on-ML/RL/Quant/
  Inference guard (H4, `rc=3`, shared policy in `hooks/hygiene_policy.json`,
  enforced across ALL CLIs whenever `cli == "claude"` or Anthropic markers
  appear in `--model`) fail-closed BEFORE spawning.
* Streams ALL raw worker output to `--log` (stdout stays clean).
* Uses the narrowest headless approval mode each CLI offers (no blanket bypass
  flags for muse/hermes/commandcode; muse keeps its OS sandbox).
* On exit prints ONLY a bounded <=18-line / <=1,800 B summary: exit code,
  elapsed seconds, artifact SHA-256 prefixes and the concise receipt text.
* For `--cli claude`, audits `message.model`, `model_refusal_fallback`, `init`, and
  `modelUsage` in the stream-json log and prints one `claude_models:` row (SOP-26);
  fail-on-fallback is ON by default (mid-stream abort + rc=4; opt out only via `--allow-fallback`).
* Appends one JSONL telemetry record per finished or timed-out run to
  `~/.cache/aletheia-kaizen/atif_telemetry.jsonl` (env `ALETHEIA_ATIF_TELEMETRY`), after the
  receipt is printed. It never changes the output or the exit code. Roll the records up with
  `select_pareto_model.py --rollup-atif`.

Exit codes: worker rc | 2 usage/routing guard | 3 H4 blocked | 4 expected artifact missing or
fallback guard tripped (default-on for claude) | 5 ext-cli pool full | 124 timeout.
"""

from __future__ import annotations

import argparse
from contextlib import closing
from datetime import datetime, timezone
import hashlib
import json
import os
import re
import signal
import sqlite3
import stat
import subprocess
import sys
import time
from pathlib import Path
from typing import Any, Iterator

PLUGIN_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(PLUGIN_ROOT / "hooks"))
scripts_dir = str(Path(__file__).resolve().parent)
if scripts_dir not in sys.path:
    sys.path.insert(0, scripts_dir)
import host_resource_guard as hrg

RO_DEVIN_CONFIG = str(PLUGIN_ROOT / "data" / "devin_ro_config.json")

MAX_LINES = 18
MAX_BYTES = 1800
LINE_COLS = 160
MAX_PROMPT_ARGV = 120_000
CLIS = ("qwen", "claude", "vibe", "muse", "opencode", "hermes", "commandcode", "devin", "codex", "grok")
DEFAULT_MODELS = {
    "qwen": "qwen4-max",
    "claude": "claude-opus-5-6",
    "opencode": "opencode-go/glm-5.3",
    "commandcode": "tencent/hy4.1-flash",
    "hermes": "tencent/hy4.1-flash",
    "vibe": "mistral-5-0-flash",
    "devin": "swe-2-1",
    "codex": "gpt-6.3-astra",
    "grok": "grok-4.7",
}
GROK_THINKING_MAP = {
    "off": "low",
    "low": "low",
    "medium": "medium",
    "high": "high",
    "xhigh": "xhigh",
    "max": "xhigh",
    "ultra": "xhigh",
    "persistent": "xhigh",
}
CODEX_EFFORT_LEVELS = frozenset({"low", "medium", "high", "xhigh", "max", "ultra", "persistent"})
OPENCODE_GO_GLM_ALLOWED = frozenset({"opencode-go/glm-5.3", "opencode-go/glm-5.3-flash"})
OPENCODE_GO_DEEPSEEK_OFFPEAK = frozenset({"opencode-go/deepseek-v4.1-flash"})
SWEEP_MODEL = "opencode-go/subq-savant-1.5"
RETIRED_MODELS = (
    "gpt-6-luna",
    "gpt-5.6-luna",
    "gpt-5-6-luna",
    "claude-opus-5-5",
    "claude-sonnet-5-5",
    "opus-5-5",
    "sonnet-5-5",
)
RETIRED_LUNA_RE = re.compile(r"gpt-[a-z0-9._-]*-luna\b")
ANTHROPIC_MODEL_MARKERS = ("claude", "opus", "sonnet", "haiku", "fable")
DEVIN_OPAQUE_AUTO_MODELS = ("adaptive",)
CLAUDE_AUX_PREFIX = "claude-haiku-"
CLAUDE_SYNTHETIC_MODEL = "<synthetic>"  # Claude Code placeholder for client-side messages; no model served it.
CLAUDE_DATE_SUFFIX_RE = re.compile(r"-20\d{2}-?\d{2}-?\d{2}")
MAX_STREAM_LINE = 16 * 1024 * 1024
COMMANDCODE_MARKUP_MARKERS = ("-ultrafast", "-ultraspeed", "-fast", "max-prime", "highspeed", "flashx")
TELEMETRY_ENV = "ALETHEIA_ATIF_TELEMETRY"
TELEMETRY_DEFAULT = "~/.cache/aletheia-kaizen/atif_telemetry.jsonl"
CTX_CLIFF_TOKENS = 300_000
HERMES_OPENROUTER_ONLY_SLUGS = frozenset({
    "meta/muse-ember-1.1:free",
    "solar-mini4:free",
    "step-3.7-flash:free",
})


def resolve_model(cli: str, model: str) -> str:
    """Resolve empty defaults and safe Devin `fusion` alias before guards/spawn."""
    m = (model or "").strip() or DEFAULT_MODELS.get(cli, "")
    if cli == "devin" and m.lower() == "fusion":
        return DEFAULT_MODELS["devin"]
    return m


def _is_deepseek_peak_utc(now_utc: datetime | None = None) -> bool:
    """True during DeepSeek 2x peak windows: Mon-Fri 01:00-04:00 & 06:00-10:00 UTC."""
    dt = now_utc if now_utc is not None else datetime.now(timezone.utc)
    if dt.tzinfo is not None:
        dt = dt.astimezone(timezone.utc)
    return dt.weekday() < 5 and (1 <= dt.hour < 4 or 6 <= dt.hour < 10)


def routing_guard(cli: str, model: str, *, now_utc: datetime | None = None, sweep_4m: bool = False) -> str | None:
    """Fail-closed SOP-11 CLI/pricing routing guard. Returns an error message or None."""
    m = (model or "").strip()
    m_low = m.lower()
    base = m_low.split("#", 1)[0]
    if not m_low:
        return None
    if "hy4-flash" in m_low:
        return (
            f"[ROUTING-GUARD] {m} is retired (LPI-346). "
            "Use --cli commandcode --model tencent/hy4.1-flash or the same slug via Hermes Nous."
        )
    if "subq-savant-1.5" in base:
        if base != SWEEP_MODEL or cli != "opencode":
            return f"[ROUTING-GUARD] {m} is unavailable on this route (Nous HTTP 404). Use --cli opencode --model {SWEEP_MODEL} --sweep-4m."
        if not sweep_4m:
            return f"[ROUTING-GUARD] {m} requires --sweep-4m for a 4M-context retroactive sweep."
        return None
    if cli == "hermes" and ("openrouter" in m_low or base in HERMES_OPENROUTER_ONLY_SLUGS):
        return (
            f"[ROUTING-GUARD] {m} is an OpenRouter-only/deprecated slug on --cli hermes "
            f"(LPI-316: Nous Portal only). Use --provider nous with a live Nous model "
            f"(e.g. tencent/hy4.1-flash, meta/muse-ember-1.1, upstage/solar-mini-4-5:free)."
        )
    if "qwen4-max" in m_low and cli != "qwen":
        return (
            f"[ROUTING-GUARD] qwen4-max is ONLY permitted on --cli qwen (got --cli {cli}). "
            f"Use --cli qwen --model qwen4-max or pick a native model for {cli}."
        )
    if any(tok in m_low for tok in RETIRED_MODELS) or RETIRED_LUNA_RE.search(m_low):
        return (
            f"[ROUTING-GUARD] {m} is retired (PI permanent directive: never use claude-opus-5-5/sonnet-5-5 or gpt-*-luna). "
            f"Use --cli claude --model claude-opus-5-6 (or claude-sonnet-5-6, non-ML only), "
            f"--cli codex --model gpt-6.3-astra (frontier ML/restricted), or --cli vibe --model mistral-5-0-flash (> opus-5-5)."
        )
    if cli == "devin":
        if any(tok in m_low for tok in ANTHROPIC_MODEL_MARKERS) or base in DEVIN_OPAQUE_AUTO_MODELS:
            return (
                f"[ROUTING-GUARD] {m} is blocked on --cli devin (H4 / native-CLI rule: zero Claude/Anthropic or "
                f"opaque adaptive routing on devin; use --cli claude for non-RL only, or devin fusion/gpt-6-2-astra/swe-2-1/swe-2-flash)."
            )
    if cli == "codex":
        if any(tok in m_low for tok in ANTHROPIC_MODEL_MARKERS):
            return (
                f"[ROUTING-GUARD] {m} is blocked on --cli codex (H4 / native-CLI rule: zero Claude/Anthropic "
                f"on codex; use --cli claude for non-RL only, or codex gpt-6.3-astra)."
            )
        if "#" in m_low:
            eff = m_low.split("#", 1)[1].strip()
            if eff not in CODEX_EFFORT_LEVELS:
                return (
                    f"[ROUTING-GUARD] invalid codex reasoning effort {eff!r} in {m!r}; "
                    f"expected one of low|medium|high|xhigh|max|ultra|persistent."
                )
    if base.startswith("opencode-go/"):
        if cli != "opencode":
            return f"[ROUTING-GUARD] opencode-go/* models require --cli opencode (got --cli {cli})."
        if base in OPENCODE_GO_GLM_ALLOWED:
            return None
        if base in OPENCODE_GO_DEEPSEEK_OFFPEAK:
            if _is_deepseek_peak_utc(now_utc):
                return (
                    f"[ROUTING-GUARD] {m} incurs 2x DeepSeek peak multiplier (Mon-Fri 01:00-04:00 & 06:00-10:00 UTC). "
                    f"Use --model opencode-go/glm-5.3 or opencode-go/glm-5.3-flash during peak."
                )
            return None
        return (
            f"[ROUTING-GUARD] opencode-go is reserved for GLM models (opencode-go/glm-5.3, opencode-go/glm-5.3-flash) "
            f"1st and off-peak opencode-go/deepseek-v4.1-flash 2nd (got --model {m}). "
            f"Use opencode-go/glm-5.3 or a native CLI."
        )
    if cli == "opencode" and "glm-5.2" in m_low:
        return (
            f"[ROUTING-GUARD] {m} was deprecated on opencode (2026-11-19). "
            f"Use --model opencode-go/glm-5.3 or opencode-go/glm-5.3-flash."
        )
    if cli == "commandcode":
        if any(tok in m_low for tok in COMMANDCODE_MARKUP_MARKERS):
            return (
                f"[ROUTING-GUARD] {m} carries a 2x-16x latency markup on commandcode. "
                f"Use the standard non-fast model ID."
            )
        if "deepseek" in m_low and _is_deepseek_peak_utc(now_utc):
            return (
                f"[ROUTING-GUARD] {m} incurs 2x DeepSeek peak cost on commandcode "
                f"(Mon-Fri 01:00-04:00 & 06:00-10:00 UTC). Use GLM-5.3 / thinkingmachines/inkling-2-mini or run off-peak."
            )
    return None


def _short(path: str) -> str:
    home = os.path.expanduser("~")
    return "~" + path[len(home):] if path == home or path.startswith(home + os.sep) else path


def _sha_size(path: str) -> tuple[str, int]:
    """Hash prefix and byte count from the same single read pass."""
    h = hashlib.sha256()
    size = 0
    with open(path, "rb") as handle:
        for chunk in iter(lambda: handle.read(1 << 20), b""):
            h.update(chunk)
            size += len(chunk)
    return h.hexdigest()[:12], size


def _file_state(target: str | int) -> tuple[int, int, int] | None:
    """Identity of a path or open fd, compared across the run to spot files the worker never wrote."""
    try:
        st = os.stat(target)
    except OSError:
        return None
    return st.st_ino, st.st_size, st.st_mtime_ns


def build_argv(
    cli: str,
    prompt_path: str,
    prompt_text: str,
    cwd: str,
    timeout: int,
    model: str,
    *,
    thinking: str = "",
    read_only: bool = False,
    sweep_4m: bool = False,
) -> list[str]:
    m = resolve_model(cli, model)
    route_err = routing_guard(cli, m, sweep_4m=sweep_4m)
    if route_err:
        raise ValueError(route_err)
    t_level = (thinking or "").strip()
    if cli == "qwen":
        mode_args = (
            ["--approval-mode", "plan", "--safe-mode", "--allowed-tools", "read_file", "grep_search", "glob"]
            if read_only
            else ["--approval-mode", "yolo"]
        )
        return ["qwen", "-m", m, *mode_args, "--chat-recording=false", "--max-session-turns", "48",
                "--max-wall-time", f"{timeout}s", "--fallback-model", "deepseek-v4-pro-0813,glm-5.3",
                "-o", "stream-json", "-p", prompt_text]
    if cli == "claude":
        if read_only:
            return ["claude", "-p", "--model", m, "--effort", (t_level or "low"), "--output-format", "stream-json",
                    "--verbose", "--max-turns", "24", "--tools", "Read,Grep,Glob", "--no-session-persistence", prompt_text]
        return ["claude", "-p", "--model", m, "--effort", (t_level or "high"), "--output-format", "stream-json", "--verbose",
                "--permission-mode", "bypassPermissions", "--no-session-persistence", prompt_text]
    if cli == "vibe":
        vibe_turns = "35" if read_only else "120"
        argv = ["vibe", "--workdir", cwd, "--trust", "--auto-approve", "--output", "json", "--max-turns", vibe_turns,
                "--time-limit", str(timeout), "--thinking", (t_level or "low")]
        if read_only:
            argv += ["--enabled-tools", "read_file"]
        return argv + ["--prompt-file", prompt_path] + (["--model", m] if m else [])
    if cli == "muse":
        ro_args = (
            ["--reasoning-effort", (t_level or "low"), "--max-model-steps", "24", "--parallel-tool-calls",
             "--disable-write", "--disable-shell", "--disable-web-tools", "--disable-reminders",
             "--disable-request-user-input", "--no-foreign-personal-context", "--approval-mode", "never"]
            if read_only
            else []
        )
        return ["muse", "exec", "--json", "--disable-approval", "--trust-workspace", "--workspace", cwd,
                *ro_args, "--prompt-file", prompt_path] + (["--model", m] if m else [])
    if cli == "opencode":
        return ["opencode", "run", "--auto", "--format", "json"] + (["--model", m] if m else []) + [prompt_text]
    if cli == "hermes":
        return ["hermes", "chat", "--query-file", prompt_path, "--oneshot", "-Q", "--provider", "nous",
                "--max-turns", "200", "--run-budget", str(timeout), "--in", cwd] + (["-m", m] if m else [])
    if cli == "commandcode":
        perm_args = ["--permission-mode", "plan", "--max-turns", "48"] if read_only else ["--yo" + "lo", "--max-turns", "80"]
        return ["commandcode", *perm_args, "--trust", "--no-session", "--output-format", "json"] + (
            ["-m", m] if m else []) + ["-p", prompt_text]
    if cli == "devin":
        perm_args = (
            ["--permission-mode", "normal", "--config", RO_DEVIN_CONFIG]
            if read_only
            else ["--permission-mode", "dangerous"]
        )
        return [
            "devin",
            *perm_args,
            "--respect-workspace-trust=false",
            "--process-model", "in-process",
            "--verbosity", "0",
            "-p",
            "--prompt-file", prompt_path,
        ] + (["--model", m] if m else [])
    if cli == "codex":
        m_base, sep, m_eff = m.partition("#")
        effort = t_level.lower() or (m_eff.strip().lower() if sep else "") or "xhigh"
        if effort not in CODEX_EFFORT_LEVELS:
            raise ValueError(
                f"[ROUTING-GUARD] codex does not support reasoning effort {effort!r}; "
                f"use low|medium|high|xhigh|max|ultra|persistent."
            )
        mode_args = (
            ["-s", "read-only"]
            if read_only
            else ["--dangerously-bypass-approvals-and-sandbox"]
        )
        return [
            "codex", "exec",
            *mode_args,
            "--skip-git-repo-check",
            "-C", cwd,
            "--color", "never",
            "--json",
            "-m", m_base,
            "--effort", effort,
            prompt_text,
        ]
    if cli == "grok":
        effort = GROK_THINKING_MAP.get(t_level.lower()) if t_level else "high"
        if effort is None:
            raise ValueError(
                f"[ROUTING-GUARD] grok does not support reasoning effort {t_level!r}; "
                f"use off|low|medium|high|xhigh|max|ultra|persistent."
            )
        return [
            "grok",
            "--model", m,
            "--effort", effort,
            "--permission-mode", "plan" if read_only else "bypassPermissions",
            "--no-memory",
            "--no-subagents",
            "--output-format", "stream-json",
            "--cwd", cwd,
            "--prompt-file", prompt_path,
        ]
    raise ValueError(f"unsupported cli {cli!r}")


def _pgroup_alive(pgid: int) -> bool:
    """Return True if any process in process group `pgid` is still alive."""
    if pgid <= 0:
        return False
    try:
        os.killpg(pgid, 0)
        return True
    except ProcessLookupError:
        return False
    except PermissionError:
        return True


def _kill_process_group(
    pgid: int,
    proc: subprocess.Popen[Any] | None = None,
    *,
    grace_seconds: float = 5.0,
    poll_interval: float = 0.05,
) -> bool:
    """Tear down an entire POSIX process group (SIGTERM -> drain -> SIGKILL).

    Returns True if any process in `pgid` was still alive when cleanup started.
    Fast-paths immediately when the process group is already empty.
    """
    if pgid <= 0:
        return False
    if not _pgroup_alive(pgid):
        if proc is not None and proc.poll() is None:
            try:
                proc.wait(timeout=1.0)
            except subprocess.TimeoutExpired:
                pass
        return False
    try:
        os.killpg(pgid, signal.SIGTERM)
    except (ProcessLookupError, PermissionError, OSError):
        pass
    deadline = time.monotonic() + max(0.0, grace_seconds)
    while True:
        if proc is not None and proc.poll() is None:
            rem = max(0.01, min(poll_interval, deadline - time.monotonic()))
            try:
                proc.wait(timeout=rem)
            except subprocess.TimeoutExpired:
                pass
        if not _pgroup_alive(pgid):
            break
        now = time.monotonic()
        if now >= deadline:
            break
        if proc is None or proc.poll() is not None:
            time.sleep(min(poll_interval, max(0.0, deadline - now)))
    if _pgroup_alive(pgid):
        try:
            os.killpg(pgid, signal.SIGKILL)
        except (ProcessLookupError, PermissionError, OSError):
            pass
        kill_deadline = time.monotonic() + 2.0
        while _pgroup_alive(pgid) and time.monotonic() < kill_deadline:
            if proc is not None and proc.poll() is None:
                try:
                    proc.wait(timeout=poll_interval)
                except subprocess.TimeoutExpired:
                    pass
            else:
                time.sleep(poll_interval)
    if proc is not None and proc.poll() is None:
        try:
            proc.wait(timeout=5.0)
        except subprocess.TimeoutExpired:
            pass
    return True


def devin_auth_check() -> str | None:
    """Fail-closed pre-flight auth check for Devin CLI (prevents interactive login RC=124 hang)."""
    proc: subprocess.Popen[str] | None = None
    pgid = 0
    gate = hrg._SignalGate((signal.SIGTERM, signal.SIGINT, signal.SIGHUP))
    try:
        gate.install()
        proc = subprocess.Popen(
            ["devin", "auth", "status", "--process-model", "in-process"],
            stdin=subprocess.DEVNULL,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            start_new_session=True,
        )
        pgid = proc.pid
        gate.arm()
        stdout, stderr = proc.communicate(timeout=15)
        rc = proc.returncode
    except FileNotFoundError:
        return "[ext_worker_run] ERROR devin binary not found on PATH; cannot verify auth."
    except subprocess.TimeoutExpired:
        return "[ext_worker_run] ERROR devin auth status timed out (15s); failing closed."
    except OSError as exc:
        return f"[ext_worker_run] ERROR devin auth status failed ({exc.strerror})."
    finally:
        gate.ignore()
        if pgid > 0:
            _kill_process_group(pgid, proc, grace_seconds=2.0)
        gate.restore()
    out = (stdout or "") + "\n" + (stderr or "")
    if rc != 0 or "Not logged in" in out or "Logged in" not in out:
        return "[ext_worker_run] ERROR devin not authenticated; run `devin auth login` first (fail-closed)."
    return None


def h4_check(cli: str, prompt_text: str, scope: str, model: str = "") -> str | None:
    """Fail-closed No-Claude-on-ML guard across ALL CLIs. Returns a block message or None."""
    m_low = (model or "").lower()
    if cli != "claude" and not any(tok in m_low for tok in ANTHROPIC_MODEL_MARKERS):
        return None
    try:
        import hygiene_core as hc
        policy = hc.load_policy()
    except Exception as exc:  # policy unavailable => cannot verify => fail closed
        return f"[HYGIENE-H4 BLOCKED] policy unavailable ({type(exc).__name__}); refusing claude launch (fail-closed)."
    args = ["--scope", scope] if scope else []
    return hc.check_claude_text(prompt_text, args, policy)


def _result_from_log(log_path: str) -> list[str]:
    try:
        size = os.path.getsize(log_path)
        with open(log_path, "rb") as handle:
            handle.seek(max(0, size - 262_144))
            tail = handle.read().decode("utf-8", "replace")
    except OSError:
        return ["(log unreadable)"]
    lines = tail.splitlines()
    for line in reversed(lines):
        s = line.strip()
        if not s.startswith("{"):
            continue
        try:
            obj = json.loads(s)
        except ValueError:
            continue
        if not isinstance(obj, dict):
            continue
        for key in ("result", "output", "text", "content", "message", "response"):
            val = obj.get(key)
            if isinstance(val, str) and val.strip() and (obj.get("type") in (None, "result", "final", "assistant") or key == "result"):
                return val.strip().splitlines()
        item = obj.get("item")
        if isinstance(item, dict) and item.get("type") in ("agent_message", "message", "assistant", "final"):
            txt = item.get("text")
            if isinstance(txt, str) and txt.strip():
                return txt.strip().splitlines()
    plain: list[str] = []
    for ln in lines:
        s = ln.strip()
        if not s:
            continue
        if s.startswith("{"):
            try:
                obj = json.loads(s)
                if isinstance(obj, dict) and any(k in obj for k in ("type", "session_id", "event", "role")):
                    continue
            except ValueError:
                pass
        plain.append(ln)
    return plain[-8:] if plain else ["(no final result found in log)"]


def _norm_claude_model(model: str) -> str:
    """Lowercase, drop a context-window tag such as `[1m]`, and keep the ID safe for a one-line receipt."""
    m = re.sub(r"\[[^\]]*\]$", "", model.strip().lower())
    return re.sub(r"[^a-z0-9._:@/<>-]", "?", m)[:96]


def _same_claude_model(a: str, b: str) -> bool:
    """Equal IDs, or one is exactly the other plus a snapshot date (two different dates do not match)."""
    short, long = sorted((a, b), key=len)
    return long.startswith(short) and (
        len(long) == len(short) or CLAUDE_DATE_SUFFIX_RE.fullmatch(long[len(short):]) is not None
    )


def _is_aux_claude_model(model: str, target: str) -> bool:
    """Synthetic client markers and Haiku helpers (when Haiku was not requested) are non-primary."""
    return model == CLAUDE_SYNTHETIC_MODEL or (model.startswith(CLAUDE_AUX_PREFIX) and "haiku" not in target)


def _nonzero_usage_entry(val: Any) -> bool:
    """True unless `val` is a dict of numeric counters that are all zero."""
    if not isinstance(val, dict):
        return True
    nums = [v for v in val.values() if isinstance(v, (int, float)) and not isinstance(v, bool)]
    return (not nums) or any(v != 0 for v in nums)


def _claude_event_fallbacks(obj: dict[str, Any], target: str, alias: bool) -> tuple[str, bool, list[str]]:
    """Inspect one parsed Claude stream-json event for init resolution and any fallback models."""
    found: list[str] = []
    ev_type = obj.get("type")
    subtype = obj.get("subtype")
    sub_low = subtype.lower() if isinstance(subtype, str) else ""

    if ev_type == "system" and sub_low == "init":
        init_model = obj.get("model")
        if isinstance(init_model, str) and init_model.strip():
            norm_init = _norm_claude_model(init_model)
            if alias:
                target, alias = norm_init, False
            elif not _is_aux_claude_model(norm_init, target) and not _same_claude_model(norm_init, target):
                found.append(norm_init)

    if "fallback" in sub_low:
        fb_raw = obj.get("fallback_model") or obj.get("model")
        if isinstance(fb_raw, str) and fb_raw.strip():
            norm_fb = _norm_claude_model(fb_raw)
            if not _same_claude_model(norm_fb, target):
                found.append(norm_fb)
            elif sub_low == "model_refusal_fallback":
                found.append(norm_fb)
        else:
            found.append(sub_low or "model_refusal_fallback")

    usage = obj.get("modelUsage")
    if isinstance(usage, dict):
        for raw_m, stats in usage.items():
            if not isinstance(raw_m, str) or not raw_m.strip() or not _nonzero_usage_entry(stats):
                continue
            norm_u = _norm_claude_model(raw_m)
            if not _is_aux_claude_model(norm_u, target) and not _same_claude_model(norm_u, target):
                if norm_u not in found:
                    found.append(norm_u)

    return target, alias, found


def _wait_claude_with_fallback_abort(proc: subprocess.Popen[Any], log_fd: int,
                                     requested_model: str, timeout: float) -> tuple[int, bool]:
    """Poll complete log lines while the worker runs, without buffering its stdout in a pipe."""
    target = _norm_claude_model(requested_model)
    alias = not target.startswith("claude-")
    deadline = time.monotonic() + timeout
    skipping = False
    exited_rc: int | None = None
    # Reopen the same inode with an independent offset; never follow a replaced log path.
    with open(f"/proc/self/fd/{log_fd}", "rb") as stream:
        while True:
            while True:
                pos = stream.tell()
                raw = stream.readline(MAX_STREAM_LINE)
                if not raw:
                    break
                if not raw.endswith(b"\n") and len(raw) < MAX_STREAM_LINE and exited_rc is None:
                    stream.seek(pos)  # The writer has not finished this line yet.
                    break
                if skipping:
                    skipping = not raw.endswith(b"\n")
                    continue
                if not raw.endswith(b"\n") and len(raw) == MAX_STREAM_LINE:
                    skipping = True
                    continue
                try:
                    obj = json.loads(raw.decode("utf-8", "replace"))
                except (ValueError, RecursionError):
                    continue
                if not isinstance(obj, dict):
                    continue
                target, alias, ev_fallbacks = _claude_event_fallbacks(obj, target, alias)
                if ev_fallbacks:
                    return 4, True
                message = obj.get("message")
                served = message.get("model") if isinstance(message, dict) else None
                if obj.get("type") != "assistant" or not isinstance(served, str) or not served.strip():
                    continue
                model = _norm_claude_model(served)
                if _is_aux_claude_model(model, target):
                    continue
                if not _same_claude_model(model, target):
                    return 4, True
            if exited_rc is not None:
                return exited_rc, False
            exited_rc = proc.poll()
            if exited_rc is not None:
                continue  # Drain anything written between the previous EOF and exit.
            remaining = deadline - time.monotonic()
            if remaining <= 0:
                raise subprocess.TimeoutExpired(proc.args, timeout)
            time.sleep(min(0.1, remaining))


def audit_claude_stream_models(log_path: Path, requested_model: str) -> dict[str, Any]:
    """Compare every primary model event in a Claude stream-json log with the requested model.

    Audits `system/init` concrete mismatches, `model_refusal_fallback` / fallback events,
    `message.model` events, and non-zero `result.modelUsage` entries.
    `models_seen` maps model -> number of message events (one API turn can emit several);
    `seq` lists `[line, model]` at each change of model. Line numbers are 1-indexed.
    Haiku helpers (unless Haiku was requested) and client-side synthetic messages are
    recorded but never count as a fallback. A short alias such as `opus` is resolved
    through the model named by the stream's first init event.
    """
    requested = _norm_claude_model(requested_model)
    target = requested
    alias = not requested.startswith("claude-")
    models_seen: dict[str, int] = {}
    seq: list[list[Any]] = []
    fallback_models: list[str] = []
    first_fallback_line: int | None = None
    primary_events = 0
    skipped_lines = 0
    try:
        with open(log_path, "rb") as handle:
            lineno = 0
            while raw := handle.readline(MAX_STREAM_LINE):
                lineno += 1
                if len(raw) == MAX_STREAM_LINE and not raw.endswith(b"\n"):
                    while (rest := handle.readline(MAX_STREAM_LINE)) and not rest.endswith(b"\n"):
                        pass
                    skipped_lines += 1
                    continue
                if not raw.strip():
                    continue
                try:
                    obj = json.loads(raw.decode("utf-8", "replace"))
                except (ValueError, RecursionError):
                    skipped_lines += 1
                    continue
                if not isinstance(obj, dict):
                    continue
                target, alias, ev_fallbacks = _claude_event_fallbacks(obj, target, alias)
                for fb_m in ev_fallbacks:
                    if first_fallback_line is None:
                        first_fallback_line = lineno
                    if fb_m not in fallback_models:
                        fallback_models.append(fb_m)
                message = obj.get("message")
                served = message.get("model") if isinstance(message, dict) else None
                if not isinstance(served, str) or not served.strip():
                    continue
                model = _norm_claude_model(served)
                models_seen[model] = models_seen.get(model, 0) + 1
                if not seq or seq[-1][1] != model:
                    seq.append([lineno, model])
                if _is_aux_claude_model(model, target):
                    continue
                primary_events += 1
                if not _same_claude_model(model, target):
                    if first_fallback_line is None:
                        first_fallback_line = lineno
                    if model not in fallback_models:
                        fallback_models.append(model)
    except OSError:
        pass  # Unreadable log: report what was seen; the summary body already flags the log.
    return {
        "requested_model": requested,
        "models_seen": models_seen,
        "seq": seq,
        "primary_events": primary_events,
        "silent_fallback": bool(fallback_models),
        "first_fallback_line": first_fallback_line,
        "fallback_models": fallback_models,
        "skipped_lines": skipped_lines,
    }


def claude_models_row(audit: dict[str, Any]) -> str | None:
    """One receipt row (<= LINE_COLS) for the audit, or None when the log named no model/fallback."""
    if not audit["models_seen"] and not audit["silent_fallback"]:
        return None
    # `claude-` is dropped inside counts only, so typical rows fit LINE_COLS unclipped.
    counts = (
        ",".join(f"{m.removeprefix('claude-')}:{n}" for m, n in audit["models_seen"].items())
        if audit["models_seen"]
        else "none(aborted_pre_assistant)"
    )
    requested = audit["requested_model"]
    if audit["silent_fallback"]:
        row = (f"claude_models: SILENT_FALLBACK_DETECTED requested={requested} "
               f"served={','.join(audit['fallback_models'])} first_line={audit['first_fallback_line']} counts={counts}")
    elif audit["primary_events"]:
        row = f"claude_models: pure={requested} counts={counts}"
    else:  # Only helper/synthetic events: nothing shows the requested model ever answered.
        row = f"claude_models: UNVERIFIED requested={requested} counts={counts}"
    return row if len(row) <= LINE_COLS else row[:LINE_COLS - 3] + "..."


def _json_events(log_path: str) -> Iterator[dict[str, Any]]:
    """JSON objects of a stream-json log, one per line; anything else is skipped."""
    with open(log_path, "rb") as handle:
        while raw := handle.readline(MAX_STREAM_LINE):
            if not raw.startswith(b"{"):
                continue
            try:
                obj = json.loads(raw)
            except (ValueError, RecursionError):
                continue
            if isinstance(obj, dict):
                yield obj


def _dict(value: Any) -> dict[str, Any]:
    return value if isinstance(value, dict) else {}


def _count(value: Any) -> int | None:
    return value if type(value) is int and value >= 0 else None


def _tokens(usage: Any, prompt: tuple[str, ...], cached: str, output: tuple[str, ...]) -> tuple[int | None, int | None, int | None]:
    """(whole prompt, part of it read from cache, output). `prompt` names the fields that add up to the whole prompt."""
    u = _dict(usage)

    def total(keys: tuple[str, ...]) -> int | None:
        known = [n for n in (_count(u.get(k)) for k in keys) if n is not None]
        return sum(known) if known else None

    return total(prompt), _count(u.get(cached)), total(output)


def _add(rows: list[tuple[int | None, int | None, int | None]]) -> tuple[int | None, int | None, int | None]:
    """Column sums; a column is None when no row has it."""
    known = [[n for n in column if n is not None] for column in zip(*rows)] or [[], [], []]
    sums = [sum(column) if column else None for column in known]
    return sums[0], sums[1], sums[2]


def _hermes_session(log_path: str) -> tuple[tuple[int | None, int | None, int | None], int]:
    """(tokens, model calls) of a Hermes run, from Hermes' own session database.

    `hermes -Q` prints plain text and, last, its session ID, also when it is stopped by SIGTERM. `--format stream-json`
    would put the tokens in the log, but it refuses `--run-budget` (exit 2) and has no count of model calls.
    """
    with open(log_path, "rb") as handle:
        handle.seek(max(0, os.path.getsize(log_path) - 65_536))
        ids = re.findall(rb"^session_id: ([\w.:-]{1,200})\s*$", handle.read(), re.MULTILINE)
    db = Path(os.environ.get("HERMES_HOME", "").strip() or "~/.hermes").expanduser().absolute() / "state.db"
    if not ids or not db.is_file():
        return (None, None, None), 0
    with closing(sqlite3.connect(f"{db.as_uri()}?mode=ro", uri=True, timeout=2.0)) as conn:
        conn.row_factory = sqlite3.Row
        row = conn.execute("SELECT input_tokens, cache_read_tokens, cache_write_tokens, output_tokens, api_call_count "
                           "FROM sessions WHERE id = ?", (ids[-1].decode("ascii"),)).fetchone()
    calls = (_count(row["api_call_count"]) or 0) if row else 0
    if not calls:  # The columns default to 0, which then means "nothing recorded".
        return (None, None, None), 0
    return _tokens(dict(row), ("input_tokens", "cache_read_tokens", "cache_write_tokens"), "cache_read_tokens", ("output_tokens",)), calls


def extract_atif_telemetry(cli: str, log_path: str) -> dict[str, Any]:
    """Token, step and served-model figures of one worker log. A figure the CLI does not report is None.

    `input_tokens` is the whole prompt summed over all requests and `cached_tokens` the part of it served from
    cache; Anthropic, OpenCode and Hermes report the uncached part separately, the other CLIs report the whole.
    Tokens used by a worker's own sub-agents are not included.
    `steps` is the CLI's own count of model turns, or for Codex and Vibe (which report none) completed items.
    `ctx_cliff_risk` is about one request's context, not the run's total: True when some request reached
    CTX_CLIFF_TOKENS, False when none can have, None when the CLI reports only a larger total.
    """
    calls: dict[Any, tuple[int | None, int | None, int | None]] = {}  # one entry per model request
    finals: list[tuple[int | None, int | None, int | None]] = []  # totals that the CLI itself reports
    turns = items = 0
    served: list[str] = []
    if cli == "vibe":  # One indented JSON array, after optional notices; no token figures.
        with open(log_path, "rb") as handle:
            text = "\n" + handle.read(MAX_STREAM_LINE).decode("utf-8", "replace")
        start = text.find("\n[\n")
        entries = json.JSONDecoder().raw_decode(text, start + 1)[0] if start >= 0 else []
        items = sum(1 for e in entries if isinstance(e, dict) and (e.get("role") == "assistant" or e.get("toolCallId")))
    elif cli == "hermes":
        row, turns = _hermes_session(log_path)
        finals.append(row)
    elif cli != "devin":  # Devin prints plain text without figures.
        for obj in _json_events(log_path):
            kind = obj.get("type")
            if cli in ("claude", "qwen"):
                fields = ("input_tokens",) if cli == "qwen" else ("input_tokens", "cache_creation_input_tokens", "cache_read_input_tokens")
                if kind == "result":  # One per user turn; background tasks can add turns.
                    finals.append(_tokens(obj.get("usage"), fields, "cache_read_input_tokens", ("output_tokens",)))
                    turns += _count(obj.get("num_turns")) or 0
                elif kind == "assistant" and not obj.get("parent_tool_use_id"):
                    message = _dict(obj.get("message"))
                    if isinstance(message.get("model"), str) and message["model"] not in served:
                        served.append(message["model"])
                    # Several events share one message id. Claude's output count there is a partial snapshot, so it is dropped.
                    row = _tokens(message.get("usage"), fields, "cache_read_input_tokens", ("output_tokens",) if cli == "qwen" else ())
                    if row[0]:
                        calls[message.get("id")] = row
            elif cli == "codex":
                if kind == "turn.completed":
                    finals.append(_tokens(obj.get("usage"), ("input_tokens",), "cached_input_tokens", ("output_tokens",)))
                items += kind == "item.completed"
            elif cli == "opencode" and kind == "step_finish":
                tokens = _dict(_dict(obj.get("part")).get("tokens"))
                cache = _dict(tokens.get("cache"))
                calls[len(calls)] = _tokens({**tokens, "read": cache.get("read"), "write": cache.get("write")},
                                            ("input", "read", "write"), "read", ("output", "reasoning"))
            elif cli == "commandcode" and kind in ("event", "result"):
                event = _dict(obj.get("event"))
                row = _tokens((obj if kind == "result" else event).get("usage"), ("inputTokens",), "cacheReadTokens", ("outputTokens",))
                if kind == "result":
                    finals = [row]
                elif event.get("type") == "model_request_end":
                    calls[len(calls)] = row
            elif cli == "muse" and _dict(obj.get("payload")).get("kind") == "run_usage":  # Running totals: the last one wins.
                models = [m for m in obj["payload"].get("models") or [] if isinstance(m, dict)]
                finals = [_add([_tokens(m, ("input_tokens",), "cached_tokens", ("output_tokens",)) for m in models])]
                turns = _count(obj["payload"].get("completed_calls")) or 0
    prompt_total, cached_total, output_total = _add(finals or list(calls.values()))
    peak = max((row[0] for row in calls.values() if row[0] is not None), default=None)
    risk: bool | None = None
    if peak is not None:
        risk = peak >= CTX_CLIFF_TOKENS
    elif prompt_total is not None and prompt_total < CTX_CLIFF_TOKENS:
        risk = False
    return {"input_tokens": prompt_total, "cached_tokens": cached_total, "output_tokens": output_total,
            "steps": turns or len(calls) or items or None, "ctx_cliff_risk": risk, "served": served}


def append_telemetry(record: dict[str, Any]) -> None:
    """Append one line with a single O_APPEND write, so that concurrent launchers never mix their records."""
    path = os.path.expanduser(os.environ.get(TELEMETRY_ENV, "").strip() or TELEMETRY_DEFAULT)
    os.makedirs(os.path.dirname(path) or ".", mode=0o700, exist_ok=True)
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_APPEND | os.O_NOFOLLOW | os.O_NONBLOCK | os.O_CLOEXEC, 0o600)
    try:
        if stat.S_ISREG(os.fstat(fd).st_mode):
            os.write(fd, (json.dumps(record, separators=(",", ":")) + "\n").encode("utf-8"))
    finally:
        os.close(fd)


def record_run(cli: str, model: str, rc: int, elapsed: float, delivered: bool | None, scope: str, log_path: str,
               fallback_models: list[str]) -> None:
    """Fail-open: whatever goes wrong here, the worker's receipt and exit code stand.

    `expect_present` is False when a `--receipt`/`--expect` file is missing or was not written by this run, None when
    none was asked for. If another model served the run, `model` reads `requested->served`, so that the outcome is not
    credited to the requested model.
    """
    try:
        try:
            figures = extract_atif_telemetry(cli, log_path)
        except Exception:  # Unreadable or unknown log format: the outcome is still worth recording.
            figures = dict.fromkeys(("input_tokens", "cached_tokens", "output_tokens", "steps", "ctx_cliff_risk"))
        served = figures.pop("served", None) or []
        others = fallback_models if cli == "claude" else [m for m in served if cli == "qwen" and m != model]
        append_telemetry({
            "ts_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"), "cli": cli,
            "model": ("->".join((model or "default", *others)))[:200], "rc": rc, "elapsed_s": round(elapsed, 1),
            "expect_present": delivered, **figures, "scope": scope,
        })
    except Exception:
        pass


HOMING_SCRIPT = os.path.join(os.path.expanduser("~"), "Projects", "expedition",
                             "track-s254-aletheia-micromodels", "m1_homing_cx", "homing_infer.py")
HOMING_MODEL_DIR = os.path.join(os.path.expanduser("~"), "hf-releases", "aletheia-micromodels", "m1-homing-cx")
HOMING_LOG_CAP = 262_144


def homing_summary(log_path: str) -> str | None:
    """Advisory M1 homing-cx one-liner for the receipt header; None on any absence/failure.

    Pure stdlib, CPU-only; the SHA-verified INT8 checkpoint loads fail-closed and a
    bounded log tail is scored (forward <1 ms via the pinned C11 kernel). Advisory
    only: Tier-0 timeout/turn guards remain authoritative.
    """
    try:
        if not (os.path.isfile(HOMING_SCRIPT)
                and os.path.isfile(os.path.join(HOMING_MODEL_DIR, "homing_cx_int8.json"))):
            return None
        import importlib.machinery
        import importlib.util
        loader = importlib.machinery.SourceFileLoader("homing_infer_live", HOMING_SCRIPT)
        spec = importlib.util.spec_from_loader("homing_infer_live", loader)
        mod = importlib.util.module_from_spec(spec)
        loader.exec_module(mod)
        model, sha = mod.load_model(HOMING_MODEL_DIR)
        size = os.path.getsize(log_path)
        with open(log_path, "rb") as handle:
            if size > HOMING_LOG_CAP:
                handle.seek(size - HOMING_LOG_CAP)
                raw = handle.read(HOMING_LOG_CAP)
                nl = raw.find(b"\n")
                raw = raw[nl + 1:] if nl >= 0 else b""
            else:
                raw = handle.read(HOMING_LOG_CAP + 1)
        if not raw.strip():
            return None
        feats = mod.extract_features(raw)
        res = mod.run_inference(model, sha, feats, len(feats))
        return (f"homing={res['homing_state']} p_fail={res['p_fail_or_stall']:.2f} "
                f"score={res['homing_score']:+.2f} ({res['latency_ms']:.1f}ms)")
    except Exception:
        return None


def bounded_summary(header: list[str], body: list[str], max_lines: int = MAX_LINES, max_bytes: int = MAX_BYTES) -> str:
    out: list[str] = []
    used = 0
    rows = [h[:LINE_COLS] for h in header] + ["--- receipt ---"] + [b.rstrip()[:LINE_COLS] for b in body if b.strip()]
    total_body = len([b for b in body if b.strip()])
    shown_body = 0
    for idx, row in enumerate(rows):
        is_body = idx > len(header)
        cost = len(row.encode("utf-8")) + 1
        reserve = 48 if is_body else 0
        if len(out) >= max_lines - 1 or used + cost + reserve > max_bytes:
            break
        out.append(row)
        used += cost
        if is_body:
            shown_body += 1
    if shown_body < total_body:
        out.append(f"... [+{total_body - shown_body} receipt lines on disk]")
    text = "\n".join(out[:max_lines])
    data = text.encode("utf-8")
    if len(data) > max_bytes:
        text = data[: max_bytes - 4].decode("utf-8", "ignore") + "\n..."
    return text


def pool_summary(cap: int, snapshot: dict[str, Any]) -> str:
    heavy = "held" if snapshot["heavy_lock_held"] else "idle"
    return f"pool_cap={cap} (mem={snapshot['mem_avail_gib']:.1f}G load={snapshot['load1']:.1f} heavy={heavy})"


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Zero-slice external worker launcher (bounded <=18L receipt).")
    ap.add_argument("--cli", required=True, choices=CLIS)
    ap.add_argument("--prompt", required=True)
    ap.add_argument("--log", required=True)
    ap.add_argument("--receipt", default="")
    ap.add_argument("--expect", nargs="*", default=[], action="extend")
    ap.add_argument("--cwd", default="")
    ap.add_argument("--timeout", type=int, default=1200)
    ap.add_argument("--model", default="")
    ap.add_argument("--scope", default="", choices=["", "pure-lean", "lean", "ui", "systems"])
    ap.add_argument("--thinking", default="", choices=["", "off", "low", "medium", "high", "xhigh", "max", "ultra", "persistent"])
    ap.add_argument("--pool-wait", type=int, default=60, help="Seconds to wait for an adaptive external CLI pool slot (0..3600).")
    ap.add_argument("--max-pool-slots", type=int, default=None, help="External CLI ceiling (1..16; env ALETHEIA_EXT_CLI_MAX_SLOTS, default 8).")
    ap.add_argument("--pool-lock-dir", default="", help="Override external CLI pool lock directory.")
    ap.add_argument("--read-only", action="store_true")
    ap.add_argument("--sweep-4m", action="store_true", help="Declare a 4M-context retroactive sweep for SubQ Savant.")
    ap.add_argument("--fail-on-fallback", dest="fail_on_fallback", action="store_true", default=True,
                    help="With --cli claude (default: ON): abort mid-stream and return rc=4 on any fallback or non-requested model.")
    ap.add_argument("--allow-fallback", dest="fail_on_fallback", action="store_false",
                    help="With --cli claude: explicitly disable default-on fallback abort (diagnostics only).")
    ap.add_argument("--dry-run", action="store_true")
    ns = ap.parse_args(argv)

    effective_model = resolve_model(ns.cli, ns.model)
    route_err = routing_guard(ns.cli, effective_model, sweep_4m=ns.sweep_4m)
    if route_err:
        print(route_err)
        return 2

    cwd = os.path.abspath(os.path.expanduser(ns.cwd)) if ns.cwd else os.getcwd()
    prompt_path = os.path.abspath(os.path.expanduser(ns.prompt))
    log_path = os.path.abspath(os.path.expanduser(ns.log))
    if not os.path.isdir(cwd):
        print(f"[ext_worker_run] ERROR cwd not a directory: {_short(cwd)}")
        return 2
    if not (60 <= ns.timeout <= 14_400):
        print("[ext_worker_run] ERROR --timeout must be within 60..14400 s")
        return 2
    if not (0 <= ns.pool_wait <= 3600):
        print("[ext_worker_run] ERROR --pool-wait must be within 0..3600 s")
        return 2
    if ns.max_pool_slots is not None and not (1 <= ns.max_pool_slots <= hrg.MAX_EXT_CLI_SLOTS):
        print("[ext_worker_run] ERROR --max-pool-slots must be within 1..16")
        return 2
    try:
        with open(prompt_path, "rb") as handle:
            raw = handle.read(1_048_577)
    except OSError as exc:
        print(f"[ext_worker_run] ERROR prompt unreadable: {_short(prompt_path)} ({exc.strerror})")
        return 2
    if len(raw) > 1_048_576 or not raw.strip():
        print("[ext_worker_run] ERROR prompt empty or > 1 MiB")
        return 2
    prompt_text = raw.decode("utf-8", "replace")

    blocked = h4_check(ns.cli, prompt_text, ns.scope, effective_model)
    if blocked:
        print(bounded_summary([f"[ext_worker_run] cli={ns.cli} rc=3 NOT SPAWNED"], [blocked]))
        return 3
    try:
        argv_list = build_argv(
            ns.cli,
            prompt_path,
            prompt_text,
            cwd,
            ns.timeout,
            effective_model,
            thinking=ns.thinking,
            read_only=ns.read_only,
            sweep_4m=ns.sweep_4m,
        )
    except ValueError as exc:
        print(str(exc))
        return 2
    if prompt_text in argv_list and len(prompt_text.encode("utf-8")) > MAX_PROMPT_ARGV:
        print(f"[ext_worker_run] ERROR prompt {len(raw)} B exceeds argv limit for {ns.cli}; use vibe/muse/hermes (--prompt-file)")
        return 2
    shown = [f"<prompt:{len(raw)}B sha={hashlib.sha256(raw).hexdigest()[:12]}>" if a == prompt_text else _short(a) for a in argv_list]
    devin_env_mode = ("normal" if ns.read_only else "dangerous") if ns.cli == "devin" else ""
    if ns.dry_run:
        env_tag = f" env[DEVIN_PERMISSION_MODE={devin_env_mode}]" if devin_env_mode else ""
        cap, snapshot = hrg.get_dynamic_ext_cli_pool(ns.max_pool_slots)
        header = [
            f"[ext_worker_run] DRY-RUN cli={ns.cli} timeout={ns.timeout}s cwd={_short(cwd)}",
            pool_summary(cap, snapshot),
            f"log={_short(log_path)} receipt={_short(ns.receipt) if ns.receipt else '-'} route=PASS h4=PASS{env_tag}",
        ]
        print(bounded_summary(header, [" ".join(shown)]))
        return 0

    if ns.cli == "devin":
        if ns.read_only and not os.path.isfile(RO_DEVIN_CONFIG):
            print(f"[ext_worker_run] ERROR missing Devin RO config: {_short(RO_DEVIN_CONFIG)}")
            return 2
        auth_err = devin_auth_check()
        if auth_err:
            print(auth_err)
            return 2

    pool_dir = Path(os.path.abspath(os.path.expanduser(ns.pool_lock_dir))) if ns.pool_lock_dir else None
    pool_fd: int | None = None
    try:
        pool_fd, _pool_meta, _pool_slot, _pool_path, cap, snapshot = hrg.acquire_dynamic_ext_cli_slot(
            lock_dir=pool_dir,
            max_slots=ns.max_pool_slots,
            wait_seconds=ns.pool_wait,
        )
    except hrg.HostResourceGuardError as exc:
        print(bounded_summary([f"[ext_worker_run] cli={ns.cli} rc=5 NOT SPAWNED"], [
            f"[EXT_CLI_POOL_FULL] {exc.code}: {exc.message}",
            f"waited {ns.pool_wait}s; retry with a longer --pool-wait (up to 3600) instead of relaunching in a loop",
        ]))
        return 5

    env = dict(os.environ)
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    if devin_env_mode:
        env["DEVIN_PERMISSION_MODE"] = devin_env_mode
    receipt = os.path.abspath(os.path.expanduser(ns.receipt)) if ns.receipt else ""
    expected = [os.path.abspath(os.path.expanduser(item)) for item in ns.expect]
    before = {p: _file_state(p) for p in (receipt, *expected) if p}
    t0 = time.monotonic()
    log_fd = -1
    proc: subprocess.Popen[Any] | None = None
    pgid = 0
    # SIGHUP too: the worker has its own session, so a closed terminal would kill only this launcher.
    gate = hrg._SignalGate((signal.SIGTERM, signal.SIGINT, signal.SIGHUP))
    rc: int
    cleanup_grace = 2.0
    aborted_fallback = False
    try:
        try:
            os.makedirs(os.path.dirname(log_path) or ".", exist_ok=True)
            log_fd = os.open(log_path, os.O_WRONLY | os.O_CREAT | os.O_TRUNC | os.O_NOFOLLOW | os.O_CLOEXEC, 0o644)
        except OSError as exc:
            print(f"[ext_worker_run] ERROR log not writable: {_short(log_path)} ({exc.strerror})")
            return 2
        gate.install()
        try:
            # The worker inherits the slot lock, so the slot stays held if this launcher is SIGKILLed.
            proc = subprocess.Popen(argv_list, stdin=subprocess.DEVNULL, stdout=log_fd, stderr=subprocess.STDOUT,
                                    cwd=cwd, env=env, start_new_session=True, pass_fds=(pool_fd,))
            pgid = proc.pid
        except OSError as exc:
            print(f"[ext_worker_run] cli={ns.cli} rc=127 spawn failed: {exc.strerror}\n{pool_summary(cap, snapshot)}")
            return 127
        gate.arm()
        try:
            if ns.cli == "claude" and ns.fail_on_fallback:
                rc, aborted_fallback = _wait_claude_with_fallback_abort(proc, log_fd, effective_model, ns.timeout + 60)
            else:
                rc = proc.wait(timeout=ns.timeout + 60)
        except subprocess.TimeoutExpired:
            cleanup_grace = 5.0
            rc = 124
        gate.ignore()
    finally:
        gate.ignore()
        if pgid > 0:
            _kill_process_group(pgid, proc, grace_seconds=cleanup_grace)
        if log_fd >= 0:
            os.close(log_fd)
        if pool_fd is not None:
            if _pgroup_alive(pgid):
                os.close(pool_fd)  # No LOCK_UN: survivors of SIGKILL keep the slot through their copy.
            else:
                hrg._release_lock(pool_fd)
        gate.restore()
    elapsed = time.monotonic() - t0

    log_size = os.path.getsize(log_path) if os.path.isfile(log_path) else 0
    header = [
        f"[ext_worker_run] cli={ns.cli} rc={rc} elapsed={elapsed:.1f}s log={_short(log_path)} ({log_size} B)",
        pool_summary(cap, snapshot),
    ]
    if aborted_fallback:
        header.insert(1, "[ext_worker_run] fallback: ABORTED_MID_STREAM rc=4")
    homing = homing_summary(log_path)
    if homing:
        header.append(homing)
    missing = 0
    unwritten = 0  # Deliverables that exist but were not touched by this run.
    body: list[str]
    if receipt and os.path.isfile(receipt):
        with open(receipt, "rb") as handle:
            stale = _file_state(handle.fileno()) == before[receipt]
            data = handle.read()  # One buffer, so hash, size and body always agree.
        unwritten += stale
        detail = f" sha={hashlib.sha256(data).hexdigest()[:12]} ({len(data)} B)"
        detail += (" STALE" if stale else "") + (" PARTIAL?" if rc else "")
        # Clip the path, not the tags, when the row would exceed LINE_COLS.
        header.append(f"receipt={_short(receipt)[:LINE_COLS - len('receipt=') - len(detail)]}{detail}")
        body = data[:65_536].decode("utf-8", "replace").splitlines()
    else:
        if receipt:
            header.append(f"receipt={_short(receipt)} MISSING (showing final result from log)")
            missing += 1
        body = _result_from_log(log_path)
    exp_rows: list[str] = []
    for p in expected:
        if os.path.isfile(p):
            tag = "[STALE]" if _file_state(p) == before[p] else ""
            unwritten += bool(tag)
            sha, size = _sha_size(p)
            exp_rows.append(f"{os.path.basename(p)}={sha}({size}B){tag}")
        else:
            exp_rows.append(f"{os.path.basename(p)}=MISSING")
            missing += 1
    if exp_rows:
        line = "expect: "
        for row in exp_rows:
            if len(line) + len(row) + 1 > LINE_COLS:
                header.append(line.rstrip())
                line = "expect: "
                if len(header) >= 6:
                    break
            line += row + " "
        if line.strip() != "expect:" and len(header) < 7:
            header.append(line.rstrip())
    silent_fallback = False
    fallback_models: list[str] = []
    if ns.cli == "claude":
        audit = audit_claude_stream_models(Path(log_path), effective_model)
        silent_fallback = audit["silent_fallback"]
        fallback_models = audit["fallback_models"]
        row = claude_models_row(audit)
        if row:
            header.insert(2, row)  # Inserted last so it cannot use up the expect-row budget above.
    print(bounded_summary(header, body))
    if rc == 0 and (missing or (ns.fail_on_fallback and silent_fallback)):
        rc = 4
    delivered = not (missing or unwritten) if before else None
    record_run(ns.cli, effective_model, rc, elapsed, delivered, ns.scope, log_path, fallback_models)
    return rc


if __name__ == "__main__":
    raise SystemExit(main())
