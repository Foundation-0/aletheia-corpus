#!/usr/bin/env python3
"""PreInvocation hook: detect new compaction CHECKPOINT events in transcriptPath
and inject a one-shot Aletheia Method SOP re-anchor reminder.

Portable across machines, stdlib-only, zero bare asserts, fail-open to `{}` on
unexpected I/O issues so it can never wedge a conversation turn.
"""

from __future__ import annotations

import hashlib
import json
import os
import select
import sys
import tempfile
from pathlib import Path
from typing import Any


REMINDER_TEXT = (
    "[aletheia-research post-compaction re-anchor] A new context compaction checkpoint "
    "was detected. Before launching new tracks, writing reports, or opening PRs, "
    "immediately loop back to The Aletheia Method (Section 4 of `skills/aletheia-research/SKILL.md`): "
    "(1) keep orchestrator reads bounded (<=40 lines / <=4096 B per CS-29, using <=20-line `read_file` slices or `head -n <=20 | cut -c1-160` on wide-line `*_REPORT.md`/`BRIEF_*.md`/`PORTALS_*.md`/`*VERDICT*.json` >=3.6 KiB) and NEVER run inline "
    "`python3 -c` transcript/goldmine-recovery scripts in `@coordinator` — offload transcript extraction, "
    "re-reads of `skills/aletheia-research/SKILL.md`, `skills/aletheia-research/references/QUICK_REFERENCE.md`, "
    "`cartography/frontier_portals.md`, `verification/AUDIT_LOG.md`, `aletheia diagnose`, "
    "and `BRIEF_*.md` drafting (using `$HOME`/relative paths, zero `unix_home_path` leaks) to a fresh "
    "0-context ephemeral `thin-worker` (`hydrogen-xhigh`, returning <=8 lines + disk paths + SHA-256s); "
    "when parsing truncated `steps/*/output.txt` overflow files, strip leading `Created At:`/`Completed At:` "
    "lines before `json.loads()`; pipe `grep`/`tail` over wide cartography/log lines "
    "(`frontier_portals.md`, `EXPERIMENTATION_QUEUE.md`, `AUDIT_LOG.md`) through `| cut -c1-160 | tail -n <=8` "
    "and inspect `members.json` via `jq 'select(.value.killed!=true)'` (never `4 KiB+` `swarm status` or "
    "`4,120 B` truncation wrappers); "
    "(2) verify `CS-01..CS-31` drift, Host CPU-RAM + GPU Single-Loader Serialization (`heavy_model_loader.lock`, "
    "`MemAvailable >= 12 GiB`, `nvidia-smi < 300 MiB`, max 1 multi-GB model worker at a time to prevent `systemd-oomd` kills), "
    "and live `isPrivate`/`state`/`headRefOid`; "
    "(3) actively document new findings/obstructions on disk and enforce SOP-17/SOP-20/SOP-21 context, cache, "
    "and rolling-window Kaizen discipline (kill [done] / >150K idle workers, run `kaizen_session_scanner.py` "
    "+ ephemeral `kaizen-optimizer` verified auto-fixes with fail-closed backup/rollback without stalling); "
    "(4) sync `Foundation-0/aletheia-corpus` immediately whenever a new finding is even suspected "
    "so traces are preserved against data loss (honoring strict secret scrubbing and privacy isolation); "
    "and (5) surface a concise 2-4 line visible Post-Compaction Re-Anchor & Active-Portal Retention receipt "
    "(verifying `PORTALS_*`/`frontier_portals.md`/`EXPERIMENTATION_QUEUE.md` SHA-256s + `CS-01..CS-31` status) "
    "in chat before parking on `swarm_wait` (never silent compaction recovery)."
)


def _state_dir() -> Path:
    plugin_data = os.environ.get("PLUGIN_DATA", "").strip()
    if plugin_data:
        return Path(plugin_data)
    xdg_cache = os.environ.get("XDG_CACHE_HOME", "").strip()
    if xdg_cache:
        return Path(xdg_cache) / "aletheia-research-hooks"
    return Path.home() / ".cache" / "aletheia-research-hooks"


def _state_file(conversation_id: str) -> Path:
    digest = hashlib.sha256(conversation_id.encode("utf-8")).hexdigest()[:24]
    return _state_dir() / f"compaction_state_{digest}.json"


def _load_state(path: Path) -> dict[str, int]:
    try:
        raw = path.read_text(encoding="utf-8")
        data = json.loads(raw)
        if not isinstance(data, dict):
            return {"offset": 0, "last_checkpoint_step": -1}
        offset = data.get("offset", 0)
        last_cp = data.get("last_checkpoint_step", -1)
        if type(offset) is not int or offset < 0:
            offset = 0
        if type(last_cp) is not int:
            last_cp = -1
        return {"offset": offset, "last_checkpoint_step": last_cp}
    except Exception:
        return {"offset": 0, "last_checkpoint_step": -1}


def _save_state(path: Path, offset: int, last_checkpoint_step: int) -> None:
    try:
        path.parent.mkdir(parents=True, exist_ok=True)
        payload = json.dumps(
            {"offset": offset, "last_checkpoint_step": last_checkpoint_step},
            separators=(",", ":"),
            sort_keys=True,
        )
        fd, tmp_name = tempfile.mkstemp(prefix=".cp_state_", dir=str(path.parent))
        try:
            with os.fdopen(fd, "w", encoding="utf-8") as handle:
                handle.write(payload)
            os.replace(tmp_name, path)
        except Exception:
            try:
                os.unlink(tmp_name)
            except OSError:
                pass
    except Exception:
        pass


def _scan_new_checkpoints(transcript_path: Path, start_offset: int) -> tuple[int, int]:
    """Return (new_offset, highest_checkpoint_step_found_or_minus_one)."""
    try:
        size = transcript_path.stat().st_size
    except OSError:
        return start_offset, -1

    offset = 0 if size < start_offset else start_offset
    if size == offset:
        return offset, -1

    highest_cp = -1
    new_offset = offset
    try:
        with transcript_path.open("rb") as handle:
            handle.seek(offset)
            while True:
                line_start = handle.tell()
                raw_line = handle.readline()
                if not raw_line:
                    break
                if not raw_line.endswith(b"\n"):
                    # Partial line still being written; stop before it.
                    new_offset = line_start
                    break
                new_offset = handle.tell()
                if b"CHECKPOINT" not in raw_line:
                    continue
                try:
                    entry = json.loads(raw_line.decode("utf-8", errors="replace"))
                except Exception:
                    continue
                if isinstance(entry, dict) and entry.get("type") == "CHECKPOINT":
                    step_idx = entry.get("step_index", 0)
                    if type(step_idx) is int and step_idx > highest_cp:
                        highest_cp = step_idx
                    elif highest_cp < 0:
                        highest_cp = 0
    except OSError:
        return start_offset, -1
    return new_offset, highest_cp


def process_event(payload: dict[str, Any]) -> dict[str, Any]:
    conv_id = payload.get("conversationId")
    transcript_raw = payload.get("transcriptPath")
    if not isinstance(conv_id, str) or not conv_id.strip():
        return {}
    if not isinstance(transcript_raw, str) or not transcript_raw.strip():
        return {}

    transcript_path = Path(transcript_raw)
    if not transcript_path.is_file():
        return {}

    state_path = _state_file(conv_id)
    state = _load_state(state_path)
    new_offset, found_cp = _scan_new_checkpoints(transcript_path, state["offset"])

    last_cp = state["last_checkpoint_step"]
    if found_cp > last_cp:
        _save_state(state_path, new_offset, found_cp)
        return {
            "injectSteps": [
                {
                    "systemMessage": {
                        "systemMessage": REMINDER_TEXT,
                    }
                }
            ]
        }

    if new_offset != state["offset"]:
        _save_state(state_path, new_offset, last_cp)
    return {}


def _read_stdin_nonblocking() -> str:
    if sys.stdin is None or sys.stdin.isatty():
        return ""
    if os.name == "posix":
        try:
            ready, _, _ = select.select([sys.stdin], [], [], 0.05)
            if not ready:
                return ""
        except Exception:
            pass
    return sys.stdin.read()


def _self_test() -> dict[str, Any]:
    if "skills/aletheia-research/references/QUICK_REFERENCE.md" not in REMINDER_TEXT:
        raise ValueError("REMINDER_TEXT missing references/QUICK_REFERENCE.md path")
    if "<=40 lines" not in REMINDER_TEXT or "Created At:" not in REMINDER_TEXT:
        raise ValueError("REMINDER_TEXT missing CS-29 bounded re-anchor guard")
    if "inline `python3 -c`" not in REMINDER_TEXT or "heavy_model_loader.lock" not in REMINDER_TEXT:
        raise ValueError("REMINDER_TEXT missing Cycle-8 inline-python or K-06 single-loader guard")
    if "unix_home_path" not in REMINDER_TEXT:
        raise ValueError("REMINDER_TEXT missing K-03 unix_home_path guard")
    if "| cut -c1-160" not in REMINDER_TEXT or "visible Post-Compaction Re-Anchor" not in REMINDER_TEXT:
        raise ValueError("REMINDER_TEXT missing Cycle-27 cut-160 or visible post-compaction receipt guard")
    if "<=20-line" not in REMINDER_TEXT or "BRIEF_*.md" not in REMINDER_TEXT:
        raise ValueError("REMINDER_TEXT missing Cycle-30 wide-line read_file slice guard")
    with tempfile.TemporaryDirectory(prefix="reanchor_selftest_") as tmp_str:
        tpath = Path(tmp_str) / "transcript.jsonl"
        tpath.write_text(
            json.dumps({"type": "CHECKPOINT", "step_index": 7}) + "\n",
            encoding="utf-8",
        )
        old_pd = os.environ.get("PLUGIN_DATA")
        os.environ["PLUGIN_DATA"] = str(Path(tmp_str) / "state")
        try:
            r1 = process_event({"conversationId": "selftest-conv", "transcriptPath": str(tpath)})
            r2 = process_event({"conversationId": "selftest-conv", "transcriptPath": str(tpath)})
        finally:
            if old_pd is None:
                os.environ.pop("PLUGIN_DATA", None)
            else:
                os.environ["PLUGIN_DATA"] = old_pd
        if "injectSteps" not in r1 or r2 != {}:
            raise ValueError("checkpoint re-anchor idempotency check failed")
    return {"schema": "aletheia.post_compaction_reanchor.self_test.v1", "passed": True}


def main() -> int:
    if len(sys.argv) == 2 and sys.argv[1] == "--self-test":
        try:
            sys.stdout.write(json.dumps(_self_test(), sort_keys=True) + "\n")
            return 0
        except Exception as exc:
            sys.stderr.write(f"ERROR[SELF_TEST_FAILED]: {exc}\n")
            return 2
    try:
        raw = _read_stdin_nonblocking()
        if not raw.strip():
            sys.stdout.write("{}\n")
            return 0
        payload = json.loads(raw)
        if not isinstance(payload, dict):
            sys.stdout.write("{}\n")
            return 0
        result = process_event(payload)
        sys.stdout.write(json.dumps(result, separators=(",", ":")) + "\n")
    except Exception:
        sys.stdout.write("{}\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
