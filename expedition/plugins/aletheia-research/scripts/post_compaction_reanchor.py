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
    "immediately loop back to The Aletheia Method (Section 4 of `aletheia-research/SKILL.md`): "
    "(1) re-read `SKILL.md` + `QUICK_REFERENCE.md` and any workspace-local runbook/living ledger; "
    "(2) check `cartography/frontier_portals.md` and `verification/AUDIT_LOG.md` for CS-01..CS-30 drift "
    "(run `aletheia diagnose` if in an expedition); "
    "(3) actively document new findings/obstructions on disk and enforce SOP-17/SOP-20/SOP-21 context, cache, "
    "thin-coordinator offload, and rolling-window Kaizen discipline (offload multi-file reads/edits, sweeps, "
    "retrievals, and >40-line logs to fresh 0-context ephemeral hydrogen-xhigh workers returning <=8-line receipts "
    "+ disk paths + SHA-256s and kill on [done]; keep manifests on disk, retire >150K idle workers, /compact "
    "before long idle gaps, and run cursor-watermarked `kaizen_session_scanner.py` + ephemeral `kaizen-optimizer` "
    "verified auto-fixes with fail-closed backup/rollback + 4-part notification cards without stalling); and "
    "(4) sync `Foundation-0/aletheia-corpus` immediately whenever a new finding is even suspected "
    "so traces are preserved against data loss (honoring strict secret scrubbing and privacy isolation)."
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


def main() -> int:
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
