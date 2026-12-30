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
import time
from pathlib import Path

TYPE_CHECKING = False  # Importing `typing` costs ~2 ms on every hook call.
if TYPE_CHECKING:
    from typing import Any


REMINDER_TEXT = (
    "[aletheia-research post-compaction re-anchor] Turn-1: run "
    "`python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/reanchor_receipt.py`; "
    "SOP-6/8/17/20/21 (`SKILL.md` §4, `QUICK_REFERENCE.md`): "
    "(1) @coordinator: `read_board(limit<=2)`, <=40L/4KB (<=8L tables, <=20L or <=25L|cut -c1-160 reports/BRIEF_*/AUDIT-*), "
    "0 inline `hf`/search_web/`python3 -c`/`swarm status` (offload $HOME, 0 unix_home_path, strip Created At:, jq live members.json->thin-worker <=8L/1500B); "
    "(2) K-06 heavy_model_loader.lock, CS-01..31, isPrivate/PRs, SOP-8 corpus sync, SOP-21 kaizen_watermark.json; "
    "(3) @coordinator: 2-4L receipt pre-swarm_wait; workers: 0 `tool_calls=[]` (post_message <=8L/1500B [done]+swarm_wait)."
)
_KAIZEN_DELTA_TEXT = (
    "[aletheia-kaizen-delta] @coordinator: answer the user first, then start both steps and wait on neither:\n"
    "1. Background, 0 LLM tokens: `nohup python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/kaizen_mechanical_sync.py "
    "> $HOME/.cache/kaizen_mechanical_sync.log 2>&1 &` (its first step writes `cartography/kaizen_delta_manifest.json`).\n"
    "2. `swarm add` a FRESH ephemeral `kaizen-delta` worker on `profiles/kaizen-ephemeral.md`, scoped to ONLY that manifest; "
    "`swarm kill` it on its `[done]`. Never reuse a persistent Kaizen worker for this."
)
_HIGH_CONTEXT_TOKENS_THRESHOLD = 240_000
_WORKER_FLUSH_TOKENS_THRESHOLD = 360_000
_MAX_CRYSTAL_SLICE_BYTES = 2900
_WORKER_FLUSH_TEXT = (
    "[aletheia-worker-flush-guard] Worker context reached >=360K tokens approaching the 450K overflow ceiling (SOP-17 / K-02). "
    "STOP issuing new bulk/unbounded reads or starting additional sub-problems/PRs; flush completed derivations, exact formulae (`FINDINGS.md`), & a <=40L state card "
    "to `scratch/` (or assigned track/repo) and close via `post_message` (`<=8L` `[done]`) + `swarm_wait` immediately."
)
_CONTEXT_GUARD_TEXT = (
    "[aletheia-context-guard] Context >=240K tokens without a recent checkpoint:\n"
    "- @coordinator: keep `read_board limit=1`, <=8L/<=20L slices, & offload heavy reads/scripts (native auto-compaction re-anchors from `coordinator_crystal.md` + `PI_IDEAS_LEDGER.md`).\n"
    "- Workers: follow `profiles/<role>.md`, keep slices <=120L, flush verbatim formulae to `FINDINGS.md`, & close via `post_message` (<=8L `[done]`) + `swarm_wait` (deep R4/Lean guards: `references/R4_AST_LEAN_HYGIENE.md`)."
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
            return {
                "offset": 0,
                "last_checkpoint_step": -1,
                "high_ctx_warned_cp": -2,
                "coord_warned_cp": -2,
                "worker_flush_warned_cp": -2,
            }
        offset = data.get("offset", 0)
        last_cp = data.get("last_checkpoint_step", -1)
        warned_cp = data.get("high_ctx_warned_cp", -2)
        coord_cp = data.get("coord_warned_cp", -2)
        flush_cp = data.get("worker_flush_warned_cp", -2)
        if type(offset) is not int or offset < 0:
            offset = 0
        if type(last_cp) is not int:
            last_cp = -1
        if type(warned_cp) is not int:
            warned_cp = -2
        if type(coord_cp) is not int:
            coord_cp = -2
        if type(flush_cp) is not int:
            flush_cp = -2
        return {
            "offset": offset,
            "last_checkpoint_step": last_cp,
            "high_ctx_warned_cp": warned_cp,
            "coord_warned_cp": coord_cp,
            "worker_flush_warned_cp": flush_cp,
        }
    except Exception:
        return {
            "offset": 0,
            "last_checkpoint_step": -1,
            "high_ctx_warned_cp": -2,
            "coord_warned_cp": -2,
            "worker_flush_warned_cp": -2,
        }


def _save_state(
    path: Path,
    offset: int,
    last_checkpoint_step: int,
    high_ctx_warned_cp: int = -2,
    coord_warned_cp: int = -2,
    worker_flush_warned_cp: int = -2,
) -> None:
    try:
        path.parent.mkdir(parents=True, exist_ok=True)
        payload = json.dumps(
            {
                "offset": offset,
                "last_checkpoint_step": last_checkpoint_step,
                "high_ctx_warned_cp": high_ctx_warned_cp,
                "coord_warned_cp": coord_warned_cp,
                "worker_flush_warned_cp": worker_flush_warned_cp,
            },
            separators=(",", ":"),
            sort_keys=True,
        )
        tmp_name = f"{path.parent}/.cp_state_{os.getpid()}_{time.monotonic_ns()}"
        fd = os.open(tmp_name, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW | os.O_CLOEXEC, 0o600)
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


def _latest_context_tokens(transcript_path: Path, *, tail_bytes: int = 32768) -> int:
    """Return latest positive `input_tokens + cache_read_tokens` from the tail of `transcript_path`."""
    try:
        size = transcript_path.stat().st_size
    except OSError:
        return 0
    if size <= 0:
        return 0
    offset = max(0, size - tail_bytes)
    try:
        with transcript_path.open("rb") as handle:
            if offset > 0:
                handle.seek(offset)
            raw = handle.read(tail_bytes)
    except OSError:
        return 0
    if not raw:
        return 0
    if offset > 0 and b"\n" in raw:
        raw = raw.split(b"\n", 1)[1]
    for raw_line in reversed(raw.splitlines()):
        if not raw_line.strip() or (b"input_tokens" not in raw_line and b"cache_read_tokens" not in raw_line):
            continue
        try:
            ev = json.loads(raw_line.decode("utf-8", errors="replace"))
        except Exception:
            continue
        if not isinstance(ev, dict):
            continue
        inp = ev.get("input_tokens")
        cache = ev.get("cache_read_tokens")
        total = (inp if type(inp) is int and inp >= 0 else 0) + (cache if type(cache) is int and cache >= 0 else 0)
        if total > 0:
            return total
    return 0


_CRYSTAL_READ_CAP_BYTES = 256 * 1024
_LEDGER_TAIL_BYTES = 64 * 1024
_SLOT5_MIN_BYTES = 600
_SLOT4_MIN_BYTES = 900
_LEDGER_MAX_ROWS = 3
_LEDGER_ROW_MAX_BYTES = 160
_CRYSTAL_HEADER = "[aletheia-crystal-reanchor] Verbatim equations & living PI threads (auto-restored post-compaction):"
_LEDGER_LABEL = "PI_IDEAS_LEDGER newest LPI rows (tail):"
_DISPLAY_FENCES = ("$$", "\\[", "\\]")


def _warn(msg: str) -> None:
    """Report a non-fatal hook problem on stderr (stdout stays valid JSON)."""
    try:
        sys.stderr.write(f"WARN[post_compaction_reanchor]: {msg}\n")
    except (OSError, ValueError):
        return


def _nbytes(line: str) -> int:
    """Byte cost of one output line including its joining newline."""
    return len(line.encode("utf-8")) + 1


def _utf8_clip(text: str, max_bytes: int) -> str:
    """Clip `text` to <= max_bytes UTF-8 bytes without splitting a multibyte char."""
    raw = text.encode("utf-8")
    if len(raw) <= max_bytes:
        return text
    if max_bytes <= 3:
        return raw[: max(0, max_bytes)].decode("utf-8", errors="ignore")
    return raw[: max_bytes - 3].decode("utf-8", errors="ignore") + "\u2026"


def _read_head_capped(path: Path, cap: int) -> str:
    """Read at most `cap` bytes; drop a partial trailing line when the file was longer."""
    with path.open("rb") as handle:
        raw = handle.read(cap + 1)
    if len(raw) > cap:
        _warn(f"{path.name} exceeds {cap} B; parsing first {cap} B only")
        raw = raw[:cap]
        cut = raw.rfind(b"\n")
        if cut >= 0:
            raw = raw[: cut + 1]
    return raw.decode("utf-8", errors="replace")


def _read_tail(path: Path, tail_bytes: int) -> str:
    """Read the last `tail_bytes` of `path`, dropping the leading partial line."""
    size = path.stat().st_size
    offset = max(0, size - tail_bytes)
    with path.open("rb") as handle:
        if offset:
            handle.seek(offset)
        raw = handle.read(tail_bytes)
    if offset and b"\n" in raw:
        raw = raw.split(b"\n", 1)[1]
    return raw.decode("utf-8", errors="replace")


def _parse_crystal_slots(text: str) -> dict[str, list[str]]:
    """Split crystal text into `## Slot N` sections keyed by N; header line is element 0."""
    slots: dict[str, list[str]] = {}
    current: list[str] | None = None
    for line in text.splitlines():
        if line.startswith("## Slot "):
            key = line[8:].lstrip()[:1]
            if key in slots:
                current = slots[key]
            else:
                current = [line]
                slots[key] = current
            continue
        if current is None or line.startswith("> ") or not line.strip():
            continue
        current.append(line)
    return slots


def _slot_tail(lines: list[str], budget: int) -> list[str]:
    """Header + newest (tail) body lines within `budget` bytes; clip one line if nothing else fits."""
    if not lines or budget <= 0:
        return []
    header = _utf8_clip(lines[0], max(0, budget - 1))
    used = _nbytes(header)
    if used > budget:
        return []
    body: list[str] = []
    for line in reversed(lines[1:]):
        cost = _nbytes(line)
        if used + cost <= budget:
            body.append(line)
            used += cost
            continue
        room = budget - used - 1
        if room >= 48:
            body.append(_utf8_clip(line, room))
        break
    body.reverse()
    return [header, *body]


def _slot_head(lines: list[str], budget: int) -> list[str]:
    """Header + oldest-first whole lines within `budget`; never ends inside a display-math block."""
    if not lines or budget <= 0:
        return []
    header = _utf8_clip(lines[0], max(0, budget - 1))
    used = _nbytes(header)
    if used > budget:
        return []
    out = [header]
    block_start = -1
    for line in lines[1:]:
        cost = _nbytes(line)
        if used + cost > budget:
            break
        out.append(line)
        used += cost
        stripped = line.strip()
        if stripped in _DISPLAY_FENCES or (stripped.startswith("$$") and stripped.count("$$") == 1):
            block_start = -1 if block_start >= 0 else len(out) - 1
    if block_start >= 0:
        del out[block_start:]
    return out


def _ledger_tail_rows(lpath: Path, max_rows: int = _LEDGER_MAX_ROWS) -> list[str]:
    """Newest distinct `LPI-NNN` rows from the TAIL of PI_IDEAS_LEDGER.md, newest first."""
    import re

    if not lpath.is_file():
        return []
    if lpath.is_symlink():
        _warn(f"{lpath.name} is a symlink; ledger rows skipped")
        return []
    text = _read_tail(lpath, _LEDGER_TAIL_BYTES)
    row_re = re.compile(r"^(?:[-|*]\s+\*\*`?|#{2,4}\s+(?:\*\*)?`?)(LPI-\d+[a-z]?)")
    rows: list[str] = []
    seen: set[str] = set()
    for line in reversed(text.splitlines()):
        m = row_re.match(line.lstrip())
        if m is None or m.group(1) in seen:
            continue
        seen.add(m.group(1))
        rows.append(_utf8_clip(line.strip(), _LEDGER_ROW_MAX_BYTES))
        if len(rows) >= max_rows:
            break
    return rows


def _resolve_expedition(payload: dict[str, Any]) -> Path | None:
    candidates: list[Path] = []
    env_exp = os.environ.get("ALETHEIA_EXPEDITION_DIR", "").strip()
    if env_exp:
        candidates.append(Path(os.path.expanduser(env_exp)))
    ws = payload.get("workspacePaths")
    if isinstance(ws, list):
        for w in ws:
            if isinstance(w, str) and w.strip():
                wp = Path(os.path.expanduser(w))
                candidates.extend([wp, wp / "Projects" / "expedition"])
    candidates.append(Path.home() / "Projects" / "expedition")
    for cand in candidates:
        if (cand / "cartography" / "crystals" / "coordinator_crystal.md").is_file():
            return cand
    return None


def _build_crystal_reanchor_slice(payload: dict[str, Any], max_bytes: int = _MAX_CRYSTAL_SLICE_BYTES) -> str:
    """Build a <= max_bytes slice: Slot 1 head + Slot 4 tail + Slot 5 tail + newest ledger LPI rows.

    The whole crystal is parsed (capped at 256 KiB). Slot 5 is guaranteed >= 600 B (or all of it),
    Slot 4 >= 900 B (newest tail lines, header kept), ledger rows <= 3 x 160 B, Slot 1 gets the rest;
    unused Slot 1 budget flows back to Slot 4, then Slot 5.
    """
    exp = _resolve_expedition(payload)
    if exp is None:
        return ""
    cpath = exp / "cartography" / "crystals" / "coordinator_crystal.md"
    lpath = exp / "cartography" / "PI_IDEAS_LEDGER.md"
    if cpath.is_symlink():
        _warn("coordinator_crystal.md is a symlink; re-anchor slice skipped")
        return ""
    try:
        ctext = _read_head_capped(cpath, _CRYSTAL_READ_CAP_BYTES)
    except OSError as exc:
        _warn(f"crystal read failed: {type(exc).__name__}: {exc}")
        return _utf8_clip(f"{_CRYSTAL_HEADER} ERROR[CRYSTAL_READ]: {type(exc).__name__}", max_bytes)

    slots = _parse_crystal_slots(ctext)
    try:
        ledger_rows = _ledger_tail_rows(lpath)
    except OSError as exc:
        _warn(f"ledger tail read failed: {type(exc).__name__}: {exc}")
        ledger_rows = []

    budget = max_bytes - _nbytes(_CRYSTAL_HEADER)
    if budget <= 0:
        return ""
    ledger_block: list[str] = []
    if ledger_rows:
        ledger_block = [_LEDGER_LABEL]
        for row in ledger_rows:
            ledger_block.append(row)
        while ledger_block and sum(map(_nbytes, ledger_block)) > budget // 3:
            ledger_block.pop()
        if len(ledger_block) == 1:
            ledger_block = []
    budget -= sum(map(_nbytes, ledger_block))

    s1 = slots.get("1", [])
    s4 = slots.get("4", [])
    s5 = slots.get("5", [])
    full4 = sum(map(_nbytes, s4))
    full5 = sum(map(_nbytes, s5))
    b5 = min(full5, _SLOT5_MIN_BYTES, max(0, budget))
    b4 = min(full4, _SLOT4_MIN_BYTES, max(0, budget - b5))
    out5 = _slot_tail(s5, b5)
    out4 = _slot_tail(s4, b4)
    used45 = sum(map(_nbytes, out4)) + sum(map(_nbytes, out5))
    out1 = _slot_head(s1, budget - used45)
    spare = budget - used45 - sum(map(_nbytes, out1))
    if spare > 0 and sum(map(_nbytes, out4)) < full4:
        out4 = _slot_tail(s4, b4 + spare)
        spare = budget - sum(map(_nbytes, out1)) - sum(map(_nbytes, out4)) - sum(map(_nbytes, out5))
    if spare > 0 and sum(map(_nbytes, out5)) < full5:
        out5 = _slot_tail(s5, b5 + spare)

    lines = [_CRYSTAL_HEADER, *out1, *out4, *out5, *ledger_block]
    while lines and len("\n".join(lines).encode("utf-8")) > max_bytes:
        lines.pop()
    if len(lines) <= 1:
        return ""
    return "\n".join(lines)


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
    warned_cp = state["high_ctx_warned_cp"]
    coord_cp = state["coord_warned_cp"]
    flush_cp = state["worker_flush_warned_cp"]
    is_coordinator = (transcript_path.parent.parent / "swarm" / "board.jsonl").is_file()
    if found_cp > last_cp:
        _save_state(state_path, new_offset, found_cp, -2, -2, -2)
        steps = [{"systemMessage": {"systemMessage": REMINDER_TEXT}}]
        crystal_slice = _build_crystal_reanchor_slice(payload)
        if crystal_slice:
            steps.append({"systemMessage": {"systemMessage": crystal_slice}})
        if is_coordinator:
            steps.append({"systemMessage": {"systemMessage": _KAIZEN_DELTA_TEXT}})
        return {"injectSteps": steps}

    latest_tokens = _latest_context_tokens(transcript_path)
    if not is_coordinator and latest_tokens >= _WORKER_FLUSH_TOKENS_THRESHOLD and flush_cp != last_cp:
        _save_state(state_path, new_offset, last_cp, last_cp, coord_cp, last_cp)
        return {
            "injectSteps": [
                {
                    "systemMessage": {
                        "systemMessage": _WORKER_FLUSH_TEXT,
                    }
                }
            ]
        }
    if latest_tokens >= _HIGH_CONTEXT_TOKENS_THRESHOLD and warned_cp != last_cp:
        next_coord_cp = last_cp if is_coordinator else coord_cp
        _save_state(state_path, new_offset, last_cp, last_cp, next_coord_cp, flush_cp)
        return {
            "injectSteps": [
                {
                    "systemMessage": {
                        "systemMessage": _CONTEXT_GUARD_TEXT,
                    }
                }
            ]
        }

    if new_offset != state["offset"]:
        _save_state(state_path, new_offset, last_cp, warned_cp, coord_cp, flush_cp)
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
    if len(REMINDER_TEXT.encode("utf-8")) >= 750:
        raise ValueError(f"REMINDER_TEXT exceeds 750 B cap: {len(REMINDER_TEXT.encode('utf-8'))} B")
    for req in (
        "[aletheia-research post-compaction re-anchor]",
        "reanchor_receipt.py",
        "read_board(limit<=2)",
        "SOP-6/8/17/20/21",
        "QUICK_REFERENCE.md",
        "<=40L/4KB",
        "Created At:",
        "heavy_model_loader.lock",
        "unix_home_path",
        "|cut -c1-160",
        "BRIEF_*/AUDIT-*",
        "kaizen_watermark.json",
        "<=8L/1500B",
        "tool_calls=[]",
    ):
        if req not in REMINDER_TEXT:
            raise ValueError(f"REMINDER_TEXT missing Kaizen #63 invariant: {req}")
    if len(_KAIZEN_DELTA_TEXT.encode("utf-8")) >= 750:
        raise ValueError(f"_KAIZEN_DELTA_TEXT exceeds 750 B cap: {len(_KAIZEN_DELTA_TEXT.encode('utf-8'))} B")
    if len(_CONTEXT_GUARD_TEXT.encode("utf-8")) > 600 or len(_CONTEXT_GUARD_TEXT.splitlines()) > 3:
        raise ValueError("_CONTEXT_GUARD_TEXT exceeded crisp 3-line / <=600B slim pointer budget")
    for req in (
        "[aletheia-context-guard]",
        "coordinator_crystal.md",
        "profiles/<role>.md",
        "R4_AST_LEAN_HYGIENE.md",
        "swarm_wait",
    ):
        if req not in _CONTEXT_GUARD_TEXT:
            raise ValueError(f"_CONTEXT_GUARD_TEXT missing slim-pointer invariant: {req}")
    if "/compact" in _CONTEXT_GUARD_TEXT:
        raise ValueError("_CONTEXT_GUARD_TEXT must not emit /compact nags")
    import tempfile

    with tempfile.TemporaryDirectory(prefix="reanchor_selftest_") as tmp_str:
        tpath = Path(tmp_str) / "transcript.jsonl"
        tpath.write_text(
            json.dumps({"type": "CHECKPOINT", "step_index": 7}) + "\n",
            encoding="utf-8",
        )
        coord_root = Path(tmp_str) / "coord_brain" / ".system_generated"
        (coord_root / "logs").mkdir(parents=True)
        (coord_root / "swarm").mkdir(parents=True)
        (coord_root / "swarm" / "board.jsonl").write_text("{}\n", encoding="utf-8")
        coord_tpath = coord_root / "logs" / "transcript.jsonl"
        coord_tpath.write_text(
            json.dumps(
                {
                    "type": "PLANNER_RESPONSE",
                    "step_index": 5,
                    "input_tokens": 5000,
                    "cache_read_tokens": 180000,
                }
            )
            + "\n",
            encoding="utf-8",
        )
        exp_mock = Path(tmp_str) / "mock_exp"
        (exp_mock / "cartography" / "crystals").mkdir(parents=True)
        (exp_mock / "cartography" / "crystals" / "coordinator_crystal.md").write_text(
            "# Crystal\n## Slot 1 — Verbatim\n- $R_{opt} = u^2/(S-t^2/b)$\n## Slot 4 — PI\n- LPI-01\n## Slot 5 — Next\n- Go\n",
            encoding="utf-8",
        )
        old_pd = os.environ.get("PLUGIN_DATA")
        old_exp = os.environ.get("ALETHEIA_EXPEDITION_DIR")
        os.environ["PLUGIN_DATA"] = str(Path(tmp_str) / "state")
        os.environ["ALETHEIA_EXPEDITION_DIR"] = str(exp_mock)
        try:
            r1 = process_event({"conversationId": "selftest-conv", "transcriptPath": str(tpath)})
            r2 = process_event({"conversationId": "selftest-conv", "transcriptPath": str(tpath)})
            with tpath.open("a", encoding="utf-8") as handle:
                handle.write(
                    json.dumps(
                        {
                            "type": "PLANNER_RESPONSE",
                            "step_index": 8,
                            "input_tokens": 5000,
                            "cache_read_tokens": 245000,
                        }
                    )
                    + "\n"
                )
            r3 = process_event({"conversationId": "selftest-conv", "transcriptPath": str(tpath)})
            r4 = process_event({"conversationId": "selftest-conv", "transcriptPath": str(tpath)})
            with tpath.open("a", encoding="utf-8") as handle:
                handle.write(
                    json.dumps(
                        {
                            "type": "PLANNER_RESPONSE",
                            "step_index": 9,
                            "input_tokens": 5000,
                            "cache_read_tokens": 365000,
                        }
                    )
                    + "\n"
                )
            r4_flush = process_event({"conversationId": "selftest-conv", "transcriptPath": str(tpath)})
            r4_flush_dup = process_event({"conversationId": "selftest-conv", "transcriptPath": str(tpath)})
            with tpath.open("a", encoding="utf-8") as handle:
                handle.write(json.dumps({"type": "CHECKPOINT", "step_index": 10}) + "\n")
            r5 = process_event({"conversationId": "selftest-conv", "transcriptPath": str(tpath)})
            rc1 = process_event({"conversationId": "selftest-coord", "transcriptPath": str(coord_tpath)})
            with coord_tpath.open("a", encoding="utf-8") as handle:
                handle.write(
                    json.dumps(
                        {
                            "type": "PLANNER_RESPONSE",
                            "step_index": 6,
                            "input_tokens": 5000,
                            "cache_read_tokens": 245000,
                        }
                    )
                    + "\n"
                )
            rc3 = process_event({"conversationId": "selftest-coord", "transcriptPath": str(coord_tpath)})
            with coord_tpath.open("a", encoding="utf-8") as handle:
                handle.write(json.dumps({"type": "CHECKPOINT", "step_index": 7}) + "\n")
            rc4 = process_event({"conversationId": "selftest-coord", "transcriptPath": str(coord_tpath)})
            rc4_dup = process_event({"conversationId": "selftest-coord", "transcriptPath": str(coord_tpath)})
        finally:
            if old_pd is None:
                os.environ.pop("PLUGIN_DATA", None)
            else:
                os.environ["PLUGIN_DATA"] = old_pd
            if old_exp is None:
                os.environ.pop("ALETHEIA_EXPEDITION_DIR", None)
            else:
                os.environ["ALETHEIA_EXPEDITION_DIR"] = old_exp
        if (
            "injectSteps" not in r1
            or len(r1["injectSteps"]) < 2
            or "[aletheia-crystal-reanchor]" not in r1["injectSteps"][1]["systemMessage"]["systemMessage"]
            or "R_{opt}" not in r1["injectSteps"][1]["systemMessage"]["systemMessage"]
            or "## Slot 4" not in r1["injectSteps"][1]["systemMessage"]["systemMessage"]
            or "## Slot 5" not in r1["injectSteps"][1]["systemMessage"]["systemMessage"]
            or len(r1["injectSteps"][1]["systemMessage"]["systemMessage"].encode("utf-8")) > 3072
            or r2 != {}
        ):
            raise ValueError("checkpoint re-anchor idempotency or crystal formula injection check failed")
        if "injectSteps" not in r3 or "[aletheia-context-guard]" not in r3["injectSteps"][0]["systemMessage"]["systemMessage"]:
            raise ValueError("240K context guard did not fire")
        if (
            r4 != {}
            or "injectSteps" not in r4_flush
            or "[aletheia-worker-flush-guard]" not in r4_flush["injectSteps"][0]["systemMessage"]["systemMessage"]
            or r4_flush_dup != {}
            or "injectSteps" not in r5
        ):
            raise ValueError("worker 240K/360K context guard idempotency or post-compaction reset failed")
        if "[aletheia-kaizen-delta]" in json.dumps(r1) or json.dumps(rc4).count("[aletheia-kaizen-delta]") != 1 or "[aletheia-kaizen-delta]" in json.dumps(rc4_dup):
            raise ValueError("kaizen-delta directive must reach @coordinator exactly once per compaction and never a worker")
        # Zero 180K /compact nag on @coordinator; 240K offload reminder still works without /compact nag
        if rc1 != {} or "injectSteps" not in rc3 or "/compact" in rc3["injectSteps"][0]["systemMessage"]["systemMessage"]:
            raise ValueError("coordinator zero-nag 180K policy or 240K guard failed")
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
    except Exception as exc:
        _warn(f"hook failed open: {type(exc).__name__}: {exc}")
        sys.stdout.write("{}\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
