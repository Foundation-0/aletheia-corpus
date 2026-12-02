#!/usr/bin/env python3
"""M1 aletheia-homing-cx trajectory dataset builder v2 (Track S254 / EXP-Q122 Stage M1a-v2).

Stdlib-only, isolated-mode clean (python3 -I -B), zero bare asserts, O_NOFOLLOW
safe reads, CPU-only. Recovers ground-truth exit codes by joining each worker /
harness run log against the brain-directory transcript.jsonl (and
transcript_full.jsonl) system messages, instead of relying on stdout footers
that most task logs never print. Streams transcripts line-by-line (peak RAM
< 100 MiB), strips ALL terminal wrapper/footer chrome BEFORE slicing each run
into T=20 strictly causal prefix bins of anonymized numeric features, and
exports a chronological 65/15/20 train/val/test JSONL plus a SHA-256 manifest.
No raw paths, prompts, code, or secrets ever reach the export.
"""
from __future__ import annotations

import glob
import hashlib
import json
import math
import os
import re
import sys
from collections import Counter
from datetime import datetime, timezone

T_BINS = 20
MIN_BODY_LINES = 1
MIN_TASK_BYTES = 512
MIN_ELAPSED_S = 5.0
SPLIT_FRACS = (0.65, 0.15, 0.20)
SCHEMA_VERSION = "m1-homing-cx-trajectories-v2"
STALL_RCS = frozenset({53, 55, 124, 137, 143})

FEATURE_NAMES = (
    "cum_bytes_log1p", "delta_bytes_log1p", "cum_lines_log1p", "delta_lines_log1p",
    "tool_call_delta", "tool_call_cum_log1p", "write_event_delta", "read_event_delta",
    "shell_event_delta", "unique_line_ratio", "bigram_repeat_ratio", "char_entropy",
    "line_len_mean_log1p", "line_len_std_log1p", "error_token_delta", "json_struct_ratio",
    "bytes_per_line_ratio", "velocity_ratio", "burstiness",
)

OUTCOME_OK = "OK"
OUTCOME_STALL = "STALL_TIMEOUT"
OUTCOME_FAIL = "FAIL_NONZERO"
OUTCOME_ENUM = (OUTCOME_OK, OUTCOME_STALL, OUTCOME_FAIL)

ERROR_TOKEN_RE = re.compile(
    r"timeout|timed out|retry|retrying|traceback|429|error|oom|out of memory|aborted|failed|exception",
    re.IGNORECASE,
)
# --- transcript ground-truth parsers -------------------------------------
TASK_FINISH_RE = re.compile(r'([0-9a-fA-F-]{36}/task-\d+)\\?"\s*finished with result:')
CMD_EXITED_SEARCH_RE = re.compile(r"Command exited with code\s+(-?\d+)")
EXT_RE = re.compile(
    r"\[ext_worker_run\]\s+cli=(\S+)\s+rc=(-?\d+)\s+elapsed=([\d.]+)s\s+log=(\S+)(?:\s+\((\d+)\s*B\))?"
)
WALL_RE = re.compile(r"Run aborted|wall-clock budget|--max-wall-time", re.IGNORECASE)
TURNS_RE = re.compile(r"Reached max (?:session )?turns|error_max_turns|max turns \(\d+\)", re.IGNORECASE)
TIMEOUT_MARK_RE = re.compile(r"TimeoutExpired|TIMEOUT\(\d+|\btimed out\b", re.IGNORECASE)
KILLED_RE = re.compile(r"\bkilled\b|SIGKILL|SIGTERM|oom-kill|out of memory|\bOOM\b", re.IGNORECASE)
DEFER_RE = re.compile(r"DEFERRED_RAM_GUARD|\b429\b|too many requests|rate.?limit", re.IGNORECASE)
# --- terminal-footer (fallback) parsers ----------------------------------
EXT_FOOTER_RE = re.compile(r"^\[ext_worker_run\] cli=\S+ rc=(-?\d+) elapsed=")
CMD_EXITED_RE = re.compile(r"^Command exited with code[:\s]+(-?\d+)\s*$")
RC_ASSIGN_RE = re.compile(r"^(?:QWEN_RC|RC|EXIT_CODE|exit_code|WORKER_RC)=(-?\d+)\s*$")
EXC_LINE_RE = re.compile(
    r"^[\w.]*(?:Error|Exception|KeyboardInterrupt|SystemExit|TimeoutExpired|CalledProcessError|FALSIFIED)\b"
)
VERDICT_RE = re.compile(r"^VERDICT:\s*(PASS|FAIL)\b")
RESULT_EQ_RE = re.compile(r"^RESULT=(GREEN|RED)\b")
TIMEOUT_LINE_RE = re.compile(r"^TIMEOUT\(\d+s?\)")
CREATED_AT_RE = re.compile(r"^Created At:\s*(\S+)")
HEADER_KEYS = ("Created At:", "Command:", "Directory:", "Timeout:")
HEADLESS_RE = re.compile(r"running headless|ext_worker_run", re.IGNORECASE)
ISO_RE = re.compile(r"^(\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2})")


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def safe_read_bytes(path: str) -> bytes:
    fd = os.open(path, os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0))
    with os.fdopen(fd, "rb") as fh:
        return fh.read()


def sha256_hex(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def parse_iso(s: str) -> int | None:
    if not s:
        return None
    m = ISO_RE.match(s.strip())
    if not m:
        return None
    try:
        return int(datetime.fromisoformat(m.group(1) + "+00:00").timestamp())
    except ValueError:
        return None


def rc_to_outcome(rc: int) -> str:
    if rc == 0:
        return OUTCOME_OK
    if rc in STALL_RCS:
        return OUTCOME_STALL
    return OUTCOME_FAIL


def classify_result(rc: int | None, text: str) -> tuple[str | None, bool]:
    """Map an exact rc plus terminal result text to (outcome_class, has_stall_marker)."""
    t = text or ""
    stall_marker = bool(WALL_RE.search(t) or TURNS_RE.search(t)
                        or TIMEOUT_MARK_RE.search(t) or KILLED_RE.search(t))
    defer_marker = bool(DEFER_RE.search(t))
    if rc is not None and rc in STALL_RCS:
        return OUTCOME_STALL, True
    if stall_marker:
        return OUTCOME_STALL, True
    if rc == 0:
        return (OUTCOME_FAIL, False) if defer_marker else (OUTCOME_OK, False)
    if rc is not None:
        return OUTCOME_FAIL, False
    if EXC_LINE_RE.search(t):
        return OUTCOME_FAIL, False
    return None, False


def terminal_outcome(last_line: str) -> str | None:
    """Ground truth from a single terminal footer line only (never body content)."""
    line = last_line.strip()
    if not line:
        return None
    if line.startswith("Run aborted"):
        return OUTCOME_STALL
    if "Reached max" in line and "turns" in line:
        return OUTCOME_STALL
    if TIMEOUT_LINE_RE.match(line):
        return OUTCOME_STALL
    m = EXT_FOOTER_RE.match(line)
    if m:
        return rc_to_outcome(int(m.group(1)))
    m = CMD_EXITED_RE.match(line)
    if m:
        return rc_to_outcome(int(m.group(1)))
    m = RC_ASSIGN_RE.match(line)
    if m:
        return rc_to_outcome(int(m.group(1)))
    m = VERDICT_RE.match(line)
    if m:
        return OUTCOME_OK if m.group(1) == "PASS" else OUTCOME_FAIL
    m = RESULT_EQ_RE.match(line)
    if m:
        return OUTCOME_OK if m.group(1) == "GREEN" else OUTCOME_FAIL
    if EXC_LINE_RE.match(line):
        return OUTCOME_FAIL
    if line.startswith("{"):
        try:
            obj = json.loads(line)
        except (ValueError, TypeError):
            return None
        if isinstance(obj, dict):
            if obj.get("type") == "result":
                sub = str(obj.get("subtype", ""))
                if sub == "error_max_turns":
                    return OUTCOME_STALL
                if sub == "success" and not obj.get("is_error", False):
                    return OUTCOME_OK
                return OUTCOME_FAIL
            pt = str(obj.get("payload_type", ""))
            if pt.startswith("run.terminal"):
                payload = obj.get("payload") or {}
                terminal = str(payload.get("terminal", ""))
                reason = str(payload.get("reason") or "")
                if terminal == "completed" and not reason:
                    return OUTCOME_OK
                if "timeout" in reason.lower() or "wall" in reason.lower() or "aborted" in terminal:
                    return OUTCOME_STALL
                if "turn" in reason.lower():
                    return OUTCOME_STALL
                return OUTCOME_FAIL
    return None


def is_wrapper_line(line: str) -> bool:
    s = line.strip()
    if s.startswith(("[ext_worker_run]", "Warning: running headless", "Run aborted",
                     "Reached max session turns", "Reached max turns", "Error: Reached max turns",
                     "Command exited with code", "Completed At:", "Encountered error in step execution:",
                     "VERDICT:", "RESULT=")):
        return True
    if TIMEOUT_LINE_RE.match(s) or CMD_EXITED_RE.match(s) or RC_ASSIGN_RE.match(s) or EXT_FOOTER_RE.match(s):
        return True
    if s.startswith('{"type":"result"') or s.startswith('{"payload_type":"run.terminal'):
        return True
    return False


def strip_body(raw: bytes) -> list[str]:
    """Remove terminal footer + ALL wrapper/header chrome; return causal body lines."""
    lines = raw.decode("utf-8", "replace").splitlines()
    while lines and not lines[-1].strip():
        lines.pop()
    if not lines:
        return []
    if terminal_outcome(lines[-1]) is not None:
        lines = lines[:-1]
    body = []
    for i, ln in enumerate(lines):
        if is_wrapper_line(ln):
            continue
        if i < 6 and ln.strip().startswith(HEADER_KEYS):
            continue
        body.append(ln)
    return body


def footer_outcome(raw: bytes) -> dict | None:
    lines = raw.decode("utf-8", "replace").splitlines()
    while lines and not lines[-1].strip():
        lines.pop()
    if not lines:
        return None
    oc = terminal_outcome(lines[-1])
    if oc is None:
        return None
    rc = None
    m = CMD_EXITED_RE.match(lines[-1].strip()) or EXT_FOOTER_RE.match(lines[-1].strip()) or RC_ASSIGN_RE.match(lines[-1].strip())
    if m:
        rc = int(m.group(1))
    return {"rc": rc, "outcome_class": oc, "elapsed_s": None,
            "has_stall_marker": oc == OUTCOME_STALL, "source": "footer", "ts": None}


def agent_worker_flag(source_kind: str, raw: bytes, outcome: dict) -> int:
    if source_kind == "scratch":
        return 1
    if outcome.get("source") == "ext_worker_run":
        return 1
    head = raw[:2048].decode("utf-8", "replace")
    return 1 if HEADLESS_RE.search(head) else 0


def scan_transcripts(home: str) -> tuple[dict, dict, Counter]:
    """Stream every brain transcript line-by-line; build ground-truth outcome maps."""
    brain = os.path.join(home, ".gemini", "antigravity-cli", "brain")
    task_outcomes: dict = {}
    scratch_ext: dict = {}
    stats: Counter = Counter()
    for conv_dir in sorted(glob.glob(os.path.join(brain, "*"))):
        if not os.path.isdir(conv_dir) or os.path.islink(conv_dir):
            continue
        for name in ("transcript.jsonl", "transcript_full.jsonl"):
            path = os.path.join(conv_dir, ".system_generated", "logs", name)
            if not os.path.isfile(path) or os.path.islink(path):
                continue
            stats["transcripts_scanned"] += 1
            try:
                fd = os.open(path, os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0))
            except OSError:
                stats["transcript_open_error"] += 1
                continue
            with os.fdopen(fd, "r", encoding="utf-8", errors="replace") as fh:
                for line in fh:
                    if "finished with result" not in line and "[ext_worker_run]" not in line:
                        continue
                    try:
                        obj = json.loads(line)
                    except (ValueError, TypeError):
                        stats["transcript_bad_json"] += 1
                        continue
                    content = obj.get("content") or ""
                    ts = parse_iso(obj.get("created_at") or "")
                    for m in TASK_FINISH_RE.finditer(content):
                        conv, task_id = m.group(1).split("/", 1)
                        region = content[m.end():m.end() + 800].split("Command output:")[0]
                        rcm = CMD_EXITED_SEARCH_RE.search(region)
                        rc = int(rcm.group(1)) if rcm else None
                        oc, stall = classify_result(rc, region)
                        if oc is None:
                            stats["task_finish_unresolved"] += 1
                            continue
                        task_outcomes[(conv, task_id)] = {
                            "rc": rc, "outcome_class": oc, "elapsed_s": None,
                            "has_stall_marker": stall, "source": "transcript_task", "ts": ts,
                        }
                        stats["task_finish_parsed"] += 1
                    for m in EXT_RE.finditer(content):
                        cli, rcs, el, logpath, size = m.groups()
                        rc = int(rcs)
                        oc, stall = classify_result(rc, m.group(0))
                        bn = os.path.basename(logpath)
                        scratch_ext.setdefault(bn, []).append({
                            "rc": rc, "outcome_class": oc, "elapsed_s": float(el),
                            "has_stall_marker": stall, "source": "ext_worker_run",
                            "ts": ts, "cli": cli, "bytes": int(size) if size else None,
                        })
                        stats["ext_worker_parsed"] += 1
    return task_outcomes, scratch_ext, stats


def resolve_scratch_outcome(bn: str, size: int, raw: bytes, scratch_ext: dict,
                            receipt_rc: dict) -> dict | None:
    cands = scratch_ext.get(bn)
    if cands:
        match = [c for c in cands if c.get("bytes") == size]
        return dict(match[-1] if match else cands[-1])
    fo = footer_outcome(raw)
    if fo is not None:
        return fo
    if bn in receipt_rc:
        return receipt_rc[bn]
    return None


def scan_receipt_rc(exp_root: str) -> dict:
    """Best-effort: pull an explicit rc from a sibling receipt keyed by log basename."""
    out: dict = {}
    rc_re = re.compile(r"(?:\brc=|exit(?:ed)? (?:with )?code\s+)(-?\d+)")
    for rp in sorted(glob.glob(os.path.join(exp_root, "scratch", "*_RECEIPT.md"))):
        try:
            txt = safe_read_bytes(rp).decode("utf-8", "replace")
        except OSError:
            continue
        for line in txt.splitlines():
            if ".log" not in line:
                continue
            rcm = rc_re.search(line)
            if not rcm:
                continue
            for lm in re.finditer(r"([A-Za-z0-9_]+\.log)", line):
                bn = lm.group(1)
                rc = int(rcm.group(1))
                oc, stall = classify_result(rc, line)
                if oc is not None and bn not in out:
                    out[bn] = {"rc": rc, "outcome_class": oc, "elapsed_s": None,
                               "has_stall_marker": stall, "source": "receipt", "ts": None}
    return out


def parse_run(raw: bytes, source_kind: str, anon_key: str, mtime: float,
              outcome: dict) -> dict | None:
    body = strip_body(raw)
    if len(body) < MIN_BODY_LINES:
        return None
    ts = outcome.get("ts")
    if ts is None:
        for hl in body[:6]:
            m = CREATED_AT_RE.match(hl.strip())
            if m:
                ts = parse_iso(m.group(1))
                break
    if ts is None:
        ts = int(mtime)
    return {
        "run_id": sha256_hex(anon_key.encode("utf-8"))[:16],
        "source_kind": source_kind,
        "outcome_class": outcome["outcome_class"],
        "is_agent_worker": agent_worker_flag(source_kind, raw, outcome),
        "ts": int(ts),
        "body": body,
        "dedup_key": sha256_hex(raw[:2048] + b"\x00" + raw[-2048:] + str(len(raw)).encode()),
    }


def line_events(line: str) -> tuple[int, int, int, int]:
    tool = 1 if ('"tool_use"' in line or '"tool_call"' in line or '"name":"run_shell_command"' in line) else 0
    write = 1 if ('"name":"write_file"' in line or '"name":"edit"' in line or '"name":"notebook_edit"' in line) else 0
    read = 1 if ('"name":"read_file"' in line or '"name":"grep_search"' in line or '"name":"glob"' in line) else 0
    shell = 1 if ('"name":"run_shell_command"' in line or '"name":"Bash"' in line) else 0
    return tool, write, read, shell


def window_features(window: list[str], state: dict) -> dict:
    n = len(window)
    joined = "\n".join(window)
    wb = joined.encode("utf-8", "replace")
    nbytes = len(wb)
    state["cum_bytes"] += nbytes
    state["cum_lines"] += n
    state["win_bytes"].append(nbytes)
    tool = write = read = shell = 0
    for ln in window:
        t, w, r, s = line_events(ln)
        tool += t
        write += w
        read += r
        shell += s
    state["tool_cum"] += tool
    lens = [len(ln) for ln in window]
    mean_len = sum(lens) / n
    var_len = sum((x - mean_len) ** 2 for x in lens) / n
    uniq = len(set(window))
    repeats = sum(1 for a, b in zip(window, window[1:]) if a == b)
    hist = [0] * 256
    for byte in wb:
        hist[byte] += 1
    entropy = 0.0
    if nbytes > 0:
        for c in hist:
            if c:
                p = c / nbytes
                entropy -= p * math.log2(p)
    err = len(ERROR_TOKEN_RE.findall(joined))
    jsonish = sum(1 for ln in window if ln.lstrip().startswith(("{", "[")))
    mean_win = sum(state["win_bytes"]) / len(state["win_bytes"])
    velocity = nbytes / mean_win if mean_win > 0 else 0.0
    if len(state["win_bytes"]) >= 2 and mean_win > 0:
        wvar = sum((x - mean_win) ** 2 for x in state["win_bytes"]) / len(state["win_bytes"])
        burst = math.sqrt(wvar) / mean_win
    else:
        burst = 0.0
    feats = {
        "cum_bytes_log1p": math.log1p(state["cum_bytes"]),
        "delta_bytes_log1p": math.log1p(nbytes),
        "cum_lines_log1p": math.log1p(state["cum_lines"]),
        "delta_lines_log1p": math.log1p(n),
        "tool_call_delta": float(tool),
        "tool_call_cum_log1p": math.log1p(state["tool_cum"]),
        "write_event_delta": float(write),
        "read_event_delta": float(read),
        "shell_event_delta": float(shell),
        "unique_line_ratio": uniq / n,
        "bigram_repeat_ratio": repeats / max(1, n - 1),
        "char_entropy": entropy,
        "line_len_mean_log1p": math.log1p(mean_len),
        "line_len_std_log1p": math.log1p(math.sqrt(var_len)),
        "error_token_delta": float(err),
        "json_struct_ratio": jsonish / n,
        "bytes_per_line_ratio": nbytes / n,
        "velocity_ratio": velocity,
        "burstiness": burst,
    }
    return {k: round(float(v), 6) for k, v in feats.items()}


def trajectory_records(run: dict, split: str) -> list[dict]:
    body = run["body"]
    n = len(body)
    state = {"cum_bytes": 0, "cum_lines": 0, "tool_cum": 0, "win_bytes": []}
    records = []
    prev = 0
    y_bad = 0 if run["outcome_class"] == OUTCOME_OK else 1
    y_stall = 1 if run["outcome_class"] == OUTCOME_STALL else 0
    for t in range(1, T_BINS + 1):
        end = (n * t) // T_BINS
        window = body[prev:end]
        prev = end
        if not window:
            window = body[max(0, end - 1):end] or [body[-1]]
        feats = window_features(window, state)
        records.append({
            "run_id": run["run_id"],
            "t": t,
            "prefix_frac": round(t / T_BINS, 3),
            "split": split,
            "source_kind": run["source_kind"],
            "outcome_class": run["outcome_class"],
            "y_fail_or_stall": y_bad,
            "y_stall": y_stall,
            "is_agent_worker": run["is_agent_worker"],
            "ts": run["ts"],
            "f": feats,
        })
    return records


def discover_runs(exp_root: str, home: str, task_outcomes: dict, scratch_ext: dict,
                  receipt_rc: dict) -> tuple[list[dict], Counter]:
    """Pass 2: collect lightweight per-run metadata (no bodies retained)."""
    metas: list[dict] = []
    seen: set[str] = set()
    stats: Counter = Counter()
    brain = os.path.join(home, ".gemini", "antigravity-cli", "brain")
    tasks = sorted(glob.glob(os.path.join(brain, "*", ".system_generated", "tasks", "task-*.log")))
    for path in tasks:
        stats["task_seen"] += 1
        try:
            st = os.lstat(path)
        except OSError:
            stats["task_stat_error"] += 1
            continue
        if not os.path.isfile(path) or os.path.islink(path):
            stats["task_not_regular"] += 1
            continue
        conv = os.path.basename(os.path.dirname(os.path.dirname(os.path.dirname(path))))
        task_id = os.path.basename(path)[:-4]
        outcome = task_outcomes.get((conv, task_id))
        elapsed = outcome.get("elapsed_s") if outcome else None
        if not (st.st_size >= MIN_TASK_BYTES or (elapsed is not None and elapsed >= MIN_ELAPSED_S)):
            stats["task_small"] += 1
            continue
        try:
            raw = safe_read_bytes(path)
        except OSError:
            stats["task_read_error"] += 1
            continue
        if outcome is None:
            outcome = footer_outcome(raw)
            if outcome is not None:
                stats["task_footer_fallback"] += 1
        else:
            stats["task_transcript_joined"] += 1
        if outcome is None:
            stats["task_no_outcome"] += 1
            continue
        rel = os.path.relpath(path, home)
        run = parse_run(raw, "task", f"task:{rel}", st.st_mtime, outcome)
        if run is None:
            stats["task_empty_body"] += 1
            continue
        if run["dedup_key"] in seen:
            stats["task_duplicate"] += 1
            continue
        seen.add(run["dedup_key"])
        run["path"] = path
        run.pop("body")
        metas.append(run)
        stats["task_kept"] += 1
    scratch = sorted(glob.glob(os.path.join(exp_root, "scratch", "*.log")))
    for path in scratch:
        stats["scratch_seen"] += 1
        try:
            st = os.lstat(path)
        except OSError:
            stats["scratch_stat_error"] += 1
            continue
        if not os.path.isfile(path) or os.path.islink(path):
            stats["scratch_not_regular"] += 1
            continue
        try:
            raw = safe_read_bytes(path)
        except OSError:
            stats["scratch_read_error"] += 1
            continue
        bn = os.path.basename(path)
        outcome = resolve_scratch_outcome(bn, st.st_size, raw, scratch_ext, receipt_rc)
        if outcome is None:
            stats["scratch_no_outcome"] += 1
            continue
        stats["scratch_resolved_" + outcome["source"]] += 1
        rel = os.path.relpath(path, home)
        run = parse_run(raw, "scratch", f"scratch:{rel}", st.st_mtime, outcome)
        if run is None:
            stats["scratch_empty_body"] += 1
            continue
        if run["dedup_key"] in seen:
            stats["scratch_duplicate"] += 1
            continue
        seen.add(run["dedup_key"])
        run["path"] = path
        run.pop("body")
        metas.append(run)
        stats["scratch_kept"] += 1
    return metas, stats


def chronological_split(runs: list[dict]) -> dict[str, list[dict]]:
    ordered = sorted(runs, key=lambda r: (r["ts"], r["run_id"]))
    n = len(ordered)
    n_train = int(n * SPLIT_FRACS[0])
    n_val = int(n * SPLIT_FRACS[1])
    return {
        "train": ordered[:n_train],
        "val": ordered[n_train:n_train + n_val],
        "test": ordered[n_train + n_val:],
    }


def iso(ts: int) -> str:
    return datetime.fromtimestamp(ts, tz=timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def build(exp_root: str, home: str, out_dir: str, manifest_path: str) -> dict:
    task_outcomes, scratch_ext, tstats = scan_transcripts(home)
    receipt_rc = scan_receipt_rc(exp_root)
    metas, stats = discover_runs(exp_root, home, task_outcomes, scratch_ext, receipt_rc)
    stats.update(tstats)
    check(len(metas) > 0, "no qualifying runs discovered")
    splits = chronological_split(metas)
    for group in splits.values():
        for run in group:
            check(run["outcome_class"] in OUTCOME_ENUM, "bad outcome enum")
    os.makedirs(out_dir, exist_ok=True)
    data_path = os.path.join(out_dir, "trajectories_v2.jsonl")
    n_records = 0
    hasher = hashlib.sha256()
    with open(data_path, "w", encoding="utf-8", newline="\n") as fh:
        for name in ("train", "val", "test"):
            for meta in splits[name]:
                raw = safe_read_bytes(meta["path"])
                body = strip_body(raw)
                check(len(body) >= MIN_BODY_LINES, "body vanished on re-read")
                run = dict(meta)
                run["body"] = body
                for rec in trajectory_records(run, name):
                    line = json.dumps(rec, sort_keys=True, separators=(",", ":")) + "\n"
                    fh.write(line)
                    hasher.update(line.encode("utf-8"))
                    n_records += 1
    classes = Counter(r["outcome_class"] for r in metas)
    aw = Counter(r["is_agent_worker"] for r in metas)
    split_summary = {}
    for name in ("train", "val", "test"):
        group = splits[name]
        gc = Counter(r["outcome_class"] for r in group)
        ga = Counter(r["is_agent_worker"] for r in group)
        split_summary[name] = {
            "n_runs": len(group),
            "n_records": len(group) * T_BINS,
            "ts_min": iso(min(r["ts"] for r in group)) if group else None,
            "ts_max": iso(max(r["ts"] for r in group)) if group else None,
            "classes": {k: gc.get(k, 0) for k in OUTCOME_ENUM},
            "is_agent_worker": {"agent_worker": ga.get(1, 0), "background": ga.get(0, 0)},
            "y_fail_or_stall_pos": sum(1 for r in group if r["outcome_class"] != OUTCOME_OK),
            "y_stall_pos": gc.get(OUTCOME_STALL, 0),
        }
    builder_sha = sha256_hex(safe_read_bytes(os.path.abspath(__file__)))
    manifest = {
        "schema_version": SCHEMA_VERSION,
        "track": "S254",
        "experiment": "EXP-Q122",
        "model": "M1-aletheia-homing-cx",
        "generated_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "t_bins": T_BINS,
        "n_runs": len(metas),
        "n_records": n_records,
        "source_breakdown": {"task_kept": stats["task_kept"], "scratch_kept": stats["scratch_kept"]},
        "join_breakdown": {
            "task_transcript_joined": stats["task_transcript_joined"],
            "task_footer_fallback": stats["task_footer_fallback"],
            "scratch_ext_worker_run": stats["scratch_resolved_ext_worker_run"],
            "scratch_footer": stats["scratch_resolved_footer"],
            "scratch_receipt": stats["scratch_resolved_receipt"],
        },
        "discovery_stats": dict(stats),
        "class_distribution": {k: classes.get(k, 0) for k in OUTCOME_ENUM},
        "is_agent_worker": {"agent_worker": aw.get(1, 0), "background": aw.get(0, 0)},
        "split_fractions": {"train": SPLIT_FRACS[0], "val": SPLIT_FRACS[1], "test": SPLIT_FRACS[2]},
        "splits": split_summary,
        "feature_names": list(FEATURE_NAMES),
        "causality": "prefix-only bins; transcript-joined labels; ALL terminal/footer chrome stripped before slicing; no global normalization",
        "anonymization": "run_id = sha256(source_kind:relpath)[:16]; numeric features + enum labels only",
        "data_file": "trajectories_v2.jsonl",
        "data_sha256": hasher.hexdigest(),
        "data_bytes": os.path.getsize(data_path),
        "builder_sha256": builder_sha,
    }
    with open(manifest_path, "w", encoding="utf-8", newline="\n") as fh:
        json.dump(manifest, fh, indent=2, sort_keys=True)
        fh.write("\n")
    return manifest


def main() -> int:
    home = os.path.expanduser("~")
    exp_root = os.path.join(home, "Projects", "expedition")
    out_dir = os.path.join(home, "hf-releases", "aletheia-micromodels", "m1-homing-cx", "data")
    manifest_path = os.path.join(exp_root, "track-s254-aletheia-micromodels", "m1_homing_cx", "dataset_manifest.json")
    manifest = build(exp_root, home, out_dir, manifest_path)
    print(json.dumps({
        "n_runs": manifest["n_runs"],
        "n_records": manifest["n_records"],
        "sources": manifest["source_breakdown"],
        "join": manifest["join_breakdown"],
        "classes": manifest["class_distribution"],
        "is_agent_worker": manifest["is_agent_worker"],
        "splits": {k: v["n_runs"] for k, v in manifest["splits"].items()},
        "data_sha256": manifest["data_sha256"],
    }, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
