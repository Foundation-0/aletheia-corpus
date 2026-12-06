#!/usr/bin/env python3
"""aletheia-hygiene core: deterministic bounded-behavior engine (stdlib only).

Shared by `context_hygiene_pre.py` (PreToolUse), `context_hygiene_post.py`
(PostToolUse), `context_hygiene_reset.py` (PreInvocation) and
`scripts/ext_worker_run.py` (H4 guard). Zero bare asserts, zero ML code.

Hook contract (Antigravity `agy-customizations/docs/hooks.md`):
  * stdin JSON is camelCase: `conversationId`, `transcriptPath`, `cwd`,
    `lastUserInput`, `hookEventName`, `toolCall{id,name,args}`, `stepIdx`.
  * PreToolUse stdout: `{"decision":"deny","reason":...}` blocks. `decision` is
    REQUIRED: agy rejects `{}` / unknown values as "tool call denied by pre-tool
    hook" (verified live 2026-12-01). Non-blocked calls therefore emit the policy
    `pretool_passthrough_decision` ("allow" matches this host's TURBO/EAGER preset;
    set "ask" on hosts that require per-call confirmation).
  * PostToolUse receives no tool output; we measure the persisted step output
    `<brain>/.system_generated/steps/<stepIdx>/output.txt` instead.
  * There is no `UserPromptSubmit` event: turn resets happen in PreInvocation by
    scanning new `USER_INPUT` transcript entries (+ `lastUserInput` hash), and
    compaction resets on new `CHECKPOINT` entries.

Role detection (exact on-disk Antigravity state, first match wins):
  transcriptPath == <BRAIN_ROOT>/<brain>/.system_generated/logs/transcript.jsonl
  1. env `ALETHEIA_HYGIENE_ROLE` in {coordinator, worker, root} (operator override).
  2. worker      : <BRAIN_ROOT>/*/.system_generated/subagents/<conversationId>.json
                   exists (every parent records each spawned subagent/swarm worker).
  3. coordinator : <brain>/.system_generated/swarm/swarm.json has
                   swarm_id == conversationId, or swarm/members.json lists
                   {"role": "coordinator", "conversation_id": conversationId}.
  4. root        : anything else (plain un-swarmed session); enforced only when
                   policy `scope.enforce_on_unswarmed_root` is true.
"""

from __future__ import annotations

import errno
import fcntl
import fnmatch
import json
import os
import re
import shlex
import sys
import time
import zlib

HOOK_DIR = os.path.dirname(os.path.abspath(__file__))
POLICY_PATH = os.path.join(HOOK_DIR, "hygiene_policy.json")
STATE_SCHEMA = 1
_MAX_INFLIGHT = 32
_MAX_ERROR_LOG_BYTES = 262_144
_TRANSCRIPT_FIRST_SCAN_BYTES = 262_144
_TRANSCRIPT_MAX_SCAN_BYTES = 8_388_608
_SID_RE = re.compile(r"[A-Za-z0-9._-]{1,128}")
_ROLES = ("coordinator", "worker", "root")


class HygieneError(Exception):
    """Internal (non-policy) failure; hooks fail open on it with a logged warning."""


# --------------------------------------------------------------------------- policy

def _reject_dup_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for key, value in pairs:
        if key in out:
            raise HygieneError(f"duplicate policy key {key!r}")
        out[key] = value
    return out


_PASSTHROUGH_DECISIONS = ("allow", "ask", "force_ask")
_REQUIRED_SECTIONS = ("scope", "h1_read_file", "h2_commands", "h3_budget", "read_board", "h4_claude_ml", "post_watermarks")
_POLICY_CACHE: dict[str, Any] = {}


def load_policy(path: str | None = None) -> dict[str, Any]:
    key = path or POLICY_PATH
    if key in _POLICY_CACHE:
        return _POLICY_CACHE[key]
    with open(key, encoding="utf-8") as handle:
        raw = handle.read()
    data = json.loads(raw, object_pairs_hook=_reject_dup_keys)
    if not isinstance(data, dict) or data.get("schema") != "aletheia.hygiene_policy.v1":
        raise HygieneError("policy schema mismatch")
    for section in _REQUIRED_SECTIONS:
        if not isinstance(data.get(section), dict):
            raise HygieneError(f"policy section {section!r} missing")
    if data.get("pretool_passthrough_decision") not in _PASSTHROUGH_DECISIONS:
        raise HygieneError("pretool_passthrough_decision must be allow|ask|force_ask")
    for rx in data["h4_claude_ml"]["patterns_ci"] + data["h4_claude_ml"]["patterns_cs"]:
        re.compile(rx)
    _POLICY_CACHE[key] = data
    return data


# --------------------------------------------------------------------------- logging / io

def state_dir(policy: dict[str, Any]) -> str:
    override = os.environ.get("ALETHEIA_HYGIENE_STATE_DIR", "").strip()
    return override if override else os.path.expanduser(str(policy.get("state_dir", "~/.cache/aletheia-hygiene")))


def _ensure_dir(path: str) -> None:
    os.makedirs(path, mode=0o700, exist_ok=True)
    st = os.lstat(path)
    if not os.path.isdir(path) or (st.st_mode & 0o170000) == 0o120000:
        raise HygieneError(f"state dir is not a real directory: {os.path.basename(path)}")


def log_warning(message: str) -> None:
    """Append a warning line (never raises). Also mirrors a one-liner to stderr."""
    line = f"{time.strftime('%Y-%m-%dT%H:%M:%S')} {message}\n"
    try:
        sys.stderr.write(f"[aletheia-hygiene WARNING] {message}\n")
    except Exception:
        pass
    try:
        try:
            policy = load_policy()
        except Exception:
            policy = {}
        d = state_dir(policy)
        _ensure_dir(d)
        p = os.path.join(d, "hook_errors.log")
        flags = os.O_WRONLY | os.O_CREAT | os.O_APPEND | os.O_NOFOLLOW | os.O_CLOEXEC
        try:
            if os.lstat(p).st_size > _MAX_ERROR_LOG_BYTES:
                flags |= os.O_TRUNC
                flags &= ~os.O_APPEND
        except OSError:
            pass
        fd = os.open(p, flags, 0o600)
        try:
            os.write(fd, line.encode("utf-8", "replace"))
        finally:
            os.close(fd)
    except Exception:
        pass


def safe_sid(conversation_id: Any) -> str:
    sid = conversation_id if isinstance(conversation_id, str) else ""
    if _SID_RE.fullmatch(sid) and sid not in (".", ".."):
        return sid
    import hashlib  # lazy: rare path, keeps hook startup < 30 ms

    return "h-" + hashlib.sha256(str(conversation_id).encode("utf-8", "replace")).hexdigest()[:32]


def fresh_state(sid: str) -> dict[str, Any]:
    return {
        "v": STATE_SCHEMA,
        "sid": sid,
        "role": "",
        "role_ts": 0.0,
        "last_input_hash": "",
        "last_user_step": -1,
        "last_cp_step": -1,
        "transcript_offset": -1,
        "turn_inspections": 0,
        "turn_bytes": 0,
        "turn_epoch": 0,
        "session_bytes": 0,
        "session_epoch": 0,
        "pending_ping": "",
        "pinged_turn_epoch": -1,
        "pinged_s_warn_epoch": -1,
        "pinged_s_compact_epoch": -1,
        "blocks": 0,
        "last_block": "",
        "inflight": {},
        "unmeasured": 0,
        "errors_seen": 0.0,
        "updated": 0.0,
    }


def _coerce_state(raw: Any, sid: str) -> dict[str, Any]:
    base = fresh_state(sid)
    if not isinstance(raw, dict) or raw.get("v") != STATE_SCHEMA:
        return base
    for key, default in base.items():
        value = raw.get(key, default)
        if type(default) is float and type(value) is int:
            value = float(value)
        if type(value) is type(default):
            base[key] = value
    if base["role"] not in _ROLES:
        base["role"] = ""
    return base


class StateTxn:
    """flock-serialised read-modify-write of `<state_dir>/<sid>.json` (O_NOFOLLOW, atomic replace)."""

    def __init__(self, policy: dict[str, Any], sid: str) -> None:
        self.dir = state_dir(policy)
        self.sid = sid
        self.path = os.path.join(self.dir, f"{sid}.json")
        self._lock_fd = -1
        self.state: dict[str, Any] = fresh_state(sid)

    def __enter__(self) -> dict[str, Any]:
        _ensure_dir(self.dir)
        lock_path = os.path.join(self.dir, f"{self.sid}.lock")
        self._lock_fd = os.open(lock_path, os.O_RDWR | os.O_CREAT | os.O_NOFOLLOW | os.O_CLOEXEC, 0o600)
        fcntl.flock(self._lock_fd, fcntl.LOCK_EX)
        self.state = _coerce_state(self._read(), self.sid)
        return self.state

    def _read(self) -> Any:
        try:
            fd = os.open(self.path, os.O_RDONLY | os.O_NOFOLLOW | os.O_CLOEXEC)
        except FileNotFoundError:
            return None
        except OSError as exc:
            if exc.errno == errno.ELOOP:
                log_warning(f"state file for {self.sid} is a symlink; discarding")
                try:
                    os.unlink(self.path)
                except OSError:
                    pass
                return None
            raise
        try:
            with os.fdopen(fd, "rb") as handle:
                blob = handle.read(1_048_576)
        except OSError:
            return None
        try:
            return json.loads(blob.decode("utf-8"))
        except (ValueError, UnicodeDecodeError):
            log_warning(f"state file for {self.sid} is corrupt; resetting")
            return None

    def __exit__(self, exc_type: Any, exc: Any, tb: Any) -> bool:
        try:
            if exc_type is None:
                self.state["updated"] = time.time()
                blob = json.dumps(self.state, separators=(",", ":"), sort_keys=True).encode("utf-8")
                tmp = os.path.join(self.dir, f".{self.sid}.{os.getpid()}.{time.monotonic_ns()}.tmp")
                fd = os.open(tmp, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW | os.O_CLOEXEC, 0o600)
                try:
                    with os.fdopen(fd, "wb") as handle:
                        handle.write(blob)
                    os.replace(tmp, self.path)
                except BaseException:
                    try:
                        os.unlink(tmp)
                    except OSError:
                        pass
                    raise
        finally:
            if self._lock_fd >= 0:
                try:
                    fcntl.flock(self._lock_fd, fcntl.LOCK_UN)
                finally:
                    os.close(self._lock_fd)
                    self._lock_fd = -1
        return False


# --------------------------------------------------------------------------- payload helpers

def coerce_arg(value: Any) -> Any:
    """Tool args may arrive JSON-encoded (`"\\"/x\\""`, `"35"`); decode primitives safely."""
    if isinstance(value, str):
        s = value.strip()
        if s[:1] in ('"', "[", "{") or s in ("true", "false", "null") or re.fullmatch(r"-?\d+", s):
            try:
                return json.loads(s)
            except ValueError:
                return value
    return value


def tool_args(payload: dict[str, Any]) -> dict[str, Any]:
    call = payload.get("toolCall")
    args = call.get("args") if isinstance(call, dict) else None
    out: dict[str, Any] = {}
    if isinstance(args, dict):
        for key, value in args.items():
            if isinstance(key, str):
                out[key.lower()] = coerce_arg(value)
    return out


def tool_name(payload: dict[str, Any]) -> str:
    call = payload.get("toolCall")
    name = call.get("name") if isinstance(call, dict) else ""
    return name if isinstance(name, str) else ""


def as_int(value: Any) -> int | None:
    value = coerce_arg(value)
    if type(value) is int:
        return value
    if isinstance(value, float) and value.is_integer():
        return int(value)
    return None


def sysgen_dir(payload: dict[str, Any]) -> str | None:
    tp = payload.get("transcriptPath")
    if not isinstance(tp, str) or not tp.strip():
        return None
    logs = os.path.dirname(tp)
    sg = os.path.dirname(logs)
    if os.path.basename(logs) == "logs" and os.path.basename(sg) == ".system_generated":
        return sg
    return None


def payload_cwd(payload: dict[str, Any], args: dict[str, Any] | None = None) -> str:
    for candidate in ((args or {}).get("cwd"), payload.get("cwd")):
        if isinstance(candidate, str) and candidate.strip():
            return candidate
    ws = payload.get("workspacePaths")
    if isinstance(ws, list) and ws and isinstance(ws[0], str):
        return ws[0]
    return os.path.expanduser("~")


# --------------------------------------------------------------------------- role detection

def detect_role(payload: dict[str, Any], policy: dict[str, Any]) -> str:
    env_name = str(policy["scope"].get("role_env_override", "ALETHEIA_HYGIENE_ROLE"))
    forced = os.environ.get(env_name, "").strip().lower()
    if forced in _ROLES:
        return forced
    conv = payload.get("conversationId")
    sg = sysgen_dir(payload)
    if not isinstance(conv, str) or not conv or sg is None:
        return "root"
    if _SID_RE.fullmatch(conv):
        brain_root = os.path.dirname(os.path.dirname(sg))
        try:
            with os.scandir(brain_root) as entries:
                for entry in entries:
                    if os.path.isfile(os.path.join(entry.path, ".system_generated", "subagents", conv + ".json")):
                        return "worker"
        except OSError:
            pass
    swarm_dir = os.path.join(sg, "swarm")
    try:
        with open(os.path.join(swarm_dir, "swarm.json"), encoding="utf-8") as handle:
            sj = json.loads(handle.read(65536))
        if isinstance(sj, dict) and sj.get("swarm_id") == conv:
            return "coordinator"
    except (OSError, ValueError):
        pass
    try:
        with open(os.path.join(swarm_dir, "members.json"), encoding="utf-8") as handle:
            members = json.loads(handle.read())
        table = members.get("members") if isinstance(members, dict) else None
        if isinstance(table, dict):
            for entry in table.values():
                if isinstance(entry, dict) and entry.get("conversation_id") == conv:
                    return "coordinator" if entry.get("role") == "coordinator" else "worker"
    except (OSError, ValueError):
        pass
    return "root"


def resolve_role(payload: dict[str, Any], policy: dict[str, Any], state: dict[str, Any]) -> str:
    now = time.time()
    cached = state.get("role", "")
    ttl = float(policy["scope"].get("root_role_recheck_seconds", 120))
    env_name = str(policy["scope"].get("role_env_override", "ALETHEIA_HYGIENE_ROLE"))
    if not os.environ.get(env_name, "").strip():
        if cached in ("coordinator", "worker"):
            return cached
        if cached == "root" and now - float(state.get("role_ts", 0.0)) < ttl:
            return cached
    role = detect_role(payload, policy)
    state["role"] = role
    state["role_ts"] = now
    return role


def is_enforced(role: str, policy: dict[str, Any]) -> bool:
    if role in policy["scope"].get("enforce_roles", ["coordinator"]):
        return True
    return role == "root" and bool(policy["scope"].get("enforce_on_unswarmed_root", False))


# --------------------------------------------------------------------------- turn tracking

def input_hash(payload: dict[str, Any]) -> str:
    text = payload.get("lastUserInput")
    if not isinstance(text, str) or not text:
        return ""
    data = text.encode("utf-8", "replace")
    return f"{zlib.crc32(data):08x}{zlib.adler32(data):08x}{len(data):x}"


def reset_turn(state: dict[str, Any]) -> None:
    state["turn_inspections"] = 0
    state["turn_bytes"] = 0
    state["turn_epoch"] = int(state.get("turn_epoch", 0)) + 1
    state["inflight"] = {}


def reset_session(state: dict[str, Any]) -> None:
    state["session_bytes"] = 0
    state["session_epoch"] = int(state.get("session_epoch", 0)) + 1


def sync_input_hash(payload: dict[str, Any], state: dict[str, Any]) -> bool:
    """Cheap turn detector usable from any hook: new `lastUserInput` => new turn."""
    h = input_hash(payload)
    if h and h != state.get("last_input_hash"):
        first = state.get("last_input_hash") == ""
        state["last_input_hash"] = h
        if not first:
            reset_turn(state)
            return True
    return False


def scan_transcript(payload: dict[str, Any], state: dict[str, Any]) -> tuple[bool, bool]:
    """Incrementally scan transcript for new USER_INPUT / CHECKPOINT. Returns (new_turn, compacted)."""
    tp = payload.get("transcriptPath")
    if not isinstance(tp, str) or not tp:
        return False, False
    try:
        size = os.stat(tp).st_size
    except OSError:
        return False, False
    offset = int(state.get("transcript_offset", -1))
    first = offset < 0
    if first or offset > size:
        offset = max(0, size - _TRANSCRIPT_FIRST_SCAN_BYTES)
    if size - offset > _TRANSCRIPT_MAX_SCAN_BYTES:
        offset = size - _TRANSCRIPT_MAX_SCAN_BYTES
    new_turn = compacted = False
    last_user = int(state.get("last_user_step", -1))
    last_cp = int(state.get("last_cp_step", -1))
    try:
        with open(tp, "rb") as handle:
            handle.seek(offset)
            if offset > 0 and (first or offset == size - _TRANSCRIPT_MAX_SCAN_BYTES):
                handle.readline()
            pos = handle.tell()
            while True:
                line = handle.readline()
                if not line:
                    break
                if not line.endswith(b"\n"):
                    break
                pos = handle.tell()
                is_user = b'"USER_INPUT"' in line
                is_cp = b'"CHECKPOINT"' in line
                if not (is_user or is_cp):
                    continue
                try:
                    entry = json.loads(line.decode("utf-8", "replace"))
                except ValueError:
                    continue
                if not isinstance(entry, dict):
                    continue
                step = entry.get("step_index")
                step = step if type(step) is int else -1
                kind = entry.get("type")
                if kind == "USER_INPUT" and step > last_user:
                    last_user = step
                    new_turn = True
                elif kind == "CHECKPOINT" and step > last_cp:
                    last_cp = step
                    compacted = True
    except OSError:
        return False, False
    state["transcript_offset"] = pos
    state["last_user_step"] = last_user
    state["last_cp_step"] = last_cp
    if first:
        return False, False
    return new_turn, compacted


# --------------------------------------------------------------------------- path helpers

def _name_matches(name: str, globs: list[str]) -> bool:
    return any(fnmatch.fnmatchcase(name, g) for g in globs)


def _file_size(path: str) -> int | None:
    try:
        st = os.stat(path)
    except OSError:
        return None
    return st.st_size if os.path.isfile(path) else None


def _count_lines(path: str, limit_bytes: int = 65536) -> int:
    try:
        with open(path, "rb") as handle:
            blob = handle.read(limit_bytes)
    except OSError:
        return 0
    return blob.count(b"\n") + (1 if blob and not blob.endswith(b"\n") else 0)


# --------------------------------------------------------------------------- H1 read_file

def check_read_file(args: dict[str, Any], policy: dict[str, Any], cwd: str) -> tuple[str | None, bool]:
    """Return (violation_message | None, counts_as_inspection)."""
    cfg = policy["h1_read_file"]
    raw_path = args.get("path") or args.get("absolutepath") or args.get("file_path") or args.get("filepath")
    if not isinstance(raw_path, str) or not raw_path:
        return None, True
    path = os.path.expanduser(raw_path)
    if not os.path.isabs(path):
        path = os.path.join(cwd, path)
    name = os.path.basename(path)
    if os.path.splitext(name)[1].lower() in [e.lower() for e in cfg["image_exts"]]:
        return None, False
    size = _file_size(path)
    start = as_int(args.get("startline"))
    end = as_int(args.get("endline"))
    if _name_matches(name, cfg["receipt_globs"]) and size is not None and size <= int(cfg["receipt_max_bytes"]):
        return None, True
    if size is None:
        return None, True
    bounded = start is not None and end is not None
    max_span = int(cfg["max_span_lines"])
    wide_max = int(cfg["wide_max_span_lines"])
    wide = _name_matches(name, cfg["wide_name_globs"]) or (
        _name_matches(name, cfg["wide_sized_globs"]) and size > int(cfg["wide_sized_min_bytes"])
    )
    if not bounded and size > int(cfg["unbounded_max_bytes"]):
        return (
            f"[HYGIENE-H1 BLOCKED] read_file of `{name}` ({size} B > {cfg['unbounded_max_bytes']} B) without both StartLine and EndLine. "
            f"Pass a <= {wide_max if wide else max_span}-line span, or delegate the excavation via scripts/ext_worker_run.py."
        ), True
    if bounded:
        span = end - start + 1
    else:
        span = _count_lines(path) - (start or 1) + 1
    if wide and span > wide_max:
        return (
            f"[HYGIENE-H1 BLOCKED] `{name}` is a wide ledger/report/log; span {span}L > {wide_max}L in @coordinator. "
            f"Read <= {wide_max} lines or delegate via scripts/ext_worker_run.py (receipt <= 18L)."
        ), True
    if span > max_span:
        return (
            f"[HYGIENE-H1 BLOCKED] read_file span {span}L > {max_span}L on `{name}` in @coordinator. "
            f"Narrow StartLine/EndLine to <= {max_span} lines or delegate via scripts/ext_worker_run.py."
        ), True
    return None, True


# --------------------------------------------------------------------------- shell analyzer

_HEREDOC_RE = re.compile(r"(?<!<)<<(?!<)-?[ \t]*(?:(['\"])([A-Za-z_][A-Za-z0-9_]*)\1|\\?([A-Za-z_][A-Za-z0-9_]*))")
_VAR_RE = re.compile(r"\$\{([A-Za-z_][A-Za-z0-9_]*)\}|\$([A-Za-z_][A-Za-z0-9_]*)")
_SHELL_VAR_CHECK_RE = re.compile(r"(?<!\\)\$[A-Za-z_{(]")
_ASSIGN_RE = re.compile(r"^([A-Za-z_][A-Za-z0-9_]*)=(.*)$", re.S)
_SUB_RE = re.compile(r"__ALSUB(\d+)__")
_CONT_RE = re.compile(r"\\\r?\n")
_VENV_PKG_IMPORT_RE = re.compile(
    r"(?:^|\n|;)\s*(?:from|import)\s+(torch|numpy|scipy|safetensors|transformers|datasets|sympy|huggingface_hub|pytest|vllm|pynvml)\b"
)
_VENV_ONLY_MODULES = (
    "torch", "numpy", "scipy", "safetensors", "transformers",
    "datasets", "sympy", "huggingface_hub", "pytest", "vllm", "pynvml",
)
_PREFIX_WORDS = {"time", "nohup", "exec", "command", "builtin", "then", "do", "else", "elif", "if", "while", "until", "!", "{", "setsid", "sudo"}
_VALUE_FLAGS = {
    "head": {"-n", "-c"}, "tail": {"-n", "-c"}, "cut": {"-c", "-f", "-d", "-b"}, "sort": {"-k", "-t", "-o"},
    "grep": {"-e", "-f", "-m", "-A", "-B", "-C", "--include", "--exclude"}, "egrep": {"-e", "-f", "-m", "-A", "-B", "-C"},
    "fgrep": {"-e", "-f", "-m", "-A", "-B", "-C"}, "rg": {"-e", "-g", "-t", "-T", "-m", "-A", "-B", "-C", "-r", "-M", "--glob", "--type"},
    "sed": {"-e", "-f"}, "awk": {"-F", "-v", "-f"}, "gawk": {"-F", "-v", "-f"}, "mawk": {"-F", "-v", "-f"},
    "jq": {"--arg", "--argjson", "--slurpfile", "--rawfile", "-f", "--indent"}, "uniq": {"-f", "-s", "-w"},
    "nl": {"-b", "-w", "-s", "-v"}, "find": set(), "ls": set(), "xxd": {"-l", "-s", "-c"}, "od": {"-N", "-j", "-t"},
}
_PATTERN_FIRST = {"grep", "egrep", "fgrep", "rg", "sed", "awk", "gawk", "mawk", "jq"}
_PY_RE = re.compile(r"^python(?:\d+(?:\.\d+)?)?$")


def _scan_line_heredocs(line: str, in_sq: bool, in_dq: bool) -> tuple[list[str], bool, bool]:
    delims: list[str] = []
    i, n = 0, len(line)
    while i < n:
        ch = line[i]
        if ch == "\\" and not in_sq:
            i += 2
            continue
        if ch == "'" and not in_dq:
            in_sq = not in_sq
            i += 1
            continue
        if ch == '"' and not in_sq:
            in_dq = not in_dq
            i += 1
            continue
        if not in_sq and not in_dq:
            if ch == "#" and (i == 0 or line[i - 1] in " \t;|&()"):
                break
            if ch == "<" and i + 1 < n and line[i + 1] == "<":
                m = _HEREDOC_RE.match(line, i)
                if m is not None:
                    delims.append(m.group(2) or m.group(3))
                    i = m.end()
                    continue
        i += 1
    return delims, in_sq, in_dq


def _strip_heredocs(cmd: str) -> tuple[str, list[str]]:
    lines = cmd.split("\n")
    out: list[str] = []
    bodies: list[str] = []
    in_sq = False
    in_dq = False
    i = 0
    while i < len(lines):
        line = lines[i]
        out.append(line)
        delims, in_sq, in_dq = _scan_line_heredocs(line, in_sq, in_dq)
        i += 1
        for delim in delims:
            body: list[str] = []
            while i < len(lines) and lines[i].strip() != delim:
                body.append(lines[i])
                i += 1
            if i < len(lines):
                i += 1
            bodies.append("\n".join(body))
    return "\n".join(out), bodies


def _extract_subs(cmd: str) -> tuple[str, list[str]]:
    """Replace `$(...)` / backtick bodies by `__ALSUBn__` placeholders (outside single quotes)."""
    subs: list[str] = []
    out: list[str] = []
    i, n = 0, len(cmd)
    in_single = in_double = False
    while i < n:
        ch = cmd[i]
        if ch == "\\" and not in_single and i + 1 < n:
            out.append(cmd[i:i + 2])
            i += 2
            continue
        if ch == "'" and not in_double:
            in_single = not in_single
            out.append(ch)
            i += 1
            continue
        if ch == '"' and not in_single:
            in_double = not in_double
            out.append(ch)
            i += 1
            continue
        if not in_single and ch == "$" and i + 1 < n and cmd[i + 1] == "(":
            depth, j = 1, i + 2
            sq = dq = False
            while j < n and depth:
                c = cmd[j]
                if c == "\\" and not sq:
                    j += 2
                    continue
                if c == "'" and not dq:
                    sq = not sq
                elif c == '"' and not sq:
                    dq = not dq
                elif not sq and not dq:
                    if c == "(":
                        depth += 1
                    elif c == ")":
                        depth -= 1
                j += 1
            body = cmd[i + 2:j - 1] if depth == 0 else cmd[i + 2:]
            subs.append(body)
            out.append(f"__ALSUB{len(subs) - 1}__")
            i = j
            continue
        if not in_single and ch == "`":
            j = cmd.find("`", i + 1)
            j = n if j < 0 else j
            subs.append(cmd[i + 1:j])
            out.append(f"__ALSUB{len(subs) - 1}__")
            i = j + 1
            continue
        out.append(ch)
        i += 1
    return "".join(out), subs


def _tokenize(cmd: str) -> list[tuple[str, str]]:
    """Return [(kind, text)] with kind in {'w','sep','redir'}; newline is a separator."""
    lex = shlex.shlex(cmd, posix=True, punctuation_chars=";&|()<>\n")
    lex.whitespace = " \t\r"
    lex.whitespace_split = False
    lex.commenters = "#"
    lex.wordchars += "$%+,:@^!{}[]=~-./*?\\"
    tokens: list[tuple[str, str]] = []
    try:
        for tok in lex:
            if tok and all(c in ";&|()<>\n" for c in tok):
                tokens.append(("redir" if ("<" in tok or ">" in tok) else "sep", tok))
            else:
                tokens.append(("w", tok))
    except ValueError:
        for tok in cmd.replace(";", " ; ").replace("|", " | ").split():
            tokens.append(("sep" if tok in (";", "|", "&&", "||") else "w", tok))
    return tokens


def _expand(text: str, env: dict[str, str]) -> str:
    def repl(m: re.Match[str]) -> str:
        name = m.group(1) or m.group(2)
        if name in env:
            return env[name]
        if name == "HOME":
            return os.path.expanduser("~")
        return m.group(0)

    out = text
    for _ in range(4):
        nxt = _VAR_RE.sub(repl, out)
        if nxt == out:
            break
        out = nxt
    if out.startswith("~"):
        out = os.path.expanduser(out)
    return out


class Segment:
    __slots__ = (
        "verb", "args", "redirects", "stdin_files", "heredoc",
        "stdout_to_file", "raw_verb", "subs", "pipe", "local_env", "unset_env", "exported_env",
    )

    def __init__(self) -> None:
        self.verb = ""
        self.raw_verb = ""
        self.args: list[str] = []
        self.redirects: list[str] = []
        self.stdin_files: list[str] = []
        self.heredoc = False
        self.stdout_to_file = False
        self.subs: list[int] = []
        self.pipe = 0
        self.local_env: dict[str, str] = {}
        self.unset_env: set[str] = set()
        self.exported_env: dict[str, str] = {}


def parse_command(cmd: str) -> tuple[list[Segment], list[str], list[str], dict[str, str]]:
    """Parse into (segments, substitution bodies, heredoc bodies, assigned vars)."""
    stripped, heredocs = _strip_heredocs(_CONT_RE.sub(" ", cmd))
    body, subs = _extract_subs(stripped)
    tokens = _tokenize(body)
    env: dict[str, str] = {}
    exported_env: dict[str, str] = {}
    segments: list[Segment] = []
    cur: list[tuple[str, str]] = []
    pipe = [0]

    def flush() -> None:
        if cur:
            seg = _build_segment(cur, env)
            if seg is not None:
                seg.pipe = pipe[0]
                if seg.verb in ("export", "declare", "readonly"):
                    exported_env.update(seg.local_env)
                elif seg.verb == "unset":
                    for name in seg.args:
                        exported_env.pop(name, None)
                seg.exported_env = dict(exported_env)
                segments.append(seg)
        cur.clear()

    for kind, text in tokens:
        if kind == "sep":
            flush()
            if text not in ("|", "|&"):
                pipe[0] += 1
        else:
            cur.append((kind, text))
    flush()
    return segments, subs, heredocs, env


def _build_segment(tokens: list[tuple[str, str]], env: dict[str, str]) -> Segment | None:
    seg = Segment()
    words: list[str] = []
    i = 0
    while i < len(tokens):
        kind, text = tokens[i]
        if kind == "redir":
            target = tokens[i + 1][1] if i + 1 < len(tokens) and tokens[i + 1][0] == "w" else ""
            fd_prefixed = bool(words) and words[-1].isdigit() and words[-1] != "1"
            if fd_prefixed:
                words.pop()
            if text.startswith("<<") and not text.startswith("<<<"):
                seg.heredoc = True
            elif text == "<" and target:
                seg.stdin_files.append(_expand(target, env))
            if target:
                seg.redirects.append(_expand(target, env))
                i += 1
            if (">" in text) and not fd_prefixed and target != "&1" and not target.startswith("&"):
                seg.stdout_to_file = True
            if text in ("&>", "&>>") and target:
                seg.stdout_to_file = True
            if text == ">&" and target and not target.isdigit():
                seg.stdout_to_file = True
            i += 1
            continue
        words.append(text)
        i += 1
    for w in words:
        seg.subs.extend(int(m.group(1)) for m in _SUB_RE.finditer(w))
    # strip assignments and prefix words
    idx = 0
    while idx < len(words):
        w = words[idx]
        m = _ASSIGN_RE.match(w)
        if m:
            val = _expand(m.group(2), env)
            env[m.group(1)] = val
            seg.local_env[m.group(1)] = val
            idx += 1
            continue
        base = os.path.basename(w)
        if base in ("export", "local", "readonly", "declare"):
            for rest in words[idx + 1:]:
                m2 = _ASSIGN_RE.match(rest)
                if m2:
                    val2 = _expand(m2.group(2), env)
                    env[m2.group(1)] = val2
                    seg.local_env[m2.group(1)] = val2
            seg.verb = base
            seg.raw_verb = w
            return seg
        if base in _PREFIX_WORDS:
            idx += 1
            continue
        if base == "env":
            idx += 1
            while idx < len(words) and (words[idx].startswith("-") or _ASSIGN_RE.match(words[idx])):
                tok = words[idx]
                if tok == "-u" and idx + 1 < len(words):
                    seg.unset_env.add(words[idx + 1])
                    idx += 2
                    continue
                if tok in ("-i", "--ignore-environment"):
                    seg.unset_env.add("PYTHONPATH")
                    idx += 1
                    continue
                m_env = _ASSIGN_RE.match(tok)
                if m_env:
                    seg.local_env[m_env.group(1)] = _expand(m_env.group(2), env)
                    idx += 1
                    continue
                idx += 2 if tok in ("-C", "-S") else 1
            continue
        if base in ("timeout", "nice", "stdbuf", "ionice", "xargs", "taskset", "chrt"):
            idx += 1
            while idx < len(words) and words[idx].startswith("-"):
                idx += 2 if words[idx] in ("-n", "-s", "-k", "-I", "-P", "-L", "-c", "-p", "-d") else 1
            if base in ("timeout", "taskset", "chrt") and idx < len(words):
                idx += 1
            continue
        break
    if idx >= len(words):
        return seg if seg.redirects else None
    seg.raw_verb = words[idx]
    seg.verb = os.path.basename(_expand(words[idx], env))
    seg.args = [_expand(w, env) for w in words[idx + 1:]]
    return seg


def _resolve(arg: str, cwd: str) -> str:
    p = os.path.expanduser(arg)
    return p if os.path.isabs(p) else os.path.join(cwd, p)


def _operands(seg: Segment) -> list[str]:
    vflags = _VALUE_FLAGS.get(seg.verb, set())
    out: list[str] = []
    skip_next = False
    pattern_pending = seg.verb in _PATTERN_FIRST
    explicit_pattern = any(a in ("-e", "-f", "--regexp", "--file") for a in seg.args)
    if seg.verb == "jq" and any(a == "-n" or a == "--null-input" for a in seg.args):
        pattern_pending = True
    after_ddash = False
    for a in seg.args:
        if skip_next:
            skip_next = False
            continue
        if not after_ddash and a == "--":
            after_ddash = True
            continue
        if not after_ddash and a.startswith("-") and a != "-":
            if a in vflags:
                skip_next = True
            continue
        if pattern_pending and not explicit_pattern:
            pattern_pending = False
            continue
        if seg.verb in ("head", "tail") and re.fullmatch(r"\d+", a):
            continue
        out.append(a)
    return out


def _file_operands(seg: Segment, cwd: str, extra_globs: list[str]) -> list[tuple[str, str, int | None]]:
    """Operands that are real files or look like ledgers: [(display_name, abs_path, size)]."""
    found: list[tuple[str, str, int | None]] = []
    for op in _operands(seg):
        if _SUB_RE.search(op):
            continue
        path = _resolve(op, cwd)
        name = os.path.basename(op)
        if any(c in op for c in "*?["):
            import glob  # lazy: only for wildcard operands

            matches = glob.glob(path)
            if matches:
                for m in matches[:16]:
                    found.append((os.path.basename(m), m, _file_size(m)))
                continue
            if _name_matches(name, extra_globs):
                found.append((name, path, None))
            continue
        size = _file_size(path)
        if size is not None or _name_matches(name, extra_globs):
            found.append((name, path, size))
    return found


def _headtail_lines(seg: Segment) -> int | None:
    args = seg.args
    for i, a in enumerate(args):
        if a == "-n" and i + 1 < len(args):
            v = args[i + 1].lstrip("+-")
            return int(v) if v.isdigit() else None
        m = re.fullmatch(r"-n?(\d+)", a) or re.fullmatch(r"--lines=(\d+)", a)
        if m:
            return int(m.group(1))
    return 10


_SHELLS = {"bash", "sh", "zsh", "dash", "ksh"}


def _shell_code(seg: Segment) -> str | None:
    """Return the inline script of `bash -c '...'` / `eval ...`, else None."""
    if seg.verb == "eval":
        return " ".join(seg.args)
    if seg.verb not in _SHELLS:
        return None
    for i, a in enumerate(seg.args):
        if a.startswith("-") and not a.startswith("--") and "c" in a[1:]:
            return seg.args[i + 1] if i + 1 < len(seg.args) else ""
        if not a.startswith("-"):
            return None
    return None


def _pipeline_bounded(seg: Segment, segments: list[Segment], max_lines: int) -> bool:
    """True if a later `head`/`tail -n <= max_lines` stage (reading stdin) bounds this pipeline."""
    later = False
    for other in segments:
        if other is seg:
            later = True
            continue
        if not later or other.pipe != seg.pipe:
            continue
        if other.verb in ("head", "tail") and not _operands(other):
            n = _headtail_lines(other)
            if n is not None and n <= max_lines:
                return True
    return False


class CommandVerdict:
    __slots__ = ("violations", "inspection", "launcher", "claude_launch", "notes")

    def __init__(self) -> None:
        self.violations: list[str] = []
        self.inspection = False
        self.launcher = False
        self.claude_launch = False
        self.notes: list[str] = []


def _python_details(seg: Segment) -> tuple[list[str], str, list[str], str | None]:
    """Return (interpreter_flags, script_basename|'-c'|'-m:<mod>'|'', script_args, inline_code)."""
    args = seg.args
    flags: list[str] = []
    i = 0
    while i < len(args):
        a = args[i]
        if a in ("-W", "-X") and i + 1 < len(args):
            flags.extend((a, args[i + 1]))
            i += 2
            continue
        if a == "-m" and i + 1 < len(args):
            return flags, "-m:" + args[i + 1], args[i + 2:], None
        if a.startswith("-") and not a.startswith("--") and a.endswith("c") and a != "-":
            flags.append(a)
            code = args[i + 1] if i + 1 < len(args) else ""
            return flags, "-c", args[i + 2:], code
        if a.startswith("-") and a != "-":
            flags.append(a)
            i += 1
            continue
        return flags, os.path.basename(a), args[i + 1:], None
    return flags, "", [], None


def _python_script(seg: Segment) -> tuple[str, list[str], str | None]:
    """Return (script_basename|'-c'|'-m:<mod>'|'', script_args, inline_code)."""
    _, script, sargs, code = _python_details(seg)
    return script, sargs, code


def _resolve_python_bin(raw_verb: str) -> str:
    expanded = os.path.expanduser(raw_verb)
    if "/" in expanded:
        return expanded
    for d in os.environ.get("PATH", "").split(os.pathsep):
        if not d:
            continue
        cand = os.path.join(d, expanded)
        if os.path.isfile(cand) and os.access(cand, os.X_OK):
            return cand
    return expanded


def _effective_pythonpath(seg: Segment) -> str:
    if "PYTHONPATH" in seg.local_env:
        return seg.local_env["PYTHONPATH"]
    if "PYTHONPATH" in seg.unset_env:
        return ""
    return seg.exported_env.get("PYTHONPATH", "")


def check_python_command_preflight(cmd: str, policy: dict[str, Any], cwd: str, _depth: int = 0) -> str | None:
    """Catch deterministic Python CLI footguns pre-exec (inline SyntaxError, PYTHONPATH+-I, bare /usr/bin ML imports)."""
    if "python" not in cmd:
        return None
    segments, subs, heredocs, _env = parse_command(cmd)
    heredoc_segs = [s for s in segments if s.heredoc]
    heredoc_map: dict[int, str] = {}
    if len(heredoc_segs) == len(heredocs):
        for seg, body in zip(heredoc_segs, heredocs):
            heredoc_map[id(seg)] = body
    elif heredocs and heredoc_segs and all(_PY_RE.match(s.verb) for s in heredoc_segs):
        for seg, body in zip(heredoc_segs, heredocs):
            heredoc_map[id(seg)] = body

    venv_py = os.path.expanduser("~/.venvs/aletheia-gpu/bin/python3")
    has_gpu_venv = os.path.isfile(venv_py)

    for seg in segments:
        inline = _shell_code(seg)
        if inline is not None and _depth < 3:
            nested = check_python_command_preflight(inline, policy, cwd, _depth + 1)
            if nested:
                return nested
            continue
        if not _PY_RE.match(seg.verb):
            continue
        py_flags, script, _sargs, code = _python_details(seg)
        py_sources: list[tuple[str, str]] = []
        if script == "-c" and code is not None:
            py_sources.append(("-c", code))
        if id(seg) in heredoc_map and script in ("", "-"):
            py_sources.append(("heredoc", heredoc_map[id(seg)]))

        for src_kind, py_src in py_sources:
            try:
                compile(py_src, "<pretool>", "exec")
            except SyntaxError as exc:
                msg = exc.msg or "invalid syntax"
                has_shell_subst = bool(_SHELL_VAR_CHECK_RE.search(py_src) or _SUB_RE.search(py_src))
                if "unexpected character after line continuation" in msg or not has_shell_subst:
                    return (
                        f"[HYGIENE-PY BLOCKED] Inline Python ({src_kind}) has SyntaxError ({msg}, line {exc.lineno}). "
                        f"Bash does not unescape \\\" inside single quotes; write scripts via write_file to scratch/ or use unescaped quotes inside << 'PY'."
                    )

        pypath = _effective_pythonpath(seg)
        has_isolated = any(
            a in ("-I", "-E") or (a.startswith("-") and not a.startswith("--") and ("I" in a[1:] or "E" in a[1:]))
            for a in py_flags
        )
        if pypath and has_isolated and (script != "-c" or "sys.path" not in (code or "")):
            return (
                "[HYGIENE-PY BLOCKED] Python `-I`/`-E` ignores `PYTHONPATH` and will raise ModuleNotFoundError. "
                "Drop `-I` (use `python3 -B`) when setting `PYTHONPATH`, or use `sys.path.insert(0, ...)` inside `-I`."
            )

        if has_gpu_venv:
            resolved = _resolve_python_bin(seg.raw_verb)
            if resolved.startswith("/usr/bin/"):
                missing_mod = ""
                if script in ("-m:pytest", *(f"-m:{m}" for m in _VENV_ONLY_MODULES)):
                    missing_mod = script.split(":", 1)[1]
                else:
                    for _, py_src in py_sources:
                        m_pkg = _VENV_PKG_IMPORT_RE.search(py_src)
                        if m_pkg:
                            missing_mod = m_pkg.group(1)
                            break
                if missing_mod:
                    return (
                        f"[HYGIENE-PY BLOCKED] `{seg.raw_verb}` resolves to system Python ({resolved}), which lacks `{missing_mod}`. "
                        f"Invoke `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` instead."
                    )

    if _depth < 3:
        for body in subs:
            nested = check_python_command_preflight(body, policy, cwd, _depth + 1)
            if nested:
                return nested
    return None


def classify_command(cmd: str, policy: dict[str, Any], cwd: str, _depth: int = 0) -> CommandVerdict:
    cfg = policy["h2_commands"]
    h3 = policy["h3_budget"]
    verdict = CommandVerdict()
    segments, subs, _heredocs, _env = parse_command(cmd)
    worker_clis = set(cfg["worker_clis"])
    report_globs = list(cfg["report_globs"])
    skip_subs: set[int] = set()
    for seg in segments:
        verb = seg.verb
        if not verb:
            continue
        if verb == "cd":
            target = next((a for a in seg.args if not a.startswith("-")), os.path.expanduser("~"))
            cwd = _resolve(target, cwd)
            continue
        inline = _shell_code(seg)
        if inline is not None:
            if _depth < 3:
                sub = classify_command(inline, policy, cwd, _depth + 1)
                verdict.violations.extend(sub.violations)
                verdict.inspection = verdict.inspection or sub.inspection
                verdict.launcher = verdict.launcher or sub.launcher
                verdict.claude_launch = verdict.claude_launch or sub.claude_launch
            continue
        # ---- worker launchers ---------------------------------------------------------
        script = ""
        script_args: list[str] = []
        code: str | None = None
        if _PY_RE.match(verb):
            script, script_args, code = _python_script(seg)
        elif verb.endswith(".py"):
            script, script_args = verb, seg.args
        if script == "ext_worker_run.py":
            verdict.launcher = True
            skip_subs.update(seg.subs)
            if "claude" in _cli_value(script_args):
                verdict.claude_launch = True
            continue
        if verb in worker_clis:
            helpish = any(a in ("-h", "--help", "-V", "-v", "--version", "--list-models", "help") for a in seg.args)
            prompting = not helpish and any(a in cfg["worker_prompt_flags"] or a.startswith("--prompt") for a in seg.args)
            if verb == "claude" and prompting:
                verdict.claude_launch = True
            if seg.stdout_to_file:
                verdict.launcher = True
                skip_subs.update(seg.subs)
                continue
            if prompting:
                verdict.violations.append(
                    f"[HYGIENE-H2 BLOCKED] `{verb}` worker launched with stdout streaming into @coordinator context. "
                    f"Redirect to a log (`> \"$LOG\" 2>&1`) or use scripts/ext_worker_run.py (<=18L receipt)."
                )
                skip_subs.update(seg.subs)
                continue
            verdict.inspection = True
            continue
        # ---- allowlisted scripts ----------------------------------------------------------
        if script in cfg["allow_scripts"]:
            skip_subs.update(seg.subs)
            continue
        req = cfg["allow_script_required_args"].get(script)
        if req is not None:
            if req in script_args:
                continue
            verdict.inspection = True
            continue
        if script == "-c" and code is not None and "\n" in code:
            verdict.violations.append(
                "[HYGIENE-H2 BLOCKED] multi-line `python3 -c` in @coordinator (inline excavation). "
                "Write a helper to scratch/ and delegate via scripts/ext_worker_run.py."
            )
            continue
        if _PY_RE.match(verb) and (script in ("-", "-c") or (script == "" and seg.heredoc)):
            verdict.inspection = True
            continue
        # ---- system controls ---------------------------------------------------------------
        if verb in cfg["system_verbs"]:
            continue
        prefix = cfg["system_verb_required_arg_prefix"].get(verb)
        if prefix is not None:
            if any(a.startswith(prefix) for a in seg.args):
                continue
            verdict.inspection = True
            continue
        # ---- network / excavation ------------------------------------------------------------
        if verb in cfg["network_verbs"]:
            verdict.violations.append(
                f"[HYGIENE-H2 BLOCKED] `{verb}` network/excavation call in @coordinator. "
                f"Delegate excavation to a worker via scripts/ext_worker_run.py."
            )
            continue
        if verb == "gh":
            positional = [a for a in seg.args if not a.startswith("-")]
            banned = False
            for pat in cfg["gh_banned_subcommands"]:
                if positional[:len(pat)] == list(pat):
                    verdict.violations.append(
                        f"[HYGIENE-H2 BLOCKED] `gh {' '.join(pat)}` inline excavation in @coordinator. "
                        f"Delegate via scripts/ext_worker_run.py and read its <=18L receipt."
                    )
                    banned = True
                    break
            if not banned and len(positional) >= 2 and positional[1] in cfg["gh_inspection_subcommands"]:
                verdict.inspection = True
            continue
        # ---- slicing / reading -------------------------------------------------------------------
        if verb in cfg["slice_verbs"] or verb in cfg["headtail_verbs"] or verb in h3["filter_verbs"]:
            if seg.stdout_to_file or (verb == "sed" and any(a.startswith("-i") or a.startswith("--in-place") for a in seg.args)):
                continue
            files = _file_operands(seg, cwd, report_globs)
            if not files:
                continue
            verdict.inspection = True
            for name, _path, size in files:
                is_report = _name_matches(name, report_globs)
                if verb in h3["filter_verbs"]:
                    continue
                if verb == "cat":
                    if is_report or (size is not None and size > int(cfg["cat_max_bytes"])):
                        verdict.violations.append(
                            f"[HYGIENE-H2 BLOCKED] raw `cat` of `{name}` ({size if size is not None else '?'} B) in @coordinator. "
                            f"Use a <=18L receipt (scripts/ext_worker_run.py) instead of dumping reports/logs."
                        )
                        break
                    continue
                if not is_report:
                    continue
                if verb in cfg["headtail_verbs"]:
                    n = _headtail_lines(seg)
                    if n is not None and n <= int(cfg["report_headtail_max_lines"]):
                        continue
                    verdict.violations.append(
                        f"[HYGIENE-H2 BLOCKED] `{verb}` of report/log `{name}` > {cfg['report_headtail_max_lines']} lines in @coordinator. "
                        f"Use `{verb} -n <=8 | cut -c1-160` or delegate via scripts/ext_worker_run.py."
                    )
                    break
                if verb in ("grep", "egrep", "fgrep", "rg") and any(a in cfg["count_only_flags"] for a in seg.args):
                    continue
                if verb != "cat" and _pipeline_bounded(seg, segments, int(cfg["report_headtail_max_lines"])):
                    continue
                verdict.violations.append(
                    f"[HYGIENE-H2 BLOCKED] `{verb}` slicing report/log `{name}` in @coordinator (slice-chaining). "
                    f"Delegate via scripts/ext_worker_run.py and synthesize from its receipt."
                )
                break
            continue
        if verb in h3["source_verbs"]:
            verdict.inspection = True
            continue
        if verb == "git":
            positional = [a for a in seg.args if not a.startswith("-")]
            if "-C" in seg.args and positional:
                positional = positional[1:]
            if positional and positional[0] in h3["git_inspection_subcommands"]:
                verdict.inspection = True
            continue
    if _depth < 3:
        for idx, body in enumerate(subs):
            if idx in skip_subs:
                continue
            sub = classify_command(body, policy, cwd, _depth + 1)
            verdict.violations.extend(sub.violations)
            verdict.inspection = verdict.inspection or sub.inspection
            verdict.claude_launch = verdict.claude_launch or sub.claude_launch
    return verdict


def _cli_value(args: list[str]) -> str:
    for i, a in enumerate(args):
        if a == "--cli" and i + 1 < len(args):
            return args[i + 1]
        if a.startswith("--cli="):
            return a.split("=", 1)[1]
    return ""


# --------------------------------------------------------------------------- H4 claude-on-ML guard

def ml_hits(text: str, policy: dict[str, Any]) -> list[str]:
    cfg = policy["h4_claude_ml"]
    hits: list[str] = []
    for rx in cfg["patterns_ci"]:
        m = re.search(rx, text, re.IGNORECASE)
        if m:
            hits.append(m.group(0))
    for rx in cfg["patterns_cs"]:
        m = re.search(rx, text)
        if m:
            hits.append(m.group(0))
    return hits


def explicit_scope(text: str, args: list[str], policy: dict[str, Any]) -> str:
    cfg = policy["h4_claude_ml"]
    for i, a in enumerate(args):
        if a == cfg["scope_flag"] and i + 1 < len(args) and args[i + 1] in cfg["allowed_scopes"]:
            return args[i + 1]
        if a.startswith(cfg["scope_flag"] + "=") and a.split("=", 1)[1] in cfg["allowed_scopes"]:
            return a.split("=", 1)[1]
    m = re.search(cfg["scope_marker_regex"], text, re.IGNORECASE)
    return m.group(1).lower() if m else ""


def h4_message(hits: list[str], policy: dict[str, Any]) -> str:
    alt = "/".join(policy["h4_claude_ml"]["reroute_clis"])
    shown = ", ".join(sorted(set(h.strip() for h in hits))[:5])
    return (
        f"[HYGIENE-H4 BLOCKED] No-Claude-on-ML/RL/Quant/Inference: `claude` target matches [{shown}]. "
        f"Route this prompt to {alt} (e.g. scripts/ext_worker_run.py --cli qwen ...). "
        f"If it is genuinely pure-Lean/UI/systems work, add `ALETHEIA-SCOPE: systems|ui|pure-lean` to the prompt."
    )


def check_claude_text(text: str, args: list[str], policy: dict[str, Any]) -> str | None:
    if explicit_scope(text, args, policy):
        return None
    hits = ml_hits(text, policy)
    return h4_message(hits, policy) if hits else None


def _read_prompt(path: str, policy: dict[str, Any]) -> str | None:
    limit = int(policy["h4_claude_ml"]["prompt_file_max_bytes"])
    try:
        fd = os.open(path, os.O_RDONLY | os.O_CLOEXEC)
    except OSError:
        return None
    try:
        with os.fdopen(fd, "rb") as handle:
            return handle.read(limit).decode("utf-8", "replace")
    except OSError:
        return None


def check_h4_command(cmd: str, policy: dict[str, Any], cwd: str) -> str | None:
    """Fail-closed H4 on any `claude` prompt launch (direct or via ext_worker_run.py --cli claude)."""
    if not re.search(r"\bclaude\b", cmd):
        return None
    segments, subs, heredocs, env = parse_command(cmd)
    texts: list[str] = []
    all_args: list[str] = []
    claude = False
    unresolved: list[str] = []
    candidates: list[str] = []
    for seg in segments:
        inline = _shell_code(seg)
        if inline:
            nested = check_h4_command(inline, policy, cwd)
            if nested:
                return nested
            continue
        is_claude = seg.verb == "claude" and any(
            a in ("-p", "--print") or a.startswith("--prompt") or not a.startswith("-") for a in seg.args
        )
        is_ewr = False
        if _PY_RE.match(seg.verb):
            script, sargs, _ = _python_script(seg)
            is_ewr = script == "ext_worker_run.py" and _cli_value(sargs) == "claude"
        elif seg.verb == "ext_worker_run.py":
            is_ewr = _cli_value(seg.args) == "claude"
        if not (is_claude or is_ewr):
            continue
        claude = True
        all_args.extend(seg.args)
        texts.append(" ".join([seg.raw_verb] + seg.args))
        if seg.heredoc:
            texts.extend(heredocs)
        for i, a in enumerate(seg.args):
            if a in ("--prompt", "--prompt-file") and i + 1 < len(seg.args):
                candidates.append(seg.args[i + 1])
            elif a.startswith("--prompt=") or a.startswith("--prompt-file="):
                candidates.append(a.split("=", 1)[1])
        candidates.extend(seg.stdin_files)
        for sidx in seg.subs:
            if 0 <= sidx < len(subs):
                ssegs, _s, _h, _e = parse_command(subs[sidx])
                for sseg in ssegs:
                    if sseg.verb in ("cat", "head", "tail", "sed"):
                        candidates.extend(_expand(a, env) for a in sseg.args if not a.startswith("-"))
    if not claude:
        return None
    for cand in candidates:
        if not cand or cand.startswith("&") or cand in ("/dev/null",):
            continue
        path = _resolve(cand, cwd)
        if os.path.isfile(path):
            body = _read_prompt(path, policy)
            if body is None:
                unresolved.append(os.path.basename(path))
            else:
                texts.append(body)
        elif "$" in cand or "__ALSUB" in cand:
            unresolved.append(cand)
        elif re.search(r"(PROMPT|BRIEF)_[^/]*\.md$", cand):
            unresolved.append(os.path.basename(cand))
    joined = "\n".join(texts)
    verdict = check_claude_text(joined, all_args, policy)
    if verdict:
        return verdict
    if unresolved:
        return (
            f"[HYGIENE-H4 BLOCKED] `claude` launch with unverifiable prompt source ({', '.join(unresolved[:3])}); "
            f"No-Claude-on-ML guard fails closed. Use scripts/ext_worker_run.py --cli claude --prompt <existing PROMPT_*.md>."
        )
    return None


# --------------------------------------------------------------------------- read_board

def check_read_board(args: dict[str, Any], policy: dict[str, Any]) -> str | None:
    cfg = policy["read_board"]
    seqs = args.get("seqs")
    if isinstance(seqs, list):
        if len(seqs) <= int(cfg["max_seqs"]):
            return None
        return f"[HYGIENE-RB BLOCKED] read_board seqs={len(seqs)} > {cfg['max_seqs']} in @coordinator. Fetch <= {cfg['max_seqs']} messages."
    limit = as_int(args.get("limit"))
    if limit is None:
        if cfg.get("require_limit", True):
            return f"[HYGIENE-RB BLOCKED] read_board without `limit` in @coordinator. Pass limit<={cfg['max_limit']} (or seqs with <= {cfg['max_seqs']} items)."
        return None
    if limit > int(cfg["max_limit"]):
        return f"[HYGIENE-RB BLOCKED] read_board limit={limit} > {cfg['max_limit']} in @coordinator. Use limit<={cfg['max_limit']} or seqs with <= {cfg['max_seqs']} items."
    return None


# --------------------------------------------------------------------------- H3 + messages

def h3_message(state: dict[str, Any], policy: dict[str, Any]) -> str:
    cfg = policy["h3_budget"]
    return (
        f"[HYGIENE-H3 BLOCKED] Coordinator per-turn inspection budget exhausted "
        f"(calls={state['turn_inspections']}/{cfg['max_turn_inspections']}, bytes={state['turn_bytes']}/{cfg['max_turn_bytes']}). "
        f"Stop slicing files in @coordinator; synthesize from existing receipts or delegate via scripts/ext_worker_run.py."
    )


def h3_exhausted(state: dict[str, Any], policy: dict[str, Any]) -> bool:
    cfg = policy["h3_budget"]
    return int(state["turn_inspections"]) >= int(cfg["max_turn_inspections"]) or int(state["turn_bytes"]) >= int(cfg["max_turn_bytes"])


def emit(obj: dict[str, Any]) -> None:
    sys.stdout.write(json.dumps(obj, separators=(",", ":")) + "\n")
    sys.stdout.flush()


def read_payload() -> dict[str, Any]:
    if sys.stdin is None or sys.stdin.isatty():
        return {}
    raw = sys.stdin.read(4_194_304)
    if not raw.strip():
        return {}
    data = json.loads(raw)
    return data if isinstance(data, dict) else {}


def deny(state: dict[str, Any], message: str) -> dict[str, Any]:
    state["blocks"] = int(state.get("blocks", 0)) + 1
    state["last_block"] = message[:240]
    return {"decision": "deny", "reason": message}


def passthrough(policy: dict[str, Any] | None) -> dict[str, Any]:
    """PreToolUse non-blocking verdict (agy requires an explicit decision)."""
    decision = (policy or {}).get("pretool_passthrough_decision", "allow")
    return {"decision": decision if decision in _PASSTHROUGH_DECISIONS else "allow"}


def run_hook(hook_name: str, handler: Any, fail_open: dict[str, Any] | None = None) -> int:
    """Common entry: parse stdin, run handler, emit JSON. Fail-open ONLY on internal crash (logged).

    `fail_open` is the output used when the payload is empty or the hook crashes
    (PreToolUse must pass an explicit decision; `{}` is a deny in agy). When
    `fail_open` carries a `decision` (PreToolUse), the emitted object is guaranteed
    to carry a known decision and — for denies — a non-empty reason, so agy can
    never surface a blank `tool call denied by pre-tool hook: `.
    """
    default = dict(fail_open or {})
    out: dict[str, Any] = default
    policy: dict[str, Any] | None = None
    try:
        payload = read_payload()
        if payload:
            policy = load_policy()
            result = handler(payload, policy)
            out = result if isinstance(result, dict) else default
    except Exception as exc:  # internal crash => fail-open, but never silently
        log_warning(f"{hook_name}: internal error {type(exc).__name__}: {str(exc)[:200]} (fail-open)")
        out = default
    if "decision" in default:
        if out.get("decision") not in _PASSTHROUGH_DECISIONS + ("deny",):
            out = default
        if out.get("decision") == "deny" and not str(out.get("reason") or "").strip():
            out = dict(out, reason=(
                f"[HYGIENE BLOCKED] {hook_name}: policy denial (reason unavailable). "
                f"Delegate excavation via scripts/ext_worker_run.py; see $HOME/.cache/aletheia-hygiene/hook_errors.log."
            ))
    emit(out)
    return 0


def error_log_mtime(policy: dict[str, Any]) -> float:
    try:
        return os.lstat(os.path.join(state_dir(policy), "hook_errors.log")).st_mtime
    except OSError:
        return 0.0


def prune_state(policy: dict[str, Any], max_age_s: float = 14 * 86400.0) -> None:
    d = state_dir(policy)
    marker = os.path.join(d, ".last_prune")
    now = time.time()
    try:
        if now - os.lstat(marker).st_mtime < 86400.0:
            return
    except OSError:
        pass
    try:
        for entry in os.scandir(d):
            if entry.name.endswith((".json", ".lock", ".marshal", ".tmp")) and entry.is_file(follow_symlinks=False):
                if now - entry.stat(follow_symlinks=False).st_mtime > max_age_s:
                    try:
                        os.unlink(entry.path)
                    except OSError:
                        pass
        fd = os.open(marker, os.O_WRONLY | os.O_CREAT | os.O_TRUNC | os.O_NOFOLLOW | os.O_CLOEXEC, 0o600)
        os.close(fd)
        os.utime(marker, None)
    except OSError:
        pass
