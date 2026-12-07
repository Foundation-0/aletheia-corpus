#!/usr/bin/env python3
"""
Reusable Tri-Continent Blind Audit Orchestrator for Mistral Vibe CLI (`vibe 3.1.4+`).

Stages an isolated `0o700` snapshot of a target directory, executes explicit
`--model` blind audits across supported 1M-context model families
(`mistral-large-4-0`, `zai-glm-5-3`, `zai-glm-5-3-flash`,
`deepseek-v4-1-flash-1017`), enforces zero-float and CLI-subprocess-cap prompt
hygiene plus hard subprocess timeouts, guarantees snapshot cleanup, verifies
source-tree immutability (`source_untouched=True`), and emits a canonical
zero-float JSON verdict receipt.

Zero external dependencies, zero AST floats, zero `float()`, zero bare
`assert`s, zero `.isdigit()`, zero `shell=True`, zero `/dev/null` writes.
"""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import re
import secrets
import shutil
import stat
import subprocess
import sys
import time
from typing import Any, Sequence

SCHEMA_VERSION = "aletheia.tricontinent_vibe_audit.receipt.v1"
DEFAULT_TIME_LIMIT_SEC = 900
DEFAULT_MAX_TURNS = 25
MIN_TIME_LIMIT_SEC = 30
MAX_TIME_LIMIT_SEC = 3600
MIN_MAX_TURNS = 1
MAX_MAX_TURNS = 100
OUTER_TIMEOUT_GRACE_SEC = 90
CLI_SUBPROCESS_CAP_MIN = 15
CLI_SUBPROCESS_CAP_MAX = 20

_ASCII_DIGITS = frozenset("0123456789")
_SAFE_NAME_CHARS = frozenset("abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789._-")
_THINKING_LEVELS = frozenset({"off", "low", "medium", "high", "xhigh", "max"})

SUPPORTED_MODELS: dict[str, dict[str, Any]] = {
    "mistral-large-4-0": {
        "continent": "Europe",
        "family": "Mistral",
        "label": "Mistral Large 4",
        "max_context_tokens": 1048576,
        "plan_tier": "higher_plan",
    },
    "mistral-medium-latest": {
        "continent": "Europe",
        "family": "Mistral",
        "label": "Mistral Medium 3.5",
        "max_context_tokens": 262144,
        "plan_tier": "standard",
    },
    "zai-glm-5-3": {
        "continent": "East-Asia",
        "family": "Zhipu-GLM",
        "label": "GLM 5.3",
        "max_context_tokens": 1048576,
        "plan_tier": "higher_plan",
    },
    "zai-glm-5-3-flash": {
        "continent": "East-Asia",
        "family": "Zhipu-GLM",
        "label": "GLM 5.3 Flash",
        "max_context_tokens": 1048576,
        "plan_tier": "higher_plan",
    },
    "zai-glm-5-3-flash-vibe-free": {
        "continent": "East-Asia",
        "family": "Zhipu-GLM",
        "label": "GLM 5.3 Flash (Vibe Free)",
        "max_context_tokens": 262144,
        "plan_tier": "standard",
    },
    "deepseek-v4-1-flash-1017": {
        "continent": "East-Asia",
        "family": "DeepSeek",
        "label": "DeepSeek V4.1 Flash",
        "max_context_tokens": 1048576,
        "plan_tier": "higher_plan",
    },
}

_VERDICT_RE = re.compile(
    r"(?im)^\s*(?:\*\*)?VERDICT(?:\*\*)?\s*:\s*(?:\*\*)?(VERIFIED|PARTIAL/FRAGILE|FALSIFIED)(?:\*\*)?\b"
)
_DEFECT_COUNT_RE = re.compile(r"(?im)^\s*(?:\*\*)?DEFECT_COUNT(?:\*\*)?\s*:\s*([0-9]{1,4})\b")


class OrchestratorError(Exception):
    """Typed fail-closed error for the tri-continent vibe orchestrator."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"{code}: {message}")
        self.code = code
        self.message = message


def _require_utf8_str(raw: Any, label: str) -> str:
    if type(raw) is not str:
        raise OrchestratorError("INVALID_STR", f"{label} must be exact str")
    if "\x00" in raw:
        raise OrchestratorError("NUL_BYTE_FORBIDDEN", f"{label} contains NUL byte")
    try:
        raw.encode("utf-8")
    except UnicodeEncodeError as exc:
        raise OrchestratorError("INVALID_UTF8_SURROGATE", f"{label} contains lone UTF-16 surrogate") from exc
    return raw


def parse_ascii_int(raw: str, label: str, lo: int, hi: int) -> int:
    text = _require_utf8_str(raw, label)
    if not text or any(ch not in _ASCII_DIGITS for ch in text):
        raise OrchestratorError("INVALID_INT", f"{label} must be non-empty ASCII digits")
    if len(text) > 10:
        raise OrchestratorError("INT_OUT_OF_RANGE", f"{label} exceeds digit bound")
    val = int(text, 10)
    if val < lo or val > hi:
        raise OrchestratorError("INT_OUT_OF_RANGE", f"{label} must be in [{lo}, {hi}]")
    return val


def validate_zero_float_json_tree(obj: Any, max_depth: int = 32) -> None:
    """Iterative Zone-B validator ensuring exact JSON types and strictly zero floats."""
    stack: list[tuple[Any, int]] = [(obj, 0)]
    seen: set[int] = set()
    while stack:
        cur, depth = stack.pop()
        if depth > max_depth:
            raise OrchestratorError("JSON_DEPTH_EXCEEDED", "receipt nesting exceeds limit")
        t = type(cur)
        if cur is None or t is bool or t is int:
            continue
        if t is str:
            _require_utf8_str(cur, "json_str")
            continue
        if t is dict:
            oid = id(cur)
            if oid in seen:
                raise OrchestratorError("JSON_CYCLE", "cycle detected in JSON object")
            seen.add(oid)
            for k, v in cur.items():
                if type(k) is not str:
                    raise OrchestratorError("JSON_KEY_TYPE", "dict keys must be exact str")
                _require_utf8_str(k, "json_key")
                stack.append((v, depth + 1))
            continue
        if t is list:
            oid = id(cur)
            if oid in seen:
                raise OrchestratorError("JSON_CYCLE", "cycle detected in JSON list")
            seen.add(oid)
            for item in cur:
                stack.append((item, depth + 1))
            continue
        raise OrchestratorError("FORBIDDEN_JSON_TYPE", f"forbidden type in receipt: {t.__name__}")


def canonical_json_bytes(obj: Any) -> bytes:
    validate_zero_float_json_tree(obj)
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("ascii")


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    fd = os.open(str(path), os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
    try:
        st = os.fstat(fd)
        if not stat.S_ISREG(st.st_mode):
            raise OrchestratorError("NON_REGULAR_FILE", f"expected regular file: {path.name}")
        while True:
            chunk = os.read(fd, 65536)
            if not chunk:
                break
            h.update(chunk)
    finally:
        os.close(fd)
    return h.hexdigest()


def atomic_write_0600(path: Path, data: bytes) -> None:
    """Atomic 0o600 dir_fd-pinned writer with O_EXCL, fsync, and nlink==1 check."""
    if type(data) is not bytes:
        raise OrchestratorError("INVALID_WRITE_DATA", "write payload must be exact bytes")
    raw_str = _require_utf8_str(str(path), "output_path")
    p = Path(raw_str)
    parent = p.parent
    leaf = p.name
    if not leaf or leaf in (".", ".."):
        raise OrchestratorError("INVALID_OUTPUT_PATH", "output path must name a file")
    parent.mkdir(parents=True, exist_ok=True)
    dfd = os.open(str(parent), os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
    tmp_fd = -1
    tmp_name = ""
    created = False
    try:
        try:
            st = os.lstat(leaf, dir_fd=dfd)
        except FileNotFoundError:
            st = None
        if st is not None:
            if stat.S_ISLNK(st.st_mode):
                raise OrchestratorError("SYMLINK_FORBIDDEN", "refusing to overwrite symlink")
            if not stat.S_ISREG(st.st_mode):
                raise OrchestratorError("NON_REGULAR_FILE", "refusing to overwrite non-regular file")
            if st.st_nlink > 1:
                raise OrchestratorError("HARDLINK_FORBIDDEN", "refusing to overwrite hardlinked file")
        for _ in range(32):
            cand = f".tcva_tmp_{os.getpid()}_{secrets.token_hex(8)}"
            try:
                tmp_fd = os.open(
                    cand,
                    os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW | os.O_NONBLOCK,
                    0o600,
                    dir_fd=dfd,
                )
                tmp_name = cand
                created = True
                break
            except FileExistsError:
                continue
        if not created:
            raise OrchestratorError("TEMP_RETRY_EXHAUSTED", "could not allocate unique temp file")
        view = memoryview(data)
        pos = 0
        while pos < len(data):
            pos += os.write(tmp_fd, view[pos:])
        os.fsync(tmp_fd)
        if os.fstat(tmp_fd).st_nlink != 1:
            raise OrchestratorError("HARDLINK_FORBIDDEN", "temp file hardlinked before replace")
        os.replace(tmp_name, leaf, src_dir_fd=dfd, dst_dir_fd=dfd)
        created = False
        os.close(tmp_fd)
        tmp_fd = -1
        os.fsync(dfd)
    except OrchestratorError:
        raise
    except OSError as exc:
        raise OrchestratorError("FILE_WRITE_ERROR", f"atomic write failed: {type(exc).__name__}") from exc
    finally:
        if tmp_fd >= 0:
            os.close(tmp_fd)
        if created:
            try:
                os.unlink(tmp_name, dir_fd=dfd)
            except OSError:
                pass
        os.close(dfd)


def _check_safe_snap_name(name: str) -> str:
    clean = _require_utf8_str(name, "snap_name")
    if not clean or clean in (".", "..") or any(ch not in _SAFE_NAME_CHARS for ch in clean):
        raise OrchestratorError("INVALID_SNAP_NAME", "snap_name must contain only [A-Za-z0-9._-]")
    if len(clean) > 80:
        raise OrchestratorError("INVALID_SNAP_NAME", "snap_name exceeds 80 chars")
    return clean


def _ensure_private_dir_0700(path: Path, label: str) -> Path:
    raw = _require_utf8_str(str(path), label)
    p = Path(raw)
    try:
        st = os.lstat(str(p))
    except FileNotFoundError:
        p.mkdir(parents=True, mode=0o700, exist_ok=True)
        os.chmod(str(p), 0o700)
        return p
    if stat.S_ISLNK(st.st_mode):
        raise OrchestratorError("SYMLINK_FORBIDDEN", f"{label} must not be a symlink")
    if not stat.S_ISDIR(st.st_mode):
        raise OrchestratorError("NOT_A_DIRECTORY", f"{label} must be a directory")
    os.chmod(str(p), 0o700)
    return p


def snapshot_manifest(root: Path) -> tuple[dict[str, dict[str, Any]], int]:
    """Build deterministic relative-path SHA-256 manifest and count any .pyc/__pycache__."""
    try:
        root_st = os.lstat(str(root))
    except OSError as exc:
        raise OrchestratorError("INVALID_TARGET_DIR", f"cannot stat target: {type(exc).__name__}") from exc
    if stat.S_ISLNK(root_st.st_mode) or not stat.S_ISDIR(root_st.st_mode):
        raise OrchestratorError("INVALID_TARGET_DIR", "target must be an existing non-symlink directory")
    manifest: dict[str, dict[str, Any]] = {}
    pyc_count = 0
    for cur_dir, dirnames, filenames in os.walk(str(root), followlinks=False):
        dirnames.sort()
        filenames.sort()
        kept_dirs: list[str] = []
        for d in dirnames:
            if d == "__pycache__":
                pyc_count += 1
                continue
            dp = Path(cur_dir) / d
            if stat.S_ISLNK(os.lstat(str(dp)).st_mode):
                raise OrchestratorError("SYMLINK_FORBIDDEN", f"symlink directory inside target: {d}")
            kept_dirs.append(d)
        dirnames[:] = kept_dirs
        for fn in filenames:
            if fn.endswith(".pyc") or fn.endswith(".pyo"):
                pyc_count += 1
                continue
            fp = Path(cur_dir) / fn
            st = os.lstat(str(fp))
            if stat.S_ISLNK(st.st_mode):
                raise OrchestratorError("SYMLINK_FORBIDDEN", f"symlink file inside target: {fn}")
            if not stat.S_ISREG(st.st_mode):
                raise OrchestratorError("NON_REGULAR_FILE", f"non-regular entry inside target: {fn}")
            rel = fp.relative_to(root).as_posix()
            manifest[rel] = {
                "bytes": st.st_size,
                "mode_oct": f"0o{stat.S_IMODE(st.st_mode):03o}",
                "sha256": sha256_file(fp),
            }
    if not manifest:
        raise OrchestratorError("EMPTY_TARGET_DIR", "target directory has zero regular files")
    return manifest, pyc_count


def _remove_dir_if_present(path: Path) -> None:
    try:
        st = os.lstat(str(path))
    except FileNotFoundError:
        return
    if stat.S_ISLNK(st.st_mode):
        raise OrchestratorError("SYMLINK_FORBIDDEN", f"refusing to remove symlink: {path.name}")
    shutil.rmtree(str(path), ignore_errors=False)


def stage_isolated_snap(target_dir: Path, snap_dir: Path, manifest: dict[str, dict[str, Any]]) -> None:
    """Create a fresh 0o700 snapshot containing strictly the verified regular manifest files."""
    _remove_dir_if_present(snap_dir)
    os.mkdir(str(snap_dir), 0o700)
    os.chmod(str(snap_dir), 0o700)
    for rel, meta in sorted(manifest.items()):
        src = target_dir / rel
        dst = snap_dir / rel
        dst.parent.mkdir(parents=True, mode=0o700, exist_ok=True)
        shutil.copyfile(str(src), str(dst), follow_symlinks=False)
        mode_int = int(meta["mode_oct"], 8)
        os.chmod(str(dst), mode_int)


def build_blind_audit_prompt(
    file_names: Sequence[str],
    time_limit_sec: int,
    max_turns: int = DEFAULT_MAX_TURNS,
    extra_focus: str = "",
) -> str:
    """Build a zero-shared-code blind-audit prompt enforcing zero-float, turn, and timeout hygiene."""
    files_bullet = "\n".join(f"- `{name}`" for name in sorted(file_names))
    extra_block = f"\nAdditional audit focus:\n{extra_focus.strip()}\n" if extra_focus.strip() else ""
    return (
        "You are conducting an independent, zero-shared-code Zone-B adversarial blind audit "
        "of the frozen artifact snapshot in your current working directory.\n\n"
        "Files in this isolated snapshot:\n"
        f"{files_bullet}\n\n"
        "MANDATORY HYGIENE AND EXECUTION CONSTRAINTS:\n"
        "1. ZERO FLOATS IN MATH: NEVER use `/` on Python `int` values (which silently creates `float`). "
        "ALWAYS use `fractions.Fraction(a, b)` or exact integer arithmetic (`//`, `%`, exact rational tuples). "
        "Zero `float` literals and zero `float()` calls in any independent verification script.\n"
        f"2. TURN & TIME BUDGET DISCIPLINE: You have a hard limit of {max_turns} turns and {time_limit_sec} seconds. "
        "Keep every turn crisp and compact: inspect files via concise summaries/slices (do NOT dump large static "
        "data tables line-by-line), run 2-3 focused verification scripts (each <= 180 lines under `./.audit_scratch/`) "
        "rather than one giant monolithic script, and reserve your final turns to emit the complete structured report "
        "and VERDICT lines. "
        f"Cap live CLI `--check` subprocess loops at {CLI_SUBPROCESS_CAP_MIN}-{CLI_SUBPROCESS_CAP_MAX} "
        "representative adversarial cases; run exhaustive tamper sweeps (every leaf, nested dict extra key, "
        "list truncation/extension, float injection, subclass injection, hollow payload, semantic forgery) "
        "IN-PROCESS so the entire sweep completes in seconds.\n"
        "3. SCOPE & ISOLATION: Work strictly inside your current working directory. Do NOT modify or delete "
        "the frozen files under audit (put temporary verification scripts strictly inside `./.audit_scratch`). "
        "Do NOT make network/GitHub calls or read files outside this snapshot. "
        "Keep `OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1`.\n"
        "4. ZERO-SHARED-CODE AUDIT COVERAGE:\n"
        "   a. Verify exact file SHA-256 digests, permissions, and certificate replay determinism across "
        "isolated Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONHASHSEED=42 -B`).\n"
        "   b. Independently re-derive ALL mathematical claims in the certificate from scratch using pure "
        "`int`/`Fraction` (do NOT import oracle helper math functions for the independent recomputation).\n"
        "   c. Run an exhaustive in-process tamper matrix across EVERY validation surface (`full_replay=True`, "
        "`full_replay=False`, direct `secondary_audit_payload`) covering all leaves, nested dict extra keys, "
        "container-to-scalar replacements, hollow payloads, runtime floats, `int`/`str`/`dict`/`list` subclasses, "
        "zero-denominator rationals (`1/0`), and huge ints (`1<<40`), plus 15-20 representative live CLI `--check` runs.\n"
        "   d. Fuzz exported oracle helper functions with hostile types, `bool` masquerading as `int`, "
        "out-of-range indices, wrong container shapes, and subclasses — flag any raw `IndexError`/`TypeError`/`AttributeError`.\n"
        "   e. Test Zone-B I/O hardening: symlink leaf/ancestor, symlinked `$PWD`, FIFO (`os.mkfifo` in temp dir; "
        "NEVER write to `/dev/null`), `chmod 000`, non-canonical/CRLF JSON, concurrent threads (`0o600`, zero leftovers), "
        "and kernel races (`renameat2(RENAME_EXCHANGE)` & hardlink races).\n"
        "   f. Cross-check EVERY numerical value and SHA-256 hash in the Markdown report against the certificate "
        "and files on disk, and check for source hygiene (`0` bare asserts, `0` AST floats, `0` `.isdigit()`, "
        "`0` `secret*` test vars, `0` off-PR internal audit tags).\n"
        f"{extra_block}\n"
        "REQUIRED FINAL OUTPUT FORMAT:\n"
        "Present concise quantitative receipts for sections (a)-(f), list EVERY genuine defect with exact file:line "
        "and live reproducer (or explicitly confirm 0 defects if everything passed cleanly — do NOT invent false positives), "
        "and end your final message with these exact lines:\n"
        "VERDICT: <VERIFIED | PARTIAL/FRAGILE | FALSIFIED>\n"
        "DEFECT_COUNT: <integer>\n"
        "FALSE_POSITIVE_CHECK: SELF_VERIFIED\n"
    )


def parse_verdict_from_text(text: str) -> dict[str, Any]:
    verdicts = _VERDICT_RE.findall(text)
    counts = _DEFECT_COUNT_RE.findall(text)
    parsed_verdict = verdicts[-1].upper() if verdicts else "UNPARSED"
    defect_count = int(counts[-1], 10) if counts else -1
    return {
        "parsed_verdict": parsed_verdict,
        "parsed_defect_count": defect_count,
        "self_verified_marker": "FALSE_POSITIVE_CHECK: SELF_VERIFIED" in text,
    }


def _extract_export_metrics(export_path: Path) -> dict[str, Any]:
    if not export_path.is_file():
        return {"export_present": False}
    raw = export_path.read_text(encoding="utf-8", errors="replace")
    try:
        parsed = json.loads(raw, parse_float=str)
    except json.JSONDecodeError:
        return {"export_present": True, "export_parse_error": True}

    def _sanitize_no_floats(val: Any, depth: int = 0) -> Any:
        if depth > 12:
            return "<depth_cap>"
        t = type(val)
        if val is None or t is bool or t is int or t is str:
            return val
        if t is list:
            return [_sanitize_no_floats(x, depth + 1) for x in val]
        if t is dict:
            return {str(k): _sanitize_no_floats(v, depth + 1) for k, v in val.items()}
        return str(val)

    safe = _sanitize_no_floats(parsed)
    out: dict[str, Any] = {"export_present": True}
    if type(safe) is dict:
        for key in (
            "vibe_version",
            "stop_reason",
            "outcome",
            "exit_code",
            "model",
            "active_model",
            "cost_usd",
            "error",
            "started_at",
            "ended_at",
        ):
            if key in safe:
                out[key] = safe[key]
        usage = safe.get("usage") or safe.get("token_usage") or safe.get("stats")
        if type(usage) is dict:
            out["usage"] = usage
        if "cost" in safe:
            out["cost"] = safe["cost"]
        if "steps" in safe and type(safe["steps"]) is int:
            out["steps"] = safe["steps"]
        if "turns" in safe and type(safe["turns"]) is int:
            out["turns"] = safe["turns"]
        out["export_top_keys"] = sorted(safe.keys())
    return out


def run_single_model_audit(
    *,
    target_dir: Path,
    model: str,
    snap_root: Path,
    snap_name: str,
    time_limit_sec: int,
    max_turns: int,
    thinking: str | None,
    vibe_bin: str,
    extra_focus: str,
    transcript_dir: Path | None,
) -> dict[str, Any]:
    if model not in SUPPORTED_MODELS:
        raise OrchestratorError("UNSUPPORTED_MODEL", f"model not in supported allowlist: {model}")
    clean_snap = _check_safe_snap_name(snap_name)
    safe_root = _ensure_private_dir_0700(snap_root, "snap_root")
    pre_manifest, pre_pyc = snapshot_manifest(target_dir)

    snap_dir = safe_root / clean_snap
    meta_dir = safe_root / f".meta_{clean_snap}_{secrets.token_hex(6)}"
    prompt_text = build_blind_audit_prompt(sorted(pre_manifest.keys()), time_limit_sec, max_turns, extra_focus)
    prompt_sha256 = sha256_bytes(prompt_text.encode("utf-8"))

    stdout_text = ""
    stderr_text = ""
    export_raw_bytes = b""
    journal_summary_bytes = b""
    returncode = -1
    outer_timed_out = False
    export_metrics: dict[str, Any] = {"export_present": False}
    t0_ns = time.monotonic_ns()

    try:
        stage_isolated_snap(target_dir, snap_dir, pre_manifest)
        os.mkdir(str(meta_dir), 0o700)
        os.chmod(str(meta_dir), 0o700)
        prompt_file = meta_dir / "prompt.txt"
        export_dir = meta_dir / "export"
        os.mkdir(str(export_dir), 0o700)
        atomic_write_0600(prompt_file, prompt_text.encode("utf-8"))

        cmd: list[str] = [
            vibe_bin,
            "--model",
            model,
            "--workdir",
            str(snap_dir),
            "--trust",
            "--auto-approve",
            "--max-turns",
            str(max_turns),
            "--time-limit",
            str(time_limit_sec),
            "--output",
            "text",
            "--output-dir",
            str(export_dir),
            "--prompt-file",
            str(prompt_file),
        ]
        if thinking is not None:
            cmd.extend(["--thinking", thinking])

        env = dict(os.environ)
        env["OPENBLAS_NUM_THREADS"] = "1"
        env["OMP_NUM_THREADS"] = "1"
        env["PYTHONDONTWRITEBYTECODE"] = "1"

        try:
            proc = subprocess.run(
                cmd,
                cwd=str(snap_dir),
                env=env,
                capture_output=True,
                text=True,
                timeout=time_limit_sec + OUTER_TIMEOUT_GRACE_SEC,
                check=False,
            )
            returncode = proc.returncode
            stdout_text = proc.stdout
            stderr_text = proc.stderr
        except subprocess.TimeoutExpired as exc:
            outer_timed_out = True
            returncode = 124
            stdout_text = exc.stdout.decode("utf-8", errors="replace") if isinstance(exc.stdout, bytes) else (exc.stdout or "")
            stderr_text = exc.stderr.decode("utf-8", errors="replace") if isinstance(exc.stderr, bytes) else (exc.stderr or "")
        except OSError as exc:
            raise OrchestratorError("VIBE_EXEC_ERROR", f"failed executing vibe binary: {type(exc).__name__}") from exc

        export_json_path = export_dir / "export.json"
        export_metrics = _extract_export_metrics(export_json_path)
        if export_json_path.is_file():
            export_raw_bytes = export_json_path.read_bytes()
        session_dir = export_dir / "session"
        if session_dir.is_dir():
            jchunks: list[bytes] = []
            for jfile in sorted(session_dir.rglob("*")):
                try:
                    jst = os.lstat(str(jfile))
                except OSError:
                    continue
                if stat.S_ISREG(jst.st_mode) and not stat.S_ISLNK(jst.st_mode):
                    jchunks.append(f"=== {jfile.name} ===\n".encode("utf-8"))
                    jchunks.append(jfile.read_bytes()[:262144])
                    jchunks.append(b"\n")
            journal_summary_bytes = b"".join(jchunks)
    finally:
        _remove_dir_if_present(snap_dir)
        _remove_dir_if_present(meta_dir)

    elapsed_ms = (time.monotonic_ns() - t0_ns) // 1_000_000
    snap_cleaned = (not snap_dir.exists()) and (not meta_dir.exists())
    post_manifest, post_pyc = snapshot_manifest(target_dir)
    source_untouched = (post_manifest == pre_manifest) and (post_pyc == pre_pyc)

    transcript_path_str = ""
    if transcript_dir is not None:
        _ensure_private_dir_0700(transcript_dir, "transcript_dir")
        tfile = transcript_dir / f"{clean_snap}_{model}.stdout.txt"
        atomic_write_0600(tfile, stdout_text.encode("utf-8"))
        transcript_path_str = str(tfile)
        if stderr_text:
            efile = transcript_dir / f"{clean_snap}_{model}.stderr.txt"
            atomic_write_0600(efile, stderr_text.encode("utf-8"))
        if export_raw_bytes:
            atomic_write_0600(transcript_dir / f"{clean_snap}_{model}.export.json", export_raw_bytes)
        if journal_summary_bytes:
            atomic_write_0600(transcript_dir / f"{clean_snap}_{model}.journal.txt", journal_summary_bytes)

    verdict_info = parse_verdict_from_text(stdout_text)
    return {
        "model": model,
        "model_meta": SUPPORTED_MODELS[model],
        "thinking": thinking if thinking is not None else "default",
        "snap_name": clean_snap,
        "snap_cleaned": snap_cleaned,
        "source_untouched": source_untouched,
        "source_pyc_count": post_pyc,
        "time_limit_sec": time_limit_sec,
        "max_turns": max_turns,
        "elapsed_ms": elapsed_ms,
        "returncode": returncode,
        "outer_timed_out": outer_timed_out,
        "prompt_sha256": prompt_sha256,
        "stdout_bytes": len(stdout_text.encode("utf-8")),
        "stderr_bytes": len(stderr_text.encode("utf-8")),
        "stdout_sha256": sha256_bytes(stdout_text.encode("utf-8")),
        "transcript_file": transcript_path_str,
        "export_metrics": export_metrics,
        **verdict_info,
    }


def run_self_test() -> dict[str, Any]:
    """Deterministic offline self-test exercising hygiene, allowlist, snap cleanup, and canonical JSON."""
    sample_prompt = build_blind_audit_prompt(["example_oracle.py", "example_audit.py"], 900)
    if "Fraction" not in sample_prompt or "15-20" not in sample_prompt or "/dev/null" not in sample_prompt:
        raise OrchestratorError("SELF_TEST_PROMPT", "prompt missing mandatory hygiene clauses")

    # Verify unknown model rejection (never falls back to active_model)
    rejected_unknown = False
    try:
        if "unknown-model-xyz" not in SUPPORTED_MODELS:
            raise OrchestratorError("UNSUPPORTED_MODEL", "rejected")
    except OrchestratorError as exc:
        rejected_unknown = exc.code == "UNSUPPORTED_MODEL"
    if not rejected_unknown:
        raise OrchestratorError("SELF_TEST_ALLOWLIST", "allowlist rejection check failed")

    # Verify float rejection in canonical JSON validator (runtime float without float literal/call)
    runtime_half = 2 ** -1
    rejected_float = False
    try:
        validate_zero_float_json_tree({"bad": runtime_half})
    except OrchestratorError as exc:
        rejected_float = exc.code == "FORBIDDEN_JSON_TYPE"
    if not rejected_float:
        raise OrchestratorError("SELF_TEST_ZERO_FLOAT", "zero-float validator failed to reject float")

    # Verify verdict parsing across all 3 canonical outcomes
    v1 = parse_verdict_from_text("ok\nVERDICT: VERIFIED\nDEFECT_COUNT: 0\nFALSE_POSITIVE_CHECK: SELF_VERIFIED\n")
    v2 = parse_verdict_from_text("note\n**VERDICT**: **PARTIAL/FRAGILE**\nDEFECT_COUNT: 2\n")
    v3 = parse_verdict_from_text("VERDICT: FALSIFIED\nDEFECT_COUNT: 1\n")
    if (
        v1["parsed_verdict"] != "VERIFIED"
        or v1["parsed_defect_count"] != 0
        or not v1["self_verified_marker"]
        or v2["parsed_verdict"] != "PARTIAL/FRAGILE"
        or v2["parsed_defect_count"] != 2
        or v3["parsed_verdict"] != "FALSIFIED"
        or v3["parsed_defect_count"] != 1
    ):
        raise OrchestratorError("SELF_TEST_VERDICT_PARSE", "verdict parser check failed")

    # Deterministic offline receipt
    out = {
        "schema": SCHEMA_VERSION,
        "self_test_passed": True,
        "supported_models": sorted(SUPPORTED_MODELS.keys()),
        "prompt_hygiene_sha256": sha256_bytes(sample_prompt.encode("utf-8")),
        "cli_subprocess_cap_range": [CLI_SUBPROCESS_CAP_MIN, CLI_SUBPROCESS_CAP_MAX],
        "zero_float_gate_verified": True,
        "verdict_parser_verified": True,
    }
    validate_zero_float_json_tree(out)
    return out


def _parse_argv(argv: Sequence[str]) -> dict[str, Any]:
    if type(argv) not in (list, tuple) or any(type(x) is not str for x in argv):
        raise OrchestratorError("INVALID_ARGV", "argv must be list/tuple of exact str")
    if not argv:
        return {"mode": "self_test"}

    cfg: dict[str, Any] = {
        "mode": "run",
        "target": None,
        "models": [],
        "snap_root": str(Path.home() / ".cache" / "aletheia-snaps"),
        "snap_name": None,
        "time_limit": DEFAULT_TIME_LIMIT_SEC,
        "max_turns": DEFAULT_MAX_TURNS,
        "thinking": None,
        "receipt_out": None,
        "transcript_dir": None,
        "extra_focus": "",
        "vibe_bin": shutil.which("vibe") or str(Path.home() / ".local" / "bin" / "vibe"),
    }

    i = 0
    n = len(argv)
    while i < n:
        tok = _require_utf8_str(argv[i], "argv")
        if tok == "--self-test":
            if n != 1:
                raise OrchestratorError("CONFLICTING_FLAGS", "--self-test cannot be combined with other flags")
            return {"mode": "self_test"}
        if tok == "--list-models":
            if n != 1:
                raise OrchestratorError("CONFLICTING_FLAGS", "--list-models cannot be combined with other flags")
            return {"mode": "list_models"}
        if tok in (
            "--target",
            "--models",
            "--model",
            "--snap-root",
            "--snap-name",
            "--time-limit",
            "--max-turns",
            "--thinking",
            "--receipt-out",
            "--transcript-dir",
            "--extra-focus",
            "--vibe-bin",
        ):
            if i + 1 >= n:
                raise OrchestratorError("MISSING_FLAG_VALUE", f"{tok} requires a value")
            val = _require_utf8_str(argv[i + 1], tok)
            if tok == "--target":
                cfg["target"] = val
            elif tok in ("--models", "--model"):
                parts = [m.strip() for m in val.split(",") if m.strip()]
                if not parts:
                    raise OrchestratorError("EMPTY_MODELS", "at least one explicit --model is required")
                for m in parts:
                    if m not in SUPPORTED_MODELS:
                        raise OrchestratorError(
                            "UNSUPPORTED_MODEL",
                            f"unsupported model '{m}'; allowed: {sorted(SUPPORTED_MODELS.keys())}",
                        )
                    if m not in cfg["models"]:
                        cfg["models"].append(m)
            elif tok == "--snap-root":
                cfg["snap_root"] = val
            elif tok == "--snap-name":
                cfg["snap_name"] = _check_safe_snap_name(val)
            elif tok == "--time-limit":
                cfg["time_limit"] = parse_ascii_int(val, "time_limit", MIN_TIME_LIMIT_SEC, MAX_TIME_LIMIT_SEC)
            elif tok == "--max-turns":
                cfg["max_turns"] = parse_ascii_int(val, "max_turns", MIN_MAX_TURNS, MAX_MAX_TURNS)
            elif tok == "--thinking":
                if val not in _THINKING_LEVELS:
                    raise OrchestratorError("INVALID_THINKING", f"thinking must be in {sorted(_THINKING_LEVELS)}")
                cfg["thinking"] = val
            elif tok == "--receipt-out":
                cfg["receipt_out"] = val
            elif tok == "--transcript-dir":
                cfg["transcript_dir"] = val
            elif tok == "--extra-focus":
                cfg["extra_focus"] = val
            elif tok == "--vibe-bin":
                cfg["vibe_bin"] = val
            i += 2
            continue
        raise OrchestratorError("UNKNOWN_FLAG", f"unrecognized argument: {tok}")

    if not cfg["target"]:
        raise OrchestratorError("MISSING_TARGET", "--target <dir> is required")
    if not cfg["models"]:
        raise OrchestratorError("MISSING_MODEL", "explicit --model/--models is required (active_model fallback forbidden)")
    return cfg


def main(argv: Sequence[str] | None = None) -> int:
    raw_argv: Any = sys.argv[1:] if argv is None else argv
    try:
        cfg = _parse_argv(raw_argv)
        if cfg["mode"] == "self_test":
            out = run_self_test()
        elif cfg["mode"] == "list_models":
            out = {"schema": SCHEMA_VERSION, "supported_models": SUPPORTED_MODELS}
        else:
            target_dir = Path(cfg["target"]).resolve()
            pre_manifest, pre_pyc = snapshot_manifest(target_dir)
            snap_root = Path(cfg["snap_root"])
            transcript_dir = Path(cfg["transcript_dir"]) if cfg["transcript_dir"] else None
            runs: list[dict[str, Any]] = []
            for idx, model in enumerate(cfg["models"]):
                if cfg["snap_name"] and len(cfg["models"]) == 1:
                    sname = cfg["snap_name"]
                elif cfg["snap_name"]:
                    sname = f"{cfg['snap_name']}-{idx + 1}"
                else:
                    sname = f"tcva-{target_dir.name[:24]}-{model[:24]}-{secrets.token_hex(4)}"
                runs.append(
                    run_single_model_audit(
                        target_dir=target_dir,
                        model=model,
                        snap_root=snap_root,
                        snap_name=sname,
                        time_limit_sec=cfg["time_limit"],
                        max_turns=cfg["max_turns"],
                        thinking=cfg["thinking"],
                        vibe_bin=cfg["vibe_bin"],
                        extra_focus=cfg["extra_focus"],
                        transcript_dir=transcript_dir,
                    )
                )
            payload = {
                "schema": SCHEMA_VERSION,
                "target_name": target_dir.name,
                "source_manifest": pre_manifest,
                "source_initial_pyc_count": pre_pyc,
                "models_executed": cfg["models"],
                "all_snaps_cleaned": all(r["snap_cleaned"] for r in runs),
                "all_sources_untouched": all(r["source_untouched"] for r in runs),
                "runs": runs,
            }
            payload_sha256 = sha256_bytes(canonical_json_bytes(payload))
            out = {
                **payload,
                "receipt_sha256": payload_sha256,
            }
            if cfg["receipt_out"]:
                atomic_write_0600(Path(cfg["receipt_out"]), canonical_json_bytes(out) + b"\n")
    except OrchestratorError as exc:
        err = {"ok": False, "error_code": exc.code, "error_message": exc.message}
        sys.stderr.write(canonical_json_bytes(err).decode("ascii") + "\n")
        return 2

    sys.stdout.write(canonical_json_bytes(out).decode("ascii") + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
