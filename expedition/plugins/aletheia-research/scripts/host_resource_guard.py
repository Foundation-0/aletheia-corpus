#!/usr/bin/env python3
"""Host CPU-RAM + GPU single-loader serialization guard (`K-06` Anti-OOM / `SOP-20`).

Prevents concurrent multi-GB PyTorch/HuggingFace model or embedding loads from
triggering `systemd-oomd` host kills on memory-bounded (`31 GiB`) workstations
even when workers serialize GPU VRAM (`nvidia-smi < 300 MiB`).

Enforces:
  1. Exclusive `fcntl.flock` lockfile (`$HOME/.cache/aletheia-locks/heavy_model_loader.lock`,
     ancestor-verified with `O_DIRECTORY | O_NOFOLLOW`, `0o600`, `st_nlink == 1`).
  2. Live `/proc/meminfo` `MemAvailable >= min_mem_gib` (default `12` GiB) +
     optional `/proc/pressure/memory` `some avg10 < max_psi_avg10`.
  3. Heavy/Lean pool exclusion and competing `/proc/<pid>/cmdline` checks.
  4. Optional GPU idle check (`nvidia-smi memory.used < max_gpu_mib` and `0`
     competing compute apps).
  5. Under `--exec`, exports `ALETHEIA_RESOURCE_GUARD_ACTIVE=1` and
     `ALETHEIA_RESOURCE_GUARD_LOCK=<lock_path>` into the guarded child env.

Stdlib-only, zero bare asserts, LF-only, R4-parity safe across `-I -B`,
`-I -O -B`, and `-I -B -W error`.
"""
from __future__ import annotations

import argparse
import errno as _errno
import fcntl
from fractions import Fraction
import hashlib
import json
import os
from pathlib import Path
import re
import signal
import stat
import subprocess
from subprocess import Popen
import sys
import tempfile
import time
from typing import Any, Callable


SCHEMA_CHECK = "aletheia.host_resource_guard.check.v1"
SCHEMA_EXEC = "aletheia.host_resource_guard.exec.v1"
SCHEMA_STATUS = "aletheia.host_resource_guard.status.v1"
SCHEMA_SELF_TEST = "aletheia.host_resource_guard.self_test.v1"

DEFAULT_MIN_MEM_GIB = 12.0
DEFAULT_MAX_GPU_MIB = 300.0
DEFAULT_MAX_PSI_AVG10 = 25.0
DEFAULT_WAIT_SECONDS = 0
# Zero-wait acquirers still retry briefly so a momentary shared probe is not reported as a held lock.
ZERO_WAIT_FLOOR_S = 0.2
ZERO_WAIT_POLL_S = 0.05
NVIDIA_SMI_TIMEOUT_S = 10
NVIDIA_SMI_KILL_WAIT_S = 2
KERNEL_JOURNAL_TIMEOUT_S = 0.5
# Below the 2 s SIGTERM grace of ext_worker_run.py, so a nested guard escalates before it is killed itself.
SIGNAL_GRACE_S = 1.5
BACKPRESSURE_MEM_GIB = 8.0
BACKPRESSURE_LOAD_1M = 12.0
BACKPRESSURE_TMPFS_PCT = 70.0
MAX_POOL_SLOTS_CAP = 8
DEFAULT_EXT_CLI_MAX_SLOTS = 8
MAX_EXT_CLI_SLOTS = 16
HEAVY_EXT_CLI_SLOTS = 4  # Most ext-cli workers beside a heavy job, however much memory is free.
_KIB_PER_GIB = 1024 * 1024
DEFAULT_LEAN_TIMEOUT_SECONDS = 120.0
DEFAULT_LEAN_MAX_RSS_GIB = 8.0
DEFAULT_LEAN_MIN_MEM_ABORT_GIB = 2.0
DEFAULT_LEAN_MEMORY_MIB = 4096
RSS_POLL_INTERVAL_S = 0.2

POOL_SPECS: dict[str, dict[str, Any]] = {
    "heavy": {
        "max_slots": 1,
        "default_min_mem_gib": DEFAULT_MIN_MEM_GIB,
        "default_skip_proc_scan": False,
        "default_timeout_seconds": 0.0,
        "default_max_rss_gib": 0.0,
        "default_min_mem_abort_gib": 0.0,
    },
    "lean": {
        "max_slots": 1,
        "default_min_mem_gib": 12.0,
        "default_skip_proc_scan": False,
        "default_timeout_seconds": DEFAULT_LEAN_TIMEOUT_SECONDS,
        "default_max_rss_gib": DEFAULT_LEAN_MAX_RSS_GIB,
        "default_min_mem_abort_gib": DEFAULT_LEAN_MIN_MEM_ABORT_GIB,
    },
    "ext-cli": {
        "max_slots": DEFAULT_EXT_CLI_MAX_SLOTS,
        "default_min_mem_gib": 1.0,
        "default_skip_proc_scan": True,
        "default_timeout_seconds": 0.0,
        "default_max_rss_gib": 0.0,
        "default_min_mem_abort_gib": 0.0,
    },
}
_CROSS_POOL = {"heavy": "lean", "lean": "heavy"}
_LEAN_EXECUTABLES = {"lake", "lean", "leanchecker"}
_VM_RSS_RE = re.compile(r"^VmRSS:\s+(\d+)\s*kB\s*$", re.MULTILINE)
# Lean 4.37.1 `leanchecker --help`/`-h` leaks memory runaway (17.7 GiB RSS in 110s, near-OOM): fail-closed ban.
_LEANCHECKER_HELP_RE = re.compile(r"\bleanchecker\b[^\n;&|]*\s(--help|-h)(\s|$)")
_SHELL_WRAPPER_BASENAMES = {"sh", "bash", "dash", "zsh", "ksh"}
_LEANCHECKER_HELP_OOM_MSG = (
    "Lean 4.37.1 `leanchecker --help` / `leanchecker -h` triggers a runaway memory leak "
    "(17.7 GiB RSS in 110s, near-OOM host kill); refusing to launch it. "
    "Call `leanchecker --fresh <Module>` directly instead."
)

_HEAVY_CMD_PATTERNS = (
    "from_pretrained",
    "AutoModel",
    "SentenceTransformer",
    "--run-live-gpu",
    "--measure-cpu",
    "--torch-selftest",
    "s175f_qwen_finale.py",
    "s182b_gemma4_deep_opt.py",
    "s182c_siliqwen_revfunctor.py",
    "s182d_",
    "s183b_inkling2_stream_quant.py",
    "epistemic_rag_graph.py",
)
_LIGHTWEIGHT_EXCLUSIONS = (
    "--cpu-selftest",
    "--self-test",
    "--check",
    "audit-check",
    "kaizen_session_scanner.py",
    "host_resource_guard.py",
)
_MEMINFO_LINE_RE = re.compile(r"^([A-Za-z0-9_()]+):\s+(\d+)\s*(?:kB)?\s*$")
_PSI_AVG10_RE = re.compile(r"^some\s+avg10=([0-9]+(?:\.[0-9]+)?)\b")


class HostResourceGuardError(RuntimeError):
    """Fail-closed domain error with stable machine-readable error code."""

    def __init__(self, code: str, message: str) -> None:
        self.code = code
        self.message = message
        super().__init__(f"{code}: {message}")


def _require(cond: bool, code: str, message: str) -> None:
    if not cond:
        raise HostResourceGuardError(code, message)


def _require_pos_number(val: Any, name: str, *, allow_zero: bool = False) -> float:
    _require(type(val) in (int, float), "INVALID_ARGUMENT", f"{name} must be int or float, got {type(val).__name__}")
    fval = float(val)
    _require(fval == fval and abs(fval) != float("inf"), "INVALID_ARGUMENT", f"{name} must be finite")
    if allow_zero:
        _require(fval >= 0.0, "INVALID_ARGUMENT", f"{name} must be >= 0")
    else:
        _require(fval > 0.0, "INVALID_ARGUMENT", f"{name} must be > 0")
    return fval


def _require_nonneg_int(val: Any, name: str) -> int:
    _require(type(val) is int and val >= 0, "INVALID_ARGUMENT", f"{name} must be non-negative int")
    return val


def _leanchecker_help_oom_message(cmd: list[str]) -> str | None:
    """Return the OOM ban message when `cmd` invokes `leanchecker --help`/`-h` (directly or via a shell wrapper), else None."""
    if not cmd:
        return None
    base = os.path.basename(cmd[0])
    if base == "leanchecker" and any(arg in ("--help", "-h") for arg in cmd[1:]):
        return _LEANCHECKER_HELP_OOM_MSG
    if base in _SHELL_WRAPPER_BASENAMES and any(_LEANCHECKER_HELP_RE.search(arg) for arg in cmd[1:]):
        return _LEANCHECKER_HELP_OOM_MSG
    return None


def default_lock_dir() -> Path:
    """Return canonical lock directory (`$XDG_CACHE_HOME/aletheia-locks` or `~/.cache/aletheia-locks`)."""
    xdg = os.environ.get("XDG_CACHE_HOME", "").strip()
    base = Path(xdg) if xdg else (Path.home() / ".cache")
    return base / "aletheia-locks"


def default_lock_path() -> Path:
    return default_lock_dir() / "heavy_model_loader.lock"


def ext_cli_max_slots() -> int:
    """Resolve the environment ceiling, failing safe on malformed values."""
    try:
        value = int(os.environ.get("ALETHEIA_EXT_CLI_MAX_SLOTS", str(DEFAULT_EXT_CLI_MAX_SLOTS)))
    except ValueError:
        return 1
    return max(1, min(MAX_EXT_CLI_SLOTS, value))


def compute_dynamic_ext_cli_slots(
    mem_avail_gib: float,
    nproc: int,
    load1: float,
    psi_mem_some10: float = 0.0,
    heavy_lock_held: bool = False,
    max_slots: int = DEFAULT_EXT_CLI_MAX_SLOTS,
    heavy_unclaimed_gib: float | None = None,
) -> int:
    """Pure LPI-127 policy. Rational arithmetic preserves decimal thresholds.

    `heavy_unclaimed_gib` is memory the running heavy job was admitted for but has not allocated yet
    (LPI-318). It is set aside, and what is left may admit up to `HEAVY_EXT_CLI_SLOTS` workers. When it
    is None (unmeasurable) a held heavy lock means 2 slots, as before.
    """
    max_slots = max(1, min(MAX_EXT_CLI_SLOTS, max_slots))
    try:
        mem = Fraction(str(mem_avail_gib))
        load = Fraction(str(load1))
        psi = Fraction(str(psi_mem_some10))
        unclaimed = None if heavy_unclaimed_gib is None else Fraction(str(heavy_unclaimed_gib))
    except (ValueError, ZeroDivisionError):
        return 1
    if min(mem, load, psi) < 0 or nproc <= 0:
        return 1
    if mem < 2 or psi >= 40:
        return 1
    if mem < 4 or psi >= 25 or load >= Fraction(5, 4) * nproc:
        return min(2, max_slots)
    cpu_cap = max(2, int((nproc - load) * Fraction(3, 4)))
    if heavy_lock_held:
        if unclaimed is None or unclaimed < 0:
            return min(2, max_slots)
        spare = (mem - 3 - unclaimed) // Fraction(3, 2)
        return min(max_slots, max(2, min(HEAVY_EXT_CLI_SLOTS, spare, cpu_cap)))
    mem_cap = (mem - 3) // Fraction(3, 2)
    return max(1, min(max_slots, mem_cap, cpu_cap))


def pool_slot_paths(
    pool_name: str,
    *,
    max_slots: int | None = None,
    lock_file: Path | None = None,
    lock_dir: Path | None = None,
) -> list[Path]:
    """Resolve slot lockfiles for an Erlang/OTP `poolboy` resource pool."""
    _require(pool_name in POOL_SPECS, "INVALID_ARGUMENT", f"unknown pool {pool_name!r}")
    spec_slots = (get_dynamic_ext_cli_pool()[0] if pool_name == "ext-cli" and max_slots is None
                  else int(POOL_SPECS[pool_name]["max_slots"]))
    slots = spec_slots if max_slots is None else _require_nonneg_int(max_slots, "pool_slots")
    limit = MAX_EXT_CLI_SLOTS if pool_name == "ext-cli" else MAX_POOL_SLOTS_CAP
    _require(1 <= slots <= limit, "INVALID_ARGUMENT", f"pool_slots must be in 1..{limit}")
    if lock_file is not None:
        _require(slots == 1, "INVALID_CLI_ARGS", "--lock-file cannot be combined with multi-slot pool")
        return [lock_file]
    eff_dir = default_lock_dir() if lock_dir is None else lock_dir
    if pool_name == "heavy" and slots == 1:
        return [eff_dir / "heavy_model_loader.lock"]
    if pool_name == "lean" and slots == 1:
        return [eff_dir / "pool_lean_slot_0_of_2.lock"]  # Retain the first pre-upgrade slot.
    if pool_name == "ext-cli":
        # Keep the actual legacy three-slot lock names/inodes. Expanded slots
        # have stable names independent of the current capacity or override.
        return [
            eff_dir / (f"pool_ext_cli_slot_{idx}_of_3.lock" if idx < 3 else f"pool_ext_cli_slot_{idx}.lock")
            for idx in range(slots)
        ]
    safe_pool = pool_name.replace("-", "_")
    return [eff_dir / f"pool_{safe_pool}_slot_{idx}_of_{slots}.lock" for idx in range(slots)]


def _open_parent_dir_nofollow(parent: Path, label: str, *, create_dirs: bool = False) -> int:
    parts = parent.parts
    _require(bool(parts), "INVALID_PATH", f"{label} empty path")
    for comp in parts:
        _require(comp != "..", "PATH_TRAVERSAL_REFUSED", f"{label} '..' traversal refused: {parent}")

    if create_dirs:
        existing_prefix = Path(os.sep) if parent.is_absolute() else Path(".")
        start_idx = 1 if parent.is_absolute() else 0
        for comp in parts[start_idx:]:
            if comp in ("", "."):
                continue
            cand = existing_prefix / comp
            try:
                st = os.lstat(cand)
                if stat.S_ISLNK(st.st_mode):
                    raise HostResourceGuardError("SYMLINK_REFUSED", f"{label} symlink directory refused: {cand}")
                if not stat.S_ISDIR(st.st_mode):
                    raise HostResourceGuardError("NOT_DIRECTORY", f"{label} non-directory parent: {cand}")
            except FileNotFoundError:
                try:
                    os.mkdir(cand, 0o700)
                except FileExistsError:
                    pass  # A concurrent launcher created it; verified by the walk below.
            existing_prefix = cand

    dir_flags = os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW
    anchor = os.sep if parent.is_absolute() else "."
    start_idx = 1 if parent.is_absolute() else 0
    open_fds: list[int] = []
    try:
        cur_fd = os.open(anchor, dir_flags)
        open_fds.append(cur_fd)
        for comp in parts[start_idx:]:
            if comp in ("", "."):
                continue
            next_fd = os.open(comp, dir_flags, dir_fd=cur_fd)
            open_fds.append(next_fd)
            os.close(cur_fd)
            open_fds.pop(0)
            cur_fd = next_fd
        return cur_fd
    except FileNotFoundError:
        for fd in open_fds:
            try:
                os.close(fd)
            except OSError:
                pass
        raise HostResourceGuardError("DIR_NOT_FOUND", f"{label} directory missing: {parent}") from None
    except OSError as exc:
        for fd in open_fds:
            try:
                os.close(fd)
            except OSError:
                pass
        if exc.errno == _errno.ELOOP:
            raise HostResourceGuardError("SYMLINK_REFUSED", f"{label} symlink directory refused: {parent}") from None
        raise HostResourceGuardError("IO_ERROR", f"{label} directory open failed: {parent}") from None


def _open_regular_nofollow_text(path: Path, *, max_bytes: int = 1048576, label: str) -> str:
    parts = path.parts
    _require(bool(parts), "INVALID_PATH", f"{label} path is empty")
    leaf = parts[-1]
    _require(leaf not in ("", ".", ".."), "INVALID_PATH", f"{label} invalid leaf: {path}")

    parent_fd = _open_parent_dir_nofollow(path.parent, label, create_dirs=False)
    leaf_fd = -1
    try:
        try:
            leaf_fd = os.open(leaf, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK, dir_fd=parent_fd)
        except FileNotFoundError:
            raise HostResourceGuardError("FILE_NOT_FOUND", f"{label} missing: {path}") from None
        except OSError as exc:
            if exc.errno == _errno.ELOOP:
                raise HostResourceGuardError("SYMLINK_REFUSED", f"{label} symlink refused: {path}") from None
            raise HostResourceGuardError("IO_ERROR", f"{label} open failed: {path}") from None
        st = os.fstat(leaf_fd)
        _require(stat.S_ISREG(st.st_mode), "NOT_REGULAR_FILE", f"{label} must be regular file: {path}")
        chunks: list[bytes] = []
        total = 0
        while True:
            chunk = os.read(leaf_fd, 65536)
            if not chunk:
                break
            total += len(chunk)
            _require(total <= max_bytes, "BYTE_CAP_EXCEEDED", f"{label} exceeds {max_bytes} B: {path}")
            chunks.append(chunk)
        return b"".join(chunks).decode("utf-8", errors="strict")
    finally:
        if leaf_fd >= 0:
            try:
                os.close(leaf_fd)
            except OSError:
                pass
        try:
            os.close(parent_fd)
        except OSError:
            pass


def read_meminfo(meminfo_path: Path | None = None) -> dict[str, int]:
    """Read Linux `/proc/meminfo` fields in KiB fail-closed."""
    target = Path("/proc/meminfo") if meminfo_path is None else meminfo_path
    text = _open_regular_nofollow_text(target, label="meminfo")
    fields: dict[str, int] = {}
    for raw_line in text.splitlines():
        m = _MEMINFO_LINE_RE.match(raw_line.strip())
        if m is not None:
            fields[m.group(1)] = int(m.group(2))
    mem_total = fields.get("MemTotal")
    mem_avail = fields.get("MemAvailable")
    _require(type(mem_total) is int and mem_total > 0, "MEMINFO_INVALID", f"{target} missing positive MemTotal")
    _require(type(mem_avail) is int and mem_avail >= 0, "MEMINFO_INVALID", f"{target} missing non-negative MemAvailable")
    return {
        "mem_total_kib": mem_total,
        "mem_available_kib": mem_avail,
        "swap_total_kib": fields.get("SwapTotal", 0),
        "swap_free_kib": fields.get("SwapFree", 0),
    }


def read_memory_psi_avg10(psi_path: Path | None = None) -> float | None:
    """Return `/proc/pressure/memory` `some avg10` percentage if available."""
    target = Path("/proc/pressure/memory") if psi_path is None else psi_path
    try:
        text = _open_regular_nofollow_text(target, label="psi_memory")
    except HostResourceGuardError as exc:
        if exc.code in ("FILE_NOT_FOUND", "DIR_NOT_FOUND"):
            return None
        raise
    for line in text.splitlines():
        m = _PSI_AVG10_RE.match(line.strip())
        if m is not None:
            return float(m.group(1))
    return None


def _read_ancestor_pids() -> set[int]:
    ancestors: set[int] = set()
    cur = os.getpid()
    for _ in range(32):
        if cur <= 1 or cur in ancestors:
            break
        ancestors.add(cur)
        stat_path = Path(f"/proc/{cur}/stat")
        try:
            raw = stat_path.read_text(encoding="utf-8", errors="replace")
        except OSError:
            break
        rparen = raw.rfind(")")
        if rparen < 0:
            break
        rest = raw[rparen + 2 :].split()
        if len(rest) < 2:
            break
        try:
            cur = int(rest[1])
        except ValueError:
            break
    return ancestors


def _default_proc_reader() -> list[tuple[int, str]]:
    out: list[tuple[int, str]] = []
    proc_root = Path("/proc")
    if not proc_root.is_dir():
        return out
    try:
        with os.scandir(proc_root) as it:
            for entry in it:
                if not entry.name.isdigit():
                    continue
                pid = int(entry.name)
                try:
                    raw = (Path(entry.path) / "cmdline").read_bytes()
                except OSError:
                    continue
                if not raw:
                    continue
                out.append((pid, raw.decode("utf-8", errors="replace")))
    except OSError:
        return out
    return out


def _is_cpu_only_rag_command(tokens: list[str]) -> bool:
    """Return True when `epistemic_rag_graph.py` runs in pure-stdlib `dense=none` mode."""
    dense_backend = "none"
    idx = 0
    while idx < len(tokens):
        tok = tokens[idx]
        if tok == "--dense-backend" and idx + 1 < len(tokens):
            dense_backend = tokens[idx + 1]
            idx += 2
            continue
        if tok.startswith("--dense-backend="):
            dense_backend = tok.split("=", 1)[1]
        idx += 1
    return dense_backend == "none"


def find_competing_heavy_loaders(
    *,
    proc_reader: Any = None,
    ignore_pids: set[int] | None = None,
) -> list[dict[str, Any]]:
    """Detect concurrent Python processes loading multi-GB checkpoints or embeddings."""
    return _find_competing_processes("heavy", proc_reader=proc_reader, ignore_pids=ignore_pids)


def _find_competing_processes(
    pool_name: str,
    *,
    proc_reader: Any = None,
    ignore_pids: set[int] | None = None,
) -> list[dict[str, Any]]:
    reader = _default_proc_reader if proc_reader is None else proc_reader
    skip_pids = _read_ancestor_pids() if ignore_pids is None else set(ignore_pids)
    competing: list[dict[str, Any]] = []
    for pid, cmd in reader():
        if pid in skip_pids:
            continue
        # Real procfs rows preserve argv boundaries, including spaces in executable paths.
        # Accept space-delimited rows from existing injected readers as well.
        tokens = cmd.removesuffix("\x00").split("\x00") if "\x00" in cmd else cmd.split()
        if not tokens or not tokens[0]:
            continue
        exe_base = os.path.basename(tokens[0])
        cmd = cmd.replace("\x00", " ").rstrip()
        if pool_name == "lean":
            matched = [exe_base] if exe_base in _LEAN_EXECUTABLES else []
        else:
            if not exe_base.lower().startswith("python") or any(ex in cmd for ex in _LIGHTWEIGHT_EXCLUSIONS):
                continue
            matched = [pat for pat in _HEAVY_CMD_PATTERNS if pat in cmd]
            if matched == ["epistemic_rag_graph.py"] and _is_cpu_only_rag_command(tokens):
                continue
        if matched:
            competing.append({"pid": pid, "patterns": matched, "cmd_head": cmd[:180]})
    return competing


_GPU_RESET_SIGNAL_RE = re.compile(
    r"(?:\[\s*GPU\s+requires\s+reset\s*\]|\bERR!(?!\w)|\bNV_ERR_(?:RESET_REQUIRED|TIMEOUT)\b|"
    r"\bXid(?:[ \t]+\([^\n)]+\):)?[ \t]+(?:119|154)\b|\bNVRM\b[^\n]*\b0x62\b|"
    r"\bGCx[ \t]+pre-requisite\b|"
    r"\A\s*\[\s*N/A\s*\](?:\s*,\s*\[\s*N/A\s*\])*\s*\Z)",
    re.IGNORECASE,
)


def _has_gpu_reset_signal(text: str) -> bool:
    """Match reset signals in nvidia-smi output or NVIDIA kernel messages."""
    return _GPU_RESET_SIGNAL_RE.search(text.strip()) is not None


def _kernel_gpu_reset_signal() -> bool:
    """Read current-boot kernel diagnostics with a deadline and no GPU or privilege requests."""
    try:
        journal = Popen(
            ["journalctl", "--dmesg", "--boot", "--no-pager", "--output=cat", "--lines=1",
             "--grep", "(?i)" + _GPU_RESET_SIGNAL_RE.pattern],
            stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
            encoding="utf-8", errors="replace",
        )
        try:
            stdout, _ = journal.communicate(timeout=KERNEL_JOURNAL_TIMEOUT_S)
            if journal.returncode == 0 and _has_gpu_reset_signal(stdout):
                return True
        finally:
            try:
                if journal.poll() is None:
                    journal.kill()
                    journal.wait(timeout=KERNEL_JOURNAL_TIMEOUT_S)
            finally:
                if journal.stdout is not None:
                    journal.stdout.close()
    except (OSError, subprocess.TimeoutExpired):
        pass

    try:
        fd = os.open("/dev/kmsg", os.O_RDONLY | os.O_NONBLOCK)
        try:
            for _ in range(2048):
                record = os.read(fd, 8192)
                if not record:
                    break
                if _has_gpu_reset_signal(record.partition(b";")[2].decode("utf-8", errors="replace")):
                    return True
        finally:
            os.close(fd)
    except OSError:
        pass  # Includes EAGAIN when all available kmsg records have been read.
    return False


def _parse_gpu_memory_rows(stdout: str) -> float:
    """Parse `nvidia-smi --query-gpu=memory.used` rows fail-closed, surfacing GPU_NEEDS_RESET on faults."""
    rows = [ln.strip() for ln in stdout.splitlines() if ln.strip()]
    _require(bool(rows), "NVIDIA_SMI_FAILED", "nvidia-smi returned no GPU memory rows")
    for row in rows:
        if _has_gpu_reset_signal(row) or "[N/A]" in row:
            raise HostResourceGuardError(
                "GPU_NEEDS_RESET",
                f"GPU requires reset / driver fault ({row!r}); pause GPU jobs and run CPU-only until GPU0 reset/reboot",
            )
    vals: list[float] = []
    for row in rows:
        try:
            val = float(row)
        except ValueError:
            raise HostResourceGuardError("NVIDIA_SMI_FAILED", f"unexpected nvidia-smi memory row: {row!r}") from None
        _require(val >= 0.0 and val == val and val != float("inf"), "NVIDIA_SMI_FAILED", f"non-finite GPU memory row: {row!r}")
        vals.append(val)
    return max(vals)


def _run_nvidia_smi(*query: str) -> subprocess.CompletedProcess[str]:
    """Run nvidia-smi with every wait bounded, even if it is stuck in D state and ignores SIGKILL.

    `subprocess.run(timeout=...)` is unsuitable: after kill() it waits without a limit.
    """
    cmd = ["nvidia-smi", *query]
    try:
        proc = subprocess.Popen(
            cmd, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
        )
    except OSError as exc:
        raise HostResourceGuardError("NVIDIA_SMI_FAILED", f"nvidia-smi could not start: {exc.strerror or exc}") from None
    try:
        stdout, stderr = proc.communicate(timeout=NVIDIA_SMI_TIMEOUT_S)
        return subprocess.CompletedProcess(cmd, proc.returncode, stdout, stderr)
    except subprocess.TimeoutExpired:
        raise HostResourceGuardError("NVIDIA_SMI_FAILED", f"nvidia-smi timed out after {NVIDIA_SMI_TIMEOUT_S}s") from None
    except OSError as exc:
        raise HostResourceGuardError("NVIDIA_SMI_FAILED", f"nvidia-smi I/O failed: {exc.strerror or exc}") from None
    finally:
        if proc.poll() is None:
            proc.kill()
            try:
                proc.wait(timeout=NVIDIA_SMI_KILL_WAIT_S)
            except subprocess.TimeoutExpired:
                pass
        for pipe in (proc.stdout, proc.stderr):
            if pipe is not None:
                pipe.close()


def _default_gpu_probe() -> tuple[float, list[str]]:
    if _kernel_gpu_reset_signal():
        raise HostResourceGuardError(
            "GPU_NEEDS_RESET",
            "current-boot kernel log reports a GPU fault; pause GPU jobs until reset/reboot",
        )
    mem_proc = _run_nvidia_smi("--query-gpu=memory.used", "--format=csv,noheader,nounits")
    if _has_gpu_reset_signal(mem_proc.stdout) or _has_gpu_reset_signal(mem_proc.stderr):
        raise HostResourceGuardError(
            "GPU_NEEDS_RESET",
            f"GPU requires reset / driver fault: {(mem_proc.stdout or mem_proc.stderr).strip()}",
        )
    _require(mem_proc.returncode == 0, "NVIDIA_SMI_FAILED", f"nvidia-smi memory query failed: {mem_proc.stderr.strip()}")
    used_mib = _parse_gpu_memory_rows(mem_proc.stdout)

    app_proc = _run_nvidia_smi("--query-compute-apps=pid,process_name,used_memory", "--format=csv,noheader")
    if _has_gpu_reset_signal(app_proc.stdout) or _has_gpu_reset_signal(app_proc.stderr):
        raise HostResourceGuardError(
            "GPU_NEEDS_RESET",
            f"GPU requires reset / driver fault: {(app_proc.stdout or app_proc.stderr).strip()}",
        )
    _require(app_proc.returncode == 0, "NVIDIA_SMI_FAILED", f"nvidia-smi apps query failed: {app_proc.stderr.strip()}")
    apps = [ln.strip() for ln in app_proc.stdout.splitlines() if ln.strip()]
    return used_mib, apps


def _lockfile_replaced(lock_fd: int, lock_path: Path) -> bool:
    """True when `lock_path` no longer names the open inode (unlinked or recreated since open)."""
    held = os.fstat(lock_fd)
    try:
        named = os.stat(lock_path, follow_symlinks=False)
    except OSError:
        return True
    return (held.st_dev, held.st_ino) != (named.st_dev, named.st_ino)


def _try_open_and_lock(
    lock_path: Path,
    *,
    meta_extra: dict[str, Any] | None = None,
) -> tuple[int | None, str]:
    """Attempt non-blocking exclusive flock on a verified regular non-symlink lockfile."""
    parts = lock_path.parts
    _require(bool(parts), "INVALID_PATH", "lock_path is empty")
    leaf = parts[-1]
    _require(leaf not in ("", ".", ".."), "INVALID_PATH", f"invalid lock_path leaf: {lock_path}")

    parent_fd = _open_parent_dir_nofollow(lock_path.parent, "lock_dir", create_dirs=True)
    lock_fd = -1
    try:
        try:
            lock_fd = os.open(leaf, os.O_CREAT | os.O_RDWR | os.O_NOFOLLOW, 0o600, dir_fd=parent_fd)
        except OSError as exc:
            if exc.errno == _errno.ELOOP:
                raise HostResourceGuardError("SYMLINK_REFUSED", f"lockfile symlink refused: {lock_path}") from None
            raise HostResourceGuardError("IO_ERROR", f"lockfile open failed ({exc.strerror or exc}): {lock_path}") from None

        st = os.fstat(lock_fd)
        _require(stat.S_ISREG(st.st_mode), "NOT_REGULAR_FILE", f"lockfile must be regular file: {lock_path}")
        if st.st_nlink == 0:
            return None, "lockfile replaced during acquisition"
        _require(st.st_nlink == 1, "HARDLINK_REFUSED", f"hardlink lockfile refused (st_nlink={st.st_nlink}): {lock_path}")
        os.fchmod(lock_fd, 0o600)

        try:
            fcntl.flock(lock_fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            holder = ""
            try:
                os.lseek(lock_fd, 0, os.SEEK_SET)
                holder = os.read(lock_fd, 512).decode("utf-8", errors="replace").strip()
            except OSError:
                holder = ""
            return None, holder

        # A lock on an unlinked inode excludes nobody: report contention so the caller retries.
        if _lockfile_replaced(lock_fd, lock_path):
            return None, "lockfile replaced during acquisition"

        payload: dict[str, Any] = {"pid": os.getpid(), "lock_path": str(lock_path)}
        if meta_extra:
            payload.update(meta_extra)
        meta = json.dumps(payload, sort_keys=True) + "\n"
        try:
            os.lseek(lock_fd, 0, os.SEEK_SET)
            os.ftruncate(lock_fd, 0)
            os.write(lock_fd, meta.encode("utf-8"))
            os.fsync(lock_fd)
        except OSError as exc:
            raise HostResourceGuardError("IO_ERROR", f"lockfile write failed ({exc.strerror or exc}): {lock_path}") from None
        ret_fd = lock_fd
        lock_fd = -1
        return ret_fd, meta.strip()
    finally:
        if lock_fd >= 0:
            try:
                os.close(lock_fd)
            except OSError:
                pass
        try:
            os.close(parent_fd)
        except OSError:
            pass


def _acquire_exclusive_lock(lock_path: Path, *, wait_seconds: int = 0) -> tuple[int, str]:
    """Open lock_path fail-closed (`O_NOFOLLOW`, `0o600`, `st_nlink==1`) and acquire `LOCK_EX`."""
    fd, meta, _slot_idx, _chosen = _acquire_pool_slot([lock_path], pool_name="heavy", wait_seconds=wait_seconds)
    return fd, meta


def _cross_pool_lock_conflict(
    pool_name: str, admission_dir: Path, slot_paths: list[Path],
) -> tuple[str, str] | None:
    other_pool = _CROSS_POOL[pool_name]
    other_slot_re = re.compile(rf"pool_{other_pool}_slot_\d+_of_\d+\.lock")
    marker_re = re.compile(r"\.host_guard_(heavy|lean)_[0-9a-f]{64}\.slot")
    single_lean_slot = pool_name == "lean" and len(slot_paths) == 1
    lean_conflict = None
    try:
        for name in sorted(os.listdir(admission_dir)):
            path = admission_dir / name
            marker = marker_re.fullmatch(name)
            if marker and (marker[1] == other_pool or single_lean_slot):
                target = Path(os.readlink(path))
                _require(target.is_absolute(), "INVALID_PATH", f"invalid custom slot marker: {path}")
                if _probe_slot_occupancy(target)["occupied"]:
                    if marker[1] == other_pool:
                        return "HEAVY_LEAN_CONFLICT", f"pool {other_pool!r} has an active lock: {target}"
                    lean_conflict = ("POOL_FULL", f"pool 'lean' has an active custom lock: {target}")
                else:
                    path.unlink()
            elif (other_slot_re.fullmatch(name) or (other_pool == "heavy" and name == "heavy_model_loader.lock")):
                if _probe_slot_occupancy(path)["occupied"]:
                    return "HEAVY_LEAN_CONFLICT", f"pool {other_pool!r} has an active lock: {path}"
            elif single_lean_slot and re.fullmatch(r"pool_lean_slot_\d+_of_\d+\.lock", name):
                if path != slot_paths[0] and _probe_slot_occupancy(path)["occupied"]:
                    lean_conflict = ("POOL_FULL", f"pool 'lean' is draining legacy or overridden slots: {path}")
    except OSError as exc:
        raise HostResourceGuardError("IO_ERROR", f"pool lock scan failed: {exc}") from None
    return lean_conflict


def _register_custom_slot(admission_dir: Path, pool_name: str, lock_path: Path) -> None:
    """Publish a path for peer probes while leaving the real slot flock on its original inode."""
    target = str(lock_path.absolute())
    digest = hashlib.sha256(os.fsencode(target)).hexdigest()
    marker = admission_dir / f".host_guard_{pool_name}_{digest}.slot"
    try:
        marker.symlink_to(target)
    except FileExistsError:
        if marker.is_symlink() and os.readlink(marker) == target:
            return
        raise HostResourceGuardError("INVALID_PATH", f"invalid custom slot marker: {marker}") from None
    except OSError as exc:
        raise HostResourceGuardError("IO_ERROR", f"custom slot registration failed: {exc}") from None


def _acquire_pool_slot(
    slot_paths: list[Path],
    *,
    pool_name: str,
    wait_seconds: int = 0,
    meta_extra: dict[str, Any] | None = None,
    admission_dir: Path | None = None,
    custom_slot: bool = False,
    process_conflict: Callable[[], str] | None = None,
) -> tuple[int, str, int, Path]:
    """Acquire one free slot from `slot_paths` under bounded wait; fail closed on contention."""
    _require(bool(slot_paths), "INVALID_ARGUMENT", "slot_paths must be non-empty")
    wait_s = _require_nonneg_int(wait_seconds, "wait_seconds")
    deadline = time.monotonic() + max(float(wait_s), ZERO_WAIT_FLOOR_S)
    total_slots = len(slot_paths)
    while True:
        holders: list[str] = []
        conflict = None
        admission_fd = None
        try:
            if admission_dir is not None:
                # Serialize peer checks and slot acquisition. The slot itself stays held for the job.
                admission_fd, _ = _try_open_and_lock(admission_dir / "host_guard_heavy_lean_admission.lock")
                if admission_fd is None:
                    conflict = ("HEAVY_LEAN_CONFLICT", "heavy/lean admission is busy")
                else:
                    conflict = _cross_pool_lock_conflict(pool_name, admission_dir, slot_paths)
                    if not conflict and process_conflict is not None:
                        process = process_conflict()
                        if process:
                            conflict = ("HEAVY_LEAN_CONFLICT", process)

            if not conflict:
                for idx, slot_path in enumerate(slot_paths):
                    extra = {"pool": pool_name, "slot": idx, "max_slots": total_slots, **(meta_extra or {})}
                    lock_fd, info = _try_open_and_lock(slot_path, meta_extra=extra)
                    if lock_fd is not None:
                        if custom_slot and admission_dir is not None:
                            try:
                                _register_custom_slot(admission_dir, pool_name, slot_path)
                            except BaseException:
                                _release_lock(lock_fd)
                                raise
                        return lock_fd, info, idx, slot_path
                    holders.append(f"slot{idx}={info or 'busy'}")
        finally:
            if admission_fd is not None:
                _release_lock(admission_fd)
        if time.monotonic() >= deadline:
            if conflict:
                code, detail = conflict
                raise HostResourceGuardError(code, f"pool {pool_name!r} unavailable: {detail}")
            if total_slots == 1 and pool_name == "heavy":
                detail = f" ({holders[0]})" if holders else ""
                raise HostResourceGuardError("LOADER_LOCK_HELD", f"heavy_model_loader lock held: {slot_paths[0]}{detail}")
            raise HostResourceGuardError(
                "POOL_FULL",
                f"pool {pool_name!r} exhausted ({total_slots}/{total_slots} slots held): {', '.join(holders)}",
            )
        time.sleep(min(0.25 if wait_s else ZERO_WAIT_POLL_S, max(0.0, deadline - time.monotonic())))


def _probe_slot_occupancy(lock_path: Path) -> dict[str, Any]:
    """Probe whether an existing slot lockfile is currently flock-held without modifying it."""
    parts = lock_path.parts
    _require(bool(parts), "INVALID_PATH", "lock_path is empty")
    leaf = parts[-1]
    _require(leaf not in ("", ".", ".."), "INVALID_PATH", f"invalid lock_path leaf: {lock_path}")
    try:
        parent_fd = _open_parent_dir_nofollow(lock_path.parent, "lock_dir", create_dirs=False)
    except HostResourceGuardError as exc:
        if exc.code == "DIR_NOT_FOUND":
            return {"lock_path": str(lock_path), "occupied": False, "holder": ""}
        raise
    lock_fd = -1
    try:
        try:
            lock_fd = os.open(leaf, os.O_RDWR | os.O_NOFOLLOW | os.O_NONBLOCK, dir_fd=parent_fd)
        except FileNotFoundError:
            return {"lock_path": str(lock_path), "occupied": False, "holder": ""}
        except OSError as exc:
            if exc.errno == _errno.ELOOP:
                raise HostResourceGuardError("SYMLINK_REFUSED", f"lockfile symlink refused: {lock_path}") from None
            raise HostResourceGuardError("IO_ERROR", f"lockfile probe failed ({exc.strerror or exc}): {lock_path}") from None
        st = os.fstat(lock_fd)
        _require(stat.S_ISREG(st.st_mode), "NOT_REGULAR_FILE", f"lockfile must be regular file: {lock_path}")
        _require(st.st_nlink == 1, "HARDLINK_REFUSED", f"hardlink lockfile refused (st_nlink={st.st_nlink}): {lock_path}")
        try:
            # Shared, so concurrent probes never mistake each other for a holder.
            fcntl.flock(lock_fd, fcntl.LOCK_SH | fcntl.LOCK_NB)
        except BlockingIOError:
            holder = ""
            try:
                os.lseek(lock_fd, 0, os.SEEK_SET)
                holder = os.read(lock_fd, 512).decode("utf-8", errors="replace").strip()
            except OSError:
                holder = ""
            return {"lock_path": str(lock_path), "occupied": True, "holder": holder}
        try:
            fcntl.flock(lock_fd, fcntl.LOCK_UN)
        except OSError:
            pass
        return {"lock_path": str(lock_path), "occupied": False, "holder": ""}
    finally:
        if lock_fd >= 0:
            try:
                os.close(lock_fd)
            except OSError:
                pass
        try:
            os.close(parent_fd)
        except OSError:
            pass


def _descendant_anon_gib(pid: int, proc_root: Path = Path("/proc")) -> float | None:
    """Private resident memory of `pid` and its descendants; None when `pid` is gone or has no child."""
    page_gib = os.sysconf("SC_PAGE_SIZE") / float(1024**3)
    total, seen, todo = 0, set(), [pid]
    while todo:
        cur = todo.pop()
        if cur in seen:
            continue
        seen.add(cur)
        base = proc_root / str(cur)
        try:
            fields = (base / "statm").read_text(encoding="ascii").split()
            total += max(0, int(fields[1]) - int(fields[2]))
            for task in os.listdir(base / "task"):
                todo.extend(int(c) for c in (base / "task" / task / "children").read_text(encoding="ascii").split())
        except (OSError, ValueError, IndexError):
            if cur == pid:
                return None
    return total * page_gib if len(seen) > 1 else None


def _heavy_unclaimed_gib(holder: str) -> float | None:
    """Memory the heavy lock's holder reserved but has not allocated; None when that cannot be measured.

    Holders without `min_mem_gib` (locks taken by older or in-process callers) and holders whose guard
    died are unmeasurable, which keeps the two-slot cap.
    """
    try:
        meta = json.loads(holder)
        pid, reserved = meta["pid"], meta["min_mem_gib"]
    except (ValueError, TypeError, KeyError):
        return None
    if type(pid) is not int or pid <= 1 or type(reserved) not in (int, float) or not 0 < reserved < 1e6:
        return None
    claimed = _descendant_anon_gib(pid)
    return None if claimed is None else max(0.0, max(float(reserved), DEFAULT_MIN_MEM_GIB) - claimed)


def read_ext_cli_snapshot(
    *,
    meminfo_path: Path | None = None,
    psi_path: Path | None = None,
    loadavg_path: Path = Path("/proc/loadavg"),
    heavy_lock_path: Path | None = None,
) -> dict[str, Any]:
    """Sample procfs and the canonical heavy flock without GPU subprocesses."""
    try:
        mem_avail_gib = read_meminfo(meminfo_path)["mem_available_kib"] / _KIB_PER_GIB
    except (HostResourceGuardError, OSError, ValueError):
        mem_avail_gib = 0.0
    try:
        load1 = float(_open_regular_nofollow_text(loadavg_path, label="loadavg").split()[0])
    except (HostResourceGuardError, OSError, ValueError, IndexError):
        load1 = float("inf")
    try:
        psi = read_memory_psi_avg10(psi_path) or 0.0
    except (HostResourceGuardError, OSError, ValueError):
        psi = 0.0
    unclaimed: float | None = None
    try:
        probe = _probe_slot_occupancy(default_lock_path() if heavy_lock_path is None else heavy_lock_path)
        heavy = probe["occupied"]
        if heavy:
            unclaimed = _heavy_unclaimed_gib(probe["holder"])
    except (HostResourceGuardError, OSError):
        heavy = True
    snapshot: dict[str, Any] = {
        "mem_avail_gib": mem_avail_gib,
        "nproc": os.cpu_count() or 4,
        "load1": load1,
        "psi_mem_some10": psi,
        "heavy_lock_held": heavy,
    }
    if unclaimed is not None:
        snapshot["heavy_unclaimed_gib"] = round(unclaimed, 3)
    return snapshot


def get_dynamic_ext_cli_pool(
    max_slots: int | None = None,
    *,
    meminfo_path: Path | None = None,
    psi_path: Path | None = None,
) -> tuple[int, dict[str, Any]]:
    """Return the computed cap and the very snapshot used to compute it."""
    snapshot = read_ext_cli_snapshot(meminfo_path=meminfo_path, psi_path=psi_path)
    ceiling = ext_cli_max_slots() if max_slots is None else max_slots
    return compute_dynamic_ext_cli_slots(**snapshot, max_slots=ceiling), snapshot


def acquire_dynamic_ext_cli_slot(
    *,
    lock_dir: Path | None = None,
    max_slots: int | None = None,
    wait_seconds: int = 0,
    meminfo_path: Path | None = None,
    psi_path: Path | None = None,
) -> tuple[int, str, int, Path, int, dict[str, Any]]:
    """Recompute admission each poll; let workers above a reduced cap drain."""
    wait_s = _require_nonneg_int(wait_seconds, "wait_seconds")
    if max_slots is not None:
        _require(1 <= max_slots <= MAX_EXT_CLI_SLOTS, "INVALID_ARGUMENT", "ext-cli max_slots must be in 1..16")
    deadline = time.monotonic() + max(wait_s, ZERO_WAIT_FLOOR_S)
    paths = pool_slot_paths("ext-cli", max_slots=MAX_EXT_CLI_SLOTS, lock_dir=lock_dir)
    admission_path = paths[0].parent / "pool_ext_cli_admission.lock"
    while True:
        cap, snapshot = get_dynamic_ext_cli_pool(max_slots, meminfo_path=meminfo_path, psi_path=psi_path)
        # Serialize the occupancy check and slot acquisition among new launchers.
        # Legacy workers still participate via their original three slot locks.
        admission_fd, _ = _try_open_and_lock(admission_path)
        if admission_fd is not None:
            try:
                occupied = sum(_probe_slot_occupancy(path)["occupied"] for path in paths)
                if occupied < cap:
                    for idx, path in enumerate(paths[:cap]):
                        fd, meta = _try_open_and_lock(path, meta_extra={"pool": "ext-cli", "slot": idx, "max_slots": cap})
                        if fd is not None:
                            return fd, meta, idx, path, cap, snapshot
            finally:
                _release_lock(admission_fd)
        if time.monotonic() >= deadline:
            raise HostResourceGuardError("POOL_FULL", f"pool 'ext-cli' unavailable (pool_cap={cap})")
        time.sleep(min(0.25 if wait_s else ZERO_WAIT_POLL_S, max(0.0, deadline - time.monotonic())))


def read_tmpfs_pressure(
    tmp_path: Path = Path("/tmp"),
    *,
    mounts_path: Path | None = None,
    statvfs_fn: Any = None,
) -> dict[str, Any]:
    """Read-only /tmp tmpfs utilization probe (`>= 70%` triggers RAM-backed tmpfs backpressure)."""
    mpath = Path("/proc/mounts") if mounts_path is None else mounts_path
    is_tmpfs = False
    try:
        target_s = str(tmp_path)
        for line in mpath.read_text(encoding="utf-8", errors="ignore").splitlines():
            parts = line.split()
            if len(parts) >= 3 and parts[1] == target_s and parts[2] == "tmpfs":
                is_tmpfs = True
                break
    except OSError:
        is_tmpfs = False
    try:
        st = os.statvfs(tmp_path) if statvfs_fn is None else statvfs_fn(tmp_path)
        frsize = int(getattr(st, "f_frsize", 0) or getattr(st, "f_bsize", 0))
        blocks = int(getattr(st, "f_blocks", 0))
        bavail = int(getattr(st, "f_bavail", 0))
        bfree = int(getattr(st, "f_bfree", bavail))
        total_b = max(0, blocks * frsize)
        avail_b = max(0, bavail * frsize)
        used_b = max(0, (blocks - bfree) * frsize)
        used_pct = round((100.0 * used_b / total_b), 2) if total_b > 0 else 0.0
    except OSError:
        total_b = 0
        avail_b = 0
        used_b = 0
        used_pct = 0.0
    return {
        "tmp_path": str(tmp_path),
        "tmp_is_tmpfs": is_tmpfs,
        "tmp_tmpfs_used_pct": used_pct,
        "tmp_tmpfs_avail_gib": round(avail_b / float(1024**3), 3),
        "tmpfs_pressure": bool(is_tmpfs and used_pct >= BACKPRESSURE_TMPFS_PCT),
    }


def get_host_pool_status(
    *,
    lock_dir: Path | None = None,
    meminfo_path: Path | None = None,
    psi_path: Path | None = None,
    tmp_path: Path = Path("/tmp"),
    mounts_path: Path | None = None,
    statvfs_fn: Any = None,
) -> dict[str, Any]:
    """Read-only host RAM/PSI/loadavg, /tmp tmpfs pressure, and Erlang/OTP pool slot occupancy status."""
    mem = read_meminfo(meminfo_path)
    psi_avg10 = read_memory_psi_avg10(psi_path)
    tmpfs = read_tmpfs_pressure(tmp_path, mounts_path=mounts_path, statvfs_fn=statvfs_fn)
    try:
        load_1m = round(float(os.getloadavg()[0]), 2)
    except OSError:
        load_1m = 0.0
    mem_avail_gib = round(mem["mem_available_kib"] / float(_KIB_PER_GIB), 3)
    mem_total_gib = round(mem["mem_total_kib"] / float(_KIB_PER_GIB), 3)
    pools: dict[str, Any] = {}
    for pname, spec in POOL_SPECS.items():
        if pname == "ext-cli":
            cap, _ = get_dynamic_ext_cli_pool(meminfo_path=meminfo_path, psi_path=psi_path)
            paths = pool_slot_paths(pname, max_slots=MAX_EXT_CLI_SLOTS, lock_dir=lock_dir)
        else:
            cap = int(spec["max_slots"])
            paths = pool_slot_paths(pname, max_slots=cap, lock_dir=lock_dir)
            if pname == "lean" and cap == 1:
                paths += pool_slot_paths("lean", max_slots=2, lock_dir=lock_dir)[1:]
        slots = [_probe_slot_occupancy(p) for p in paths]
        occupied = sum(1 for row in slots if row["occupied"])
        pools[pname] = {
            "max_slots": cap,
            "occupied_slots": occupied,
            "free_slots": max(0, cap - occupied),
            "slots": slots[:cap] + [row for row in slots[cap:] if row["occupied"]],
        }
    return {
        "schema": SCHEMA_STATUS,
        "passed": True,
        "mem_available_kib": mem["mem_available_kib"],
        "mem_available_gib": mem_avail_gib,
        "mem_total_gib": mem_total_gib,
        "swap_free_kib": mem["swap_free_kib"],
        "psi_memory_some_avg10": psi_avg10,
        "loadavg_1m": load_1m,
        "tmp_is_tmpfs": tmpfs["tmp_is_tmpfs"],
        "tmp_tmpfs_used_pct": tmpfs["tmp_tmpfs_used_pct"],
        "tmp_tmpfs_avail_gib": tmpfs["tmp_tmpfs_avail_gib"],
        "tmpfs_pressure": tmpfs["tmpfs_pressure"],
        "backpressure": bool(
            mem_avail_gib < BACKPRESSURE_MEM_GIB
            or load_1m > BACKPRESSURE_LOAD_1M
            or tmpfs["tmpfs_pressure"]
        ),
        "pools": pools,
    }


def _release_lock(lock_fd: int) -> None:
    try:
        try:
            os.lseek(lock_fd, 0, os.SEEK_SET)
            os.ftruncate(lock_fd, 0)
        except OSError:
            pass
        try:
            fcntl.flock(lock_fd, fcntl.LOCK_UN)
        except OSError:
            pass
    finally:
        try:
            os.close(lock_fd)
        except OSError:
            pass


def evaluate_host_resources(
    *,
    min_mem_gib: float = DEFAULT_MIN_MEM_GIB,
    require_gpu_idle: bool = False,
    max_gpu_mib: float = DEFAULT_MAX_GPU_MIB,
    max_psi_avg10: float = DEFAULT_MAX_PSI_AVG10,
    lock_path: Path | None = None,
    lock_dir: Path | None = None,
    pool_name: str = "heavy",
    pool_slots: int | None = None,
    wait_seconds: int = DEFAULT_WAIT_SECONDS,
    meminfo_path: Path | None = None,
    psi_path: Path | None = None,
    skip_proc_scan: bool = False,
    proc_reader: Any = None,
    ignore_pids: set[int] | None = None,
    gpu_probe: Any = None,
    hold_lock: bool = False,
) -> tuple[dict[str, Any], int | None]:
    """Validate pool slot lock, host CPU RAM, memory PSI, competing processes, and optional GPU idle."""
    min_mem = _require_pos_number(min_mem_gib, "min_mem_gib")
    max_gpu = _require_pos_number(max_gpu_mib, "max_gpu_mib")
    max_psi = _require_pos_number(max_psi_avg10, "max_psi_avg10")
    wait_s = _require_nonneg_int(wait_seconds, "wait_seconds")

    def process_conflict() -> str:
        other_pool = _CROSS_POOL[pool_name]
        other = _find_competing_processes(other_pool, proc_reader=proc_reader, ignore_pids=ignore_pids)
        return f"pool {other_pool!r} has an active process: {other[0]}" if other else ""

    if pool_name == "ext-cli" and lock_path is None:
        lock_fd, holder_meta, slot_idx, chosen_lock, pool_cap, _ = acquire_dynamic_ext_cli_slot(
            lock_dir=lock_dir, max_slots=pool_slots, wait_seconds=wait_s,
            meminfo_path=meminfo_path, psi_path=psi_path,
        )
    else:
        slot_paths = pool_slot_paths(pool_name, max_slots=pool_slots, lock_file=lock_path, lock_dir=lock_dir)
        admission_dir = (lock_dir if lock_dir is not None else slot_paths[0].parent) if pool_name in _CROSS_POOL else None
        lock_fd, holder_meta, slot_idx, chosen_lock = _acquire_pool_slot(
            slot_paths, pool_name=pool_name, wait_seconds=wait_s,
            meta_extra={"min_mem_gib": min_mem} if pool_name == "heavy" else None,
            admission_dir=admission_dir, custom_slot=lock_path is not None,
            process_conflict=process_conflict if admission_dir is not None and not skip_proc_scan else None,
        )
        pool_cap = len(slot_paths)
    try:
        mem = read_meminfo(meminfo_path)
        req_kib = int(min_mem * float(_KIB_PER_GIB))
        avail_kib = mem["mem_available_kib"]
        _require(
            avail_kib >= req_kib,
            "INSUFFICIENT_CPU_RAM",
            f"MemAvailable {avail_kib / _KIB_PER_GIB:.2f} GiB < required {min_mem:.2f} GiB",
        )

        psi_avg10 = read_memory_psi_avg10(psi_path)
        if psi_avg10 is not None:
            _require(
                psi_avg10 < max_psi,
                "HIGH_MEMORY_PRESSURE",
                f"/proc/pressure/memory some avg10={psi_avg10:.2f}% >= {max_psi:.2f}%",
            )

        competing: list[dict[str, Any]] = []
        if not skip_proc_scan:
            if pool_name == "lean":
                lean = _find_competing_processes("lean", proc_reader=proc_reader, ignore_pids=ignore_pids)
                if lean:
                    raise HostResourceGuardError("COMPETING_LEAN_PROCESS", f"competing Lean process active: {lean[0]}")
            else:
                competing = find_competing_heavy_loaders(proc_reader=proc_reader, ignore_pids=ignore_pids)
                if competing:
                    raise HostResourceGuardError(
                        "COMPETING_HEAVY_LOADER",
                        f"competing heavy model/embedding process active: {competing[0]}",
                    )

        gpu_used_mib: float | None = None
        gpu_apps: list[str] = []
        if require_gpu_idle:
            probe_fn = _default_gpu_probe if gpu_probe is None else gpu_probe
            gpu_used_mib, gpu_apps = probe_fn()
            _require(
                gpu_used_mib < max_gpu,
                "GPU_MEMORY_BUSY",
                f"GPU memory.used={gpu_used_mib:.1f} MiB >= {max_gpu:.1f} MiB",
            )
            if gpu_apps:
                if any(_has_gpu_reset_signal(row) for row in gpu_apps):
                    raise HostResourceGuardError(
                        "GPU_NEEDS_RESET",
                        f"GPU requires reset / driver fault ({gpu_apps}); pause GPU jobs and run CPU-only until GPU0 reset/reboot",
                    )
                raise HostResourceGuardError(
                    "GPU_COMPUTE_BUSY",
                    f"active GPU compute apps present: {gpu_apps}",
                )

        report = {
            "schema": SCHEMA_CHECK,
            "passed": True,
            "pool": pool_name,
            "pool_slot": slot_idx,
            "pool_max_slots": pool_cap,
            "lock_path": str(chosen_lock),
            "lock_acquired": True,
            "holder": holder_meta,
            "min_mem_gib": min_mem,
            "mem_total_kib": mem["mem_total_kib"],
            "mem_available_kib": avail_kib,
            "swap_free_kib": mem["swap_free_kib"],
            "psi_memory_some_avg10": psi_avg10,
            "competing_heavy_loaders": len(competing),
            "require_gpu_idle": bool(require_gpu_idle),
            "gpu_used_mib": gpu_used_mib,
            "gpu_apps_count": len(gpu_apps),
        }
        if hold_lock:
            ret_fd = lock_fd
            lock_fd = -1
            return report, ret_fd
        return report, None
    finally:
        if lock_fd >= 0:
            _release_lock(lock_fd)


def _default_cpu_threads() -> str:
    """Return physical-core-aligned BLAS/OMP thread count to avoid PyTorch/OpenBLAS oversubscription."""
    cpus = os.cpu_count() or 8
    return str(max(1, min(8, cpus // 2 or 4)))


def _build_exec_child_env(
    base_env: Any,
    *,
    lock_path: str,
    require_gpu_idle: bool,
    pool_name: str = "heavy",
    pool_slot: int = 0,
) -> dict[str, str]:
    """Build guarded subprocess env, defaulting BLAS/OMP thread caps, pool tags, and CUDA expandable segments."""
    child_env = dict(base_env)
    child_env["ALETHEIA_RESOURCE_GUARD_ACTIVE"] = "1"
    child_env["ALETHEIA_RESOURCE_GUARD_LOCK"] = lock_path
    child_env["ALETHEIA_POOL_NAME"] = pool_name
    child_env["ALETHEIA_POOL_SLOT"] = str(pool_slot)
    default_threads = _default_cpu_threads()
    for var in (
        "OMP_NUM_THREADS",
        "OPENBLAS_NUM_THREADS",
        "MKL_NUM_THREADS",
        "VECLIB_MAXIMUM_THREADS",
        "NUMEXPR_NUM_THREADS",
    ):
        child_env.setdefault(var, default_threads)
    if require_gpu_idle:
        child_env.setdefault("PYTORCH_CUDA_ALLOC_CONF", "expandable_segments:True")
    return child_env


def _expect_error(code: str, fn: Any) -> None:
    try:
        fn()
    except HostResourceGuardError as exc:
        if exc.code != code:
            raise HostResourceGuardError(
                "SELF_TEST_FAILED",
                f"expected {code!r}, got {exc.code!r}: {exc.message}",
            ) from None
        return
    raise HostResourceGuardError("SELF_TEST_FAILED", f"expected failure {code!r} succeeded unexpectedly")


def run_self_test() -> dict[str, Any]:
    """Verify RAM/GPU/PSI/process/lock gates, R5 negative controls, and 3x -I parity."""
    with tempfile.TemporaryDirectory(prefix="hrg_selftest_") as tmp_str:
        tmp = Path(tmp_str)
        lock_ok = tmp / "locks" / "heavy.lock"
        mem_ok = tmp / "meminfo_ok"
        mem_ok.write_text(
            "MemTotal:       32535272 kB\n"
            "MemAvailable:   22320192 kB\n"
            "SwapTotal:      65069792 kB\n"
            "SwapFree:       65069792 kB\n",
            encoding="utf-8",
        )
        psi_ok = tmp / "psi_ok"
        psi_ok.write_text("some avg10=0.00 avg60=0.00 avg300=0.00 total=0\n", encoding="utf-8")

        # 1. Clean check passes and releases lock (incl. pure-stdlib dense=none RAG builds)
        rep, held_fd = evaluate_host_resources(
            min_mem_gib=12.0,
            require_gpu_idle=True,
            lock_path=lock_ok,
            meminfo_path=mem_ok,
            psi_path=psi_ok,
            proc_reader=lambda: [
                (999991, "python3 -I -B kaizen_session_scanner.py --self-test"),
                (999993, "python3 -I -B tools/epistemic_rag_graph.py --build --dense-backend none"),
            ],
            ignore_pids=set(),
            gpu_probe=lambda: (2.0, []),
            hold_lock=False,
        )
        _require(rep["passed"] is True and held_fd is None, "SELF_TEST_FAILED", "clean check failed")

        # 2. R5 Negative Control: insufficient CPU RAM (< 12 GiB) refused
        mem_low = tmp / "meminfo_low"
        mem_low.write_text("MemTotal: 32535272 kB\nMemAvailable: 8388608 kB\n", encoding="utf-8")
        _expect_error(
            "INSUFFICIENT_CPU_RAM",
            lambda: evaluate_host_resources(
                min_mem_gib=12.0,
                lock_path=lock_ok,
                meminfo_path=mem_low,
                psi_path=psi_ok,
                skip_proc_scan=True,
            ),
        )

        # 3. R5 Negative Control: high memory pressure PSI refused
        psi_high = tmp / "psi_high"
        psi_high.write_text("some avg10=50.56 avg60=12.00 avg300=2.00 total=100\n", encoding="utf-8")
        _expect_error(
            "HIGH_MEMORY_PRESSURE",
            lambda: evaluate_host_resources(
                min_mem_gib=12.0,
                lock_path=lock_ok,
                meminfo_path=mem_ok,
                psi_path=psi_high,
                skip_proc_scan=True,
            ),
        )

        # 4. R5 Negative Controls: competing heavy loader refused (incl. dense RAG & S182d)
        for heavy_cmd in (
            "python3 s182c_siliqwen_revfunctor.py --measure-cpu",
            "python3 -I -B tools/epistemic_rag_graph.py --build --dense-backend multilingual-e5-small",
            "python3 s182d_sililoop.py --run-live-gpu",
        ):
            _expect_error(
                "COMPETING_HEAVY_LOADER",
                lambda cmd=heavy_cmd: evaluate_host_resources(
                    min_mem_gib=12.0,
                    lock_path=lock_ok,
                    meminfo_path=mem_ok,
                    psi_path=psi_ok,
                    proc_reader=lambda c=cmd: [(999992, c)],
                    ignore_pids=set(),
                ),
            )

        # 5. R5 Negative Control: busy GPU refused
        _expect_error(
            "GPU_MEMORY_BUSY",
            lambda: evaluate_host_resources(
                min_mem_gib=12.0,
                require_gpu_idle=True,
                lock_path=lock_ok,
                meminfo_path=mem_ok,
                psi_path=psi_ok,
                skip_proc_scan=True,
                gpu_probe=lambda: (7633.0, []),
            ),
        )
        _expect_error(
            "GPU_COMPUTE_BUSY",
            lambda: evaluate_host_resources(
                min_mem_gib=12.0,
                require_gpu_idle=True,
                lock_path=lock_ok,
                meminfo_path=mem_ok,
                psi_path=psi_ok,
                skip_proc_scan=True,
                gpu_probe=lambda: (10.0, ["12345, python, 4280 MiB"]),
            ),
        )
        for fault_rows in (
            ["[N/A], [N/A], [N/A]"],
            ["[GPU requires reset], 2 MiB, [N/A]"],
        ):
            _expect_error(
                "GPU_NEEDS_RESET",
                lambda rows=fault_rows: evaluate_host_resources(
                    min_mem_gib=12.0,
                    require_gpu_idle=True,
                    lock_path=lock_ok,
                    meminfo_path=mem_ok,
                    psi_path=psi_ok,
                    skip_proc_scan=True,
                    gpu_probe=lambda r=rows: (2.0, list(r)),
                ),
            )
        _expect_error("GPU_NEEDS_RESET", lambda: _parse_gpu_memory_rows("ERR!\n"))
        _expect_error("GPU_NEEDS_RESET", lambda: _parse_gpu_memory_rows("[N/A]\n"))

        # 6. R5 Negative Control: symlink lockfile refused
        sym_lock = tmp / "sym.lock"
        sym_lock.symlink_to(lock_ok)
        _expect_error(
            "SYMLINK_REFUSED",
            lambda: evaluate_host_resources(
                min_mem_gib=12.0,
                lock_path=sym_lock,
                meminfo_path=mem_ok,
                psi_path=psi_ok,
                skip_proc_scan=True,
            ),
        )

        # 7. R5 Negative Control: bool parameter rejected under R3
        _expect_error(
            "INVALID_ARGUMENT",
            lambda: evaluate_host_resources(
                min_mem_gib=True,  # type: ignore[arg-type]
                lock_path=lock_ok,
                meminfo_path=mem_ok,
                psi_path=psi_ok,
                skip_proc_scan=True,
            ),
        )

        # 8. R5 Negative Control: held flock contention refused across child subprocess
        _, lock_fd = evaluate_host_resources(
            min_mem_gib=12.0,
            lock_path=lock_ok,
            meminfo_path=mem_ok,
            psi_path=psi_ok,
            skip_proc_scan=True,
            hold_lock=True,
        )
        _require(lock_fd is not None, "SELF_TEST_FAILED", "expected held lock fd")
        try:
            script_path = Path(__file__).resolve()
            c_proc = subprocess.run(
                [
                    sys.executable,
                    "-I",
                    "-B",
                    str(script_path),
                    "--check",
                    "--lock-file",
                    str(lock_ok),
                    "--meminfo-file",
                    str(mem_ok),
                    "--psi-file",
                    str(psi_ok),
                    "--skip-proc-scan",
                    "--json",
                ],
                stdin=subprocess.DEVNULL,
                capture_output=True,
                timeout=15,
                check=False,
            )
            _require(c_proc.returncode == 2, "SELF_TEST_FAILED", f"contended lock expected rc=2, got {c_proc.returncode}")
            c_obj = json.loads(c_proc.stdout.decode("utf-8"))
            _require(c_obj.get("error") == "LOADER_LOCK_HELD", "SELF_TEST_FAILED", f"expected LOADER_LOCK_HELD, got {c_obj}")
        finally:
            if lock_fd is not None:
                _release_lock(lock_fd)

        # 9. R4 3x -I bit-identical parity on deterministic --check fixture
        r4_lock = tmp / "locks" / "r4_fixed.lock"
        r4_modes = (
            ("B", [sys.executable, "-I", "-B", str(Path(__file__).resolve()), "--check", "--lock-file", str(r4_lock), "--meminfo-file", str(mem_ok), "--psi-file", str(psi_ok), "--skip-proc-scan", "--json"]),
            ("O_B", [sys.executable, "-I", "-O", "-B", str(Path(__file__).resolve()), "--check", "--lock-file", str(r4_lock), "--meminfo-file", str(mem_ok), "--psi-file", str(psi_ok), "--skip-proc-scan", "--json"]),
            ("B_Werror", [sys.executable, "-I", "-B", "-W", "error", str(Path(__file__).resolve()), "--check", "--lock-file", str(r4_lock), "--meminfo-file", str(mem_ok), "--psi-file", str(psi_ok), "--skip-proc-scan", "--json"]),
        )
        r4_hashes: set[str] = set()
        for label, cmd in r4_modes:
            proc = subprocess.run(cmd, stdin=subprocess.DEVNULL, capture_output=True, timeout=15, check=False)
            _require(
                proc.returncode == 0,
                "R4_MODE_FAILED",
                f"R4 mode {label} exited {proc.returncode}: {proc.stderr.decode('utf-8', errors='replace')}",
            )
            # Normalize self PID/path strings before comparing stdout determinism across processes.
            parsed = json.loads(proc.stdout.decode("utf-8"))
            parsed.pop("holder", None)
            parsed.pop("lock_path", None)
            canon = json.dumps(parsed, sort_keys=True).encode("utf-8")
            r4_hashes.add(hashlib.sha256(canon).hexdigest())
        _require(len(r4_hashes) == 1, "R4_PARITY_MISMATCH", f"R4 canonical check differed: {sorted(r4_hashes)}")

        # 10. --exec holds flock and exports ALETHEIA_RESOURCE_GUARD_ACTIVE=1 & ALETHEIA_RESOURCE_GUARD_LOCK
        exec_lock = tmp / "locks" / "exec_guard.lock"
        child_check_code = (
            "import os, subprocess, sys; "
            "ok = (os.environ.get('ALETHEIA_RESOURCE_GUARD_ACTIVE') == '1' "
            "and os.environ.get('ALETHEIA_RESOURCE_GUARD_LOCK') == sys.argv[1]); "
            "sub = subprocess.run([sys.executable, '-I', '-B', sys.argv[2], '--check', "
            "'--lock-file', sys.argv[1], '--meminfo-file', sys.argv[3], '--psi-file', sys.argv[4], "
            "'--skip-proc-scan', '--json'], stdin=subprocess.DEVNULL, capture_output=True, text=True, check=False); "
            "sys.exit(0 if (ok and sub.returncode == 2 and '\"LOADER_LOCK_HELD\"' in sub.stdout) else 9)"
        )
        exec_proc = subprocess.run(
            [
                sys.executable,
                "-I",
                "-B",
                str(script_path),
                "--exec",
                "--lock-file",
                str(exec_lock),
                "--meminfo-file",
                str(mem_ok),
                "--psi-file",
                str(psi_ok),
                "--skip-proc-scan",
                "--",
                sys.executable,
                "-I",
                "-B",
                "-c",
                child_check_code,
                str(exec_lock),
                str(script_path),
                str(mem_ok),
                str(psi_ok),
            ],
            stdin=subprocess.DEVNULL,
            capture_output=True,
            timeout=15,
            check=False,
        )
        _require(
            exec_proc.returncode == 0,
            "SELF_TEST_FAILED",
            f"--exec env/lock self-test failed rc={exec_proc.returncode}: {exec_proc.stderr.decode('utf-8', errors='replace')}",
        )
        # Verify both flag-after-exec (`--min-mem-gib` before `--exec --`) and missing-cmd fail-closed
        empty_exec = subprocess.run(
            [sys.executable, "-I", "-B", str(script_path), "--exec", "--"],
            stdin=subprocess.DEVNULL,
            capture_output=True,
            timeout=15,
            check=False,
        )
        _require(
            empty_exec.returncode == 2 and b"MISSING_EXEC_COMMAND" in empty_exec.stderr,
            "SELF_TEST_FAILED",
            f"empty `--exec --` should fail MISSING_EXEC_COMMAND, got rc={empty_exec.returncode}",
        )
        post_flag_exec = subprocess.run(
            [
                sys.executable,
                "-I",
                "-B",
                str(script_path),
                "--lock-file",
                str(exec_lock),
                "--meminfo-file",
                str(mem_ok),
                "--psi-file",
                str(psi_ok),
                "--skip-proc-scan",
                "--exec",
                "--",
                sys.executable,
                "-I",
                "-B",
                "-c",
                "import os, sys; sys.exit(0 if os.environ.get('ALETHEIA_RESOURCE_GUARD_ACTIVE') == '1' else 9)",
            ],
            stdin=subprocess.DEVNULL,
            capture_output=True,
            timeout=15,
            check=False,
        )
        _require(
            post_flag_exec.returncode == 0,
            "SELF_TEST_FAILED",
            f"post-flag `--exec --` failed rc={post_flag_exec.returncode}: {post_flag_exec.stderr.decode('utf-8', errors='replace')}",
        )

        # 11. Guarded child env defaults CUDA expandable segments (GPU) & BLAS/OMP thread caps without overriding explicit settings
        test_lock_str = str(tmp / "l.lock")
        expected_threads = _default_cpu_threads()
        gpu_default_env = _build_exec_child_env({"PATH": "/usr/bin"}, lock_path=test_lock_str, require_gpu_idle=True)
        gpu_override_env = _build_exec_child_env(
            {"PYTORCH_CUDA_ALLOC_CONF": "max_split_size_mb:64", "OPENBLAS_NUM_THREADS": "2"},
            lock_path=test_lock_str,
            require_gpu_idle=True,
        )
        cpu_only_env = _build_exec_child_env({}, lock_path=test_lock_str, require_gpu_idle=False)
        _require(
            gpu_default_env.get("PYTORCH_CUDA_ALLOC_CONF") == "expandable_segments:True"
            and gpu_override_env.get("PYTORCH_CUDA_ALLOC_CONF") == "max_split_size_mb:64"
            and "PYTORCH_CUDA_ALLOC_CONF" not in cpu_only_env
            and cpu_only_env.get("OMP_NUM_THREADS") == expected_threads
            and cpu_only_env.get("OPENBLAS_NUM_THREADS") == expected_threads
            and cpu_only_env.get("MKL_NUM_THREADS") == expected_threads
            and gpu_override_env.get("OPENBLAS_NUM_THREADS") == "2",
            "SELF_TEST_FAILED",
            f"CUDA/thread env default/override check failed: {(gpu_default_env, gpu_override_env, cpu_only_env)}",
        )

        # 12. --timeout-seconds bounds hung children fail-closed with EXEC_TIMEOUT and releases lock
        _expect_error("INVALID_ARGUMENT", lambda: _require_pos_number(-1, "timeout_seconds", allow_zero=True))
        _expect_error("INVALID_ARGUMENT", lambda: _require_pos_number(True, "timeout_seconds", allow_zero=True))
        to_ok = subprocess.run(
            [
                sys.executable,
                "-I",
                "-B",
                str(script_path),
                "--lock-file",
                str(exec_lock),
                "--meminfo-file",
                str(mem_ok),
                "--psi-file",
                str(psi_ok),
                "--skip-proc-scan",
                "--timeout-seconds",
                "5",
                "--exec",
                "--",
                sys.executable,
                "-I",
                "-B",
                "-c",
                "import sys; sys.exit(0)",
            ],
            stdin=subprocess.DEVNULL,
            capture_output=True,
            timeout=15,
            check=False,
        )
        _require(
            to_ok.returncode == 0,
            "SELF_TEST_FAILED",
            f"--timeout-seconds positive control failed rc={to_ok.returncode}: {to_ok.stderr.decode('utf-8', errors='replace')}",
        )
        to_fail = subprocess.run(
            [
                sys.executable,
                "-I",
                "-B",
                str(script_path),
                "--lock-file",
                str(exec_lock),
                "--meminfo-file",
                str(mem_ok),
                "--psi-file",
                str(psi_ok),
                "--skip-proc-scan",
                "--timeout-seconds",
                "0.2",
                "--exec",
                "--",
                sys.executable,
                "-I",
                "-B",
                "-c",
                "import time; time.sleep(10)",
            ],
            stdin=subprocess.DEVNULL,
            capture_output=True,
            timeout=15,
            check=False,
        )
        _require(
            to_fail.returncode == 2 and b"EXEC_TIMEOUT" in to_fail.stderr,
            "SELF_TEST_FAILED",
            f"--timeout-seconds negative control expected EXEC_TIMEOUT rc=2, got rc={to_fail.returncode} err={to_fail.stderr!r}",
        )
        rep_after_to, held_after_to = evaluate_host_resources(
            min_mem_gib=12.0,
            lock_path=exec_lock,
            meminfo_path=mem_ok,
            psi_path=psi_ok,
            skip_proc_scan=True,
            hold_lock=False,
        )
        _require(
            rep_after_to["passed"] is True and held_after_to is None,
            "SELF_TEST_FAILED",
            "lock was not released cleanly after EXEC_TIMEOUT",
        )

        # 13. Missing executables / shell builtin `time` after `--exec --` fail closed cleanly with EXEC_COMMAND_NOT_FOUND
        missing_time = subprocess.run(
            [
                sys.executable,
                "-I",
                "-B",
                str(script_path),
                "--lock-file",
                str(exec_lock),
                "--meminfo-file",
                str(mem_ok),
                "--psi-file",
                str(psi_ok),
                "--skip-proc-scan",
                "--exec",
                "--",
                "time",
                "true",
            ],
            stdin=subprocess.DEVNULL,
            capture_output=True,
            timeout=15,
            check=False,
        )
        _require(
            missing_time.returncode == 2
            and b"EXEC_COMMAND_NOT_FOUND" in missing_time.stderr
            and b"Traceback" not in missing_time.stderr
            and b"BEFORE host_resource_guard.py" in missing_time.stderr,
            "SELF_TEST_FAILED",
            f"--exec -- time negative control expected EXEC_COMMAND_NOT_FOUND rc=2, got rc={missing_time.returncode} err={missing_time.stderr!r}",
        )
        missing_bin = subprocess.run(
            [
                sys.executable,
                "-I",
                "-B",
                str(script_path),
                "--lock-file",
                str(exec_lock),
                "--meminfo-file",
                str(mem_ok),
                "--psi-file",
                str(psi_ok),
                "--skip-proc-scan",
                "--timeout-seconds",
                "5",
                "--exec",
                "--",
                "definitely_nonexistent_aletheia_binary_xyz",
            ],
            stdin=subprocess.DEVNULL,
            capture_output=True,
            timeout=15,
            check=False,
        )
        _require(
            missing_bin.returncode == 2
            and b"EXEC_COMMAND_NOT_FOUND" in missing_bin.stderr
            and b"Traceback" not in missing_bin.stderr,
            "SELF_TEST_FAILED",
            f"missing binary negative control expected EXEC_COMMAND_NOT_FOUND rc=2, got rc={missing_bin.returncode} err={missing_bin.stderr!r}",
        )
        rep_after_missing, held_after_missing = evaluate_host_resources(
            min_mem_gib=12.0,
            lock_path=exec_lock,
            meminfo_path=mem_ok,
            psi_path=psi_ok,
            skip_proc_scan=True,
            hold_lock=False,
        )
        _require(
            rep_after_missing["passed"] is True and held_after_missing is None,
            "SELF_TEST_FAILED",
            "lock was not released cleanly after EXEC_COMMAND_NOT_FOUND",
        )

        # 14. Lean pool occupancy, cross-pool exclusion, and adaptive status.
        pool_dir = tmp / "pool_locks"
        pool_args = {
            "lock_dir": pool_dir,
            "meminfo_path": mem_ok,
            "psi_path": psi_ok,
            "skip_proc_scan": True,
        }
        rep_lean, fd_lean = evaluate_host_resources(pool_name="lean", hold_lock=True, **pool_args)
        _require(fd_lean is not None and rep_lean["pool_slot"] == 0, "SELF_TEST_FAILED", "lean slot failed")
        try:
            _expect_error("POOL_FULL", lambda: evaluate_host_resources(pool_name="lean", **pool_args))
            _expect_error("HEAVY_LEAN_CONFLICT", lambda: evaluate_host_resources(pool_name="heavy", **pool_args))
            status_proc = subprocess.run(
                [
                    sys.executable, "-I", "-B", str(script_path), "--status",
                    "--lock-dir", str(pool_dir), "--meminfo-file", str(mem_ok),
                    "--psi-file", str(psi_ok), "--json",
                ],
                stdin=subprocess.DEVNULL, capture_output=True, timeout=15, check=False,
            )
            _require(status_proc.returncode == 0, "SELF_TEST_FAILED", f"--status failed: {status_proc.stderr!r}")
            status_obj = json.loads(status_proc.stdout)
            _require(
                status_obj["pools"]["lean"]["occupied_slots"] == 1
                and status_obj["pools"]["lean"]["free_slots"] == 0
                and 1 <= status_obj["pools"]["ext-cli"]["max_slots"] <= MAX_EXT_CLI_SLOTS,
                "SELF_TEST_FAILED",
                f"unexpected pool status: {status_obj}",
            )
        finally:
            _release_lock(fd_lean)

        _, fd_heavy = evaluate_host_resources(pool_name="heavy", hold_lock=True, **pool_args)
        _require(fd_heavy is not None, "SELF_TEST_FAILED", "heavy slot failed after lean released")
        try:
            _expect_error("HEAVY_LEAN_CONFLICT", lambda: evaluate_host_resources(pool_name="lean", **pool_args))
        finally:
            _release_lock(fd_heavy)

        rep_lean_after, _ = evaluate_host_resources(pool_name="lean", **pool_args)
        _require(rep_lean_after["passed"] is True, "SELF_TEST_FAILED", "lean slot not freed after release")

        ext_fds: list[int] = []
        legacy_paths = pool_slot_paths("ext-cli", max_slots=3, lock_dir=pool_dir)
        try:
            for slot_expected in range(3):
                fd_ext, _, idx, _ = _acquire_pool_slot(legacy_paths, pool_name="ext-cli")
                _require(idx == slot_expected, "SELF_TEST_FAILED", "ext-cli slot mismatch")
                ext_fds.append(fd_ext)
            _expect_error(
                "POOL_FULL",
                lambda: acquire_dynamic_ext_cli_slot(lock_dir=pool_dir, max_slots=3),
            )
        finally:
            for fd_ext in ext_fds:
                _release_lock(fd_ext)

        # 12. /tmp tmpfs pressure backpressure controls (>=70% positive, <70% negative)
        fake_mounts = tmp / "fake_mounts"
        fake_mounts.write_text("tmpfs /tmp tmpfs rw,nosuid,nodev 0 0\n", encoding="utf-8")

        class _FakeVfs:
            def __init__(self, blocks: int, bfree: int) -> None:
                self.f_frsize = 4096
                self.f_bsize = 4096
                self.f_blocks = blocks
                self.f_bfree = bfree
                self.f_bavail = bfree

        st_tmpfs_low = get_host_pool_status(
            lock_dir=pool_dir,
            meminfo_path=mem_ok,
            psi_path=psi_ok,
            mounts_path=fake_mounts,
            statvfs_fn=lambda _p: _FakeVfs(1000, 790),
        )
        _require(
            st_tmpfs_low["tmp_is_tmpfs"] is True
            and st_tmpfs_low["tmp_tmpfs_used_pct"] == 21.0
            and st_tmpfs_low["tmpfs_pressure"] is False,
            "SELF_TEST_FAILED",
            f"tmpfs negative control failed: {st_tmpfs_low}",
        )
        st_tmpfs_high = get_host_pool_status(
            lock_dir=pool_dir,
            meminfo_path=mem_ok,
            psi_path=psi_ok,
            mounts_path=fake_mounts,
            statvfs_fn=lambda _p: _FakeVfs(1000, 200),
        )
        _require(
            st_tmpfs_high["tmp_is_tmpfs"] is True
            and st_tmpfs_high["tmp_tmpfs_used_pct"] == 80.0
            and st_tmpfs_high["tmpfs_pressure"] is True
            and st_tmpfs_high["backpressure"] is True,
            "SELF_TEST_FAILED",
            f"tmpfs positive control failed: {st_tmpfs_high}",
        )

    return {
        "schema": SCHEMA_SELF_TEST,
        "passed": True,
        "negative_controls_passed": 20,
        "tmpfs_pressure_guard_verified": True,
        "exec_env_exported": True,
        "poolboy_slots_verified": {"heavy": 1, "lean": 1, "ext-cli": 3},
        "r4_parity": True,
        "r4_canonical_sha256": next(iter(r4_hashes)),
    }


def _raise_exec_os_error(cmd: list[str], exc: OSError) -> None:
    """Convert missing/unexecutable `--exec` target OSError into a fail-closed HostResourceGuardError."""
    prog = cmd[0] if cmd else ""
    if isinstance(exc, FileNotFoundError) or getattr(exc, "errno", None) == _errno.ENOENT:
        hint = (
            "; note: 'time' is a shell builtin and /usr/bin/time is absent — place 'time' BEFORE host_resource_guard.py --exec -- ... or use --json"
            if prog == "time"
            else ""
        )
        raise HostResourceGuardError(
            "EXEC_COMMAND_NOT_FOUND",
            f"guarded executable not found: {prog!r}{hint}",
        ) from None
    raise HostResourceGuardError(
        "EXEC_START_FAILED",
        f"failed to execute {prog!r}: {exc.strerror or exc}",
    ) from None


class _SignalGate:
    """Signal policy around one child: defer until its pid is known, raise once, ignore in teardown.

    Handlers are used instead of `pthread_sigmask`, whose blocked mask the child would inherit.
    """

    def __init__(self, signums: tuple[int, ...]) -> None:
        self._signums = signums
        self._previous: dict[int, Any] = {}
        self._armed = False
        self.pending = 0
        self.raised = 0

    def _raise(self, signum: int) -> None:
        self.raised = signum
        if signum == signal.SIGINT:
            raise KeyboardInterrupt
        raise SystemExit(128 + signum)

    def _handle(self, signum: int, _frame: Any) -> None:
        if not self._armed:
            self.pending = self.pending or signum
        elif not self.raised:
            self._raise(signum)

    def install(self) -> None:
        for signum in self._signums:
            # Keep SIGINT/SIGHUP ignored if the caller ignored them (nohup, `cmd &`).
            if signum != signal.SIGTERM and signal.getsignal(signum) is signal.SIG_IGN:
                continue
            try:
                self._previous[signum] = signal.signal(signum, self._handle)
            except ValueError:  # Not the main thread: handlers cannot be installed.
                return

    def arm(self) -> None:
        """Call once the child pid is recorded; delivers a signal deferred during spawn."""
        self._armed = True
        if self.pending and not self.raised:
            self._raise(self.pending)

    def ignore(self) -> None:
        for signum in self._previous:
            signal.signal(signum, signal.SIG_IGN)

    def restore(self) -> None:
        for signum, previous in self._previous.items():
            signal.signal(signum, signal.SIG_DFL if previous is None else previous)


def _signal_group(pgid: int, signum: int, proc: subprocess.Popen[Any], wait_seconds: float) -> bool:
    """Signal process group `pgid`, then poll; True once no member is left."""
    try:
        os.killpg(pgid, signum)
    except OSError:
        pass
    deadline = time.monotonic() + wait_seconds
    while True:
        proc.poll()  # Reap the leader, else its zombie keeps the group alive.
        try:
            os.killpg(pgid, 0)
        except ProcessLookupError:
            return True
        except OSError:
            pass
        if time.monotonic() >= deadline:
            return False
        time.sleep(0.02)


def _read_pgroup_rss_kib(pgid: int, proc_root: Path = Path("/proc")) -> int:
    """Sum VmRSS (KiB) across all live processes belonging to process group `pgid`."""
    total_kib = 0
    try:
        entries = list(proc_root.iterdir())
    except OSError:
        return 0
    for entry in entries:
        if not entry.name.isdigit():
            continue
        try:
            stat_txt = (entry / "stat").read_text(encoding="utf-8", errors="ignore")
            _, _, rest = stat_txt.rpartition(")")
            fields = rest.split()
            if len(fields) < 3 or int(fields[2]) != pgid:
                continue
            status_txt = (entry / "status").read_text(encoding="utf-8", errors="ignore")
            match = _VM_RSS_RE.search(status_txt)
            if match is not None:
                total_kib += int(match.group(1))
        except (OSError, ValueError):
            continue
    return total_kib


def _apply_lean_memory_guardrail(
    cmd: list[str],
    *,
    pool_name: str,
    max_rss_gib: float,
) -> list[str]:
    """Inject Lean `-M <MiB>` when invoking `lean` under `--pool lean` without an explicit memory cap."""
    out = list(cmd)
    if pool_name != "lean" or max_rss_gib <= 0.0 or not out:
        return out
    if os.path.basename(out[0]) != "lean":
        return out
    args = out[1:]
    for arg in args:
        if (
            arg in ("-M", "--memory", "--version", "-v", "--help", "-h", "--print-prefix")
            or arg.startswith("-M=")
            or arg.startswith("--memory=")
        ):
            return out
    mem_mib = max(256, min(DEFAULT_LEAN_MEMORY_MIB, int(max_rss_gib * 1024)))
    return [out[0], "-M", str(mem_mib), *args]


def _run_guarded_subprocess(
    cmd: list[str],
    *,
    env: dict[str, str],
    timeout_seconds: float,
    held_fd: int | None = None,
    max_rss_gib: float = 0.0,
    min_mem_abort_gib: float = 0.0,
    meminfo_path: Path | None = None,
    rss_reader: Callable[[int], int] | None = None,
    poll_interval: float = RSS_POLL_INTERVAL_S,
) -> int:
    """Run the guarded child in its own process group, killing the group on timeout, RSS cap, low RAM, signal or error.

    Takes ownership of `held_fd`. The child inherits it, so the flock outlives a SIGKILLed guard.
    """
    # SIGHUP is included because the child's own session no longer gets the terminal's hangup.
    gate = _SignalGate((signal.SIGTERM, signal.SIGINT, signal.SIGHUP))
    proc: subprocess.Popen[Any] | None = None
    finished = False
    try:
        gate.install()
        try:
            proc = subprocess.Popen(
                cmd, env=env, start_new_session=True, pass_fds=() if held_fd is None else (held_fd,),
            )
        except OSError as exc:
            _raise_exec_os_error(cmd, exc)
        gate.arm()
        if max_rss_gib <= 0.0 and min_mem_abort_gib <= 0.0:
            try:
                rc = int(proc.wait(timeout=timeout_seconds if timeout_seconds > 0.0 else None))
            except subprocess.TimeoutExpired:
                raise HostResourceGuardError(
                    "EXEC_TIMEOUT",
                    f"guarded command exceeded timeout_seconds={timeout_seconds:g}",
                ) from None
        else:
            deadline = (time.monotonic() + timeout_seconds) if timeout_seconds > 0.0 else None
            max_rss_kib = int(max_rss_gib * _KIB_PER_GIB)
            min_mem_abort_kib = int(min_mem_abort_gib * _KIB_PER_GIB)
            read_rss = _read_pgroup_rss_kib if rss_reader is None else rss_reader
            step_s = max(0.01, float(poll_interval))
            while True:
                if deadline is not None:
                    remaining = deadline - time.monotonic()
                    if remaining <= 0.0:
                        raise HostResourceGuardError(
                            "EXEC_TIMEOUT",
                            f"guarded command exceeded timeout_seconds={timeout_seconds:g}",
                        ) from None
                    wait_slice = min(step_s, remaining)
                else:
                    wait_slice = step_s
                try:
                    rc = int(proc.wait(timeout=wait_slice))
                    break
                except subprocess.TimeoutExpired:
                    if deadline is not None and time.monotonic() >= deadline:
                        raise HostResourceGuardError(
                            "EXEC_TIMEOUT",
                            f"guarded command exceeded timeout_seconds={timeout_seconds:g}",
                        ) from None
                    if max_rss_gib > 0.0:
                        rss_kib = int(read_rss(proc.pid))
                        if rss_kib > max_rss_kib:
                            rss_gib = rss_kib / float(_KIB_PER_GIB)
                            raise HostResourceGuardError(
                                "EXEC_RSS_EXCEEDED",
                                f"guarded process group RSS {rss_gib:.2f} GiB exceeded max_rss_gib={max_rss_gib:g}",
                            ) from None
                    if min_mem_abort_gib > 0.0:
                        avail_kib = read_meminfo(meminfo_path)["mem_available_kib"]
                        if avail_kib < min_mem_abort_kib:
                            avail_gib = avail_kib / float(_KIB_PER_GIB)
                            raise HostResourceGuardError(
                                "EXEC_LOW_HOST_MEM",
                                f"host MemAvailable dropped to {avail_gib:.2f} GiB (< min_mem_abort_gib={min_mem_abort_gib:g}) during guarded exec",
                            ) from None
        finished = True
        gate.ignore()
        return rc
    finally:
        gate.ignore()
        group_gone = finished or proc is None
        if proc is not None and not finished:
            if gate.raised:  # Forward the signal first so the child can clean up.
                group_gone = _signal_group(proc.pid, gate.raised, proc, SIGNAL_GRACE_S)
            if not group_gone:
                group_gone = _signal_group(proc.pid, signal.SIGKILL, proc, 5.0)
        if held_fd is not None:
            if group_gone:
                _release_lock(held_fd)
            else:
                # LOCK_UN would drop the lock for the survivors' inherited copies too.
                os.close(held_fd)
        gate.restore()


class _GuardArgumentParser(argparse.ArgumentParser):
    def error(self, message: str) -> None:  # type: ignore[override]
        raise HostResourceGuardError("INVALID_CLI_ARGS", message)


def _build_parser() -> _GuardArgumentParser:
    parser = _GuardArgumentParser(
        description="Host CPU-RAM + GPU single-loader serialization guard.",
        allow_abbrev=False,
    )
    parser.add_argument("--check", action="store_true", help="Acquire/release lock and verify CPU-RAM (+ optional GPU) headroom.")
    parser.add_argument("--status", action="store_true", help="Read-only host RAM/PSI/loadavg and Erlang/OTP pool slot occupancy status.")
    parser.add_argument(
        "--exec",
        action="store_true",
        help="Run command (after `--`, or trailing args) under exclusive pool slot flock after checks pass (exports ALETHEIA_RESOURCE_GUARD_ACTIVE=1 & ALETHEIA_RESOURCE_GUARD_LOCK).",
    )
    parser.add_argument("--pool", choices=tuple(POOL_SPECS.keys()), default=None, help="Erlang/OTP poolboy pool (`heavy`:1, `lean`:1, `ext-cli`:adaptive 1..8 by default).")
    parser.add_argument("--pool-slots", type=int, default=0, help="Optional slot count override (1..8; ext-cli ceiling 1..16).")
    parser.add_argument("--min-mem-gib", type=float, default=None, help="Minimum /proc/meminfo MemAvailable in GiB (default: pool-specific; 12.0 for heavy and lean).")
    parser.add_argument("--require-gpu-idle", action="store_true", help="Also verify nvidia-smi memory.used < --max-gpu-mib and 0 compute apps.")
    parser.add_argument("--max-gpu-mib", type=float, default=DEFAULT_MAX_GPU_MIB, help="Maximum allowed GPU memory.used MiB when --require-gpu-idle.")
    parser.add_argument("--max-psi-avg10", type=float, default=DEFAULT_MAX_PSI_AVG10, help="Maximum /proc/pressure/memory some avg10 %% (default: 25.0).")
    parser.add_argument("--wait-seconds", type=int, default=DEFAULT_WAIT_SECONDS, help="Seconds to wait for pool admission (default: 0 fail-closed).")
    parser.add_argument(
        "--timeout-seconds",
        type=float,
        default=None,
        help="Wall-clock timeout in seconds for --exec (kills child process group on expiry; default: pool-specific, 120s for lean, 0 = unbounded).",
    )
    parser.add_argument(
        "--max-rss-gib",
        type=float,
        default=None,
        help="Total process-group RSS cap in GiB for --exec (kills child process group on breach; default: pool-specific, 8.0 GiB for lean, 0 = unbounded).",
    )
    parser.add_argument("--lock-file", type=Path, help="Override single lockfile path.")
    parser.add_argument("--lock-dir", type=Path, help="Override pool lock directory.")
    parser.add_argument("--meminfo-file", type=Path, help="Override /proc/meminfo path.")
    parser.add_argument("--psi-file", type=Path, help="Override /proc/pressure/memory path.")
    parser.add_argument("--skip-proc-scan", action="store_true", help="Skip /proc competing process scans.")
    parser.add_argument("--json", action="store_true", help="Emit canonical sorted JSON.")
    parser.add_argument("--self-test", action="store_true", help="Run deterministic self-test suite.")
    return parser


def _split_exec_argv(raw_argv: list[str]) -> tuple[list[str], list[str] | None]:
    """Split guard flags and child command around `--exec ... -- <cmd>` (or trailing `--exec <cmd>`)."""
    if "--exec" not in raw_argv:
        return raw_argv, None
    exec_idx = raw_argv.index("--exec")
    after = raw_argv[exec_idx + 1 :]
    if after and after[0].startswith("-") and "--" in after:
        sep_idx = raw_argv.index("--", exec_idx + 1)
        guard_argv = raw_argv[:exec_idx] + ["--exec"] + raw_argv[exec_idx + 1 : sep_idx]
        exec_cmd = raw_argv[sep_idx + 1 :]
        return guard_argv, exec_cmd
    guard_argv = raw_argv[:exec_idx] + ["--exec"]
    exec_cmd = after
    return guard_argv, exec_cmd


def main(argv: list[str] | None = None) -> int:
    raw_argv = sys.argv[1:] if argv is None else argv
    if not raw_argv:
        try:
            rep = run_self_test()
        except HostResourceGuardError as exc:
            sys.stderr.write(f"ERROR[{exc.code}]: {exc.message}\n")
            return 2
        sys.stdout.write(json.dumps(rep, sort_keys=True) + "\n")
        return 0

    try:
        guard_argv, exec_cmd = _split_exec_argv(raw_argv)
        parser = _build_parser()
        args = parser.parse_args(guard_argv)
        if exec_cmd is not None and (args.check or args.self_test or args.status):
            raise HostResourceGuardError("INVALID_CLI_ARGS", "--exec cannot be combined with --check, --status, or --self-test")
        if args.status and (args.check or args.self_test):
            raise HostResourceGuardError("INVALID_CLI_ARGS", "--status cannot be combined with --check or --self-test")
    except HostResourceGuardError as exc:
        if "--json" in raw_argv and exec_cmd is None:
            sys.stdout.write(json.dumps({"passed": False, "error": exc.code, "message": exc.message}, sort_keys=True) + "\n")
        else:
            sys.stderr.write(f"ERROR[{exc.code}]: {exc.message}\n")
        return 2

    try:
        if args.self_test:
            rep = run_self_test()
            sys.stdout.write(json.dumps(rep, sort_keys=True) + "\n")
            return 0

        if args.status:
            st_rep = get_host_pool_status(
                lock_dir=args.lock_dir,
                meminfo_path=args.meminfo_file,
                psi_path=args.psi_file,
            )
            if args.json:
                sys.stdout.write(json.dumps(st_rep, sort_keys=True) + "\n")
            else:
                p_summary = " ".join(
                    f"{pn}={pv['occupied_slots']}/{pv['max_slots']}"
                    for pn, pv in st_rep["pools"].items()
                )
                sys.stdout.write(
                    f"HOST_STATUS mem_avail={st_rep['mem_available_gib']:.2f}GiB "
                    f"load1={st_rep['loadavg_1m']:.2f} tmpfs={st_rep['tmp_tmpfs_used_pct']:.1f}% "
                    f"backpressure={st_rep['backpressure']} "
                    f"pools: {p_summary}\n"
                )
            return 0

        eff_pool = args.pool or "heavy"
        eff_slots = int(args.pool_slots) if args.pool_slots else None
        eff_min_mem = (
            float(POOL_SPECS[eff_pool]["default_min_mem_gib"])
            if args.min_mem_gib is None
            else args.min_mem_gib
        )
        eff_skip_proc = bool(args.skip_proc_scan or POOL_SPECS[eff_pool]["default_skip_proc_scan"])

        if exec_cmd is not None:
            cmd = list(exec_cmd)
            _require(bool(cmd), "MISSING_EXEC_COMMAND", "--exec requires a command after `--`")
            oom_message = _leanchecker_help_oom_message(cmd)
            if oom_message is not None:
                raise HostResourceGuardError("LEANCHECKER_HELP_OOM", oom_message)
            raw_timeout = (
                float(POOL_SPECS[eff_pool]["default_timeout_seconds"])
                if args.timeout_seconds is None
                else args.timeout_seconds
            )
            timeout_s = _require_pos_number(raw_timeout, "timeout_seconds", allow_zero=True)
            raw_max_rss = (
                float(POOL_SPECS[eff_pool]["default_max_rss_gib"])
                if args.max_rss_gib is None
                else args.max_rss_gib
            )
            max_rss_gib = _require_pos_number(raw_max_rss, "max_rss_gib", allow_zero=True)
            min_mem_abort_gib = float(POOL_SPECS[eff_pool]["default_min_mem_abort_gib"])
            cmd = _apply_lean_memory_guardrail(cmd, pool_name=eff_pool, max_rss_gib=max_rss_gib)
            rep, held_fd = evaluate_host_resources(
                min_mem_gib=eff_min_mem,
                require_gpu_idle=args.require_gpu_idle,
                max_gpu_mib=args.max_gpu_mib,
                max_psi_avg10=args.max_psi_avg10,
                lock_path=args.lock_file,
                lock_dir=args.lock_dir,
                pool_name=eff_pool,
                pool_slots=eff_slots,
                wait_seconds=args.wait_seconds,
                meminfo_path=args.meminfo_file,
                psi_path=args.psi_file,
                skip_proc_scan=eff_skip_proc,
                hold_lock=True,
            )
            child_env = _build_exec_child_env(
                os.environ,
                lock_path=str(rep["lock_path"]),
                require_gpu_idle=bool(args.require_gpu_idle),
                pool_name=eff_pool,
                pool_slot=int(rep["pool_slot"]),
            )
            rc = _run_guarded_subprocess(
                cmd,
                env=child_env,
                timeout_seconds=timeout_s,
                held_fd=held_fd,
                max_rss_gib=max_rss_gib,
                min_mem_abort_gib=min_mem_abort_gib,
                meminfo_path=args.meminfo_file,
            )
            if args.json:
                payload = {
                    "schema": SCHEMA_EXEC,
                    "guard": rep,
                    "returncode": rc,
                }
                sys.stdout.write(json.dumps(payload, sort_keys=True) + "\n")
            return rc

        rep, _ = evaluate_host_resources(
            min_mem_gib=eff_min_mem,
            require_gpu_idle=args.require_gpu_idle,
            max_gpu_mib=args.max_gpu_mib,
            max_psi_avg10=args.max_psi_avg10,
            lock_path=args.lock_file,
            lock_dir=args.lock_dir,
            pool_name=eff_pool,
            pool_slots=eff_slots,
            wait_seconds=args.wait_seconds,
            meminfo_path=args.meminfo_file,
            psi_path=args.psi_file,
            skip_proc_scan=eff_skip_proc,
            hold_lock=False,
        )
        if args.json:
            sys.stdout.write(json.dumps(rep, sort_keys=True) + "\n")
        else:
            avail_gib = rep["mem_available_kib"] / float(_KIB_PER_GIB)
            sys.stdout.write(
                f"HOST_GUARD_PASS pool={rep['pool']}:{rep['pool_slot']}/{rep['pool_max_slots']} "
                f"mem_available_gib={avail_gib:.2f} competing={rep['competing_heavy_loaders']} "
                f"gpu_used_mib={rep['gpu_used_mib']}\n"
            )
        return 0
    except HostResourceGuardError as exc:
        if getattr(args, "json", False):
            sys.stdout.write(json.dumps({"passed": False, "error": exc.code, "message": exc.message}, sort_keys=True) + "\n")
        else:
            sys.stderr.write(f"ERROR[{exc.code}]: {exc.message}\n")
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
