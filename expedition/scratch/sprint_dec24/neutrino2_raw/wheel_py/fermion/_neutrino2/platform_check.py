"""Which Neutrino-2 engine this machine can run, checked before any download."""
from __future__ import annotations

import platform
import sys

IS_APPLE_SILICON = sys.platform == "darwin" and platform.machine().lower() == "arm64"

UNSUPPORTED_MSG = (
    "Neutrino-2 runs on Apple silicon Macs and on Linux x86_64 or Windows x64 machines with an NVIDIA GPU "
    "(Turing or newer, Python 3.10 to 3.14; about 8 GB of free GPU memory, see `fermion doctor`). "
    "CPU-only Linux and Windows are not supported in this release."
)


VC_REDIST_URL = "https://aka.ms/vs/17/release/vc_redist.x64.exe"


def torch_load_problem():
    """One line saying why PyTorch cannot run Neutrino-2 here, or None: its DLLs fail to load on Windows (no Visual C++
    Redistributable), or it is a CPU-only build."""
    try:
        import torch
    except (ImportError, OSError) as exc:
        msg = str(exc)
        if sys.platform == "win32" and (isinstance(exc, OSError) or "DLL load failed" in msg or "WinError 126" in msg):
            return ("[Neutrino-2] PyTorch cannot load its DLLs on this Windows machine. Install the Microsoft Visual C++ "
                    f"Redistributable ({VC_REDIST_URL}), then run the command again.")
        return None  # not installed: the usual messages cover it
    if getattr(getattr(torch, "version", None), "cuda", None) is None:
        idx = "cu126" if sys.platform == "win32" else "cu128"
        return ("[Neutrino-2] This PyTorch is a CPU-only build, so it cannot use the NVIDIA GPU. Install a CUDA build: "
                f"pip install --force-reinstall torch --index-url https://download.pytorch.org/whl/{idx}")
    return None


MIN_MACOS = (15, 0)  # the Metal engine: libfermion_n2.dylib minos 15.0; fermion_n2_m32.metallib (Metal 3.2) below macOS 26
MIN_MACOS_METAL4 = (26, 0)  # fermion_n2.metallib (Metal 4 tensor ops: faster prefill on M5, drafts up to 16 tokens)


def macos_version() -> tuple:
    """(major, minor) of macOS, or () when unknown. Asks sw_vers when Python reports the 10.16 compatibility version."""
    v = platform.mac_ver()[0] or ""
    if not v or v.startswith("10.16"):
        try:
            import subprocess

            v = subprocess.run(["sw_vers", "-productVersion"], capture_output=True, text=True, timeout=5).stdout.strip()
        except Exception:
            return ()
    try:
        parts = [int(x) for x in v.split(".")[:2]]
    except ValueError:
        return ()
    return tuple(parts + [0] * (2 - len(parts)))


def macos_version_problem():
    """One line when this Mac's macOS is too old for the Neutrino-2 Metal engine, else None."""
    if not IS_APPLE_SILICON:
        return None
    v = macos_version()
    if not v or v >= MIN_MACOS:
        return None
    return (f"[Neutrino-2] Neutrino-2 on the Mac needs macOS {MIN_MACOS[0]} or later (you have {v[0]}.{v[1]}). "
            "Update in System Settings > General > Software Update.")


def engine_kind() -> str:
    """'metal', 'cuda', or raise SystemExit with a clear reason."""
    if IS_APPLE_SILICON:
        problem = macos_version_problem()
        if problem:
            raise SystemExit(problem)
        return "metal"
    if (sys.platform.startswith("linux") or sys.platform == "win32") and platform.machine().lower() in ("x86_64", "amd64"):
        problem = torch_load_problem()
        if problem:
            raise SystemExit(problem)
        try:
            from ._gpu import backend as _b  # noqa: F401
            from ._gpu import _model as _m  # noqa: F401
        except ImportError:
            raise SystemExit(
                "[Neutrino-2] This install has no NVIDIA runtime for this Python. " + UNSUPPORTED_MSG
                + " Upgrade with: pip install -U fermion-research"
            )
        info = _b.probe()
        if not info.get("ok"):
            cc = str(info.get("compute_capability") or "0.0")
            try:
                new_enough = tuple(int(x) for x in cc.split(".")[:2]) >= (7, 5)
            except ValueError:
                new_enough = False
            if new_enough and info.get("memory_gb"):
                # the GPU is supported but small: say what this release needs, with the measured numbers
                raise SystemExit(gpu_too_small_message(info.get("name", "This GPU"), float(info["memory_gb"]) * 1e9))
            raise SystemExit(f"[Neutrino-2] {info.get('reason')}. {UNSUPPORTED_MSG}")
        return "cuda"
    raise SystemExit(f"[Neutrino-2] {UNSUPPORTED_MSG}")


def _pid_alive(pid: int) -> bool:
    """Check whether a process id is currently alive without risking killing it on Windows."""
    import os

    if pid <= 0:
        return False
    if sys.platform == "win32":
        import ctypes
        from ctypes import wintypes

        PROCESS_QUERY_LIMITED_INFORMATION = 0x1000
        STILL_ACTIVE = 259
        ERROR_ACCESS_DENIED = 5
        kernel32 = ctypes.WinDLL("kernel32", use_last_error=True)
        kernel32.OpenProcess.argtypes = [wintypes.DWORD, wintypes.BOOL, wintypes.DWORD]
        kernel32.OpenProcess.restype = wintypes.HANDLE
        kernel32.GetExitCodeProcess.argtypes = [wintypes.HANDLE, ctypes.POINTER(wintypes.DWORD)]
        kernel32.GetExitCodeProcess.restype = wintypes.BOOL
        kernel32.CloseHandle.argtypes = [wintypes.HANDLE]
        kernel32.CloseHandle.restype = wintypes.BOOL

        handle = kernel32.OpenProcess(PROCESS_QUERY_LIMITED_INFORMATION, False, int(pid))
        if not handle:
            return ctypes.get_last_error() == ERROR_ACCESS_DENIED
        try:
            exit_code = wintypes.DWORD()
            if not kernel32.GetExitCodeProcess(handle, ctypes.byref(exit_code)):
                return False
            return int(exit_code.value) == STILL_ACTIVE
        finally:
            kernel32.CloseHandle(handle)
    try:
        os.kill(pid, 0)
        return True
    except OSError:
        return False


def _running_servers() -> list:
    """Neutrino-2 servers on this machine, from the pid files `fermion serve` writes."""
    import json
    import os

    from .brand import STATE_DIR

    found = []
    try:
        metas = sorted(STATE_DIR.glob("server*.json"))
    except OSError:
        return found
    for mp in metas:
        try:
            meta = json.loads(mp.read_text(encoding="utf-8"))
            pid = int(meta.get("pid") or 0)
            if pid <= 0 or pid == os.getpid():
                continue
            if not _pid_alive(pid):
                continue
        except (OSError, ValueError, TypeError):
            continue
        host = str(meta.get("host") or "127.0.0.1")
        if host in ("0.0.0.0", "::"):
            host = "127.0.0.1"
        found.append({"pid": pid, "host": host, "port": int(meta.get("port") or 8000)})
    return found


def gpu_busy_message() -> str:
    """One line for a CUDA out-of-memory while loading: say who holds the GPU and what to do."""
    servers = _running_servers()
    if servers:
        sv = servers[0]
        base = f"http://{sv['host']}:{sv['port']}"
        stop_cmd = f"taskkill /PID {sv['pid']} /F" if sys.platform == "win32" else f"kill {sv['pid']}"
        return (
            f"[Neutrino-2] Not enough free GPU memory to load the model: a Neutrino-2 server is already running "
            f"on this machine (pid {sv['pid']}, {base}/v1). Use it (`collider --base-url {base}/v1`, or open {base}/ "
            f"for the Studio UI), or stop it first (`{stop_cmd}`)."
        )
    free = ""
    try:
        import torch

        f_b, t_b = torch.cuda.mem_get_info()
        free = f" ({f_b / 1e9:.1f} GB free of {t_b / 1e9:.1f} GB)"
    except Exception:
        pass
    return (
        f"[Neutrino-2] Not enough free GPU memory to load the model{free}. Another program is using the GPU "
        "(`nvidia-smi` shows which): stop it, or use a smaller --ctx."
    )


# Free GPU memory Neutrino-2 needs on NVIDIA, measured on an L4 with this release: a fixed part for the model and
# the runtime, plus the cache for --ctx (40 sliding passes x 1024 tokens + 8 global passes x ctx, 4 KiB per token),
# plus room to read a prompt of ordinary length. Long prompts need more (the server answers 413 when they do not fit).
# NVIDIA engine memory plan (measured on an L4 with this release): the model's fixed part (with the input embedding
# kept in host memory when less than 20 GB is free), the sliding-window cache, 32 KiB per context token for the
# full-attention passes, and working room. The engine sizes the context to the free memory itself; these numbers
# drive the messages and `fermion doctor`.
# Measured on an L4 (nvidia-smi, process total including the CUDA context): 8,032 MiB at --ctx 8k and 11,872 MiB at
# 131k with 23.5 GB free; with 8.2 GB free the engine keeps the input embedding in host memory and holds 12K.
GPU_FIXED_BYTES_SMALL = int(6.9e9)
GPU_FIXED_BYTES_LARGE = int(8.0e9)
GPU_SLIDING_BYTES = 40 * 1024 * 4096
GPU_PER_TOKEN_BYTES = 8 * 4096
# with the 4-bit Fermion-KV cache (--kv auto when BF16 does not fit, compact, balanced): 8 passes x 8 heads x 132 B
GPU_PER_TOKEN_BYTES_4BIT = 8 * 8 * 132
GPU_MIN_CTX = 2048


def _is_turing() -> bool:
    """Turing GPUs (compute capability 7.5: T4, RTX 20xx) run with FP16 projection copies and 0.1 GB more working room."""
    try:
        import torch

        return tuple(torch.cuda.get_device_capability()) < (8, 0)
    except Exception:
        return False


def _plan(free_bytes: float, turing: bool = False):
    """(fixed, working room) the engine plans with: below 20 GB free the embedding stays in host memory."""
    extra = int(0.1e9) if turing else 0
    if free_bytes >= 20e9:
        return GPU_FIXED_BYTES_LARGE, int(2.0e9) + extra
    return GPU_FIXED_BYTES_SMALL, int(0.75e9) + extra


def gpu_bytes_needed(max_seq: int, free_bytes: float = 0.0, turing: bool = False, four_bit: bool = False) -> int:
    fixed, room = _plan(free_bytes, turing)
    per_tok = GPU_PER_TOKEN_BYTES_4BIT if four_bit else GPU_PER_TOKEN_BYTES
    return fixed + GPU_SLIDING_BYTES + per_tok * int(max_seq) + room


def gpu_ctx_that_fits(free_bytes: float, turing: bool = False, four_bit: bool = False) -> int:
    """Largest context (tokens, multiple of 1024) the engine can hold in this much free GPU memory."""
    fixed, reserve = _plan(free_bytes, turing)
    room = free_bytes - fixed - GPU_SLIDING_BYTES - reserve
    per_tok = GPU_PER_TOKEN_BYTES_4BIT if four_bit else GPU_PER_TOKEN_BYTES
    return int(max(0, room) // per_tok) // 1024 * 1024


CTX_STEPS = (1048576, 524288, 262144, 131072, 65536, 32768, 16384, 8192)


def _gb(n_bytes: float) -> str:
    return f"{n_bytes / 1e9:.1f} GB"


def needs_summary() -> str:
    return (f"about {_gb(gpu_bytes_needed(GPU_MIN_CTX))} of free GPU memory for a 2K context, "
            f"{_gb(gpu_bytes_needed(32768))} for 32K")


def gpu_too_small_message(name: str, total_bytes: float) -> str:
    return (
        f"[Neutrino-2] {name} has {_gb(total_bytes)} of GPU memory; Neutrino-2 needs a GPU with at least 8 GB. Its weights "
        f"are 4.8 GB, and the NVIDIA engine needs {needs_summary()} (the context is sized to the free memory)."
    )


def _ctx_label(n: int) -> str:
    return {8192: "8k", 16384: "16k", 32768: "32k", 65536: "65k", 131072: "131k", 262144: "256k",
            524288: "512k", 1048576: "1M"}.get(int(n), str(n))


def gpu_memory_preflight(max_seq: int) -> None:
    """Before loading on NVIDIA: stop with one line only when not even a 2K context fits. The engine itself sizes the
    context to the free memory (and says so when it is smaller than asked)."""
    try:
        import torch

        free_b, total_b = torch.cuda.mem_get_info()
    except Exception:
        return
    need = gpu_bytes_needed(GPU_MIN_CTX, free_b, _is_turing())
    if free_b >= need:
        return
    busy = _running_servers()
    if busy:
        sv = busy[0]
        hint = (f" A Neutrino-2 server is already running on this machine (pid {sv['pid']}, "
                f"http://{sv['host']}:{sv['port']}/v1): use it, or stop it first.")
    else:
        hint = " Stop other programs using the GPU (`nvidia-smi` shows them), or use a GPU with more memory."
    raise SystemExit(
        f"[Neutrino-2] Not enough free GPU memory: Neutrino-2 needs about {_gb(need)} free (4.8 GB of weights plus "
        f"working memory and a 2K context) and this GPU has {_gb(free_b)} free of {_gb(total_b)}.{hint}"
    )


def gpu_keep_free_bytes() -> int:
    """GPU memory `fermion serve` leaves free when it picks the number of conversations itself: max(2 GB, 15%)."""
    try:
        import torch

        return int(max(2e9, 0.15 * torch.cuda.mem_get_info()[1]))
    except Exception:
        return int(2e9)


def auto_parallel_plan(max_seq: int):
    """(conversations at once, GPU bytes kept free) for `fermion serve` on NVIDIA when --parallel is not given.
    Slots never shorten the context, and at least max(2 GB, 15% of the GPU) stays free for the desktop, `fermion chat`
    and other programs. At most 4 conversations under 40 GB, 8 at 40-80 GB, 16 above."""
    try:
        import torch

        free_b, total_b = torch.cuda.mem_get_info()
    except Exception:
        return 1, 0
    keep = max(2e9, 0.15 * total_b)
    cap = 4 if total_b < 40e9 else (8 if total_b < 80e9 else 16)
    fixed, room = _plan(free_b, _is_turing())
    per_slot = GPU_PER_TOKEN_BYTES * int(max_seq) + GPU_SLIDING_BYTES
    n = int((free_b - fixed - room - keep) // per_slot)
    return max(1, min(cap, n)), int(keep)


def fit_ctx_to_gpu(max_seq: int, explicit: bool) -> int:
    """Kept for callers: the NVIDIA engine now sizes the context to the free memory itself."""
    return max_seq
