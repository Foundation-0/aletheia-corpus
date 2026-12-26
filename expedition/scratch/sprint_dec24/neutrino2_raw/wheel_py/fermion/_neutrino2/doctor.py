"""`fermion doctor` - fast, non-destructive hardware, binary-only runtime, and weight checks."""
from __future__ import annotations

import ctypes
import json
import os
import platform
import socket
import sys
from pathlib import Path
from typing import Any, Dict, List, Tuple

from .brand import (
    BRAND,
    DEFAULT_HOST,
    DEFAULT_PORT,
    DYLIB_PATH,
    HF_DRAFT_REPO,
    HF_MODEL_REPO,
    METALLIB_PATH,
    MODEL_NAME,
    STUDIO_HTML_PATH,
    TOKENIZER_DIR,
    VERSION,
    detect_chip_name,
)
from .engine import platform_ok, verify_native_asset
from .profiles import (
    DRAFT_MAGICS,
    MODEL_MAGIC,
    check_file_magic,
    resolve_model_path,
    resolve_spec_path,
)

BOLD = "\033[1m"
GREEN = "\033[1;32m"
RED = "\033[1;31m"
RESET = "\033[0m"

FORBIDDEN_SOURCE_EXTS = {".metal", ".mm", ".inl", ".cu", ".cuh", ".cpp", ".cc", ".c", ".h", ".hpp"}


def _audit_package_binary_only() -> List[str]:
    pkg_root = Path(__file__).resolve().parent.parent
    leaks: List[str] = []
    for dirpath, dirnames, filenames in os.walk(pkg_root):
        dirnames[:] = [d for d in dirnames if d not in ("__pycache__", ".git", ".pytest_cache")]
        for fn in filenames:
            if os.path.splitext(fn)[1].lower() in FORBIDDEN_SOURCE_EXTS:
                leaks.append(str((Path(dirpath) / fn).relative_to(pkg_root)))
    return leaks


def _is_port_open(host: str, port: int) -> bool:
    with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as s:
        s.settimeout(0.25)
        return s.connect_ex((host, int(port))) == 0


def run_checks(port: int = DEFAULT_PORT) -> Tuple[bool, List[Dict[str, Any]]]:
    checks: List[Dict[str, Any]] = []

    def add(name: str, ok: bool, detail: str, status: str = ""):
        checks.append({"check": name, "ok": bool(ok), "status": status or ("ok" if ok else "fail"), "detail": detail})

    # 1. Hardware
    sys_name = platform.system()
    arch = platform.machine()
    chip = detect_chip_name() if sys_name == "Darwin" else platform.processor() or arch
    add("hardware", True, f"{sys_name} {arch} · {chip}")
    if platform_ok():
        from .platform_check import MIN_MACOS, macos_version, macos_version_problem

        mv = macos_version()
        problem = macos_version_problem()
        if problem:
            add("macos_version", False, problem.replace("[Neutrino-2] ", ""))
        else:
            add("macos_version", True, f"macOS {'.'.join(map(str, mv)) if mv else '?'} (Neutrino-2 needs {MIN_MACOS[0]} or later)")

    # 2. Neutrino-2 native Metal dylib & metallib (SHA-256 + ABI check, ZERO model load!)
    if platform_ok():
        d_ok, d_detail = verify_native_asset(DYLIB_PATH)
        if d_ok:
            try:
                lib = ctypes.CDLL(str(DYLIB_PATH))
                lib.fv51_phys_footprint.restype = ctypes.c_uint64
                fp_mb = lib.fv51_phys_footprint() / (1024.0 * 1024.0)
                d_ok = fp_mb > 0
                d_detail = f"{d_detail}, ABI ok"
            except Exception as exc:
                d_ok = False
                d_detail = f"load error: {exc}"
        add("neutrino2_dylib", d_ok, d_detail)

        from .engine import select_metallib

        ml = select_metallib()
        m_ok, m_detail = verify_native_asset(ml)
        kind = "Metal 3.2" if ml.name != METALLIB_PATH.name else "Metal 4"
        add("neutrino2_metallib", m_ok, f"{m_detail}; loads the {kind} library")
    else:
        gpu_ok = False
        from .platform_check import torch_load_problem

        _tp = torch_load_problem()
        try:
            if _tp:
                raise RuntimeError(_tp)
            from ._gpu import backend as _gb
            lib_name = "neutrino2_gpu.dll" if sys.platform == "win32" else "libneutrino2_gpu.so"
            so = Path(_gb.__file__).resolve().parent / "native" / lib_name
            info = _gb.probe()
            if not so.is_file():
                add("neutrino2_runtime", False, "NVIDIA runtime library missing; reinstall fermion-research")
            elif info.get("ok"):
                gpu_ok = True
                add("neutrino2_runtime", True, f"{info.get('name')} ({info.get('memory_gb')} GB, compute {info.get('compute_capability')}, CUDA {info.get('cuda')})")
                try:
                    import torch
                    from .platform_check import _is_turing, _running_servers, gpu_bytes_needed, gpu_ctx_that_fits

                    free_b, _t = torch.cuda.mem_get_info()
                    tu = _is_turing()
                    fits = gpu_ctx_that_fits(free_b, tu)
                    fits4 = gpu_ctx_that_fits(free_b, tu, four_bit=True)
                    needs = ", ".join(f"{lbl} {gpu_bytes_needed(n, free_b, tu) / 1e9:.1f} GB "
                                      f"({gpu_bytes_needed(n, free_b, tu, four_bit=True) / 1e9:.1f} GB with the 4-bit cache)"
                                      for lbl, n in (("2K", 2048), ("32K", 32768), ("131K", 131072)))
                    detail = f"{free_b / 1e9:.1f} GB free; free memory needed for a context of {needs}"
                    busy = _running_servers()
                    if fits >= 2048:
                        add("gpu_memory", True, f"{detail} (room now for up to {min(fits, 1048576):,} tokens of context "
                            f"with the BF16 cache, {min(fits4, 1048576):,} with the 4-bit Fermion-KV cache, which "
                            f"--kv auto uses when the BF16 cache does not fit)")
                    elif busy:
                        sv = busy[0]
                        add("gpu_memory", True, f"{detail}; a Neutrino-2 server is using the GPU now "
                            f"(pid {sv['pid']}, http://{sv['host']}:{sv['port']}/v1)")
                    else:
                        add("gpu_memory", False, f"{detail}: not enough free GPU memory for Neutrino-2 right now")
                except Exception:
                    pass
            else:
                reason = info.get("reason")
                cc = str(info.get("compute_capability") or "0.0")
                try:
                    new_enough = tuple(int(x) for x in cc.split(".")[:2]) >= (7, 5)
                except ValueError:
                    new_enough = False
                if new_enough and info.get("memory_gb"):
                    from .platform_check import gpu_too_small_message
                    reason = gpu_too_small_message(info.get("name", "This GPU"), float(info["memory_gb"]) * 1e9)
                    reason = reason.replace("[Neutrino-2] ", "").rstrip(".")
                add("neutrino2_runtime", True, f"not available: {reason} (speech models still work)", status="unavailable")
        except RuntimeError as exc:  # PyTorch cannot run Neutrino-2 here (Windows DLLs, CPU-only build): say what to do
            add("neutrino2_runtime", False, str(exc).replace("[Neutrino-2] ", ""))
        except ImportError:
            add("neutrino2_runtime", True, "not available on this platform; Neutrino-2 runs on Apple silicon Macs, Linux x86_64, and Windows x64 with an NVIDIA GPU (speech models still work)", status="unavailable")

    # 3. Binary-only IP hygiene check
    leaks = _audit_package_binary_only()
    add(
        "package_files",
        len(leaks) == 0,
        "package files complete" if not leaks else f"unexpected files: {leaks}",
    )

    # 4. Tokenizer & Jinja2
    tok_files_ok = all((TOKENIZER_DIR / f).exists() for f in ("tokenizer.json", "chat_template.jinja", "config.json"))
    tok_api_ok = tok_files_ok
    tok_detail = "bundled Neutrino-2 tokenizer + jinja2 ready" if tok_files_ok else f"incomplete: {TOKENIZER_DIR}"
    if tok_files_ok:
        try:
            import jinja2  # noqa: F401
            import tokenizers as _tok_mod

            if not hasattr(_tok_mod.Tokenizer, "encode"):
                tok_api_ok = False
                tok_detail = f"incompatible tokenizers {getattr(_tok_mod, '__version__', '?')}"
        except Exception as exc:
            tok_api_ok = False
            tok_detail = f"dependency missing: {exc}"
    add("tokenizer", tok_api_ok, tok_detail)

    # 5. Studio Web UI
    ui_ok = STUDIO_HTML_PATH.is_file() and STUDIO_HTML_PATH.stat().st_size > 10_000
    add("studio_ui", ui_ok, f"{STUDIO_HTML_PATH.name} ({STUDIO_HTML_PATH.stat().st_size // 1024} KB)" if ui_ok else "missing studio.html")

    # 6. Local Neutrino-2 weights (non-destructive, never downloads or maps GPU)
    mp = resolve_model_path()
    m_ok = mp is not None and check_file_magic(mp, MODEL_MAGIC)
    if m_ok and mp is not None:
        m_gb = mp.stat().st_size / 1e9
        add("neutrino2_weights", True, f"{MODEL_NAME} ({m_gb:.2f} GB, verified)")
    else:
        add("neutrino2_weights", True, f"not cached locally (auto-downloads from {HF_MODEL_REPO} on first run)")

    sp = resolve_spec_path()
    s_ok = sp is not None and check_file_magic(sp, DRAFT_MAGICS)
    if s_ok and sp is not None:
        s_mb = sp.stat().st_size / (1024 * 1024)
        from .profiles import draft_head_label

        add("draft_head", True, f"speculative decoding draft head {draft_head_label(sp)} ({sp.name}, {s_mb:.1f} MB, verified)")
    else:
        add("draft_head", True, f"optional; auto-downloads from {HF_DRAFT_REPO} on first run")

    # 7. Phonon speech runtime summary
    try:
        from fermion._speech import backends

        sp_desc = backends.describe()
        if sp_desc.get("available"):
            add("speech_runtime", True, f"ready ({sp_desc.get('engine', 'default')} engine)")
        else:
            add("speech_runtime", True, f"optional: {sp_desc.get('why_not', 'unavailable')}")
    except Exception as exc:
        add("speech_runtime", True, f"speech check skipped ({exc})")

    # 8. Port state
    if _is_port_open(DEFAULT_HOST, port):
        add("server_port", True, f"port {port} active")
    else:
        add("server_port", True, f"port {port} available (idle)")

    return all(c["ok"] for c in checks), checks


def add_parser(sub, common) -> None:
    p = sub.add_parser("doctor", help="check the machine, the bundled runtime and the weights on disk")
    p.add_argument("--port", type=int, default=DEFAULT_PORT, help=f"Server port to probe (default: {DEFAULT_PORT})")
    p.add_argument("--json", action="store_true", help="machine-readable JSON output")


def run_early(args) -> int:
    port = int(getattr(args, "port", DEFAULT_PORT) or DEFAULT_PORT)
    all_ok, checks = run_checks(port=port)
    if getattr(args, "json", False):
        print(json.dumps({"ok": all_ok, "package": "fermion-research", "version": VERSION, "checks": checks}, indent=2))
        return 0 if all_ok else 1

    color = sys.stdout.isatty() and not os.environ.get("NO_COLOR")
    b, g, r, z = (BOLD, GREEN, RED, RESET) if color else ("", "", "", "")
    print(f"\n{b}Fermion Doctor v{VERSION}{z}")
    for c in checks:
        if c.get("status") == "unavailable":
            icon = "-"
        else:
            icon = f"{g}✓{z}" if c["ok"] else f"{r}✗{z}"
        print(f"  {icon} {c['check']:20s} {c['detail']}")
    print()
    return 0 if all_ok else 1


def run(args, kind, path) -> int:  # pragma: no cover
    return run_early(args)
