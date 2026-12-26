"""`fermion studio neutrino-2` - launch local OpenAI API server and open Studio Web UI."""
from __future__ import annotations

import argparse
import json
import os
import signal
import socket
import subprocess
import sys
import time
import webbrowser
from pathlib import Path
from typing import Optional

from .brand import (
    BRAND,
    BRAND_NAME,
    DEFAULT_HOST,
    DEFAULT_PORT,
    LOG_FILE,
    META_FILE,
    MODEL_NAME,
    ORG_NAME,
    PID_FILE,
    STATE_DIR,
)
from .profiles import (
    KV_PUBLIC_CHOICES,
    fmt_ctx_k,
    fmt_spec_display,
    kv_display_label,
    kv_public_alias,
    resolve_effective_kv_and_ctx,
)

BOLD = "\033[1m"
DIM = "\033[2m"
GREEN = "\033[1;32m"
CYAN = "\033[1;36m"
YELLOW = "\033[1;33m"
RED = "\033[1;31m"
RESET = "\033[0m"


def _http_json(host: str, port: int, path: str, timeout: float = 1.5) -> Optional[dict]:
    s = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
    s.settimeout(timeout)
    try:
        s.connect((host, int(port)))
        req = (
            f"GET {path} HTTP/1.1\r\n"
            f"Host: {host}:{int(port)}\r\n"
            "Accept: application/json\r\n"
            "Connection: close\r\n\r\n"
        )
        s.sendall(req.encode("ascii"))
        chunks: list[bytes] = []
        while True:
            buf = s.recv(65536)
            if not buf:
                break
            chunks.append(buf)
        raw = b"".join(chunks)
        sep = raw.find(b"\r\n\r\n")
        if sep == -1:
            return None
        first_line = raw[:sep].split(b"\r\n", 1)[0].decode("ascii", errors="ignore")
        if " 200 " not in first_line:
            return None
        return json.loads(raw[sep + 4:].decode("utf-8"))
    except Exception:
        return None
    finally:
        try:
            s.close()
        except Exception:
            pass


def _is_port_open(host: str, port: int) -> bool:
    with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as s:
        s.settimeout(0.25)
        return s.connect_ex((host, int(port))) == 0


def _pid_file(port: int) -> Path:
    return PID_FILE if int(port) == int(DEFAULT_PORT) else (STATE_DIR / f"server_{int(port)}.pid")


def _meta_file(port: int) -> Path:
    return META_FILE if int(port) == int(DEFAULT_PORT) else (STATE_DIR / f"server_{int(port)}.meta.json")


def _log_file(port: int) -> Path:
    return LOG_FILE if int(port) == int(DEFAULT_PORT) else (STATE_DIR / f"server_{int(port)}.log")


def _stop_studio_server(host: str, port: int) -> bool:
    pf = _pid_file(port)
    mf = _meta_file(port)
    pid: Optional[int] = None
    if pf.exists():
        try:
            pid = int(pf.read_text(encoding="utf-8").strip())
        except Exception:
            pid = None
    if not pid:
        st = _http_json(host, port, "/api/status", timeout=0.6)
        if st and st.get("pid"):
            pid = int(st["pid"])
    if not pid:
        pf.unlink(missing_ok=True)
        mf.unlink(missing_ok=True)
        print(f"[{BRAND}] Studio server is not running on port {port}.")
        return True
    try:
        os.kill(pid, signal.SIGTERM)
    except (OSError, SystemError):
        pass
    deadline = time.time() + 1.5
    while time.time() < deadline and _is_port_open(host, port):
        time.sleep(0.05)
    if sys.platform == "win32" and _is_port_open(host, port):
        try:
            subprocess.run(
                ["taskkill", "/PID", str(pid), "/T", "/F"],
                stdout=subprocess.DEVNULL,
                stderr=subprocess.DEVNULL,
                timeout=5.0,
            )
        except Exception:
            pass
        deadline = time.time() + 2.0
        while time.time() < deadline and _is_port_open(host, port):
            time.sleep(0.05)
    pf.unlink(missing_ok=True)
    mf.unlink(missing_ok=True)
    closed = not _is_port_open(host, port)
    if closed:
        print(f"{GREEN}✓{RESET} {BRAND_NAME} stopped cleanly (PID {pid}, port {port} closed).")
    else:
        print(f"{RED}✗{RESET} Port {port} is still open after signaling PID {pid}.", file=sys.stderr)
    return closed


def _print_studio_card(st: dict, host: str, port: int) -> None:
    ctx_k = fmt_ctx_k(st.get("max_seq", 32768))
    phys_gb = float(st.get("phys_footprint_gb", st.get("resident_gb", 0.0)))
    kv_lbl = st.get("kv_label", "Fermion-KV (Balanced)")
    kv_mb = float(st.get("kv_mb", 0.0))
    spec_disp = fmt_spec_display(st.get("spec_label", "off"))
    print(f"\n{BOLD}╭─ {BRAND_NAME} · {MODEL_NAME} ({ORG_NAME}) ─────────────────────────╮{RESET}")
    print(f"  {GREEN}● READY{RESET}   PID {st.get('pid')}")
    print(f"  Studio UI : {CYAN}http://{host}:{port}/{RESET}")
    print(f"  OpenAI API: {CYAN}http://{host}:{port}/v1{RESET}")
    print(f"  Memory    : {BOLD}{phys_gb:.2f} GB{RESET} physical RAM  (KV: {kv_lbl} · {kv_mb:.1f} MB · {ctx_k} ctx)")
    print(f"  Drafting  : {BOLD}{spec_disp}{RESET}")
    print(f"  Stop      : {DIM}{BRAND} studio --stop --port {port}{RESET}")
    print(f"  Logs      : {DIM}{_log_file(port)}{RESET}")
    print(f"{BOLD}╰──────────────────────────────────────────────────────────────────────╯{RESET}\n")


def add_parser(sub, common) -> None:
    p = sub.add_parser(
        "studio",
        help="launch the local Neutrino-2 server and open the browser Studio UI",
    )
    p.add_argument(
        "model_pos",
        nargs="?",
        default="neutrino-2",
        metavar="MODEL",
        help="model to launch in Studio UI (default: neutrino-2)",
    )
    p.add_argument("--kv", default=None, choices=list(KV_PUBLIC_CHOICES),
                   help="KV cache mode: auto (default; Apple silicon: Balanced for 32K/65K, Compact at 131K), compact (Fermion-KV Compact), "
                        "balanced (Fermion-KV Balanced), fp16 (standard uncompressed FP16); NVIDIA GPUs: auto picks BF16 or the 4-bit Fermion-KV cache by what fits GPU memory (the context, then more conversations at once), compact and balanced always use the 4-bit cache, fp16 keeps BF16")
    p.add_argument("--kv-mode", default=None, help=argparse.SUPPRESS)
    p.add_argument("--ctx", default=None, help="Context window: 32k (default), 65k, 131k, or token count")
    p.add_argument("--no-spec", action="store_true", help="Disable speculative decoding")
    p.add_argument("--force-spec", action="store_true", help=argparse.SUPPRESS)
    p.add_argument("--kv-blk-skip", action="store_true", help="Enable block-skip acceleration for 131K context")
    p.add_argument("--host", default=DEFAULT_HOST, help=f"Bind address (default: {DEFAULT_HOST})")
    p.add_argument("--port", type=int, default=DEFAULT_PORT, help=f"Local server port (default: {DEFAULT_PORT})")
    p.add_argument("--effort", default="medium", choices=["none", "low", "medium", "high", "xhigh"], help="Default reasoning effort (default: medium)")
    p.add_argument("--temperature", type=float, default=0.6, help="Default sampling temperature (default: 0.6)")
    p.add_argument("--spec", default=None, help="Override path to the draft head weights")
    p.add_argument("--adapter", default=None, help="Path to portable .fadapt LoRA adapter")
    p.add_argument("--no-open", action="store_true", help="Do not open Studio UI in the default browser")
    p.add_argument("--restart", action="store_true", help="Restart Studio server if already running")
    p.add_argument("--foreground", action="store_true", help="Run server in the foreground instead of daemonizing")
    p.add_argument("--stop", action="store_true", help="Stop a running Studio server on --port")


def run_early(args) -> int:
    host = getattr(args, "host", DEFAULT_HOST) or DEFAULT_HOST
    port = int(getattr(args, "port", DEFAULT_PORT) or DEFAULT_PORT)

    if getattr(args, "stop", False):
        return 0 if _stop_studio_server(host, port) else 1

    model_spec = getattr(args, "model_pos", None) or "neutrino-2"
    from fermion import _catalog

    if not _catalog.is_neutrino2(model_spec):
        print(
            f"[{BRAND}] studio currently supports Neutrino-2 (`{BRAND} studio neutrino-2`). "
            f"For other models, use `{BRAND} serve {model_spec}`.",
            file=sys.stderr,
        )
        return 2

    from .platform_check import engine_kind
    engine_kind()

    try:
        eff_kv, eff_seq = resolve_effective_kv_and_ctx(
            kv_arg=getattr(args, "kv", None),
            kv_mode_hidden=getattr(args, "kv_mode", None),
            ctx_arg=getattr(args, "ctx", None),
        )
    except ValueError as exc:
        print(f"[{BRAND}] {exc}", file=sys.stderr)
        return 2

    if getattr(args, "foreground", False):
        args.model = model_spec
        if not getattr(args, "no_open", False):
            url = f"http://{host}:{port}/"
            import threading

            def _open_when_ready():
                for _ in range(400):
                    if _http_json(host, port, "/api/status", timeout=0.4):
                        try:
                            webbrowser.open(url)
                        except Exception:
                            pass
                        return
                    time.sleep(0.15)

            threading.Thread(target=_open_when_ready, daemon=True).start()
        from .server import serve_cli

        serve_cli(args)
        return 0

    st = _http_json(host, port, "/api/status", timeout=1.0)
    if st and getattr(args, "restart", False):
        _stop_studio_server(host, port)
        st = None

    if not st:
        if _is_port_open(host, port):
            print(f"{RED}✗{RESET} Port {port} is already occupied. Pass --port <PORT>.", file=sys.stderr)
            return 1

        STATE_DIR.mkdir(parents=True, exist_ok=True)
        cmd = [
            sys.executable, "-u", "-m", "fermion.cli", "serve", model_spec,
            "--host", host,
            "--port", str(port),
            "--kv", kv_public_alias(eff_kv) if getattr(args, "kv_mode", None) is None else str(eff_kv),
            "--ctx", str(eff_seq),
            "--effort", str(getattr(args, "effort", "medium") or "medium"),
            "--temperature", str(float(getattr(args, "temperature", 0.6) or 0.6)),
        ]
        if getattr(args, "kv_mode", None) is not None and getattr(args, "kv", None) is None:
            cmd = [c for c in cmd]
            idx = cmd.index("--kv")
            cmd[idx] = "--kv-mode"
            cmd[idx + 1] = str(args.kv_mode)
        if getattr(args, "no_spec", False):
            cmd.append("--no-spec")
        if getattr(args, "force_spec", False):
            cmd.append("--force-spec")
        if getattr(args, "kv_blk_skip", False):
            cmd.append("--kv-blk-skip")
        if getattr(args, "spec", None):
            cmd.extend(["--spec", str(args.spec)])
        if getattr(args, "adapter", None):
            cmd.extend(["--adapter", str(args.adapter)])

        lf = _log_file(port)
        log_fp = lf.open("wb")
        popen_kw = dict(
            stdin=subprocess.DEVNULL,
            stdout=log_fp,
            stderr=subprocess.STDOUT,
            start_new_session=(os.name == "posix"),
        )
        if sys.platform == "win32":
            popen_kw["creationflags"] = (
                getattr(subprocess, "CREATE_NEW_PROCESS_GROUP", 0)
                | getattr(subprocess, "DETACHED_PROCESS", 0)
            )
        proc = subprocess.Popen(cmd, **popen_kw)
        log_fp.close()

        kv_disp = kv_display_label(eff_kv, bool(getattr(args, "kv_blk_skip", False)))
        from .platform_check import IS_APPLE_SILICON as _mac
        if not _mac:
            # NVIDIA: the label of the --kv choice (BF16 / 4-bit), not the Mac cache's
            kv_disp = kv_display_label(str(getattr(args, "kv", None) or "auto"))
        print(
            f"{CYAN}⚡{RESET} Starting {BOLD}{BRAND_NAME}{RESET} "
            f"({MODEL_NAME} · {kv_disp} · {fmt_ctx_k(eff_seq)} ctx)…",
            flush=True,
        )
        t0 = time.time()
        deadline = t0 + 180.0
        hinted = False
        while time.time() < deadline:
            if proc.poll() is not None:
                break
            st = _http_json(host, port, "/api/status", timeout=0.5)
            if st and st.get("status") == "ok":
                break
            if not hinted and (time.time() - t0) >= 6.0:
                print(
                    f"  {DIM}Loading weights (first launch takes a few seconds)…{RESET}",
                    flush=True,
                )
                hinted = True
            time.sleep(0.1)

        if not st:
            print(f"{RED}✗{RESET} {BRAND_NAME} failed to start (exit={proc.poll()}). Recent log:", file=sys.stderr)
            try:
                for ln in lf.read_text(encoding="utf-8", errors="replace").splitlines()[-20:]:
                    print(f"  {DIM}{ln}{RESET}", file=sys.stderr)
            except Exception:
                pass
            return 1
    else:
        print(f"{GREEN}✓{RESET} {BRAND_NAME} is already running on port {port} (reusing active instance).", flush=True)

    _print_studio_card(st, host, port)

    if not getattr(args, "no_open", False):
        url = f"http://{host}:{port}/"
        try:
            if sys.platform == "darwin":
                subprocess.Popen(["open", url], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
            elif sys.platform == "win32":
                try:
                    os.startfile(url)
                except Exception:
                    webbrowser.open(url)
            else:
                webbrowser.open(url)
        except Exception:
            pass
    return 0


def run(args, kind, path) -> int:  # pragma: no cover
    return run_early(args)
