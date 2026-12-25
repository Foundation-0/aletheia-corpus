"""Interactive terminal chat REPL for `fermion chat neutrino-2`."""
from __future__ import annotations

import os
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Optional

from .brand import (
    BRAND,
    CHAT_SYSTEM_PROMPT,
    MODEL_NAME,
    ORG_NAME,
    TOKENIZER_DIR,
    TUI_GOODBYE,
    TUI_ICON,
    VERSION,
    detect_chip_name,
)
from .profiles import (
    ensure_weights,
    fmt_ctx_k,
    fmt_spec_display,
    resolve_effective_kv_and_ctx,
)

BOLD = "\033[1m"
DIM = "\033[2m"
CYAN = "\033[1;36m"
GREEN = "\033[1;32m"
YELLOW = "\033[1;33m"
RED = "\033[1;31m"
RESET = "\033[0m"


def _use_color(stream=None) -> bool:
    s = stream or sys.stdout
    return bool(getattr(s, "isatty", lambda: False)()) and not os.environ.get("NO_COLOR")


def _c(code: str, text: str, color: bool) -> str:
    return f"{code}{text}{RESET}" if color else text


def _read_pasted_lines(first: str, wait_s: float = 0.03) -> str:
    """Join the lines of a multi-line paste (they arrive in one burst) into one message."""
    import select

    lines = [first]
    try:
        while True:
            r, _, _ = select.select([sys.stdin], [], [], wait_s)
            if not r:
                break
            lines.append(input(""))
    except (EOFError, OSError, ValueError):
        pass
    return "\n".join(lines)


def _stream_turn_inprocess(
    rt,
    messages: List[Dict[str, Any]],
    *,
    effort: str,
    temperature: float,
    top_p: float,
    max_tokens: int,
    show_thinking: bool,
    color: bool,
) -> tuple[str, dict]:
    """Stream one turn directly through `ColliderRuntime` with zero HTTP/port overhead."""
    from .runtime import default_thinking_budget

    prompt_ids, sys_prefix_len = rt.tok.encode_messages_with_prefix(
        messages, reasoning_effort=effort, tools=None
    )
    if len(prompt_ids) >= rt.max_seq:
        raise RuntimeError(f"Prompt length {len(prompt_ids)} exceeds context window {rt.max_seq}.")
    eff_max = max(1, min(int(max_tokens), rt.max_seq - len(prompt_ids)))
    eff_budget = default_thinking_budget(eff_max, effort)

    mode = "init"
    pending = ""
    content_parts: List[str] = []
    in_think = False
    started_content = False
    t_req = time.perf_counter()
    first_tok_t: Optional[float] = None
    last_st: dict = {}

    markers = [
        ("<|content_thinking|>", "START_TH"),
        ("<|content_text|>", "START_TX"),
        ("<|message_model|>", "START_HDR"),
        ("<|end_message|>", "END_MSG"),
        ("<|content_model_end_sampling|>", "DROP"),
        ("<|end_turn|>", "DROP"),
    ]

    def on_th(txt: str):
        nonlocal in_think, first_tok_t
        if first_tok_t is None:
            first_tok_t = time.perf_counter()
        if not show_thinking or not txt:
            return
        if not in_think:
            sys.stdout.write(_c(DIM, "  [thinking] ", color))
            in_think = True
        sys.stdout.write(_c(DIM, txt, color))
        sys.stdout.flush()

    def on_ct(txt: str):
        nonlocal in_think, started_content, first_tok_t
        if not txt:
            return
        if first_tok_t is None:
            first_tok_t = time.perf_counter()
        if in_think:
            sys.stdout.write("\n")
            in_think = False
        started_content = True
        content_parts.append(txt)
        sys.stdout.write(txt)
        sys.stdout.flush()

    def flush_chunk(s: str, final: bool = False):
        nonlocal mode, pending
        buf = pending + s
        pending = ""
        while buf:
            if not final:
                lt = buf.rfind("<|")
                if lt != -1 and "|>" not in buf[lt:]:
                    pending = buf[lt:]
                    buf = buf[:lt]
                    if not buf:
                        break
            hit_pos, hit_tag, hit_act = None, None, None
            for tag, act in markers:
                idx = buf.find(tag)
                if idx != -1 and (hit_pos is None or idx < hit_pos):
                    hit_pos, hit_tag, hit_act = idx, tag, act
            if hit_pos is None:
                if mode == "think":
                    on_th(buf)
                elif mode in ("text", "init"):
                    on_ct(buf)
                break
            pre = buf[:hit_pos]
            if pre:
                if mode == "think":
                    on_th(pre)
                elif mode in ("text", "init"):
                    on_ct(pre)
            buf = buf[hit_pos + len(hit_tag):]
            if hit_act == "START_TH":
                mode = "think"
            elif hit_act == "START_TX":
                mode = "text"
            elif hit_act in ("START_HDR", "END_MSG"):
                mode = "header"

    from .server import RepeatGuard
    guard = RepeatGuard()
    n_seen, text_so_far = 0, ""
    for _, delta, st in rt.generate_stream(
        prompt_ids, eff_max, float(temperature), float(top_p), eff_budget, sys_prefix_len=sys_prefix_len
    ):
        last_st = st
        flush_chunk(delta, final=False)
        if len(content_parts) != n_seen:
            text_so_far += "".join(content_parts[n_seen:])
            n_seen = len(content_parts)
            if guard.looping(text_so_far):
                break  # the answer fell into a loop: stop it
    flush_chunk("", final=True)

    if in_think and not started_content:
        sys.stdout.write("\n")
    full_content = "".join(content_parts)
    if full_content and not full_content.endswith("\n"):
        sys.stdout.write("\n")
    sys.stdout.flush()

    ttft_s = round((first_tok_t - t_req), 3) if first_tok_t is not None else round(time.perf_counter() - t_req, 3)
    last_st = dict(last_st)
    last_st["ttft_s"] = ttft_s
    return full_content, last_st


def _find_running_server(args) -> Optional[dict]:
    """A Neutrino-2 server already running on this machine that `fermion chat` can use instead of loading the model
    again (a second copy may not fit in GPU memory). Only with the default model and no adapter/draft override;
    FERMION_CHAT_LOCAL=1 always loads in-process."""
    import json
    import urllib.request

    if os.environ.get("FERMION_CHAT_LOCAL") == "1" or getattr(args, "adapter", None) or getattr(args, "spec", None):
        return None
    model_spec = getattr(args, "model", None)
    if model_spec and Path(str(model_spec)).expanduser().is_file():
        return None
    try:
        from .platform_check import _running_servers
        servers = _running_servers()
    except Exception:
        return None
    for sv in servers:
        base = f"http://{sv['host']}:{sv['port']}"
        try:
            with urllib.request.urlopen(base + "/health", timeout=3) as r:
                h = json.loads(r.read().decode("utf-8"))
        except Exception:
            continue
        if h.get("status") == "ok" and str(h.get("model", "")).startswith("neutrino-2") and not h.get("auth_required"):
            return {"base": base, "pid": sv["pid"], "health": h}
    return None


class _ServerEngine:
    def __init__(self, h: dict):
        self.gpu_name = h.get("gpu_name")
        self._h = h

    def kv_label(self) -> str:
        return str(self._h.get("kv_label") or "BF16 (GPU)")

    def phys_footprint_gb(self) -> float:
        return float(self._h.get("gpu_memory_used_gb") or self._h.get("phys_footprint_gb") or 0.0)


class _ServerRuntime:
    """Stand-in for ColliderRuntime when `fermion chat` talks to a running server: the server keeps the prompt cache."""

    def __init__(self, sv: dict):
        self.base = sv["base"]
        self.pid = sv["pid"]
        self.engine = _ServerEngine(sv["health"])
        self.max_seq = int(sv["health"].get("max_seq") or 32768)
        self._cached_ids: list = []
        self._spec = str(sv["health"].get("spec_label") or "off")
        self.last_stats: dict = {}   # the server's numbers for the last turn (prompt, cached and answer tokens)

    def status_line(self) -> str:
        """For /status: the running server's own numbers (its prompt cache lives there, not in this process)."""
        import json
        import urllib.request

        h: dict = {}
        try:
            with urllib.request.urlopen(self.base + "/api/status", timeout=3) as r:
                h = json.loads(r.read().decode("utf-8"))
        except Exception:
            pass
        st = self.last_stats or {}
        parts = [f"attached to the server at {self.base} (pid {self.pid})"]
        kv = h.get("kv_label") or h.get("kv") or self.engine.kv_label()
        if kv:
            parts.append(str(kv))
        if st:
            used = int(st.get("prompt_tokens") or 0) + int(st.get("completion_tokens") or 0)
            parts.append(f"context {used:,}/{self.max_seq:,} tok after the last turn "
                         f"({int(st.get('cached_tokens') or 0):,} of its {int(st.get('prompt_tokens') or 0):,} prompt tokens from the cache)")
        else:
            parts.append(f"context 0/{self.max_seq:,} tok (no turn yet)")
        gb = h.get("resident_gb")
        if gb:
            parts.append(f"server GPU memory={float(gb):.2f} GB")
        return " · ".join(parts)

    def active_spec_label(self) -> str:
        return self._spec

    def reset_cache(self) -> None:
        pass

    def close(self) -> None:
        pass


def _stream_turn_server(
    rt: "_ServerRuntime",
    messages: List[Dict[str, Any]],
    *,
    effort: str,
    temperature: float,
    top_p: float,
    max_tokens: int,
    show_thinking: bool,
    color: bool,
) -> tuple[str, dict]:
    """Stream one turn through the running server's OpenAI API."""
    import json
    import urllib.request

    body = {"model": "neutrino-2", "messages": messages, "stream": True, "reasoning_effort": effort,
            "temperature": float(temperature), "top_p": float(top_p), "max_tokens": int(max_tokens)}
    req = urllib.request.Request(rt.base + "/v1/chat/completions", json.dumps(body).encode("utf-8"),
                                 {"Content-Type": "application/json"})
    parts: List[str] = []
    in_think = False
    st: dict = {}
    t0 = time.perf_counter()
    first: Optional[float] = None
    with urllib.request.urlopen(req, timeout=3600) as resp:
        for raw in resp:
            line = raw.decode("utf-8", errors="replace").strip()
            if not line.startswith("data:"):
                continue
            data = line[5:].strip()
            if data == "[DONE]":
                break
            try:
                ev = json.loads(data)
            except ValueError:
                continue
            if isinstance(ev.get("error"), dict):
                raise RuntimeError(ev["error"].get("message") or "server error")
            if ev.get("fermion_stats"):
                st = dict(ev["fermion_stats"])
            for ch in ev.get("choices") or []:
                d = ch.get("delta") or {}
                th = d.get("reasoning_content") or d.get("reasoning")
                if th:
                    first = first or time.perf_counter()
                    if show_thinking:
                        if not in_think:
                            sys.stdout.write(_c(DIM, "  [thinking] ", color)); in_think = True
                        sys.stdout.write(_c(DIM, th, color)); sys.stdout.flush()
                txt = d.get("content")
                if txt:
                    first = first or time.perf_counter()
                    if in_think:
                        sys.stdout.write("\n"); in_think = False
                    parts.append(txt)
                    sys.stdout.write(txt); sys.stdout.flush()
    sys.stdout.write("\n"); sys.stdout.flush()
    st.setdefault("ttft_s", (first or time.perf_counter()) - t0)
    rt.last_stats = dict(st)
    return "".join(parts), st


def run_cli_chat(args) -> int:
    """Entry point invoked by `fermion chat neutrino-2`."""
    from .runtime import ColliderRuntime

    try:
        kv_mode, max_seq = resolve_effective_kv_and_ctx(
            kv_arg=getattr(args, "kv", None),
            kv_mode_hidden=getattr(args, "kv_mode", None),
            ctx_arg=getattr(args, "ctx", None),
        )
    except ValueError as exc:
        raise SystemExit(f"[{BRAND}] {exc}")

    from .platform_check import engine_kind, fit_ctx_to_gpu
    server = _find_running_server(args)
    if server is not None:
        print(f"[{BRAND}] Using the Neutrino-2 server already running at {server['base']}/v1 (pid {server['pid']}).", flush=True)
        return _chat_loop(args, _ServerRuntime(server), _stream_turn_server)
    if engine_kind() == "cuda":
        max_seq = fit_ctx_to_gpu(max_seq, explicit=bool(getattr(args, "ctx", None)))
    model_spec = getattr(args, "model", None)
    model_override = model_spec if (model_spec and Path(str(model_spec)).expanduser().is_file()) else None
    no_spec = bool(getattr(args, "no_spec", False))
    spec_override = getattr(args, "spec", None)

    model_p, spec_p = ensure_weights(
        model_override=model_override,
        spec_override=spec_override,
        need_spec=(not no_spec),
        auto_download=True,
    )

    rt = ColliderRuntime(
        model_path=model_p,
        tok_dir=TOKENIZER_DIR,
        max_seq=max_seq,
        spec_path=spec_p,
        enable_spec=(not no_spec),
        force_spec=bool(getattr(args, "force_spec", False)),
        spec_mode="tree",
        kv_mode=kv_mode,
        kv_blk_skip=bool(getattr(args, "kv_blk_skip", False)),
        adapter_path=Path(args.adapter).expanduser().resolve() if getattr(args, "adapter", None) else None,
        quiet=True,
    )

    return _chat_loop(args, rt, _stream_turn_inprocess)

def _chat_loop(args, rt, turn_fn) -> int:
    """The chat REPL, over an in-process runtime or a running server."""
    temp = getattr(args, "temperature", None)
    if temp is None:
        temp = 0.6
    top_p = getattr(args, "top_p", None)
    if top_p is None:
        top_p = 0.95
    _mn = getattr(args, "max_new", None)
    max_tokens = 16384 if _mn is None else int(_mn)
    cur_effort = getattr(args, "effort", None) or "medium"
    cur_think = bool(getattr(args, "show_thinking", False))

    color = _use_color(sys.stdout)
    interactive = sys.stdin.isatty()
    messages: List[Dict[str, Any]] = [{"role": "system", "content": CHAT_SYSTEM_PROMPT}]

    try:
        if interactive:
            try:
                import readline  # noqa: F401
            except Exception:
                pass
            gpu_name = getattr(rt.engine, "gpu_name", None)
            chip = gpu_name or detect_chip_name()
            mem_lbl = "GB GPU memory" if gpu_name else "GB RAM"
            ctx_k = fmt_ctx_k(rt.max_seq)
            spec_lbl = fmt_spec_display(rt.active_spec_label())
            phys_gb = rt.engine.phys_footprint_gb()
            print()
            print(
                f"{_c(CYAN, TUI_ICON, color)} {_c(BOLD, f'{BRAND} v{VERSION}', color)} · "
                f"{_c(GREEN, MODEL_NAME, color)} {_c(DIM, f'({ORG_NAME})', color)}"
            )
            print(
                _c(
                    DIM,
                    f"  {chip} · {rt.engine.kv_label()} ({ctx_k}) · {spec_lbl} · {phys_gb:.2f} {mem_lbl} · effort={cur_effort}",
                    color,
                )
            )
            print(_c(DIM, "  Commands: /help  /clear  /effort <none|low|medium|high|xhigh>  /think  /status  /exit", color))
            print()

        last_ctrl_c = 0.0
        while True:
            try:
                prompt_str = f"\n{_c(BOLD, '❯', color)} " if interactive else ""
                line = input(prompt_str)
            except EOFError:
                if interactive:
                    print(f"\n{_c(DIM, TUI_GOODBYE, color)}")
                return 0
            except KeyboardInterrupt:
                if not interactive:
                    return 130
                # Ctrl-C twice (within 2 s) quits, like other terminal tools
                now = time.monotonic()
                if now - last_ctrl_c <= 2.0:
                    print(f"\n{_c(DIM, TUI_GOODBYE, color)}")
                    return 0
                last_ctrl_c = now
                print("\n" + _c(DIM, "(Press Ctrl-C again to exit, or Ctrl-D / /exit)", color))
                continue

            if interactive:
                line = _read_pasted_lines(line)
            text = line.strip()
            if not text:
                continue
            if text.startswith("/") and "\n" not in text:
                parts = text.split()
                cmd = parts[0].lower()
                if cmd in ("/exit", "/quit", "/q"):
                    if interactive:
                        print(_c(DIM, TUI_GOODBYE, color))
                    return 0
                if cmd == "/help":
                    print(
                        "  /clear              Reset conversation and KV cache\n"
                        "  /effort <level>     Set reasoning effort (none, low, medium, high, xhigh)\n"
                        "  /think [on|off]     Toggle streaming thinking display\n"
                        "  /status             Show cache and memory use\n"
                        "  /exit               Quit chat (also Ctrl-D, or Ctrl-C twice)"
                    )
                    continue
                if cmd in ("/clear", "/reset"):
                    messages[:] = [{"role": "system", "content": CHAT_SYSTEM_PROMPT}]
                    rt.reset_cache()
                    print(_c(GREEN, "✓ Conversation & KV cache cleared.", color))
                    continue
                if cmd == "/effort":
                    if len(parts) >= 2 and parts[1].lower() in ("none", "low", "medium", "high", "xhigh", "off", "n", "l", "m", "h", "x"):
                        mp = {"off": "none", "n": "none", "l": "low", "m": "medium", "h": "high", "x": "xhigh"}
                        cur_effort = mp.get(parts[1].lower(), parts[1].lower())
                        print(_c(GREEN, f"✓ Reasoning effort set to {cur_effort}.", color))
                    else:
                        print(f"Current effort: {cur_effort} (usage: /effort none|low|medium|high|xhigh)")
                    continue
                if cmd == "/think":
                    if len(parts) >= 2:
                        cur_think = parts[1].lower() in ("on", "1", "true", "yes")
                    else:
                        cur_think = not cur_think
                    print(_c(GREEN, f"✓ Show thinking: {'ON' if cur_think else 'OFF'}", color))
                    continue
                if cmd == "/status" and isinstance(rt, _ServerRuntime):
                    print(f"  {MODEL_NAME} · " + rt.status_line())
                    continue
                if cmd == "/status":
                    mem_name = "GPU memory" if getattr(rt.engine, "gpu_name", None) else "RAM"
                    print(
                        f"  {MODEL_NAME} · {rt.engine.kv_label()} · "
                        f"cached={len(rt._cached_ids)}/{rt.max_seq} tok · "
                        f"{mem_name}={rt.engine.phys_footprint_gb():.2f} GB"
                    )
                    continue
                print(_c(YELLOW, f"Unknown command: {cmd} (try /help)", color))
                continue

            messages.append({"role": "user", "content": text})
            if interactive:
                sys.stdout.write(f"\n{_c(CYAN, f'{TUI_ICON} {MODEL_NAME}', color)}\n")
                sys.stdout.flush()
            try:
                answer, st = turn_fn(
                    rt,
                    messages,
                    effort=cur_effort,
                    temperature=float(temp),
                    top_p=float(top_p),
                    max_tokens=max_tokens,
                    show_thinking=cur_think,
                    color=color,
                )
            except KeyboardInterrupt:
                sys.stdout.write("\n" + _c(YELLOW, "[interrupted]", color) + "\n")
                messages.pop()
                continue
            except Exception as exc:
                sys.stderr.write(f"\n{_c(RED, '✗', color)} {exc}\n")
                messages.pop()
                continue

            if interactive:
                in_tok = int(st.get("prompt_tokens") or 0)
                cached = int(st.get("cached_tokens") or 0)
                gen_tok = int(st.get("completion_tokens") or 0)
                tps = float(st.get("decode_tok_s") or 0.0)
                ttft = float(st.get("ttft_s") or st.get("prefill_s") or 0.0)
                tau = st.get("spec_tau")
                tau_s = f" · τ={tau:.2f}" if tau else ""
                cache_pct = int(round(100.0 * cached / in_tok)) if in_tok > 0 else 0
                cache_note = f"{cache_pct}% cached" if cached > 0 else "cold"
                sys.stdout.write(
                    _c(DIM, f"  [{in_tok} in ({cache_note}) · TTFT {ttft:.2f}s · {gen_tok} out @ {tps:.1f} tok/s{tau_s}]\n", color)
                )
                sys.stdout.flush()
            messages.append({"role": "assistant", "content": answer})
    finally:
        rt.close()


def run_cli_generate(args) -> int:
    """`fermion generate neutrino-2 "prompt"`: one answer, printed to stdout (reasoning to stderr with
    --show-thinking). Uses a Neutrino-2 server already running on this machine, else loads the model in-process."""
    from .runtime import ColliderRuntime, default_thinking_budget
    from .server import StreamParser

    prompt = str(getattr(args, "prompt", "") or "")
    effort = getattr(args, "effort", None) or "none"
    show = bool(getattr(args, "show_thinking", False))
    max_tokens = int(args.max_new) if ("--max-new" in sys.argv and getattr(args, "max_new", None)) else 16384
    temp = float(getattr(args, "temperature", None) if "--temperature" in sys.argv else 0.0)  # greedy, like generate
    msgs = [{"role": "system", "content": CHAT_SYSTEM_PROMPT}, {"role": "user", "content": prompt}]
    parser = StreamParser([])

    def emit(events):
        for kind, val in events:
            if kind == "content":
                sys.stdout.write(val)
                sys.stdout.flush()
            elif kind == "reasoning_content" and show:
                sys.stderr.write(val)
                sys.stderr.flush()

    server = _find_running_server(args)
    if server is not None:
        import json
        import urllib.request

        print(f"[{BRAND}] Using the Neutrino-2 server already running at {server['base']}/v1 (pid {server['pid']}).",
              file=sys.stderr, flush=True)
        body = {"model": "neutrino-2", "messages": msgs, "stream": True, "reasoning_effort": effort,
                "temperature": temp, "max_tokens": max_tokens}
        req = urllib.request.Request(server["base"] + "/v1/chat/completions", json.dumps(body).encode("utf-8"),
                                     {"Content-Type": "application/json"})
        with urllib.request.urlopen(req, timeout=3600) as resp:
            for raw in resp:
                line = raw.decode("utf-8", errors="replace").strip()
                if not line.startswith("data:") or line[5:].strip() == "[DONE]":
                    continue
                try:
                    ev = json.loads(line[5:].strip())
                except ValueError:
                    continue
                if isinstance(ev.get("error"), dict):
                    raise SystemExit(f"[{BRAND}] {ev['error'].get('message')}")
                for ch in ev.get("choices") or []:
                    d = ch.get("delta") or {}
                    emit([(k, d[k]) for k in ("reasoning_content", "content") if d.get(k)])
        sys.stdout.write("\n")
        return 0

    try:
        kv_mode, max_seq = resolve_effective_kv_and_ctx(kv_arg=getattr(args, "kv", None),
                                                        kv_mode_hidden=getattr(args, "kv_mode", None),
                                                        ctx_arg=getattr(args, "ctx", None))
    except ValueError as exc:
        raise SystemExit(f"[{BRAND}] {exc}")
    from .platform_check import engine_kind, fit_ctx_to_gpu
    if engine_kind() == "cuda":
        max_seq = fit_ctx_to_gpu(max_seq, explicit=bool(getattr(args, "ctx", None)))
    no_spec = bool(getattr(args, "no_spec", False))
    model_p, spec_p = ensure_weights(need_spec=not no_spec, auto_download=True)
    rt = ColliderRuntime(model_path=model_p, tok_dir=TOKENIZER_DIR, max_seq=max_seq, spec_path=spec_p,
                         enable_spec=not no_spec, spec_mode="tree", kv_mode=kv_mode, quiet=True)
    try:
        ids, spl = rt.tok.encode_messages_with_prefix(msgs, reasoning_effort=effort, tools=None)
        if len(ids) >= rt.max_seq:
            raise SystemExit(f"[{BRAND}] the prompt is {len(ids):,} tokens; this context holds {rt.max_seq:,} (use --ctx)")
        n = max(1, min(max_tokens, rt.max_seq - len(ids)))
        budget = 0 if effort == "none" else default_thinking_budget(n, effort)
        for _, delta, _st in rt.generate_stream(ids, n, temp, 0.95, budget, sys_prefix_len=spl):
            emit(parser.feed(delta))
        emit(parser.finish())
        sys.stdout.write("\n")
        sys.stdout.flush()
        return 0
    finally:
        rt.close()
