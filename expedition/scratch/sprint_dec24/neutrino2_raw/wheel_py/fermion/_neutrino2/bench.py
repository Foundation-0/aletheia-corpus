"""`fermion bench neutrino-2`: prefill and decode speed of Neutrino-2 on this machine (uses the weights already on
disk, or downloads them once into the usual models folder like `fermion chat` does)."""
from __future__ import annotations

import platform
import sys
import time

from fermion._brand import BRAND, VERSION


def _machine_line(rt) -> str:
    gpu = getattr(rt.engine, "gpu_name", None)
    if gpu:
        return f"{gpu} · {platform.system()} {platform.release()}"
    from .brand import detect_chip_name

    return f"{detect_chip_name()} · macOS {platform.mac_ver()[0] or platform.release()}"


def run_bench(args) -> int:
    from .brand import TOKENIZER_DIR
    from .platform_check import engine_kind, fit_ctx_to_gpu
    from .profiles import ensure_weights, fmt_ctx_k, fmt_spec_display, resolve_effective_kv_and_ctx
    from .runtime import ColliderRuntime

    try:
        kv_mode, max_seq = resolve_effective_kv_and_ctx(kv_arg=getattr(args, "kv", None), ctx_arg=getattr(args, "ctx", None))
    except ValueError as exc:
        raise SystemExit(f"[{BRAND}] {exc}")
    if engine_kind() == "cuda":
        max_seq = fit_ctx_to_gpu(max_seq, explicit=bool(getattr(args, "ctx", None)))
    no_spec = bool(getattr(args, "no_spec", False))
    model_p, spec_p = ensure_weights(need_spec=not no_spec, auto_download=True)
    t0 = time.perf_counter()
    rt = ColliderRuntime(model_path=model_p, tok_dir=TOKENIZER_DIR, max_seq=max_seq, spec_path=spec_p,
                         enable_spec=not no_spec, spec_mode="tree", kv_mode=kv_mode, quiet=True)
    load_s = time.perf_counter() - t0
    n_dec = max(16, int(getattr(args, "tokens", 256) or 256))
    n_pre = max(128, int(getattr(args, "prefill_tokens", 2048) or 2048))
    try:
        # prefill: a fresh prompt of about n_pre tokens, timed to the first token
        filler = " ".join(f"Item {i}: the river carries stones to the sea." for i in range(n_pre // 11 + 1))
        msgs = [{"role": "user", "content": filler + "\nSummarize the list in one word."}]
        ids, _ = rt.tok.encode_messages_with_prefix(msgs, reasoning_effort="none")
        ids = ids[-min(len(ids), max_seq - 64):]
        rt.reset_cache()
        st = {}
        for _tok, _d, st in rt.generate_stream(ids, max_tokens=1, temperature=0.0, top_p=1.0, thinking_budget=0):
            break
        pre_s = float(st.get("prefill_s") or 0.0)
        # decode: greedy, a long answer, single stream
        dmsgs = [{"role": "user", "content": "Count from 1 to 2000, one number per line, nothing else."}]
        dids, _ = rt.tok.encode_messages_with_prefix(dmsgs, reasoning_effort="none")
        rt.reset_cache()
        n = 0
        st = {}
        t1 = None
        for _tok, _d, st in rt.generate_stream(dids, max_tokens=n_dec, temperature=0.0, top_p=1.0, thinking_budget=0):
            n += 1
            if n == 1:
                t1 = time.perf_counter()
        dec_s = time.perf_counter() - (t1 or time.perf_counter())
        dec_tok_s = (n - 1) / dec_s if n > 1 and dec_s > 0 else 0.0
        out = [
            "",
            f"  {BRAND} bench · Neutrino-2",
            f"  {'machine':<10}{_machine_line(rt)}",
            f"  {'runtime':<10}{BRAND} {VERSION} · {rt.engine.kv_label()} · {fmt_ctx_k(rt.max_seq)} ctx · "
            f"{fmt_spec_display(rt.active_spec_label())} · loaded in {load_s:.1f}s",
            f"  {'prefill':<10}{len(ids):,} tokens in {pre_s:.2f}s = {len(ids) / max(pre_s, 1e-6):,.0f} tok/s",
            f"  {'decode':<10}{n} tokens, greedy, single stream = {dec_tok_s:.1f} tok/s",
            "",
        ]
        print("\n".join(out))
        return 0
    finally:
        rt.close()
