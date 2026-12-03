"""Tiny 3-call Nebius TF response-format probe (<= $0.02) to verify thinking/reasoning fields."""
from __future__ import annotations

import json
import os
import sys
import time
import urllib.request
from pathlib import Path

os.environ["CUDA_VISIBLE_DEVICES"] = ""

KEY_PATH = Path.home() / "Documents" / "aletheia" / "setup" / "chabi" / "nebius.txt"
NEBIUS_BASE_URL = "https://api.tokenfactory.nebius.com/v1"


def load_key() -> str:
    raw = KEY_PATH.read_text(encoding="utf-8-sig").strip()
    line = next((ln.strip() for ln in raw.splitlines() if ln.strip() and not ln.strip().startswith("#")), "")
    if "=" in line and not line.startswith("v1."):
        line = line.split("=", 1)[1].strip().strip('"').strip("'")
    if not line:
        raise RuntimeError("Empty Nebius API key")
    return line


def call(key: str, model: str, max_tokens: int, extra: dict | None = None) -> dict:
    payload = {
        "model": model,
        "messages": [
            {"role": "system", "content": "Output ONLY a Pure-Init Lean 4.36.0 proof body starting with `by`."},
            {"role": "user", "content": "Prove in Pure-Init Lean 4.36.0 (return ONLY the proof body after `:=`):\n```lean\ntheorem demo (u v : Int) : 0 ≤ (3 * u - 5 * v) * (3 * u - 5 * v) + 7 :=\n```"},
        ],
        "temperature": 0.0,
        "max_tokens": max_tokens,
    }
    if extra:
        payload.update(extra)
    req = urllib.request.Request(
        f"{NEBIUS_BASE_URL}/chat/completions",
        data=json.dumps(payload).encode("utf-8"),
        headers={
            "Authorization": f"Bearer {key}",
            "Content-Type": "application/json",
            "User-Agent": "wc-spec-corpus-6k/1.0",
        },
        method="POST",
    )
    t0 = time.perf_counter()
    with urllib.request.urlopen(req, timeout=90) as resp:
        data = json.loads(resp.read().decode("utf-8"))
    dt = round(time.perf_counter() - t0, 2)
    ch = data["choices"][0]
    msg = ch.get("message", {})
    return {
        "model": model,
        "extra": extra or {},
        "dt": dt,
        "finish_reason": ch.get("finish_reason"),
        "msg_keys": sorted(msg.keys()),
        "content_len": len(msg.get("content") or ""),
        "reasoning_len": len(msg.get("reasoning_content") or msg.get("reasoning") or ""),
        "content_preview": (msg.get("content") or "")[:240],
        "usage": data.get("usage"),
    }


def main() -> int:
    key = load_key()
    tests = [
        ("deepseek-ai/DeepSeek-V4.1-Flash-1017-fast", 1024, {"chat_template_kwargs": {"thinking": False, "enable_thinking": False}}),
        ("deepseek-ai/DeepSeek-V4.1-Flash-1017-fast", 2560, {"chat_template_kwargs": {"thinking": True, "enable_thinking": True}}),
        ("zai-org/GLM-5.4", 4096, {}),
    ]
    for model, mt, extra in tests:
        try:
            res = call(key, model, mt, extra)
            print(json.dumps(res, ensure_ascii=True))
        except Exception as e:
            print(json.dumps({"model": model, "error": f"{type(e).__name__}: {e}"}))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
