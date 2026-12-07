"""Quick 4-call Nebius TF probe for DeepSeek-V4.1-Flash (no-think) & GLM-5.4 thinking controls."""
from __future__ import annotations

import json
import os
import time
import urllib.error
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
    return line


def call(key: str, model: str, max_tokens: int, extra: dict, sys_extra: str = "") -> dict:
    payload = {
        "model": model,
        "messages": [
            {"role": "system", "content": "Output ONLY a Pure-Init Lean 4.36.0 proof body starting with `by`." + sys_extra},
            {"role": "user", "content": "Prove in Pure-Init Lean 4.36.0 (return ONLY the proof body after `:=`):\n```lean\ntheorem demo (u v : Int) : 0 ≤ (3 * u - 5 * v) * (3 * u - 5 * v) + 7 :=\n```"},
        ],
        "temperature": 0.0,
        "max_tokens": max_tokens,
    }
    payload.update(extra)
    body = json.dumps(payload).encode("utf-8")
    for att in range(4):
        req = urllib.request.Request(
            f"{NEBIUS_BASE_URL}/chat/completions",
            data=body,
            headers={
                "Authorization": f"Bearer {key}",
                "Content-Type": "application/json",
                "User-Agent": "wc-spec-corpus-6k/1.0",
            },
            method="POST",
        )
        t0 = time.perf_counter()
        try:
            with urllib.request.urlopen(req, timeout=120) as resp:
                data = json.loads(resp.read().decode("utf-8"))
            ch = data["choices"][0]
            msg = ch.get("message", {})
            return {
                "model": model,
                "extra": extra,
                "dt": round(time.perf_counter() - t0, 2),
                "finish_reason": ch.get("finish_reason"),
                "content_len": len(msg.get("content") or ""),
                "reasoning_len": len(msg.get("reasoning_content") or msg.get("reasoning") or ""),
                "content": (msg.get("content") or "")[:300],
                "usage": data.get("usage"),
            }
        except urllib.error.HTTPError as e:
            if e.code in (429, 500, 502, 503, 504, 529) and att < 3:
                time.sleep(2.0 * (2**att))
                continue
            return {"model": model, "extra": extra, "error": f"HTTP {e.code}"}
        except Exception as e:
            return {"model": model, "extra": extra, "error": f"{type(e).__name__}: {e}"}
    return {"model": model, "extra": extra, "error": "retries_exhausted"}


def main() -> int:
    key = load_key()
    tests = [
        ("deepseek-ai/DeepSeek-V4.1-Flash-1017-fast", 1024, {"chat_template_kwargs": {"thinking": False, "enable_thinking": False}}, ""),
        ("zai-org/GLM-5.4", 1024, {"chat_template_kwargs": {"enable_thinking": False, "thinking": False}}, ""),
        ("zai-org/GLM-5.4", 1024, {"thinking": {"type": "disabled"}}, ""),
        ("zai-org/GLM-5.4", 8192, {}, " Think very briefly (under 150 words) then immediately output the Lean proof body."),
    ]
    for model, mt, extra, se in tests:
        print(json.dumps(call(key, model, mt, extra, se), ensure_ascii=True), flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
