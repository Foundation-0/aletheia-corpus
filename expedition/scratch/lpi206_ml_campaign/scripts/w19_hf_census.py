#!/usr/bin/env python3
"""W19 diffusion census: HF *metadata only* (no weight downloads).

Reads model metadata through huggingface_hub (card data, safetensors index
metadata, tags) and fetches only tiny text files (config.json / README.md)
over HTTPS. Never touches .safetensors/.bin/.pt payloads.

Run with the Aletheia GPU venv:
  $HOME/.venvs/aletheia-gpu/bin/python3 -I -B w19_hf_census.py
"""
from __future__ import annotations

import json
import urllib.request
from pathlib import Path

from huggingface_hub import HfApi

OUT = Path(__file__).resolve().parents[1] / "w19_hf_census.json"

DLLM = [
    # study-grade
    "louaaron/sedd-small", "louaaron/sedd-medium",
    "kuleshov-group/mdlm-owt",
    "kuleshov-group/bd3lm-owt-block_size4",
    "kuleshov-group/bd3lm-owt-block_size8",
    "kuleshov-group/bd3lm-owt-block_size16",
    "dllm-hub/Qwen3-0.6B-diffusion-mdlm-v0.1",
    "dllm-hub/Qwen3-0.6B-diffusion-bd3lm-v0.1",
    # mid
    "Efficient-Large-Model/Fast_dLLM_v2_1.5B",
    "JetLM/SDAR-1.7B-Chat",
    "JetLM/SDAR-4B-Chat",
    # flagship
    "Dream-org/Dream-v0-Base-7B", "Dream-org/Dream-v0-Instruct-7B",
    "Dream-org/Dream-Coder-v0-Base-7B", "Dream-org/Dream-Coder-v0-Instruct-7B",
    "Dream-org/DreamOn-v0-7B", "Dream-org/DreamReasoner-8B",
    "GSAI-ML/LLaDA-8B-Base", "GSAI-ML/LLaDA-8B-Instruct", "GSAI-ML/LLaDA-1.5",
    "GSAI-ML/LLaDA-MoE-v2-30B-A3B-Instruct", "GSAI-ML/iLLaDA-8B-Instruct",
    "GSAI-ML/ReFusion",
    "inclusionAI/LLaDA2.0-mini", "inclusionAI/LLaDA2.1-mini",
    "JetLM/SDAR-8B-Chat", "JetLM/SDAR-30B-A3B-Chat",
    "Efficient-Large-Model/Fast_dLLM_v2_7B",
    "apple/DiffuCoder-7B-Base", "apple/DiffuCoder-7B-Instruct", "apple/DiffuCoder-7B-cpGRPO",
    "rp-yu/Dimple-7B",
]

CONT = [
    "facebook/DiT-XL-2-256",
    "danielgilo/fwdit-sit-xl-2-256",
    "PixArt-alpha/PixArt-Sigma-XL-2-1024-MS",
    "stabilityai/stable-diffusion-3.5-medium",
    "black-forest-labs/FLUX.1-schnell",
    "black-forest-labs/FLUX.1-dev",
    "black-forest-labs/FLUX.2-dev",
    "black-forest-labs/FLUX.2-klein-4B",
    "Efficient-Large-Model/SANA-Video_2.0_5B_720p",
    "polymathic-ai/aion-base",
    "polymathic-ai/aion-large",
    "chaidiscovery/chai-1",
]

CONFIG_PROBES = [
    "Dream-org/Dream-v0-Base-7B", "Dream-org/Dream-v0-Instruct-7B",
    "GSAI-ML/LLaDA-8B-Base", "GSAI-ML/LLaDA-8B-Instruct",
    "inclusionAI/LLaDA2.0-mini", "inclusionAI/LLaDA2.1-mini",
    "JetLM/SDAR-8B-Chat", "JetLM/SDAR-1.7B-Chat",
    "apple/DiffuCoder-7B-Base", "kuleshov-group/mdlm-owt",
    "dllm-hub/Qwen3-0.6B-diffusion-mdlm-v0.1",
    "Qwen/Qwen2.5-7B",
]

README_PROBES = [
    "Dream-org/Dream-v0-Base-7B", "GSAI-ML/LLaDA-8B-Base",
    "JetLM/SDAR-8B-Chat", "inclusionAI/LLaDA2.0-mini",
    "apple/DiffuCoder-7B-Base",
]


def raw_text(repo: str, name: str, limit: int = 300_000) -> str:
    url = f"https://huggingface.co/{repo}/raw/main/{name}"
    try:
        with urllib.request.urlopen(url, timeout=30) as resp:
            return resp.read(limit).decode("utf-8", "replace")
    except Exception as exc:  # noqa: BLE001 - metadata probes may 404
        return f"__UNAVAILABLE__ {type(exc).__name__}: {exc}"


def config_digest(repo: str) -> dict:
    txt = raw_text(repo, "config.json")
    if txt.startswith("__UNAVAILABLE__"):
        return {"available": False, "error": txt[:160]}
    try:
        cfg = json.loads(txt)
    except json.JSONDecodeError as exc:
        return {"available": False, "error": f"json: {exc}"}
    keep = {}
    for key in (
        "architectures", "model_type", "hidden_size", "num_hidden_layers",
        "num_attention_heads", "num_key_value_heads", "intermediate_size",
        "vocab_size", "max_position_embeddings", "mask_token_id",
        "num_experts", "num_experts_per_tok", "moe_intermediate_size",
    ):
        if key in cfg:
            keep[key] = cfg[key]
    if isinstance(cfg.get("text_config"), dict):
        keep["text_config"] = {
            k: cfg["text_config"][k]
            for k in ("hidden_size", "num_hidden_layers", "num_attention_heads",
                      "intermediate_size", "vocab_size")
            if k in cfg["text_config"]
        }
    return {"available": True, "fields": keep}


def readme_hits(repo: str) -> dict:
    txt = raw_text(repo, "README.md", limit=120_000)
    if txt.startswith("__UNAVAILABLE__"):
        return {"available": False}
    lowered = txt.lower()
    needles = ["qwen", "from scratch", "initialized from", "initialize", "based on",
               "llada", "masked diffusion", "block diffusion", "autoregressive"]
    hits = {}
    for needle in needles:
        idx = lowered.find(needle)
        if idx >= 0:
            hits[needle] = txt[max(0, idx - 120):idx + 220].replace("\n", " ")
    return {"available": True, "hits": hits}


def main() -> int:
    api = HfApi()
    records = {}
    for rid in DLLM + CONT:
        try:
            info = api.model_info(rid, files_metadata=False)
        except Exception as exc:  # noqa: BLE001
            records[rid] = {"error": f"{type(exc).__name__}: {exc}"}
            continue
        card = info.cardData or {}
        st = getattr(info, "safetensors", None)
        total = st.get("total") if isinstance(st, dict) else None
        size_bytes = 0
        largest: list[tuple[str, int]] = []
        try:
            for entry in api.list_repo_tree(rid, recursive=True):
                sz = getattr(entry, "size", None)
                if sz:
                    size_bytes += sz
                    largest.append((entry.path, sz))
        except Exception:  # noqa: BLE001 - size metadata is best-effort
            pass
        largest.sort(key=lambda item: -item[1])
        records[rid] = {
            "repo_size_bytes": size_bytes,
            "largest_files": largest[:4],
            "downloads": info.downloads,
            "likes": info.likes,
            "pipeline_tag": info.pipeline_tag,
            "library_name": info.library_name,
            "license": card.get("license"),
            "license_name": card.get("license_name"),
            "tags": list(info.tags or [])[:30],
            "safetensors_total_params": total,
            "gated": str(info.gated) if info.gated is not None else None,
            "last_modified": str(info.lastModified),
        }
    configs = {rid: config_digest(rid) for rid in CONFIG_PROBES}
    readmes = {rid: readme_hits(rid) for rid in README_PROBES}
    payload = {"schema": "w19.hf_census.v1", "weights_downloaded": 0,
               "records": records, "configs": configs, "readme_probes": readmes}
    OUT.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps({"out": str(OUT), "n_records": len(records),
                      "n_configs": len(configs), "n_readmes": len(readmes)}, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
