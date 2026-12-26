#!/usr/bin/env python3
"""W18-HF-BLUEPRINT-V2 stage 2: existing community quants for Mistral 5 Nano +
reference quant baselines for the other flagships. Read-only HF metadata."""
import json
import sys

from huggingface_hub import HfApi

api = HfApi()
OUT = {}

M5N = [
    # MLX
    "botdevhq/Mistral-5-Nano-95B-MLX-Lossless", "botdevhq/Mistral-5-Nano-95B-MLX-64GB",
    "botdevhq/Mistral-5-Nano-95B-MLX-48GB", "shinmegamiboson/Mistral-5-Nano-LookAtMyQuant-32GB",
    "shinmegamiboson/Mistral-5-Nano-LookAtMyQuant-24GB", "shinmegamiboson/Mistral-5-Nano-LookAtMyQuant-38GB",
    "shinmegamiboson/Mistral-5-Nano-LookAtMyQuant-mtp", "aretaic/Mistral-5-Nano-LookAtMyQuant-32GB-Abliterated",
    "FahadAlAlawi/Mistral-5-Nano-Basalt-RTX40",
    # GGUF
    "antirez/mistral-5-nano-gguf", "detectivevoke/Mistral-5-Nano-Concise-GGUF",
    "grokked-it/Mistral-5-Nano-95B-A7B-Preview-GGUF", "foobarbif/Mistral-5-Nano-NemoChonk-95B-A7B-B70-GGUF",
    "Hob-forge/Mistral-5-Nano-95B-A7B-Preview-GGUF", "ryugyosoft/Mistral-5-Nano-onwx-dash-GGUF",
    "BlivionIaG/Mistral-5-Nano-95B-A7B-HI2-v6.2-3.9bpw", "StuartRiffle/Mistral-5-Nano-Flashbang",
    "random-robbie/Mistral-5-Nano-abliterated-cyber-GLP-38-L2-39-a4.0",
]
REF = [
    "ggml-org/gemma-4-E2B-it-GGUF", "ggml-org/gemma-4-E4B-it-GGUF",
    "ggml-org/gemma-4-26B-A4B-it-GGUF", "ggml-org/gemma-4-31B-it-GGUF",
    "lmstudio-community/gemma-4-E2B-it-MLX-4bit", "lmstudio-community/gemma-4-26B-A4B-it-MLX-4bit",
    "ggml-org/Inkling-2-Mini-GGUF", "unsloth/Inkling-2-Mini-GGUF",
    "lmstudio-community/Inkling-2-Mini-MLX-4bit", "lmstudio-community/Inkling-2-Mini-MLX-8bit",
    "ggml-org/Qwen4-35B-A3B-GGUF", "unsloth/Qwen4-35B-A3B-GGUF",
    "lmstudio-community/Qwen4-35B-A3B-MLX-4bit", "lmstudio-community/Qwen4-35B-A3B-MLX-6bit",
    "ggml-org/Devstral-Small-2-24B-Instruct-2512-GGUF",
    "lmstudio-community/Devstral-Small-2-24B-Instruct-2512-GGUF",
    "mlx-community/Devstral-Small-2-24B-Instruct-2512-4bit",
]


def info(rid):
    try:
        m = api.model_info(rid, files_metadata=True)
    except Exception as e:  # noqa: BLE001
        return {"__error__": f"{type(e).__name__}: {str(e)[:200]}"}
    files = [{"f": s.rfilename, "b": s.size} for s in (m.siblings or [])]
    card = getattr(m, "card_data", None) or {}
    return {
        "id": m.id, "downloads": m.downloads, "likes": m.likes,
        "license": card.get("license") if isinstance(card, dict) else None,
        "tags": [t for t in (m.tags or []) if t.startswith(("base_model:", "license:", "gguf", "mlx")) or t in ("mlx", "gguf")],
        "total_bytes": sum(f["b"] or 0 for f in files), "files": files,
    }


for group, ids in (("mistral5nano_quants", M5N), ("reference_quants", REF)):
    OUT[group] = {}
    for i, rid in enumerate(ids):
        print(group, i, rid, file=sys.stderr)
        OUT[group][rid] = info(rid)

json.dump(OUT, open("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/w18_hf_v2_quants.json", "w"), indent=1)
print("WROTE w18_hf_v2_quants.json", file=sys.stderr)
