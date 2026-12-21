#!/usr/bin/env python3
"""Render the W18-R3 audit tables from the snapshot + clean summary.

Outputs:
  w18r3_work/table_cards.md   -- 67-row per-card cleanup table
  w18r3_work/table_models.md  -- 62-row consumer-value audit table
  w18r3_work/class_totals.json
"""

import json
from pathlib import Path

CAMPAIGN = Path.home() / "Projects/expedition/scratch/lpi206_ml_campaign"
WORK = CAMPAIGN / "w18r3_work"

snap = json.loads((CAMPAIGN / "W18R3_CARDS_SNAPSHOT.json").read_text())
summary = json.loads((WORK / "clean_summary.json").read_text())
repos = snap["repos"]

# --------------------------------------------------------------------------- #
# Consumer-value classification (LOCKED).  Rubric in the audit report.
# --------------------------------------------------------------------------- #
DROP = "DROP_IN_STANDARD"
CUST = "CUSTOM_LOADER_WITH_GAIN"
POINT = "POINTLESS_CUSTOM_OR_OVERSIZED"

CLASS = {
    # ---- 2 pointless / oversized ------------------------------------------
    "Gemma-3-27B-it-A16-BG128-b560s16-4.5bpw-GGUF-mlabs": (
        POINT, "F16 evaluation GGUF: 52.71 GB on disk for a 4.5018-bpw *modelled* "
              "codebook; needs >= 64 GB RAM. The bit-packed equivalent is ~14.82 GiB."),
    "Muse-Glimmer-1.5-30B-Dyadic-G64-4.49bpw-mlabs": (
        POINT, "16.75 GB packed download but the loader expands to BF16: >= 60 GB "
              "for weights, 80.37 GB measured peak CUDA. Custom loader, no 16/24/32 GB fit."),
    # ---- drop-in ----------------------------------------------------------
    "Qwen2.5-0.5B-Aletheia-Prover-LoRA-mlabs": (DROP, "stock transformers safetensors; light fine-tune"),
    "Qwen2.5-0.5B-Aletheia-Weaver-merged-mlabs": (DROP, "stock transformers safetensors; merged fine-tune"),
    "Qwen2.5-0.5B-Aletheia-Scribe-LoRA-mlabs": (DROP, "stock transformers safetensors; merged rank-16 LoRA"),
    "Gemma-4-31B-it-OrthTriad-LoRA-GRPO-mlabs": (DROP, "PEFT LoRA adapter (0.52 GB); stock peft"),
    "Gemma-4-31B-it-OrthTriad-LoRA-GRPO-Wave2-mlabs": (DROP, "PEFT LoRA adapter (0.52 GB); stock peft"),
    "Muse-Glimmer-30B-OrthTriad-LoRA-DAPO-mlabs": (DROP, "PEFT LoRA adapter (0.41 GB); stock peft"),
    "Hone-0-v2-600Cell-Muon-125M-mlabs": (DROP, "stock transformers, 0.06 GB"),
    "Holosphere-v2-CayleySU2-15M-mlabs": (DROP, "plain PyTorch .pt, 0.06 GB"),
    "Holosphere-v6-Quaternion-Cayley-SECDED-mlabs": (DROP, "transformers micro-model, 19 MB"),
    "Holosphere-v5-A16-BlockH4-SECDED-mlabs": (DROP, "transformers micro-model, 19 MB"),
    "Holosphere-v3-Unified-sm86-15M-mlabs": (DROP, "PyTorch micro-model, 9 MB"),
    "Holosphere-v4-Monarch2-sm86-15M-mlabs": (DROP, "PyTorch micro-model, 9 MB"),
    "Caelis-v2-FaddeevLeverrier-SU2-Cayley-mlabs": (DROP, "transformers micro-model, 1 MB"),
    "Caelis-v1-CayleyMenger-mlabs": (DROP, "transformers micro-model, 1 MB"),
}

NOTE = {
    "Qwen4-35B-A3B-Joint1b46-NVFP4-FWHT-TubeGuard-mlabs":
        "26.95 GiB GPU + 41 GB CPU PLE; 32 GB-class card, 48 GB host RAM",
    "Qwen4-35B-A3B-OnlineFWHT-PCWSC-DRQ-4bit-mlabs":
        "23.53 GiB GPU + 19.67 GB CPU PLE; fits a 24 GB card",
    "Goedel-Prover-V3-SelectiveGDN-Joint1b46-NVFP4-mlabs":
        "26.33 GiB backbone (1.71x vs 53.8 GB BF16); 32 GB-class",
    "Qwen4-35B-A3B-SLQW4PLE-8GB-B2-Pro-mlabs":
        "7.16 GiB VRAM + 7.80 GB CPU mmap; 15.78 GB download is ~2.2x the VRAM target",
    "Qwen4-35B-A3B-SLQW-v5-8GB-B2-Pro-mlabs":
        "14.61 GiB archive, 8 GB VRAM target",
    "Inkling-2-Mini-A16-BlockH4-ZeroBackpropES-mlabs":
        "14.22 GB payload, 6.11 GiB peak on an 8 GiB card (HYST_2 expert cache)",
    "Inkling-2-Mini-A16-BlockH4-CUDA-sm86-AVX512-v1-mlabs":
        "6.18 GiB runtime; twin of the KVQuant repo (same 12.068 GB archive name/size)",
    "Inkling-2-Mini-A16-BlockH4-KVQuant-HadamardRot-CUDA-sm86-v2-mlabs":
        "6.12 GiB runtime; twin of the AVX512 repo (same 12.068 GB archive name/size)",
    "Gemma-4-E4B-it-E8Y-PCWSC-C2-4.5bpw-mlabs":
        "10.76 GiB vs 16.04 GiB BF16; 10.17 GiB peak, fits 16 GB",
    "Qwen3.5-9B-E8Y-PCWSC-4.5bpw-mlabs":
        "7.43 GiB vs 16.68 GiB BF16; 8.11 GiB peak",
    "Nanbeige4.3-3B-DualLoop-PCWSC-DRQ-4bit-mlabs":
        "3.44 GiB resident vs 7.83 GiB BF16",
    "Nanbeige4.3-3B-DualLoop-PCWSC-DRQ-REMProjection-SchmittGuard-4bit-mlabs":
        "3.47 GiB resident vs 7.83 GiB BF16",
    "NVIDIA-Nemotron-3.5-Lightning-30B-A3B-BF16-SLQW-v5-8GB-mlabs":
        "8.22 GiB archive for a 30B-A3B model; 8 GiB target",
    "Muse-Glimmer-30B-SLQW-v5-8GB-mlabs":
        "8.17 GiB archive for 30B; 8 GiB VRAM target; quality NOT_RUN_IN_STAGE2",
    "Gemma-4-31B-it-SLQW-v5-8GB-mlabs":
        "7.24 GiB archive for 31B; 8 GiB target (aggressive ~1.9 bpw)",
    "Devstral-Small-2-24B-Instruct-2512-SLQW-v5-8GB-mlabs":
        "6.96 GiB archive for 24B; 8 GiB target",
    "gpt-oss-20b-SLQW-v5-8GB-mlabs":
        "5.87 GiB archive for 20B; 8 GiB target",
    "Gemma-4-E2B-it-A16-BlockH4-ZeroBackpropES-mlabs":
        "4.38 GiB runtime; 8 GiB card",
    "Gemma-4-E2B-it-A16-BlockH4-CUDA-sm86-Native-mlabs":
        "2.68 GiB runtime; bare-metal sm_86 engine",
    "Gemma-4-E2B-it-A16-BlockH4-CUDA-sm86-v1-mlabs":
        "2.33 GiB runtime; bare-metal sm_86 engine",
    "Gemma-4-E2B-it-A16-BlockH4-CUDA-sm86-v2-mlabs":
        "2.10 GiB runtime; bare-metal sm_86 engine",
    "Gemma-4-E4B-it-Hadamard-SECDED-KVCompression-v3-mlabs":
        "3.04 GiB runtime; 8 GiB card",
    "Gemma-4-26B-A4B-it-FWHT-PCWSC-DRQ-4bit-mlabs":
        "14.59 GiB resident / 15.05 GiB peak; 16 GB-class",
    "Qwen2.5-3B-A16-BlockH4-QuadSnake-4.5bpw-mlabs": "2.27 GiB runtime; 8 GiB card",
    "Qwen2.5-3B-A16-BlockH4-QuadLPT-p0375-4.5bpw-mlabs": "2.27 GiB runtime; 8 GiB card",
    "Qwen2.5-3B-A16-BlockH4-QuadLPT-Sqrt-4.5bpw-mlabs": "2.27 GiB runtime; 8 GiB card",
    "Qwen2.5-3B-A16-ProjTypeUniform-ZeroCal-4.5bpw-mlabs": "2.25 GiB runtime; 8 GiB card",
    "Qwen2.5-3B-A16-BlockH4-QuadSnake-3.0bpw-mlabs": "1.84 GiB runtime; 8 GiB card",
    "Qwen2.5-1.5B-A16-BlockH4-MXFP8-ZeroBackpropES-mlabs": "1.27 GiB runtime; 8 GiB card",
    "Qwen2.5-1.5B-A16-BlockH4-QuadLPT-SharedNorm-4.5bpw-mlabs": "1.23 GiB runtime; 8 GiB card",
    "Qwen2.5-1.5B-A16-BlockH4-QuadSnake-DownZeroCost-4.5bpw-mlabs": "1.23 GiB runtime; 8 GiB card",
    "Qwen2.5-0.5B-A16-BlockH4-QuadLPT-4.5bpw-mlabs": "0.5 GiB runtime; 8 GiB card",
    "SmolLM2-360M-A16-BlockH4-QuadSnake-DownZeroCost-4.5bpw-mlabs": "0.3 GiB; 8 GiB card",
    "SmolLM2-360M-A16-BlockH4-AdaptZeroCal-4.5bpw-mlabs": "0.3 GiB; 8 GiB card",
    "Qwen2.5-1.5B-Instruct-A16-SloaneHadamard-MXFP8-SECDED-mlabs": "0.91 GiB runtime; 8 GiB card",
    "Qwen2.5-1.5B-Instruct-Ternary-MXFP8-KVCache-Hadamard-mlabs": "0.91 GiB archive; 8 GiB card",
    "Hone-X-v3-50M-Byte-mlabs": "custom byte-model code, 50M params, 0.21 GB",
    "Aletheia-VacuityRadar-INT8-mlabs": "CPU INT8 micro-model, 0.66 MiB payload",
    "Aletheia-OperatorFingerprint-INT8-mlabs": "CPU INT8 micro-model, 0.64 MiB payload",
    "Aletheia-SteelmanLens-INT8-mlabs": "CPU INT8 micro-model, 0.63 MiB payload",
    "Aletheia-LeanTriage-INT8-mlabs": "CPU INT8 micro-model, 0.35 MiB, stdlib only",
    "Aletheia-HarnessOracle-INT8-mlabs": "CPU INT8 micro-model, 0.11 MiB, stdlib only",
    "Aletheia-HomingCX-INT8-mlabs": "CPU INT8 micro-model, 86.6 KiB, stdlib only",
}


def ext_summary(r):
    names = [s["name"] for s in r.get("siblings", [])]
    ext = []
    for n in names:
        if n.endswith(".safetensors"): e = "safetensors"
        elif n.endswith(".slqw"): e = ".slqw"
        elif n.endswith(".slqi"): e = ".slqi"
        elif n.endswith(".slhs"): e = ".slhs"
        elif n.endswith(".slgb"): e = ".slgb"
        elif n.endswith(".gguf"): e = "GGUF"
        elif n.endswith(".py"): e = "py"
        elif n.endswith((".cu", ".c", ".h", ".hpp", ".cpp")): e = "cuda/C"
        elif n.endswith(".json"): e = "json"
        elif n.endswith(".jinja"): e = "jinja"
        elif n.endswith(".model"): e = ".model"
        elif n.endswith(".pt"): e = ".pt"
        elif n.endswith((".bin",)): e = ".bin"
        elif n.endswith(".jsonl"): e = ".jsonl"
        else: e = "other"
        ext.append(e)
    order = ["safetensors", ".slqw", ".slqi", ".slhs", ".slgb", "GGUF", "py", "cuda/C", "json", "jinja", ".model", ".pt", ".bin", ".jsonl", "other"]
    counts = {}
    for e in ext:
        counts[e] = counts.get(e, 0) + 1
    parts = []
    for e in order:
        if e in counts:
            parts.append(e if counts[e] == 1 else f"{e}x{counts[e]}")
    return ", ".join(parts)


def md_cell(s):
    return str(s).replace("|", "\\|")


# --------------------------------------------------------------------------- #
# 67-card table
# --------------------------------------------------------------------------- #
lines = [
    "| # | Repository | Type | Download | README | Diff lines | Cleaning notes |",
    "|---:|---|---|---:|---|---:|---|",
]
for i, r in enumerate(sorted(repos, key=lambda x: (-(x.get("total_bytes") or 0), x["repo_id"])), 1):
    rid = r["repo_id"]
    s = summary.get(rid, {})
    notes = s.get("notes") or []
    notes_txt = "; ".join(notes) if notes else "-"
    if len(notes) > 2:
        notes_txt = f"{len(notes)} artifact names elided"
    status = "updated" if s.get("changed") else "already clean"
    lines.append(
        f"| {i} | `{rid}` | {r['repo_type']} | {r['total_bytes'] / 1e9:.3f} GB | "
        f"{status} | {s.get('diff_lines', 0)} | {md_cell(notes_txt)} |"
    )
(WORK / "table_cards.md").write_text("\n".join(lines) + "\n")

# --------------------------------------------------------------------------- #
# 62-model table
# --------------------------------------------------------------------------- #
models = [r for r in repos if r["repo_type"] == "model"]
lines = [
    "| # | Model repo | Download | Format / stack | Documented footprint | Class | Why |",
    "|---:|---|---:|---|---|---|---|",
]
totals = {DROP: {"n": 0, "gb": 0.0}, CUST: {"n": 0, "gb": 0.0}, POINT: {"n": 0, "gb": 0.0}}
for i, r in enumerate(sorted(models, key=lambda x: -(x.get("total_bytes") or 0)), 1):
    rid = r["repo_id"]
    short = rid.split("/")[-1]
    cls, why = CLASS.get(short, (CUST, "custom format/runtime with a documented size win"))
    note = NOTE.get(short, "-")
    gb = (r.get("total_bytes") or 0) / 1e9
    totals[cls]["n"] += 1
    totals[cls]["gb"] += gb
    lib = r.get("library_name") or "-"
    lines.append(
        f"| {i} | `{rid}` | {gb:.3f} GB | {lib} ({ext_summary(r)}) | {md_cell(note)} | "
        f"**{cls}** | {md_cell(why)} |"
    )
(WORK / "table_models.md").write_text("\n".join(lines) + "\n")
(WORK / "class_totals.json").write_text(json.dumps(totals, indent=1) + "\n")
print(json.dumps(totals, indent=1))
print("cards:", len(repos), "models:", len(models))
