# Nested-Link DAG (`LINK_DAG.md`, Depth 2, Cycle-Safe, Public-Only) — Portal `#813`

Root: `ParkingSoman/Cale_Experimentation@a2c0a5f1e4` (MIT) + `parkingsoman` HF portfolio (`11` models)

```mermaid
flowchart LR
  P813["Portal #813 (Cale_Experimentation, MIT)"]
  P813 --> HF_PC["HF: Qwen4-35B-A3B-Programmable-Cartridges-MLX (50.8+3.7GB)"]
  P813 --> HF_59["HF: Qwen4-35B-A3B-5.9B-Reasoning-Core-MLX (22.7GB)"]
  P813 --> HF_3B["HF: Qwen4-35B-A3B-3B-Reasoning-Core-BF16 (5.9GB)"]
  P813 --> HF_CK["HF: Qwen4-35B-A3B-Carving-Kit-32K (3.3GB, bonus)"]
  HF_PC --> BASE_MLX["mlx-community/Qwen4-35B-A3B-oQ3e-mtp"]
  HF_59 --> BASE_MLX
  HF_CK --> BASE_MLX
  HF_3B --> BASE_Q4["Qwen/Qwen4-35B-A3B (apache-2.0)"]
  BASE_MLX --> BASE_Q4
  P813 --> M_WANDA["locuslab/wanda (prune.py)"]
  P813 --> M_S1["simplescaling/s1 (sft.py)"]
  P813 --> M_EVAL["evalplus/evalplus (evaluate.py)"]
  P813 --> M_Z3["Z3Prover/z3 (z3.py)"]
  P813 --> M_CLEAN["already-clean.goodfire.com/essay.md"]
  P813 --> ISS12["Issue #12 (archafton): Dory2-4B 6/6 X1-X6"]
  P813 --> AG_CRAK["crakbox-notes (NO LICENSE, QUARANTINED)"]
  P813 --> AG_AX["axiya-model-fixes (NO LICENSE, QUARANTINED)"]
  AG_AX --> AX_SITE["axiya.io"]
  AG_AX --> G4_D7["HF gemma-4-E4B-it-qat discussions/7"]
  AG_AX --> HF_G4E["HF gemma-4-{e2b,e4b,12b}-it-onnx-webgpu"]
  HF_G4E --> MS_OLIVE["microsoft/Olive + onnxruntime/mobius"]
  P813 --> AG_OM["omniya-core (Apache-2.0)"]
  AG_OM --> LIBL["liblouis.io"]
```

## Depth-1 & Depth-2 Triage Table

| Depth | URL | Type / License | Triage | Notes |
|---:|---|---|---|---|
| 0 | `https://github.com/ParkingSoman/Cale_Experimentation` | GitHub / MIT | **INSPECTED** | Sparse clone `prototypes/` + `labs/` (`57 MB`). |
| 1 | `https://huggingface.co/parkingsoman/Qwen4-35B-A3B-Programmable-Cartridges-MLX` | HF / Apache-2.0+MIT | **INSPECTED (meta)** | 11 cartridges + stray `3.71 GB` `.Uj3FFGcGHE` file. |
| 1 | `https://huggingface.co/parkingsoman/Qwen4-35B-A3B-5.9B-Reasoning-Core-MLX` | HF / Apache-2.0+MIT | **INSPECTED (meta)** | `R2_FullH_a05`, `25%` ch × `40/65%` density = `5.90B` nz. |
| 1 | `https://huggingface.co/parkingsoman/Qwen4-35B-A3B-3B-Reasoning-Core-BF16` | HF / Apache-2.0 | **INSPECTED (meta)** | `U17D_1_Raw32K`, `2.961B`, `PLE=OFF`, `0/69` trace_study. |
| 1 | `https://huggingface.co/parkingsoman/Qwen4-35B-A3B-Carving-Kit-32K` | HF / Apache-2.0 | **INSPECTED (meta)** | Bonus unlinked repo (`3.33 GB`, 32K vault + `G_pull`). |
| 1 | `https://github.com/ParkingSoman/Cale_Experimentation/issues/12` | GitHub Issue | **INSPECTED** | `Dory 2.0-4B-Q6_K` `6/6` on `X1-X6`; KV-quant collapse. |
| 1 | `https://github.com/ParkingSoman/omniya-core` | GitHub / Apache-2.0 | Metadata/README | Screen-reader math workspace (`liblouis.io`). |
| 1 | `https://github.com/ParkingSoman/crakbox-notes` | GitHub / None | **QUARANTINED** | README only: Qwen3.6 1-head addition fix `61->82%`. |
| 1 | `https://github.com/ParkingSoman/axiya-model-fixes` | GitHub / None | **QUARANTINED** | README only: Gemma-4 PLE 64x scale + Intel WebGPU f16. |
| 1 | `https://already-clean.goodfire.com/essay.md` | Essay | Link-recorded | Referenced in `hyperlab/AGENTS.md` (conceptual). |
| 1 | `https://github.com/locuslab/wanda/blob/main/lib/prune.py` | Reference code | Link-recorded | Pruning baseline referenced in `trace_study/AGENTS.md`. |
| 1 | `https://github.com/evalplus/evalplus/blob/master/evalplus/evaluate.py` | Reference code | Link-recorded | Executable grader for `trace_study` HumanEval+. |
| 1 | `https://github.com/simplescaling/s1/blob/main/train/sft.py` | Reference code | Link-recorded | Baseline citation in `trace_study/AGENTS.md`. |
| 1 | `https://github.com/Z3Prover/z3/blob/master/src/api/python/z3/z3.py` | Reference code | Link-recorded | SMT verifier citation in `trace_study/AGENTS.md`. |
| 2 | `https://huggingface.co/Qwen/Qwen4-35B-A3B` | Base model / Apache-2.0 | Known (`LPI-353`) | `105.87 GiB` BF16 / `56.07 GiB` FP8 parent. |
| 2 | `https://huggingface.co/mlx-community/Qwen4-35B-A3B-oQ3e-mtp` | Quantized parent | Link-recorded | 3-bit MLX affine parent used by `hyperlab` & cartridges. |
| 2 | `https://huggingface.co/google/gemma-4-E4B-it-qat-q4_0-unquantized/discussions/7` | HF Discussion | Link-recorded | Gemma-4 PLE scale bug discussion (`axiya-model-fixes`). |
| 2 | `https://github.com/microsoft/Olive`, `https://github.com/onnxruntime/mobius` | Export tools | Link-recorded | Used for earlier `parkingsoman` Gemma-4 ONNX WebGPU ports. |
| 2 | `https://huggingface.co/LiquidAI/LFM2.5-VL-3B-ONNX`, `https://huggingface.co/justinchuby/gemma-4-12b-onnx`, `https://axiya.io` | Earlier portfolio | Link-recorded | Pre-Qwen4 browser-inference lineage. |
