# Brief: Ground-Truth Audit of Best New Models (`Dory-2.0`, `Glimmer 1.5`, `Qwen4`, `Inkling-2-Mini`, `Mistral-5-Nano`) & PI Ledger Registration (`LPI-350..353`)

CPU-only. ZERO GPU usage. ZERO Claude (H4 strictly enforced). ZERO paid API/cloud spend. ZERO HF uploads. ZERO git push.

## Part 1: SOP-12 Living PI Ideas Registration (`LPI-350..LPI-353`, Zero-Drop)
1. Append 4 clean JSONL entries to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_INBOX.jsonl` for Raz's 2026-12-25 16:59 directive:
   - `LPI-350`: Why-peel Fiber-Unidentifiability Theorem, extract convergences, and publish theorem + peel + applications/convergences to appropriate repos (`Foundation-0/math0`, `quotient-lp-bounds`, `siliconcordat/weft`, `Moissanite-Labs/quant`).
   - `LPI-351`: Excavate `1337isnot1337/solved-conjectures` & author graph for new progress/solves to cross-pollinate and converge with our work.
   - `LPI-352`: Execute next past-value recovery strikes (decoupled `CrystalSpinor v2 A3+fp_loss+BoundedLLG` PR to `siliconcordat/weft`, Stein-shrinkage `SiliQuant E1`, `S-01` functional-slice weight distillation, `S-02..S-09`).
   - `LPI-353`: Audit and build best local-runnable versions of the newest cutting-edge models (`Dory-2.0`, `Glimmer 1.5`, `Qwen4`, `Inkling-2-Mini`, `Mistral-5-Nano`, etc.) folding in our verified quantization/speculation/architecture breakthroughs.
2. Add corresponding `ALIVE` threads in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_IDEAS_LEDGER.md` and queue cleanly in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md` (strictly keeping open WIP `<= 25` by archiving any already-closed/superseded rows 1-for-1!), plus log preregistration SHA-256 in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md`.

## Part 2: Ground-Truth Model Availability, License, Architecture & Local/Cloud Hardware Audit (`LPI-353`)
Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (or `hf` CLI / public HF Hub API — read-only!) AND check local caches (`$HOME/hf-models`, `$HOME/hf-releases`, `$HOME/.cache/huggingface/hub`, `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/` existing Dory/CrystalSpec notes) to audit EVERY target model honestly (ZERO guessing from memory!):
1. **NVIDIA Nemotron `Dory-2.0`** (check existing `scratch/sprint_dec24/` Dory excavation + exact HF Hub repos under `nvidia/` for Dory 2.0 checkpoints, exact param counts, architecture details: looped/recurrent layers, `relu^2` sparsity, `beta=sigmoid(b)`, KV shift, license, VRAM in FP16/BF16/W8A8/W4/SQ4-E8Y).
2. **`Glimmer 1.5`** (search HF Hub for `glimmer`, `muse`, `meta-llama`, `Meta` Glimmer 1.5 checkpoints — check exact open-weight status, param counts, license, and **strictly flag Meta `HOLD_PRIVATE_TOS` if custom/restricted license**!).
3. **`Qwen4`** (search HF Hub under `Qwen/` for all `Qwen4*` open-weight releases — exact repo IDs, dense vs MoE sizes, architecture, license, which sizes fit on RTX 3080 8 GiB VRAM in W4/SQ4-E8Y or FP8/INT8!).
4. **`Inkling-2-Mini`** (search HF Hub for `thinkingmachines/inkling-2-mini` or `inkling` open weights — confirm whether open weights exist or API-only!).
5. **`Mistral-5-Nano`** (search HF Hub under `mistralai/` for `Mistral-5-Nano*` or newest small Mistral 5 models — exact repo IDs, param counts, architecture, license, RTX 3080 8 GiB fit!).
6. **Bonus Check:** Also check `$HOME/hf-models` and HF Hub for `Gemma-4` or any newly released Dec 2026 sub-10B open-weight frontier models that fit our RTX 3080 8 GiB Laptop (and check remaining compute credits recorded in `cartography/COMPUTE_CREDITS.md` — Modal `$35`, Nebius `$87`, HF `$7.50`).

## Part 3: Concrete Executable Engineering Blueprint (Fold Our Verified Tech In!)
For EACH open-weight model confirmed downloadable & RTX 3080-runnable (`<= 7.5 GiB` VRAM quantized/drafted):
- Map which of our **verified** breakthroughs drop directly into it (ZERO unproven hype!):
  1. **`SiliQuant SQ4-E8Y` + `FWHT` + `A3` Per-Row Causal Activation Quant** (eliminates prefix leakage, fits 4B–9B models comfortably on 8 GiB VRAM with zero quality cliff).
  2. **`CrystalSpec v7` (`C1/C2` Fisher-tension gated self-speculation + Daughter `HalfShift-Pointer` + `LogPower-Pos` 0-param drafter + `GDP` Householder-WY lowering)** — note exact architecture fit (e.g., Dory's `last_loop` KV shift & `90% relu^2` sparsity!).
  3. **`S-01` Quantized-Proxy Functional-Slice Weight Distillation (`LPI-333b`)** — using activations of our quantized local proxy to isolate functional weight slices from larger teacher weights on Modal/Nebius (`<= $35/$87`, gated on PI spend approval before any paid run!).
- Rank the exact build order (Model #1 first -> #2 -> #3) with: exact download size, disk free space check (`/home` currently `211 GiB` free), exact local RTX 3080 Stage-1 smoke-test plan (`host_resource_guard.py --min-mem-gib 12 --require-gpu-idle`), exact benchmark metrics (WikiText-2 / real tasks / tok/s / NVML J/tok / `A3` zero-prefix-leakage check), and HF release checklist (`ahrazzle/...`, `SOP-13`, requiring PI approval before public upload).

## Deliverables (in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/new_models_v7/`)
1. `NEW_MODELS_PIPELINE_PLAN.md` (complete ground-truth availability table, architecture/license/VRAM matrix, verified-tech integration blueprint, ranked execution order).
2. `models_inventory.json` (machine-readable exact HF repo IDs, sizes, licenses, local-fit flags).
3. Concise receipt (`<=30 lines`) at `LPI353_MODELS_AUDIT_RECEIPT.md` summarizing confirmed open weights vs unavailable/API-only models, disk/VRAM fit, ranked #1-#5 build targets, and `epistemic_health_check.py` status (`<=25` WIP confirmed!).
