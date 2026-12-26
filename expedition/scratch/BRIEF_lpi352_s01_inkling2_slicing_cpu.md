# Brief: `S-01` Quantized-Proxy Functional-Slice Distillation (`LPI-333b`) + `Inkling-2-Mini` Active-Loop 8 GiB Blueprint (CPU-Only, `LPI-352`/`LPI-353`)

STRICT `H4`: ZERO Claude anywhere. CPU-only (`CUDA_VISIBLE_DEVICES=""`, ZERO GPU usage — another worker owns the RTX 3080 slot!). ZERO downloads (`HF_HUB_OFFLINE=1`). ZERO paid spend. ZERO HF uploads. ZERO `git push`.

## Primary Local Inputs (Already Cached!)
1. Local cached `thinkingmachines/Inkling-2-Mini`: inspect `$HOME/.cache/huggingface/hub/models--thinkingmachines--Inkling-2-Mini/` (`config.json`, `model.safetensors.index.json`, modeling files — metadata/header read ONLY via `safetensors` / JSON, do NOT load 18.8 GiB into RAM!).
2. Prior local staging: `[REDACTED_SECRET:unix_home_path]/hf-releases/Inkling-2-Mini-Siliquant-A16-H1/` and `[REDACTED_SECRET:unix_home_path]/hf-releases/staging-siliinkling-2-mini-forma-v2/` (inspect what already exists so we build strictly forward, zero duplication!).
3. Prior `LPI-333b` / `S-01` specs: check `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/new_models_v7/NEW_MODELS_PIPELINE_PLAN.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_IDEAS_LEDGER.md` (`LPI-333b`) + `SUBQ_SAVANT15_RETRO_SWEEP.md` (`S-01`).

## Mission (CPU-Only, Bounded RAM `< 4 GiB`!)
1. **Exact Tensor-Map & Memory-Budget Audit of `Inkling-2-Mini` (Metadata/Header Read Only):**
   - Inspect `config.json` and `model.safetensors.index.json` (and prior `Inkling-2-Mini-Siliquant-A16-H1` receipts) to compute the exact parameter & byte breakdown across:
     - embeddings / lm_head,
     - non-looped outer layers vs the `12` middle layers looped `3x` (`48` effective layer applications),
     - MoE router + per-expert sizes (`8` active experts -> `5.4B` effective active params),
     - `sconv_kernel_size=4` causal convs and `log_scaling_n_floor=8192`, `log_scaling_alpha=0.1` attention scaling.
   - Determine the exact exact-byte feasibility of running `Inkling-2-Mini` on RTX 3080 `8 GiB` VRAM via:
     - (a) **`S-01` Functional-Slice Expert/Weight Harvesting** (selecting the active expert subset + core shared loop weights via quantized-proxy activation telemetry on a target task slice -> exact `<= 6.5 GiB` GPU footprint!), vs
     - (b) **Hybrid GPU-Core + Pinned-CPU-Expert Offload** (keeping shared loop trunk + attention + `sconv` + hot experts in `<= 6.0 GiB` VRAM and streaming cold experts from `23 GiB` RAM, measuring exact byte traffic per token!).
2. **Exact-$\mathbb Q$ Stage-1 CPU Proof-of-Principle of `S-01` Functional-Slice Weight Distillation (`LPI-333b`):**
   - Build a clean, self-contained CPU verifier `verify_s01_functional_slice_q.py` (passes `3x -I -B`, `-I -O -B`, `-I -B -W error` byte-identically!) testing Raz's exact `LPI-333b` hypothesis on a controlled modular teacher-student benchmark (dense + routed MoE teacher -> W4 quantized proxy isolates active weight/expert coordinates -> student trained on isolated functional weight slices vs whole-weight random slices vs matched magnitude/random nulls):
     - Prove exact conditions (subspace alignment, routing sparsity, scale-invariance / `Fiber-Unidentifiability` gauge freedom of teacher weight coordinates!) under which raw weight-slice training succeeds vs fails (identifying the exact **basis/permutation gauge obstruction** and testing the **canonicalized/SVD-aligned weight-slice fix**!).
     - Run matched controls + scrambled-slice null!
3. **Executable RTX 3080 Stage-2 Builder Script (Ready to Run Once GPU Slot Frees!):**
   - Write a clean, guard-ready `build_inkling2_s01_rtx3080.py` script (CPU-dry-run tested with `--dry-run`, zero GPU touch now!) that implements the winning `Inkling-2-Mini` 8 GiB strategy (`S-01` active-expert profiler + `A3` per-row causal conv quant + `LogPower-Pos` 0-param check + NVML telemetry + `host_resource_guard` compliance) so we can execute it immediately after `Dory-2.0-4B` releases the GPU!

## Deliverables (in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/new_models_v7/inkling2_s01/`)
1. `INKLING2_S01_ARCHITECTURE_AND_BUDGET.md` (exact byte/VRAM breakdown + honest feasibility + gauge-obstruction analysis of `LPI-333b`).
2. `verify_s01_functional_slice_q.py` + `verify_s01_functional_slice_q.out` (3-mode byte-identical).
3. `build_inkling2_s01_rtx3080.py` (tested with `--dry-run` on CPU, zero GPU touch).
4. Concise receipt (`<=30 lines`) at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/new_models_v7/INKLING2_S01_CPU_RECEIPT.md`.
