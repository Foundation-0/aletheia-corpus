You are preparing a high-signal, zero-fluff **Apple Silicon (M1 Max 64 GB) Engineering Handoff Issue** on `Moissanite-Labs/diffusion` (and linking `Moissanite-Labs/quant`) so the MacBook team can immediately build & benchmark our highest-value Apple Silicon text/code/multimodal diffusion LLM releases without duplicating any of our Wave 21 excavation work.

CRITICAL RULES:
- Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/clean-writing.md` first!
- The GitHub issue body MUST pass:
  `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes <file>`
  with `rc=0`, `0 failure(s)`, `0 warning(s)` (ZERO em dashes `—`, ZERO internal IDs like `LPI-*`, `SOP-*`, `KG-*`, `Track S*`, `Wave 21`, `EXP-Q*`, `CS-*`, ZERO host paths like `[REDACTED_SECRET:unix_home_path]`, ZERO secrets).
- Cite ONLY real, verified facts from our Wave 21 reports (do NOT invent benchmarks):
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_LPI215_BATCH_A_DLLM.md`
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_LPI215_BATCH_B_SYS.md`
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_LPI215_BATCH_C_DEEP.md`
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_BATCH_E_DEPTH2_PORTALS.md`
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_HF_WAVE1B2_BRAID_QWEN3.md`

CONTENT TO INCLUDE IN THE HANDOFF ISSUE:
1. **Priority Apple Silicon (M1 Max 64 GB) Diffusion LLM Targets (with pinned HF commits, licenses, sizes, and verified deployment hooks):**
   - **`tohoku-nlp/sumi-7b`** (`f0a4376b`, Apache-2.0, uniform-state GIDD `generation_sumi.py` — genuinely allows token revisions unlike absorbing-mask models; ideal for testing scan-cycle revision/hysteresis + `PACT` + Value-Brake Q4 on Metal/MLX).
   - **`hustvl/DiffusionVL-Qwen2.5VL-3B`** (`f793d2f0`, Apache-2.0, multimodal vision-language block dLLM `generate_with_bd3lm` — quantize language matrices while preserving visual tokens + inference-only clock-corrected denoising residuals from `arXiv:2612.11920v1`).
   - **`GSAI-ML/iLLaDA-8B-Instruct`** (`5769f049`, 7.62B unique) & **`ByteDance-Seed/Stable-DiffCoder-8B-Instruct`** (`10cdaf9b`, 8B code dLLM) — ideal 64 GB unified-memory MLX / Metal Q4 + `PACT` (`arXiv:2611.04152v1`) targets.
   - Mention our active Linux/CPU/3080 work on `fredzzp/open-dcoder-0.5B` (`d0d86d5b`, Apache-2.0) and our verified `Qwen3-0.6B-diffusion-mdlm-v0.1` findings (L2 `99.995%` & L27 `88.677%` SwiGLU outlier channels; protecting 6 outlier layers + ridge-regularized GPTQ cut 50%-mask KL `6.47x` and beat byte-matched random layer protection `5.91x` at identical payload bytes; packed C++20 forward cut peak RSS `67.48%` with `3.08e-11` KL vs expanded).
2. **Concrete Reusable Runtime & Quantization Primitives Verified From Upstream Source (with exact repo links & commits):**
   - **`PACT` (`arXiv:2611.04152v1`)**: zero-training drop-in parallel sampler (draw `x_i ~ p_i^(1/T)`, score untempered `log p_i(x_i)`, certify descending prefix with `prod p_i(x_i) >= tau` + spacing; reported Dream-7B HumanEval `20.9% -> 31.9%` at `5.1` tok/fwd).
   - **`JoDD` (`arXiv:2612.29437v1`)**: ~72K to 135K frozen-head low-rank chain CRF with exact `O(LV)` forward-backward normalization to counter factorized parallel diversity collapse.
   - **`jesdga95/basalt`** (MIT): STQ PAIR1 Hadamard-128 trellis quantization (`3.59 bpw`, `11.93 GiB`, `KL 0.0353` vs NVFP4 `0.0491` on Glimmer 1.5).
   - **`magnitudedev/magnitude`** (Apache-2.0): Rust/Metal (`routed_experts.metal`) GPU/RAM/SSD streaming + DFlash acceptance.
   - **`fermionresearch/llama.cpp` (`fermion-fv5`)**: packed 1.58-bpw ternary MLX kernels (`33.7 tok/s` reported on Neutrino 8B) + note `meta-models/muse-inference` PR `#127` Metal 4 GiB KV tensor limit caveat.
3. **Exact Publish Gate Criteria (so M1 Max models match our Hugging Face `Diffusion Models` collection quality bar):**
   - Naming: `<base-name>-<tag>-mlabs` (no `sili-` prefix), upstream license notice, matched-byte random-protection null control (`>= 2x` KL advantage), KL `< 0.030`, real executable/held-out task parity + distinct-2 diversity `>= 0.90x` stock (never rely on Teacher NLL alone), real wall-clock speedup and peak memory measurements on M1 Max.

ACTION:
1. Check existing open issues on `Moissanite-Labs/diffusion` and `Moissanite-Labs/quant` via `gh issue list` so you don't duplicate an existing MacBook diffusion handoff issue.
2. Write the issue draft to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/ISSUE_DIFFUSION_M1MAX_HANDOFF.md` and run `verify_apros_gate.py --dupes` until `rc=0`, `0 failure(s)`, `0 warning(s)`.
3. Post the issue cleanly to `Moissanite-Labs/diffusion` (and if there is an active MacBook handoff issue on `Moissanite-Labs/quant`, leave a short 3-line cross-link comment — also `apros`-checked!).
4. Write a concise receipt (<= 25 lines, ZERO em dashes) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_M1MAX_DIFFUSION_HANDOFF.md` with exact issue URL(s) and `apros` check result.
