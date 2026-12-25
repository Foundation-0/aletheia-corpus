# Task: Zero-Spend (`$0.00`) Preflight & Verified Dry-Run Kit for Dory 2.0 4B Stage-1B Option B+ (`KG-336B`)

**CRITICAL HARD GUARD:** Spend **`$0.00`**! Do **NOT** call `modal run`, `modal deploy`, Nebius API, or any paid endpoint, and do **NOT** touch the local GPU or `chabi/`! This is a 100% offline CPU engineering + mathematical verification + tiny-model unit-test pass so that the exact second the PI approves the `<= $1.80` Modal H200 + `<= $2.00` Nebius Stage-1B budget, we can launch cleanly with zero bugs or wasted GPU seconds.

## Context & Verified Local Inputs
Read these exact local files first:
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/DORY2_GAUGE_REPAIR_AND_FT_BLUEPRINT.md` (Modal H200 rate `$5.689728/hr`, exact 774-tensor Dory 2.0 4B layout, `FLA_TILELANG=0`, `Triton >= 3.7.1`, FP32 `A_log`/`dt_bias`, `Automodel#5448` vs `vLLM#69214`).
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/dory2_e2e_crystalspec/FINDINGS.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/SOP27_WHY_PEEL_DORY2_E2E_WALLS.md` (exact RTX 3080 timings: `M=1 k=4 = 17.03 ms`, `M=1 k=1 = 7.91 ms`, `M=4 k=4 = 24.88 ms`, `M=8 k=4 ~ 29 ms`, `89.9%` `relu^2` zeros, `last_loop` 8K AR flip `11.72%`, `2.15x` serial `k=1` algebraic ceiling).
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/dory2_stage1a/configuration_dory2.py`, `modeling_dory2.py`, `chat_template.jinja`.
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/dory2_e2e_crystalspec/dory2_crystalspec_engine.py` (to ensure the new EAGLE-1 / MTP-4 draft head wires cleanly into our exact `sm_86` W4/W8 engine & CUDA graphs!).

## Deliverables (Output dir: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/dory2_stage1b_kit/`)

1. **`eagle_mtp_dory2.py` — Clean-Room Apache-2.0 Lightweight Draft Head (`~16M–25M` params) for Dory 2.0 4B:**
   - Design the optimal ultra-fast speculative draft module reading Dory 2.0 4B's already-computed `k=4` Coda hidden state `h_O` (`d=3072`) + embedded token `e(x_{t+1})` and sharing the frozen `lm_head` (`131072 × 3072`).
   - Compare analytically (exact FLOPs, bytes, and RTX 3080 `sm_86` W8 latency at `370 GB/s`) two candidate designs:
     - **(i) 1-Layer Autoregressive EAGLE-Style Head** (1 compact SwiGLU/`relu^2` + single-head/GQA block at `d=3072` or bottleneck `d_e=1024 -> 3072`, sharing `lm_head`): exact `ms` per step (`L=3..5` draft tokens) + exact total `tok/s` projection for `E[L] = 3.0, 3.5, 4.0, 4.5`!
     - **(ii) Parallel MTP-3/MTP-4 Linear/Bottleneck Heads** (`3–4` tiny parallel projection heads from `h_O` + shared `lm_head`, `1` batched `M=4` `lm_head` call = `1.415 ms` total!!): compare latency (`~1.6 ms` total for ALL 3–4 drafts vs `~5–6 ms` autoregressive EAGLE-1) and acceptance trade-off!
   - Implement the winning architecture (and support optional `k=1 -> k=4` self-distillation simultaneously!) in clean PyTorch (`0` bare `assert`s, `3x -I` R4 clean), with exact `safetensors` sidecar export (`<= 40 MiB` quantized!) compatible with `dory2_crystalspec_engine.py`.

2. **`modal_dory2_stage1b.py` — Hard-Capped (`<= $1.80`) Modal H200 Stage-1B Training Script (`Option B+`):**
   - Strictly `retries=0`, explicit wall-clock hard timeout (`<= 1,050 s` = `<= $1.66` @ `$5.689728/hr`, guaranteed `<= $1.80` including image warm-up!), `FLA_TILELANG=0`, `Triton >= 3.7.1`, FP32 `A_log`/`dt_bias`, `PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True`.
   - Implements the unified **Option B+ Multi-Objective Loss**:
     - Primary (~50%): SFT on Nebius-synthesized math / code / IFBench / tool-use traces formatted with fixed `chat_template.jinja`.
     - Speculative Speed Unlock (~35%): Joint **`k=1 -> k=4` self-distillation** (`KL(p_{k=4}.detach() || p_{k=1})`) + **EAGLE/MTP draft head training** on `h_O` (`h_O.detach()` for head warm-up, then gentle joint coupling so base `k=4` PPL cannot regress!).
     - Long-Context Stability (~15%): Auxiliary `last_loop` vs `per_loop` KL consistency regularizer on `4K–8K` sequence windows (targeting repeated NoPE layers `19, 26, 33` + `loop_conditioning`) to cut the `11.72%` 8K AR flip rate!
   - Trains targeted parameter subset (`loop_conditioning` + repeated NoPE QKV `19, 26, 33` + LoRA/targeted `R`/`O` adapters + full EAGLE/MTP draft head) with exact memory budget math fitting comfortably inside 1× H200 `141 GiB` HBM3e (exact activation + optimizer + weight GiB breakdown!).
   - Saves checkpoints to a Modal Volume AND exports clean delta/adapter + merged BF16 + draft head sidecar + `STAGE1B_METRICS.json` with built-in kill gates (`WT2/C4` regression `<= 1%`, `k=1->4` agreement `>= 93%`, draft-head `L=3` `E[L] >= 3.3`, 8K `last_loop` flip cut `>= 40%`).

3. **`nebius_dory2_traces.py` — Hard-Capped (`<= $2.00`) Nebius Token Factory Data Synthesizer:**
   - Reads Nebius API key from env var (`NEBIUS_API_KEY`, NEVER hardcoded, NEVER reads `chabi/` during this dry-run!).
   - Tracks exact token usage and enforces a hard `<= $2.00` dollar stop-guard before every request batch!
   - Generates balanced, verified-format training JSONL: math (step-by-step exact checks), code (Python/CUDA/C clean specs), IFBench constraint-following prompts, and 4K–8K long-context retrieval/summarization traces formatted cleanly with `chat_template.jinja`.
   - Includes `--dry-run` mode that validates prompt templates, token count estimates, budget math, and JSONL schema offline at `$0.00`.

4. **`test_stage1b_dryrun.py` — Full Offline CPU End-to-End Verification (`3x -I` R4):**
   - Instantiates a tiny toy Dory 2.0 model (`d=64`, `I=2, R=4, O=2`, `k=4`, `V=256`, exact same `configuration_dory2.py`/`modeling_dory2.py` math!) + `eagle_mtp_dory2.py` head on CPU.
   - Runs 3 full training steps of the Option B+ combined loss (`SFT + k=1->4 KL + EAGLE/MTP head + 0.15 last_loop aux`), verifies finite gradients on every trainable parameter, verifies loss decreases, verifies checkpoint export/reload parity (`<= 1e-6`), and runs `nebius_dory2_traces.py --dry-run`!
   - Must pass `-I -B`, `-I -O -B`, and `-I -B -W error` with `0` bare `assert`s, `PYCACHE=0`, `WEIGHTS=0`, and `SHA256SUMS` `100% OK`!

## Receipt
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/DORY2_STAGE1B_PREFLIGHT_RECEIPT.md` summarizing:
- Exact latency & `tok/s` math comparing EAGLE-1 vs Parallel MTP-4 on our `sm_86` RTX 3080 (`M=4` `24.88 ms`, `M=8` `~29 ms`),
- Exact H200 VRAM & wall-clock cost table (`<= $1.80` Modal + `<= $2.00` Nebius),
- Exact CPU tiny-Dory 3-mode R4 test results & `SHA256SUMS` status,
- Ready-to-run exact command lines (NOT executed!) waiting for PI sign-off.
