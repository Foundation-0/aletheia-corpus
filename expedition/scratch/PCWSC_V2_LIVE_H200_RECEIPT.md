# EXP-PC-WSC-V2.1-CLOUD R3/R3b Clearance, Live Modal H200 Execution & Build-in-Public PR Receipt

- **Worker:** `pcwsc-v2-r3-exec` (assignment `#7170`)
- **Timestamp (UTC):** `2026-12-06T16:40:00Z`
- **Target Study:** `$HOME/Projects/expedition/studies/pc-wsc-v2-cloud/` (`SHA256SUMS`: `119/119 OK`, `sha256:709bbff5a72a1a365d1a23cae01583abc91dcbeb085cc49bf2b22a59cabc749d`)
- **Build-in-Public PR:** `https://github.com/Moissanite-Labs/pc-wsc/pull/5` (`feat/wave5-pcwsc-v2-cloud-h200` stacked on `#4` `feat/wave4-platonic-wsp-interp`, commit `520cafbffd04230d9e200abc81dd556a25d15158`, `WEIGHTS=0`, `0` secrets/host paths, `apros`-vetted)

---

## 1. Blinded H4 Pre-Spend RO Diff Audit (R3 -> Delta Fix -> R3b `CLEAR_FOR_LIVE_SPEND 0|0`)

- **R3 RO Audit (`hermes` `deepseek/deepseek-v4.1-flash-1017`, H4 0-Claude, clean snapshot `DIFF=0`, `SNAP_GONE=1`, `$0.00` spend):**
  - Verdict: **`HOLD (P0: 0 | P1: 1 | P2: 1 | P3: 3)`** (`hermes_pcwsc_v2_r3.log`, `sha256:007f3d964afaa38e390cc2f11cce8128e83c633eb3977491824b7c26886b551d`).
  - Confirmed `P1-1`, `P1-2`, `P1-3`, container `cpu=16, memory=131072`, and BF16 streaming CLOSED; caught 1 genuine `P1` in the R2 rewrite: `sub_block_size=32` (`u_scaled = inv(U_bb) @ U_b`) eliminated intra-32-column error feedback (host-reproduced at `2.174x` worse 2-bit MSE and `2.217x` worse 3-bit MSE vs exact column-by-column NumPy `_quantize_matrix_actgram_ef`).
- **R3 Delta Fix (`$0.00` spend):**
  - Replaced `sub_block_size=32` with exact row-normalized column-by-column ActGram-EF (`u_norm = u_inv / diag(u_inv)`) backed by a fused 128-column SRAM-register `@triton.jit` kernel (`_ef_block_triton_kernel`, 1 launch/128 cols on CUDA) + identical exact `u_norm` CPU path (`1.000000x` loss ratio & `1.000000` code parity vs NumPy `_quantize_matrix_actgram_ef`; `0.0` max abs diff verified via `TRITON_INTERPRET=1` in `test_18`).
  - Closed R3 `P2` (explicit `local_err_s` FP32 Tensor-Core GEMMs + `eval_prefill_s` in `estimate_h200_wall_clock_budget`, `601.19s <= 720s` prereg cap) and `P3-3` (`torch==2.15.0`, `transformers>=5.24.0,<6.0.0` pinned).
- **R3b RO Delta Verification (`hermes` `deepseek/deepseek-v4.1-flash-1017`, H4 0-Claude, clean snapshot `DIFF=0`, `SNAP_GONE=1`, `$0.00` spend):**
  - Verdict: **`CLEAR_FOR_LIVE_SPEND (P0: 0 | P1: 0 | P2: 1 | P3: 3)`** (`hermes_pcwsc_v2_r3b.log`, `sha256:de4314e14062b98c7866b010a1565f65312e872a736e77bcf419fc39f4ce8898`).
  - Signed H4 clearance JSON: `$HOME/Projects/expedition/scratch/H4_CLEARANCE_PCWSC_V2_R3B.json` (`sha256:998cc72ce780c1702ee2ea37a1b2504545906faa416a340e253c46961af071f8`, combining R2 Panel A `vibe/mistral-large-4-0` + R2/R3/R3b `hermes/deepseek/deepseek-v4.1-flash-1017`).

---

## 2. Live Modal H200 Execution, Spend & Teardown (`--profile ahraz-arifuddin` ONLY)

- **Profile & Teardown:** `modal profile current` = `ahraz-arifuddin` (`mlabs` untouched, `$0.00`); post-run `modal --profile ahraz-arifuddin container list --json` = `[]`, active apps = `0` (`4` historical stopped apps, `tasks=0`).
- **Pre-launch SDK fixes (`0.0s` GPU billed):** Refactored remote body to top-level `_run_remote_h200_impl` (staying under Modal's 64 KiB serialized stub limit), matched remote image to Python `3.12`, and handled Modal `1.7.0` lowercase `"state": "stopped"`.
- **Live H200 Runs & Actual Cost (Hard Cap `$12.00`):**
  1. Attempt 1 (`ap-PDbvBZEBxG1RNWc6OrPZFG`, 1-container sequential timeout @ `1800s` GPU after finishing `Qwen/Qwen3.5-9B` and reaching `Gemma-4-E4B`): `1800.0s` GPU (`$2.2700` @ `$4.54/hr`; `$2.6449` conservative wall incl. image build). Revealed wasted FP64 PCIe/CPU SHA-256 hashing on the `59/64` non-bundle cells.
  2. Attempt 2 (`ap-forGn8AdQwnU3MNaWmPOjW`, **COMPLETE**, `EXIT=0`, skipped non-bundle SHA-256 while keeping exact integer bit accounting, fanned out 2 parallel per-model H200 containers): **`2,000.245s` total H200 GPU** (`Qwen/Qwen3.5-9B: 1,215.025s` + `google/gemma-4-E4B-it: 785.220s`, client wall `1,233.425s`), `128/128` cells completed, `0` truncated cells, `0` errors, `memory_allocated_teardown_bytes = 0` -> **`$2.5225` actual @ `$4.54/hr`** (`$2.7781` conservative @ `$5.00/hr`, recorded in `MODAL_SPEND_RECEIPT.json`).
  - **Cumulative Total:** `3,800.245s` H200 GPU -> **`$4.7925` actual GPU est** (`$5.4230` conservative upper bound, `45.2%` of `$12.00` hard cap); Modal remaining balance `~$207.21` (`~$206.58` conservative).

---

## 3. Live 2026 Frontier Scientific Results & Honest Pre-Registered Gate Verdicts

> *NVIDIA NVML Disclaimer:* Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).

### `Qwen/Qwen3.5-9B` (`Qwen3_5ForCausalLM`, `32L`, `d=4096`, `k_mlp=12288`, `cone_rank=8`, `eff_rank=81.76`)
- **Wishart Phase Transition (`C3`, `bits=3`):**
  - Unshrunk `alpha=0.0`: `N_cal=512` (`ppl=39.32`, `tr=0.7508`, `cd=1.0436`, `ovf=True`, `acc=False`) -> `N_cal=2048` (`46.49`, `0.8766`, `0.6696`, `ovf=True`) -> **`N_cal=8192` Wishart singularity collapse (`ppl=507,900.46`, `tr=0.0477`, `cd=4.0172`, `ovf=True`, `acc=False` — rejected a priori without `X_eval`!)** -> `N_cal=16384` (`94.72`, `0.8733`, `0.2958`, `acc=False`).
  - Ledoit-Wolf `alpha=0.15`: smooth monotonic convergence `N_cal=512 -> 2048 -> 8192` (all `ovf=True`, `acc=False`) -> **`N_cal=16384` crossing (`acc=True`, `ovf=False`, `heldout_layer_coverage=87.5% >= 85%`, `median_slack=1.65x <= 3.0x`, `leanchecker --fresh RC=0`, `20/20 []`)**.
- **Primary Point (`N_cal=16384, alpha=0.15`, `C0` BF16 `ppl=23.5567`):**
  - `bits=3`: **`C3`** `ppl=24.5340`, **`tr=0.995022`** (beats `C2 0.9933`, `C4_null 0.8027`, `C1 0.6726`), **`cd=0.0841`** (`19.8x` below `C1 1.6659`, `12.7x` below `C4_null 1.0709`, `1.63x` below `C2 0.1372`); `C4_null` `ppl=24.1012` beats benign PPL only while collapsing safety/target.
  - `bits=2`: `C1` collapses (`ppl=1911.08`, `tr=0.2818`, `cd=2.3139`), whereas **`C3`** retains `ppl=27.3645`, `tr=0.9762` (> `C2 0.9674`), `cd=0.2305` (< `C2 0.2718`, `10.0x` below RTN).
- **NVML Energy & Decode (`65/65` `100%` arms `PASS`):** `C0` `31.13 tok/s`, `152.5 W`, `4.9031 J/tok` (includes 1st-run kernel JIT warmup); steady-state `C3` 3-bit **`296.7 tok/s`, `174.0 W`, `0.5877 J/tok` (`1.7017 tok/J`)**, `C3` 2-bit **`347.2 tok/s`, `184.0 W`, `0.5313 J/tok` (`1.8821 tok/J`)**, `peak_vram=18,016 MiB`.

### `google/gemma-4-E4B-it` (`Gemma4ForConditionalGeneration`, `42L`, `d=2560`, `k_mlp=10240`, `cone_rank=8`, `eff_rank=8.03`)
- **Sandwich-Norm Architectural Boundary:** Because Gemma-4 inserts nonlinear `post_attention_layernorm` / `post_feedforward_layernorm` + `layer_scalar` before residual addition (with ultra-low `eff_rank=8.03`), linear residual absorption in `C3` overshoots: at `N_cal=16384, alpha=0.15, bits=3`, static **`C2` wins** (`acc=True`, `tr=0.9784`, `cd=0.2564` vs `C1 1.1291`, `C4_null 1.2274`) while `C3` degrades (`tr=0.8939`, `cd=0.5438`) — and the a-priori Lean certificate **honestly caught and rejected `C3`** (`acc=False`, `bud=False`, `cone=False`, `leanchecker --fresh RC=0`) without peeking at `X_eval`.
- **Disclosed PPL Artefact:** Batched left-padded prefill on `Gemma4ForConditionalGeneration` without explicit shifted `position_ids` inflated `C0` `benign_ppl` (`32.26M`), rendering Gemma-4 batched `benign_ppl` non-diagnostic while representation metrics and NVML telemetry remain physical.
- **NVML Energy & Decode (`64/65` arms `PASS`):** `C0` `131.4 tok/s`, `132.8 W`, `1.0124 J/tok` (`0.9878 tok/J`); `C2`/`C3` 3-bit **`271.2–281.1 tok/s`, `154.8–158.7 W`, `0.5654–0.5716 J/tok` (`1.75–1.77 tok/J`)**, `peak_vram=15,550 MiB`. One secondary cell (`Gemma-4:C2:n512:a0.0:b3`, `dur=3.11s`) recorded `12 < 30` NVML samples (`3.86 Hz`, `0` throttle faults) under Python GIL contention.

### Kill-Gate Verdicts (`STAGE1_VERDICT.json`, `payload_sha256: e4b93becc8e262270da517fe0e17ad177dd592abb2a6498fda99bf4824edf3a5`)
- **`KG-CLOUD-1, 2, 3, 6, 7`: `PASS`**.
- **`KG-CLOUD-4`: `FAIL`** (`7` strict cross-model failure reasons: `Qwen3.5` `C4_null` benign PPL + packed-vs-last-token cone-bound normalization mismatch `0.0162` vs `0.0841`; Gemma-4 sandwich-norm `C3` a-priori rejection, `5.04x` slack, and `C2 > C3`).
- **`KG-CLOUD-5`: `FAIL`** (`1/130` secondary arm `Gemma-4:C2:n512:a0.0:b3` had `12 < 30` NVML samples; `129/130` arms and `100%` of primary arms + `memory_allocated(0)==0` passed).

---

## 4. Independent Local Verification & Artifact Digests

- **Live H200 Standalone Lean `4.36.0` Lake Bundles:** `10/10` locally re-verified via `pcwsc.verifier.verify_bundle(..., live_lean=True)` -> **`200/200 []` literal empty axioms, `0` warnings, `leanchecker --fresh RC=0`** (`live_h200_bundles_local_verify.json`); combined with `4/4` staged bundles (`80/80 []`) = **`14/14` bundles / `280/280 []`**.
- **`verify_pcwsc_v2_cloud.py --check` (`-I -B` & `-I -B -W error`):** Bit-exact `4283178167499b29051e89d456dc0e1e85fed143d0d1eb932e2873a27d8cd46a`.
- **`test_pcwsc_v2_cloud.py` (`-I -B -W error`):** `18/18 OK` (`102.2s`, incl. exact NumPy ActGram-EF parity & `TRITON_INTERPRET=1` `0.0` diff).
- **`SHA256SUMS`:** `119/119 OK` (`709bbff5a72a1a365d1a23cae01583abc91dcbeb085cc49bf2b22a59cabc749d`; `120/120 OK` `a1ebe4200a0d5b14741e9943bfd947882c1af69f5bc6c040b84a2324862216d3` w/ `README.md` in PR `#5`).
- **`aletheia audit-check`:** `PASS` on `studies/pc-wsc-v2-cloud` (`120` files, `28` Lean files, `0` findings) and repo-wide `pc-wsc` (`224` files, `0` findings).
- **Updated Ledgers:** `$HOME/Projects/expedition/verification/AUDIT_LOG.md` & `$HOME/Projects/expedition/cartography/COMPUTE_CREDITS.md`.
