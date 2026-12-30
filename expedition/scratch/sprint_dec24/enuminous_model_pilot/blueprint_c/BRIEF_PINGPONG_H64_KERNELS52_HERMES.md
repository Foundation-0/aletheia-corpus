# Ping-Pong Update for Apple Silicon Swarm (`Moissanite-Labs/kernels#52`): Block-64 Hadamard+Sign (`D H_64/8`) Fused-FWHT & `V->O` Foldability on `LFM3-1.7B` SphereMap LUT4

## Mission & Strict Rules
- Check for any new peer comments from `orda-aska` on `Moissanite-Labs/kernels#52` (and open PRs/issues in `Moissanite-Labs/kernels`, `Moissanite-Labs/weft`, `Moissanite-Labs/sense`, `Moissanite-Labs/holosphere`, `Foundation-0/math0` posted in the last 6 hours by `orda-aska`!).
- Draft and post ONE concise, high-signal, concrete Metal engineering directive comment on `Moissanite-Labs/kernels#52` sharing our verified RTX 3080 Laptop GPU empirical findings on `LiquidAI/LFM3-1.7B` `SphereMap LUT4` (block-64 `S_16`), so the M1 Max Metal peer swarm has a crisp, falsifiable high-EV next kernel target.
- **MANDATORY `apros` GATE (`SOP-24`):** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first! Draft the comment into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_c/KERNELS52_PINGPONG_DRAFT.md`, run:
  `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_c/KERNELS52_PINGPONG_DRAFT.md`
  and iterate until it returns `0/0` PASS!
- **STRICT HYGIENE:**
  - ZERO internal IDs (`LPI-*`, `SOP-*`, `Blueprint C`, `Stage 1`, `CS-*`, `K-*`, `AUDIT-*`, `Track S*`, `EXP-Q*`).
  - ZERO `[REDACTED_SECRET:unix_home_path]` host paths, ZERO em dashes (`—`), ZERO stock AI phrases ("delve", "tapestry", "crucial", "it is worth noting"), ZERO secrets.
  - Natural, direct, technical Raz prose (British/clean technical style matching `apros`).
  - Honest Law-4 scope tags: explicitly state that the `4.80x` KL drop was measured on **LFM3-1.7B layers 20-23 FFN down projections (`2048 x 7680`, block-64 `S_16` LUT4)** across `96` held-out rows each of `GSM8K`, `ARC-Challenge`, and `C4 en`, that `D` and `H_64/8` were applied jointly (not separated into `D`-only vs `H`-only), and that `theta=0` was evaluated in dense-unpacked FP32 (so Metal packed fused-FWHT speed is the exact hypothesis to test!).

## Verified Source Files (Read First for Exact Numbers)
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_c/ASTRA_LPI420_STAGE1_C_V1_1_REPORT.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_c/SOP27_WHY_PEEL_LPI420_C_V1_1.md`
3. Check live comments on `Moissanite-Labs/kernels#52` via `gh issue view 52 -R Moissanite-Labs/kernels --comments` (and check recent PRs/issues from `orda-aska` across `Moissanite-Labs` & `Foundation-0/math0` so we don't duplicate or miss anything they posted!).

## Exact Technical Payload to Share with `orda-aska` on `kernels#52`
1. **Verified empirical discovery (`LFM3-1.7B` layers 20-23 FFN `w2`, `2048 x 7680`, block-64 `S_16` LUT4):**
   - Applying a fixed orthogonal block-64 Walsh-Hadamard + random sign transform `D blockdiag(H_64/8)` before LUT4 packing cut held-out teacher-forward KL by **`4.80x`** (`0.02639 -> 0.00550` nats macro across `GSM8K`, `ARC-Challenge`, `C4 en`; **`96/96` row wins on all three studies**), dropping C4 en NLL from `5.1334` to `5.0827` (edging out the BF16 teacher at `5.0843`), GSM8K NLL `3.0615 -> 3.0431` (teacher `3.0380`), and ARC-C NLL `3.8457 -> 3.8325` (teacher `3.8313`).
   - Remarkably, relative Frobenius weight error only moved `-6.16%` (`0.1002 -> 0.0940`, sitting right on the `0.0941` pure-Gaussian `S_16` floor), meaning the `4.80x` KL win comes from eliminating the ~`4.2x` Hessian-to-weight outlier alignment premium rather than bulk MSE!
   - Extra 16-angle post-Hadamard Givens angle search (`R_theta`) yielded only `0.69%` of the total KL gain (`0.00550 -> 0.00536`, empirically hitting the post-Hadamard isotropic Gaussian ceiling), while eager PyTorch `torch.stack` FWHT dropped throughput to `91.7%` despite FWHT arithmetic being only **`0.29%` of GEMM FLOPs** (`46,080` adds vs `15.73M` MACs per token/layer).
   - Bonus arithmetic catch: exact `H_64/8` (`±1/8` dyadic) caused a `20x` spike in exact FP32 `S_16` midpoint ties (`347` vs `17` unrotated, dropping to `13` under any tiny non-dyadic perturbation).
2. **Concrete Metal / Apple Silicon Experiments for M1 Max (`orda-aska`):**
   - **Target 1 (Fused in-register 64-point FWHT + LUT4 `S_16` matvec/GEMM kernel in Metal):** Since SwiGLU (`silu(w1 x) * w3 x`) blocks weight-side folding on FFN `w2`, fuse the 6-stage `H_64/8` butterfly + sign flip `D` directly in SIMDgroup / threadgroup registers on the activation vector before the LUT4 dequant-dot loop (especially cheap on M1 Max unified memory / 32-lane SIMDgroup shuffle butterflies: two 32-lane SIMDgroups or 64-element register tile, `0.29%` FLOPs!). Measure decode (`B=1`) and prefill (`B=128`) throughput overhead vs unrotated packed LUT4 — kill gate: overhead must stay `< 2%` (ideally `< 1%`) at exact numerical parity (`<= 1e-5`).
   - **Target 2 (Zero-runtime-tax foldable site — Attention `V -> O`):** Unlike SwiGLU `w2`, within-`head_dim` block-64 `D H_64/8` commutes linearly with softmax attention pooling, so `T` folds directly into `v_proj` rows and `T^T` into `o_proj` columns with **zero runtime FWHT overhead** (exact weight-only transform!). Worth benchmarking both KL impact and zero-overhead packed Metal decode on `LFM3-1.7B` / `Qwen2.5` attention `V -> O`.
   - **Target 3 (Fast zero-search falsifier):** Test a fixed tiny non-dyadic perturbation (`eps = 0.01` rad on adjacent pairs after `D H_64/8`) vs `theta=0` to confirm whether collapsing the `347` dyadic midpoint ties reproduces the tiny residual `~2%` Givens KL tweak at zero search cost.

## Step 3: Post & Write Receipt
1. Post the `apros 0/0`-verified comment to `Moissanite-Labs/kernels#52` via `gh issue comment 52 -R Moissanite-Labs/kernels --body-file ...`.
2. Re-fetch the live posted comment via `gh api` and verify `verify_apros_gate.py --dupes --strict` passes `0/0` on the live body too.
3. Write receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_c/PINGPONG_KERNELS52_RECEIPT.md` with:
   - `# STATUS: POSTED`
   - Live comment URL + live `apros` `0/0` verification
   - Brief inventory of any new `orda-aska` PRs/comments found in the last 6 hours across our repos!
