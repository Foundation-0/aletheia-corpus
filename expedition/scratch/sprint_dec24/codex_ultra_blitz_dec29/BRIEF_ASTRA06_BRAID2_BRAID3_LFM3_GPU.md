# ASTRA-6: Savant Braid 2 + Braid 3 on RTX 3080 GPU — Custom-LUT Fused-Decode Relabel Fix (`207/64`), `>= 3`-Lineage `LFM3` `M2` + Contractive Quaternion Observer Deconvolution, & Paired Zero-Shock Birth

## Mission & Hardware Guard (`K-06`)
- Working directory: `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra06_braid23_lfm3_gpu`
- Model/speed: Codex `gpt-6.3-astra --thinking xhigh` (NORMAL SPEED ONLY).
- **STRICT RTX 3080 GPU GUARD (`K-06`):**
  - Before EVERY GPU script, verify NO Lean jobs are running (`pgrep -x 'lake|leanchecker'` empty) and wrap GPU runs with:
    `time env PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True HF_HUB_OFFLINE=1 python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 10 --require-gpu-idle --timeout-seconds 1800 -- "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B ...`
  - Keep peak VRAM safely under `7.2 GiB` (`< 8 GiB` card), chunk logits to prevent OOM, initialize `cuda:0` before `reset_peak_memory_stats`, collect real NVML power/energy telemetry (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`), and leave GPU clean (`< 50 MiB`) after teardown.

## Primary T⁰ Artifacts to Inspect First
1. `$HOME/Projects/expedition/scratch/sprint_dec24/portal_enuminous/INBOUND_DECODE_FIBER_LINEAGE_REPORT.md` (exact `207/64` custom-LUT fused-decode relabel defect, `10647/2048` Gaussian tie asymmetry, and LFM3 v2 `1/3` study-lineage veto!)
2. `$HOME/hf-releases/LFM3-1.7B-SphereMap-LUT4-Deconv-v2` and `$HOME/hf-releases/LFM3-1.7B-SphereMap-LUT4-Deconv` (frozen checkpoints, LUT/PTX/Triton/CUDA fused decode paths, and existing evaluation code!)
3. Local `Moissanite-Labs/kernels` repo (`$HOME/Projects/silikernels` or fresh clone of `Moissanite-Labs/kernels` into `$HOME/.cache/pr_stage/astra06_kernels_check` read-only for locating the shipped fused decode kernel!).
4. Local offline datasets under `$HOME/hf-datasets/` and `$HOME/.cache/huggingface/` to construct **`>= 3` genuinely independent study lineages** (disjoint raw corpora, disjoint domains/split families — verified programmatically by the clone-aware lineage equivalence-class gate!).
5. `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/savant_4m_sweep_dec30/SAVANT_4M_HOLOSPHERIC_DEC30_REPORT.md` (Sections: Braid 2 & Braid 3).

## Preregistration First (Mandatory Law-3 Discipline)
BEFORE running any GPU benchmark arm, write and SHA-256 freeze `PREREGISTRATION.json` containing:
- Exact kill gates for all 3 parts below;
- Exact dataset/corpus lineage provenance graph proving **`>= 3` distinct study lineages** (passing the clone-aware equivalence-class gate with zero shared corpus root or split family);
- Exact seed list, window counts (`>= 48` cal / `8` val / `8` test per lineage or matched across lineages), matched null definitions, and NVML board-power methodology.

## Part 1 — Exact Fix & Bitwise Gate for the Custom-LUT Fused-Decode Relabel Bug (`207/64` Residual)
1. Independently reproduce the exact `207/64` defect on a `16 x 256` layer with unit scales, all-positive signs, basis input `x[0] = 1/8`, and code `2 <-> 13` matching LUT/index relabeling (CPU & exact rational oracle return `-207/128`, broken fused path omits the LUT buffer and returns `+207/128`!).
2. Fix the fused CUDA/Triton/PTX dispatch so the custom LUT buffer is ALWAYS passed and indexed by the fused kernel (and also inspect and document/test symmetric tie-breaking vs lower-bin ties for the `10647/2048` oddness defect without breaking existing quantized checkpoints!).
3. Verify on RTX 3080 GPU:
   - Exact `0` bitwise error vs CPU/exact rational oracle across default LUT, `2 <-> 13` relabel, random LUT permutations (`>= 16` permutations), zero-scale rows, and subnormals;
   - Throughput benchmark (tok/s, latency, NVML W) proving the fixed custom-LUT fused kernel retains full fused speed (zero material regression vs hardcoded LUT!).
4. Save a clean, minimal patch/diff + standalone test ready to ship to `Moissanite-Labs/kernels`!

## Part 2 — Braid 2 on Frozen `LFM3-1.7B` Across `>= 3` Independent Study Lineages
On frozen `LFM3-1.7B` (using the fixed custom-LUT fused path!) across **`>= 3` genuinely independent study lineages** (each passing the source-aware lineage equivalence gate — fixing LFM3 v2's `1/3` veto!):
- Compare all 7 arms under identical held-out windows per lineage:
  1. `raw_lut4`: Raw SphereMap-LUT4 quantized baseline
  2. `ema_ctrl`: Equal-storage EMA smoothing control
  3. `blind_pair`: Equal-storage learned blind-pair linear receiver (`W = C S^{-1}` / ridge control)
  4. `u7_observer`: Contractive quaternion observer (`v_t = rho_t^2 p_{t-1} + q_t`, `beta_t = v_t / (v_t + r_t)`, `p_t = (1 - beta_t) v_t`, `m_t = rho_t (1 - beta_t) u_t ⊗ m_{t-1} + beta_t z_t`; explicitly measure scan discrepancy `<= 1e-12`!)
  5. `m2_cov`: `M2` local student-covariance deconvolution (`b_t = -Cov(W_t ΔX_t, X_s) G_{X_s}^{-1}`, `0 B` extra weights / `0` extra inference FLOPs!)
  6. `braid_obs_m2`: Braided `U7 Observer + M2`
  7. `oracle_frame`: Teacher/oracle-only upper bound
- Report per lineage AND aggregate: forward KL vs teacher, NLL/PPL, exact cold-reload logit max abs diff (`MUST == 0`), wall time, and real NVML GPU board power (`nvml_avg_power_w`, `tok/J`, `J/tok`).
- **Matched Nulls (all mandatory!):**
  - Reflected / sign-flipped scale null (`reflected_null` must win `0` windows);
  - Shuffled scale / reversed reliability metadata null;
  - Duplicate-lineage null verifying that the clone-aware lineage gate REJECTS 3 splits from 1 corpus (`insufficient`) while ACCEPTING our `>= 3` distinct lineages!
- **Explicit Kill Gates (report honestly even if an arm loses!):**
  - Kill fused fast path if ANY custom-LUT relabel mismatch `> 0`;
  - Kill `M2` promotion if `< 3` independent study lineages show strictly positive KL drop, or if cold-reload diff `!= 0`, or if reflected null wins `> 0`;
  - Report honestly whether `u7_observer` or `braid_obs_m2` beats `blind_pair` and `m2_cov` (never inflate weak gains!).

## Part 3 — Braid 3: Paired Zero-Shock Birth (`F^+ = F + B_{φ+} - B_{φ-}`) vs Unpaired & Cosine-Reset Controls
Test the exact paired zero-shock birth morphism (`F^+(x) = F(x) + B_{φ+}(x) - B_{φ-}(x)`, initialized identically so `ΔL_0 = 0` to machine precision, first-step descent `ΔL = -2η||J^T g||^2 + O(η^2)`) on a compact frozen/fine-tuned LFM3-scale or matched language+structured-graph backbone on RTX 3080 against:
- Control A: Unpaired single-branch birth (nonzero shock or zero-outgoing saddle);
- Control B: Global-cosine newborn LR reset (Trap-5 control);
- Control C: Affine `df_eff` scaling `λ' = 2λ + 1` control.
Verify exact `ΔL_0 == 0` at birth, exact first-step loss drop matching `-2η||J^T g||^2`, held-out loss + structured-task accuracy across `>= 3` seeds, and real NVML `tok/J`!

## Exact Stdlib Verifier (`3× R4`) & Final Report
- Write a deterministic, stdlib-only exact verifier `verify_astra06_braid23.py` (ZERO bare `assert`s, `Fraction`/`int` exact verification of: custom-LUT `207/64` basis oracle & `0`-error relabel fix, source-aware lineage equivalence-class gate + duplicate-lineage veto, `F^+(x) = F(x) + B_+ - B_-` exact `ΔL_0 = 0` and first-step gradient identity, plus `>= 15` adversarial mutation controls + checksum verification of all GPU telemetry JSONs).
- Confirm 3× R4 parity (`python3 -I -B`, `-I -O -B`, `-I -B -W error`): RC=0, 0-byte stderr, byte-identical stdout SHA-256!
- Write comprehensive report to `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra06_braid23_lfm3_gpu/ASTRA06_BRAID23_LFM3_GPU_REPORT.md` with Law-4 verdicts (`PASS` / `PARTIAL` / `FALSIFIED` per part), exact numbers, NVML receipts, kernel diff summary, and `SHA256SUMS` manifest ready to ship to `Moissanite-Labs/kernels` + `Moissanite-Labs/holosphere`!
