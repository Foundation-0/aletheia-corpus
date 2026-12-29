# Real-Silicon RTX 3080 Strike (`GPU_STRIKE13`): Layer-Wise Zero-FLOP Observer-Medium Flat-Field & Wiener Cascade Deconvolution on `Dory-2.0-4B-SphereMap-v4-LUT4`

## Scientific Question & Law-5 Bare Operator
In `GPU_STRIKE12` (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike12_fullstack_observer_and_kv_bifurcation/`), a single final-layer diagonal affine correction (`y_i = a_i x_i + b_i`) improved `Dory-2.0-4B-SphereMap-v4-LUT4` BOTH in-distribution (`21.016 -> 20.967`) AND out-of-distribution (`5.131 -> 5.108`), whereas low-rank `costar_kl_r16/r32` overfit OOD (`eval_ood` KL `0.03943 -> 0.04103/0.04213`).

Under the **Observer-Medium Noise Inversion** hypothesis (`y = H(x) + eta`, see `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi411_observer_medium_deconvolution/OPUS56_LPI411_INVERSE_THEORY.md`), each quantized transformer layer acts as an optical medium introducing per-channel gain attenuation (`a_{\ell,i} != 1`) and DC offset (`b_{\ell,i} != 0`). Compensating ONLY at the final readout ignores multiplicative error propagation across all layers.

**Exact Zero-FLOP Transfer Test:**
Can per-layer **flat-field gain calibration** (`a_{\ell,i}` folded directly into existing `RMSNorm` / `SphereMap` output scales -> **EXACTLY `0` extra runtime FLOPs and `0 B` extra weight bytes**!) — estimated with **Wiener / James-Stein empirical-Bayes shrinkage** toward `1.0` AND computed **sequentially through the propagating quantized medium (cascade)** rather than teacher-forced — significantly reduce held-out **OOD** KL divergence & perplexity relative to the FP16/BF16 reference model on real RTX 3080 silicon?

## Exact Local Inputs (OFFLINE ONLY — `HF_HUB_OFFLINE=1`)
- Quantized model: `[REDACTED_SECRET:unix_home_path]/hf-releases/Dory-2.0-4B-SphereMap-v4-LUT4` (read-only! NEVER mutate!)
- Prior reference & loader/eval datasets: inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike12_fullstack_observer_and_kv_bifurcation/` to locate the exact cached FP16/BF16 base `Dory-2.0-4B` checkpoint, tokenizer, in-distribution calibration/eval split, and disjoint OOD eval split (using the EXACT same held-out splits so comparisons are strictly apples-to-apples!).
- Python environment: `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B` (`PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True`, `HF_HUB_OFFLINE=1`).
- **Mandatory Host Resource Guard (`K-06`):** Wrap EVERY GPU run via:
  ```bash
  time env PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 \
    python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" \
    --exec --min-mem-gib 10 --require-gpu-idle --wait-seconds 600 --timeout-seconds 1200 -- \
    [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B ...
  ```
- Single-pass GPU budget (`<= 15` minutes total GPU wall time!). Init `cuda:0` before `reset_peak_memory_stats`, chunk logits to stay `< 7.5 GiB` VRAM on 8 GiB RTX 3080, capture real NVML telemetry (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`), and confirm clean GPU teardown (`torch.cuda.memory_allocated() == 0`, `nvidia-smi < 50 MiB`).

## Arms & Mandatory Adversarial Controls (strict train-calib / ID-eval / OOD-eval separation!)
Evaluate ALL arms on BOTH held-out **in-distribution eval** AND completely disjoint **OOD eval** (reporting exact PPL, exact KL divergence vs FP16/BF16 teacher logits, and top-1 agreement):
1. **Baseline A — Unmodified `Dory-2.0-4B-SphereMap-v4-LUT4`** (zero change).
2. **Baseline B — Final-layer-only `diag_affine`** (reproducing `GPU_STRIKE12` reference arm).
3. **Arm 1 — Layer-wise Teacher-Forced OLS Flat-Field** (per-layer diagonal gain `a_{\ell,i}` folded into existing scales/norms at 0 extra FLOPs, estimated from independent teacher-forced layer inputs on calib split).
4. **Arm 2 — Layer-wise Teacher-Forced Wiener / James-Stein Shrinkage Flat-Field** (shrinks noisy channel gains toward `1.0` using channel variance / jackknife uncertainty on calib split — zero extra FLOPs).
5. **Arm 3 — Layer-wise Sequential Cascade Wiener Flat-Field** (calibrates layer `\ell` on the *actual compensated quantized activations* propagated from layers `1..\ell-1`, directly inverting cumulative medium drift — zero extra FLOPs!).
6. **Arm 4 (Ablation) — Layer-wise Cascade Wiener Gain + Bias** (tests whether per-layer dark-frame offset `b_{\ell,i}` helps beyond gain-only flat-field; clearly note if adding biases adds `O(L*d)` params/ops).
7. **Arm 5 (Mandatory Null Control) — Permuted-Channel Matched Null** (applies the exact same learned cascade gains `a_{\ell,\pi(i)}` with a random per-layer channel permutation `\pi` — MUST worsen KL/PPL, proving genuine channel-aligned medium inversion rather than scale regularization!).
8. **Arm 6 (Bonus Orthogonal Check if fast & fits budget) — Exact Quantization-Error Medium Spectrum Audit:** Measure per-layer cosine attenuation `a_{\ell,i}`, dark-frame fraction, and cumulative error growth rate across depth (`\ell = 1..L`) to answer *WHY* (SOP-27!) cascade gain inversion succeeds or hits a physical floor!

## Preregistered Falsifiable Kill Gates (Honest Reporting — PASS or NO_RELEASE!)
- **K-1 (Zero-FLOP OOD Gain):** Best zero-FLOP folded arm (Arm 1/2/3) reduces held-out **OOD KL divergence vs FP16 teacher by `>= 10.0%`** relative to unmodified `SphereMap v4-LUT4` AND beats BOTH Baseline A and Baseline B (`final-layer diag_affine`) on held-out OOD KL & PPL, while Null Arm 5 worsens OOD KL/PPL!
- **K-2 (Cascade vs Teacher-Forced Physics):** Sequential Cascade (Arm 3) beats Teacher-Forced (Arm 2) on held-out OOD KL (testing whether cumulative multi-layer medium drift is real and invertible).
- **K-3 (Zero Overhead & Exact Folding):** Folded zero-FLOP checkpoint achieves `0 B` extra weight bytes, `<= 1.0%` decode `tok/s` delta (within measurement noise, `>= 3` timed runs with CUDA events + NVML), and bit-exact/near-exact (`< 1e-4` max logit diff) equivalence between explicit runtime scaling and folded weight scales!

## Deliverable & Reporting
- Work dir: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike13_medium_cascade_flatfield/`
- Deliverable dir (ZERO model weights saved inside `expedition/`! `WEIGHTS=0`!):
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike13_medium_cascade_flatfield/deliverable/`
  containing clean reproducible scripts (`calibrate_cascade.py`, `eval_arms.py`, `test_fold_invariants.py`), `results/summary.json`, `results/nvml.json`, `results/layer_spectrum.json`, `README.md`, and `SHA256SUMS`.
  (If K-1..K-3 ALL PASS and produce a genuinely superior folded checkpoint, stage any exported checkpoint ONLY under `[REDACTED_SECRET:unix_home_path]/hf-releases/dory-2.0-4b-spheremap-v4-cascade-flatfield/` — NEVER inside `expedition/`! If any kill gate fails, report `VERDICT: NO_RELEASE` honestly and do NOT stage a checkpoint.)
- Verify `test_fold_invariants.py` in all 3 R4 modes (`-I -B`, `-I -O -B`, `-I -B -W error`, zero bare `assert`s), verify `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict deliverable/README.md` (`0/0`), and verify `sha256sum -c SHA256SUMS`.
- Write concise final report (`<= 55` lines) to:
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike13_medium_cascade_flatfield/ASTRA_GPU_STRIKE13_REPORT.md`
  with exact kill-gate table, all 7 arms' ID/OOD PPL & KL table, NVML power/energy numbers, physical depth-spectrum diagnosis, and honest verdict (`PROMOTE` or `NO_RELEASE`).
