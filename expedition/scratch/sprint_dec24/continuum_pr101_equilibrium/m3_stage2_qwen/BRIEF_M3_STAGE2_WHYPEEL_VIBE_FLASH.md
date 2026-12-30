# Worker Brief — Mandatory SOP-25 & SOP-27 Why-Peel of `LPI-421` M3 Stage-2 (`STOP_KILL_GATE_TRIPPED`)

**Environment & Hygiene Rules (STRICT):**
- CPU-only: `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`. **ZERO GPU use, ZERO Lean builds.**
- Read-only on `STAGE2_M3_VERDICT.json`, `ASTRA_M3_STAGE2_GPU_REPORT.md`, `PREREG_M3_STAGE2.md`, `run_m3_stage2_qwen.py`, `m3_codec_and_stats.py`, and `SHA256SUMS` inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/m3_stage2_qwen/`. Confirm `sha256sum -c SHA256SUMS` (5/5 OK) before and after!
- Any new verification script you write goes in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/m3_stage2_qwen/whypeel_analysis/` and must pass R4 3/3 (`-I -B`, `-I -O -B`, `-I -B -W error`, zero bare `assert`s).

---

## Objective
`LPI-421` M3 Stage-2 on `Qwen2.5-1.5B-Instruct` (`STAGE2_M3_VERDICT.json`, SHA `24caf46e...`) returned an honest scientific split (`# VERDICT: STOP_KILL_GATE_TRIPPED`):
- **Inside fixed 4-bit LUT4 (`1,656 B/tok`):** `mz1_h64_lut4` (KL `0.1345`) beat **4/4** LUT4 controls (`95/96` to `96/96` docs, Holm `p <= 3.67e-27`, `-9.24%` vs `markov_h64_lut4`, `5.60%` prefill overhead).
- **Kill Gate 1 (Bit-Budget Dominance):** `single_slot_8bit_h64_gain` (`1,564 B/tok`, 92 fewer bytes than 2-slot LUT4) hit KL **`0.0646`** (virtually identical to unquantized BF16 `proj_only` `0.0645`), winning `96/96` docs against `mz1_h64_lut4` by **`2.082x`** lower KL!
- **Kill Gate 2 (Fast-Bath Violation):** Deep-block directional ratios climbed **`0.8216` (block 21) -> `0.8827` (block 22) -> `0.9391` (block 23)**, violating the preregistered `<= 0.20` fast-bath Mori–Zwanzig criterion.

Per SOP-25 (Expectation-Mismatch Inversion) and SOP-27 (Retrodictive Future-Back Inversion & Recursive "Why?" Peeling with T1–T4 sieve), peel BOTH surprises to certified mathematical bedrock!

## Required Work
1. **Exact Data Audit (Zero-Shared-Code CPU Script):**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/m3_stage2_qwen/whypeel_analysis/peel_m3_verdict.py` (passes R4 3/3).
   - Parse `STAGE2_M3_VERDICT.json` completely: per-doc KL distributions, layer-by-layer directional ratios & memory kernel norms across all 28 layers, byte-budget vs distortion breakdown (`proj_only`, `single_slot_8bit`, `mz1_h64_lut4`, `markov_h64_lut4`, and all other arms), and exact variance decomposition between projection error (`0.0645` floor) and quantization noise (`KL - KL_proj_only`).
2. **SOP-25 Expectation-Mismatch Inversion (Isolate the Hidden Basis/Rate-Distortion Equation):**
   - **Mismatch A (Precision vs. Temporal Lag):** Compare exact distortion scaling of scalar quantization ($\sim \sigma_x^2 2^{-2b}$) against 2-slot predictive coding at equal total bytes (`B_tot = B_slots + B_meta`). Show quantitatively from the measured `KL - KL_proj_only` excess (`0.0001` for 8-bit vs `0.0700` for 4-bit `mz1` vs `0.0837` for 4-bit `markov`!) why splitting `b` bits across two `b/2`-bit slots (`4+4` vs `8`) explodes quantization floor by `~2^(2*4) = 256x` unless the lag-1 innovation variance collapses by `> 256x`! Derive the exact crossover bit-budget `b*` / correlation threshold `rho*` where 2-slot MZ-1 could EVER beat single-slot at equal bytes, and check whether ANY layer in `Qwen2.5-1.5B-Instruct` crosses `rho*`.
   - **Mismatch B (Slow-Bath Breakdown in Deep Layers 21–23):** Why does the residual directional ratio climb monotonically to `0.9391` near the unembedding layer instead of decaying like a thermal bath (`<= 0.20`)? Connect to the exact operator geometry of late-layer residual streams (coherent next-token direction drift / non-ergodic slow manifold / lack of fluctuation-dissipation separation between fast orthogonal fluctuations and slow macroscopic readout coordinates).
3. **SOP-27 Recursive "Why?" Peeling + T1–T4 False-Bedrock Sieve:**
   - Peel each mismatch layer-by-layer until hitting certified mathematical/rate-distortion bedrock (clearly classifying T1 heuristic vs T2 implementation artifact vs T3 architecture-specific vs T4 fundamental rate-distortion / non-Markovian operator limit).
   - Apply **Future-Back Inversion** and **Law 2b Transformational Steelman**: what is the strongest surviving theorem/mechanism from M3?
     - Option 1: Tight **Rate-Distortion Obstruction** killing naive 2-slot bit-splitting for KV/state caches at moderate precision (`>= 4 b/dim`), while proving where ordered lag-1 memory *does* help (e.g., sub-3-bit / ternary regimes where `b` is already fixed at minimum hardware width, OR cross-layer state transport where slots are already free in memory).
     - Option 2: Separate the `0.0645` subspace projection error (`proj_only`) from quantization error: is `H=64` subspace truncation already the dominant bottleneck once 8-bit scalar quantization achieves `0.0001` excess KL?
   - Propose at most ONE concrete, falsifiable follow-up kill-gated experiment (or explicitly recommend `CLOSE_M3_WITH_OBSTRUCTION_THEOREM` if no high-EV salvage survives the math).
4. **Stage Honest Negative Summary Candidate for `Foundation-0/continuum#103` (`analysis/ml_bridge/REPORT_CANDIDATE.md`):**
   - Draft `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/m3_stage2_qwen/whypeel_analysis/ML_BRIDGE_REPORT_CANDIDATE.md` following `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` + `source-examples.md` and gate it with `verify_apros_gate.py --dupes --strict` -> **0/0**!
   - ZERO model/vendor/CLI names, ZERO `/home/` paths, ZERO internal IDs (`LPI-`, `SOP-`, etc.), ZERO em dashes (`—`). Concise, honest, crystal clear: states both what worked (ordered lag-1 memory beat all 4 matched 4-bit controls on 95-96/96 documents) and exactly why the equilibrium fast-bath hypothesis failed on deep transformer layers and lost to equal-byte 8-bit single-slot coding.

## Deliverable
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/m3_stage2_qwen/M3_STAGE2_SOP25_27_WHYPEEL.md` starting with:
`# VERDICT: M3_WHYPEEL_COMPLETE`
Include:
- Verified `SHA256SUMS` (5/5 before == after) and `peel_m3_verdict.py` R4 3/3 pass summary
- Exact distortion-rate decomposition table & crossover equation `(b*, rho*)`
- Layer-by-layer slow-bath telemetry & operator explanation
- Full SOP-27 T1–T4 recursive peel ladder
- Clear recommendation (`CLOSE_WITH_OBSTRUCTION` vs single kill-gated salvage)
- Confirmation that `ML_BRIDGE_REPORT_CANDIDATE.md` passed `verify_apros_gate.py --dupes --strict 0/0`
