# SOP-25 x SOP-27 Forensic Why-Peel: `LPI-239` Tidepool Stage-3B v1.1 Measured Surprises (`T1-T4` Sieve)

**Context:** Stage-3B v1.1 (`REPORT_W21_LPI239_STAGE3B_V11_BENCHMARK_RESULTS.md`, `STAGE3B_TIDEPOOL_RECEIPT_S23901_V11.json`) passed **147/147** preflight + **159/159** final checks (`0/0/0` replay diff, `WEIGHTS=0`) and delivered real wins (`48.7k` sites/s = `1.79x` AR / `2.47x` MDLM; Tidepool beat MDLM by `-0.585` CE & `2.25x` accuracy; `lambda` pressure verified causal `+0.046/+0.076` bits; `7.77 <= 9.0` activation bound; `G4` W4 PASS `6.8x–14.6x` less BPB loss than AR; `0` certified flips + `1.62x` speedup) alongside five concrete measured failures (`G1` `34.96%` opt ratio, `G2` `3.04` BPB & `1.57` CE gap vs AR + near-zero `mu`, `G3` `eff_rank = 1.35` collapse, `G5` `2.54%` certified early exits, `G6` visual MSE `0.0256` vs `0.0213`).

**Mission:** Apply **SOP-25 (Expectation-Mismatch Inversion)** + **SOP-27 (Recursive "Why?" Peeling & Four-Test False-Bedrock Sieve `T1-T4`)** directly against `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/src/`, `STAGE3B_TIDEPOOL_RECEIPT_S23901_V11.json`, and `REPORT_W21_LPI239_STAGE3B_V11_BENCHMARK_RESULTS.md` (strictly read-only on `tidepool/src/` — DO NOT mutate the binary yet!). Isolate the **EXACT mathematical & code root cause** behind EVERY failing gate and test every hypothesis with a small standalone Python diagnostic script (`scratch/lpi206_ml_campaign/diagnose_tidepool_v11_peel.py`, `0` bare `assert`s, R4 parity) over the receipt JSON & exact equations!

## Specific `T1-T4` Questions to Peel Down to Bedrock
1. **`G3` (Min Effective Rank `1.3533` wall / `1.9203` compute — THE CENTRAL MECHANISM?):**
   - Inspect `src/model.hpp`, `src/pressure.hpp`, `src/experiment.hpp` to find **WHERE and WHY** the pooled down-projection input collapses to effective rank `1.35`!
   - Test all three `T1/T2/T3` causes:
     - (`T1`) Did Tidepool's frozen unswept pilot LR (`x1, beta2=0.95` vs AR/MDLM `x4, beta2=0.999`) or initialization / `mu` fixed gain `1.0` starve or collapse rank?
     - (`T2`) Does continuous spherical MSE/cosine regression toward `GF(16)` RS codewords force the Bayes-optimal predictor `E[z | context]` toward the **low-rank centroid of ambiguous codewords** (causing BOTH rank collapse `1.35` AND weak margin `G5` `2.54%` AND poor calibration `G2` `4.94` BPB)? Check exact Bayes-optimal norm & rank of `E[z]` under uniform/skewed byte entropy!
     - (`T3`) Does repeated application of the shared L2 PLC scan core (`K` synchronous steps with spherical normalization) act as a **power-iteration rank-1 projector** (Perron-Frobenius contraction toward the dominant singular vector!), AND how does `lambda > 0` pressure solve resist vs amplify it?
2. **`G2` (`3.04` BPB Gap vs `AR` + `2.25x` Win Over `MDLM` + Near-Zero `mu`):**
   - Quantify the exact decomposition of the `Tidepool` vs `AR` gap (`4.942` vs `1.901` BPB; `4.474` vs `2.906` 16-hole CE) across:
     - (i) **Diffusion vs AR sample-efficiency / supervision density** (AR supervises all 64 sites per step with exact CE; MDLM also got `5.085` BPB / `5.059` CE — proving `~2.15–3.18` bits of the gap is **diffusion-objective/training-budget**, NOT Tidepool's spherical core!),
     - (ii) **Unswept LR (`1x` vs `4x`) & `mu` dead weight** (why did `mu = 0` give `+0.0015` wall / `-0.0011` compute? Check its exact magnitude/gradient scale in `src/pressure.hpp`!),
     - (iii) **External `GF(16)` RS codec readout vs direct 256-way softmax** (how much calibration BPB is lost by converting spherical chord distance to 256-byte probabilities via temperature/kernel vs direct log-odds?!).
3. **`G1` (`34.96%` Optimizer/Reduction/Packing Ratio vs `< 15%`):**
   - Break down exact ms/step for forward/backward vs optimizer vs gradient reduction vs packing in `STAGE3B_TIDEPOOL_RECEIPT_S23901_V11.json`! Confirm whether `G1` is a pure **`T1` engineering inversion** (the L2-resident core ran so fast at `48.7k` sites/s that per-step scalar AdamW/reduction/packing dominated wall time — fixable via AVX-512 fused AdamW + microbatch gradient accumulation!).
4. **`G5` (`100%` Early Windows, `0` Certified Flips, `1.62x` Speedup, Yet Only `2.54%` Certified):**
   - Check the exact distribution of `gap` vs `32 * R_k * kappa_fp`! Is `32 * R_k * kappa_fp` catastrophically over-conservative (a **`T2` Lipschitz-bound slack** by `10x–30x`), OR is `gap` tiny because of `G3` rank collapse? Compute exact flip rate across tightened thresholds!
5. **`G6` (Visual `8x8` Easy `0.0143` vs Hard `0.0416` MSE):**
   - Explain why easy visual tiles were `2.9x` cleaner than hard tiles and whether `G3` rank collapse (`1.35`) + `2D` RoPE/circle-codec coupling caused the `0.0256` vs `0.0213` AR gap!
6. **Concrete Tidepool v2.0 Upgrade Blueprint (Ranked by Expected BPB / Rank / Speed Gain, with Exact Kill Gates):**
   - Synthesize the top 4–5 surgically targeted, zero-bloat upgrades for Tidepool v2.0 (preserving pure C++20 + AVX-512, L2-resident core, `98,688` param parity, and `G4` W4 dominance!) that directly resolve `G1`, `G2`, `G3`, `G5`, and `G6`!

## Deliverables
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/diagnose_tidepool_v11_peel.py` (exact `T1-T4` diagnostic script over `STAGE3B_TIDEPOOL_RECEIPT_S23901_V11.json`, `0` bare `assert`s, R4 parity).
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_LPI239_STAGE3B_V11_SURPRISE.md`:
   - Put a **compact `<=22`-line Executive Table right at the top** classifying every gate (`G1`–`G6`) by `T1/T2/T3/T4` verdict, exact root equation/file:line, and exact Tidepool v2.0 fix!
   - Zero em dashes (`—`), strictly public-safe (`0` private repo paths).
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_SOP27_PEEL_V11.md` (8-line summary receipt).
