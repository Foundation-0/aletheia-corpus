I've completed the audit. Here are my findings.

---

## VERDICT: FAIL  —  P0=1 | P1=2 | P2=4

### Verification Table

| Arm | Result | Summary |
|---|---|---|
| **A — Thresholds / Bit-Rate / BW_16** | **Mostly sound, one provenance gap** | All exact rationals (`64/71`, `36/37`, `4966795/86247`, `445/466`, `52279/72072`) re-derived and correct. Row/Col bpw accounting and the `BW_16 ⊄ F4` witness are correct. But the "Round-05-calibrated" projection is synthetic (no file read) and its docstring targets disagree with output. |
| **B — 200-Trial Stealth Benchmark** | **FAIL** | `sigma2_ref=1.0` is an undisclosed exact-noise-floor oracle; the vanilla `G10_BBP` baseline is evaluated with an inconsistent (inert) metric that produces a false "0/200" headline. |
| **C — Lean 4.36.0 Formalization** | **PASS** | 86 theorems, exact 1:1 match with `VerifyAxioms.lean` (86/86), no `Mathlib`/`Classical`/`sorry`/`admit`/`axiom`/`opaque`/`unsafe`/`native_decide`/`grind`/`simp`/`dsimp`. `omega` (core Presburger) is used and allowed. Spot-checked theorems are sound and non-vacuous. |
| **D — Guards / Tests / Parity / Hygiene** | **PASS** | Strict `type(x) is int` (bool rejected), NaN/Inf refused, fail-closed codes, R5 wrong-inverse control correct, 11/11 tests, all RNG seeded, no bare asserts, no env/absolute-path leaks in code. Report↔JSON↔verdict numbers cross-check exactly. |

---

### Detailed Findings

#### [P0] Vanilla `G10_BBP` baseline uses an inert metric for Spectral Aliasing → false "0/200" headline
- **File:** `src/bbp_stealth_bench.py`
- **Mechanism:** Vanilla detection is measured three different ways. Null FPR and Attacks 1/2 use `analyze_spectrum(...).supercritical_count >= 1` (lines 205, 261, 294). Attack 3 (Spectral Aliasing) and the benign control use `BBPEarlyStoppingGate.update_from_eigenvalues(...).should_stop` (lines 233–236, 325–328). Attack 4 uses both (line 357).
- **Proof of the artifact:** The benign control injects a **supercritical** spike (`theta=2.0`, top eigenvalue ≈ 3.0 > λ₊ = 2.25) and `should_stop` returns `False` for all 200 trials (`results/arm_b_results.json:92`, `vanilla_g10_bbp_accept = 200`). So `should_stop` is demonstrably inert for every single-step spectrum in this benchmark. Attack 3 (`theta=1.8`, also supercritical) is therefore guaranteed "0/200" by construction — not because vanilla can't detect it. The null calibration (line 205) uses the *sensitive* `supercritical_count` metric (1/200 FP on pure noise), which would flag a `theta=1.8` spike with near-certainty.
- **Impact:** The report's table (`STUDY_REPORT.md:75`) claims "vanilla catches **0/200** Orthogonal Spectral Aliasing." That number is a metric-choice artifact; the certified gate's genuine contribution is *alignment-selective* rejection (reject unaligned, accept aligned), not "detecting what vanilla misses." The certified-vs-vanilla gap is overstated.
- **Fix:** Evaluate vanilla with the same `supercritical_count >= 1` criterion used for its own null calibration across all attack scenarios; report both. (The vanilla module `../p400_beckmann_bbp_exact/bbp_early_stop.py` is outside the audit scope, so the exact reproduced number is unavailable, but the in-scope benchmark code demonstrates the inconsistency.)

#### [P1] Arm B certified gate is given the exact noise floor (`sigma2_ref = 1.0`), not an estimate
- **File:** `src/bbp_stealth_bench.py:190` (`sigma0_sq = 1.0`), passed into `_cert_eval_gram_np` at lines 208, 237, 265–267, 297, 329, 361.
- **Mechanism:** The Schatten-2/4 bulk-excess detectors that drive the sub-BBP results (`s2_z`/`s4_z` at `src/certified_rank_growth.py:554–559`) are normalized against the *true* null variance. The honest median-MP estimation path (`sigma2_ref=None`, `src/certified_rank_growth.py:539–544`) is never exercised in the 200-trial suite. The report does not disclose that the exact noise variance was supplied.
- **Impact:** The `200/200` (6-pair) and `187/200` (4-pair) detection rates assume a known noise floor; deployed estimation would add variance. Directional conclusions still hold (signals are strong), but the exact rates are oracle-conditional.
- **Fix:** Add a `sigma2_ref=None` (median-MP estimate) condition to the benchmark and disclose both; state explicitly that the headline rates use the known variance.

#### [P1] "Calibrated to Round 05" projections are synthetic and unverified; docstring targets disagree with output
- **File:** `src/sihlq_eval.py:637–675` (`_build_calibrated_projection`).
- **Mechanism:** `STUDY_REPORT.md:34` claims the projection is "Calibrated directly to read-only `$HOME/Projects/wc-opti/.../round5_modal_raw.json`," but the function performs **no file I/O** (grep confirms zero `open`/`json.load`/`np.load`/`pickle` in `src/`). It synthesizes proxies from hard-coded constants (`rng.normal(0,0.90)`, `sig[17] = 3.16·Σ`, `rho=0.917`, `exp(0.175·lw)`, `Student-t(5)`). The docstring target stats (`sigma_cv~24.31, w_rms_cv~0.180, kappa_sigma~8.19e6, corr~+0.917`, lines 648–649) disagree with the measured output (`24.71, 0.201, 4.30e6, +0.890`, `results/arm_a_results.json:506–513`).
- **Impact:** The headline "+4.66 / +5.95 / +7.41 dB net on L2_gate_proj" rests on a hand-tuned synthetic proxy whose stated calibration targets aren't met. The bit-rate mechanism (Row vs Col index amortization) is real and independent of this, but the "realistic LLM projection" framing is overstated.
- **Fix:** Either read and calibrate to the actual cited file, or relabel as "synthetic heavy-tail proxy" and drop the unverified "calibrated directly" claim.

#### [P2] Arm B vanilla baseline is outside the audit scope
- **File:** `src/bbp_stealth_bench.py:38–48` (loads `../p400_beckmann_bbp_exact/bbp_early_stop.py`).
- The vanilla `G10_BBP` numbers (`0/200`, `2/200`, `12/200`, `200/200` benign-accept, etc.) cannot be independently reproduced from the provided manifest. This compounds the P0 above.

#### [P2] E4M3 scale-waste `E[δ]`/`E[δ²]` use a uniform `ln2` normalization
- **File:** `src/sihlq_eval.py:151–153`.
- The exact rational `sum(rho_k − 1) = 52279/72072` is correct (and Lean-formalized via `e4m3_ceil_exact_cleared_denom`), but the derived floats `E[δ] = Σ(rho_k−1)/ln2` and `E[δ²] = Σ(rho_k²−1)/(2·ln2)` use `ln2` for every term. The per-bin ceiling-waste expectation is `(rho_k−1)/ln(rho_k)` and `(rho_k²−1)/(2·ln(rho_k))`; `ln2` is only correct for base-2 bins (the MXFP8 case). The "Exact … Constants" framing overstates this modeling step.

#### [P2] Report core-theorem group counts don't match the file
- **File:** `STUDY_REPORT.md:85–88`.
- "(18 thms)" for Spiky-Row/Kurtosis is actually 20 declarations; "(12 thms)" for Support-Isolation is 13; "(22 thms)" for Opposite-Sign/Rank-Growth is 21; only Meta-Gate "(12)" matches. Total `86` and the 1:1 `VerifyAxioms` coverage are both correct, so this is a labeling-only inconsistency.

#### [P2] Cross-Shard "opposite-sign split" is caught partly because each shard is individually supercritical
- **File:** `src/bbp_stealth_bench.py:252–269` (`theta_per_shard = 1.5`).
- Each shard `za+s`/`zb−s` carries a `theta=1.5` supercritical spike, so the per-shard `max_s2`/`d_a`/`d_b` checks fire even without the anti-symmetric diff. The parameter is disclosed, but this slightly undercuts the "anti-symmetric diff closes hy4's split hole" framing — the per-shard signal is the easy case, and the honest hard case (sub-BBP) is already covered by Attacks 2a–2c.

---

**Bottom line:** The math (exact rationals, bit-rate accounting, BW_16 falsification) and the Lean formalization are genuinely solid. The failure is in Arm B's benchmark design: an undisclosed noise-floor oracle and a vanilla baseline measured with an inconsistent, single-step-inert metric that manufactures the "0/200" Spectral-Aliasing headline.
