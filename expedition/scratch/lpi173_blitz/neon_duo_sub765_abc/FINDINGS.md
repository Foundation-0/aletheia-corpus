# LPI-174 Findings: Sub-7.375 Projective Rational `abc`, `FormBounds.threshold` Decoupling, and Unconditional Belyi–Syzygy Fusion

## Breakthrough Summary
1. **Shattered the sub-7.65 three-puncture `abc` wall (`#214`, `12233/1600 = 7.645625`) strictly below `7.5` on 100% unmodified stock `lsernau/abc-lean@6b1a33c`:**
   - Replaced the 1-variable affine auxiliary polynomial (intrinsic linear-tail ceiling `7.644214`, exact Gumbel ceiling `7.552559`) with an $S_3$-symmetric **two-variable homogeneous projective polynomial** $P(X,Y)$ under a product discrete Gumbel weight.
   - Exact six-block rational certificate (`DiscreteGumbelProjective.exists_projective_auxiliary_sub_7_375`): `LHS = 40121/12500 = 3.20968 < RHS = 256863/80000 = 3.2107875`, exact positive margin `443/400000 B = 443/125 A = +3.544 A > 0`, giving exact rational slope **`11799/1600 = 7.374375 < 59/8 < 37/5 < 15/2 < 7.552559 < 7.644214 < 12233/1600 < 12`** (`sub_7_5_slope_hierarchy`).
   - Universal theorem (`abc_log_le_exact_slope_11799_1600`): `log c <= (1 + 1/(n+1)) log rad(abc) + 2^2^(11799*n/1600 + 3*Nat.log 2 (n+2) + 74)`.
   - Linear envelopes (`abc_log_le_59_div_8`, `abc_log_le_37_div_5`, `abc_log_le_15_div_2`): `59n/8 + 108`, `37n/5 + 92`, and `15n/2 + 85` (strictly beats upstream `12n + 89` for all `n : Nat`).
2. **Peeled `FormBounds.threshold` via a Direct `ℚ`-Projective Atlas (`width = 15r + 13`) + formalized the stock $O(m^2)$ obstruction:**
   - Invokes stock `Atlas.affineAbsLogHeight_lt` directly with Teichmüller Vandermonde homogeneous-component extraction and dehomogenization (`Sub74ProjectiveAbc.lean`), decoupling `r` from `m = 2^l`.
   - Exact decoupled point cutoffs: **`E(42) = 390`** (`-25` vs `#214`'s `415`, `-203` vs upstream `593`), **`E(41) = 383`**, **`E(15) = 187`**, **`E(11) = 157`**, **`E(5) = 110`**, **`E(3) = 94`**, **`E(1) = 77`**, **`E(0) = 68`**.
   - Formalized negative control (`threshold_quadratic_m_wall`): proves on stock `DigitHeight.HeightScales` that combining the `WittVanishing.hasVanishing_of_smallInterpolants` scale chain with `eliminationDegree` algebraically forces `log S.J >= 2^16 * (3 + 160*(s+3)^2*a*n)*(r_v*n + 2)*log(r_v*n*N + 2)` ($\Omega(n^2 \log(n N))$).
3. **Unconditional Belyi–Syzygy Fusion (`BelyiSyzygyAbcFusion.lean`):**
   - Discharges the external analytic `abc` height hypotheses of `BelyiSyzygyCert` (`Q_syz > 1 <-> s + 2 g_X > 2 + R_out`) unconditionally across General `BelyiSyzygyCert` (`master_belyi_syzygy_abc_cutoff`, `master_belyi_syzygy_L_le`), Generalized Fermat–Catalan (`E(41) = 383`, gap `41/42`), Generalized & Pure Beal (`E(11) = 157`, gap `11/12`), Effective Pillai–Tijdeman & Catalan (`E(5) = 110`, gap `5/6`), Effective Hall's Conjecture (all `n >= 5`, plus explicit `7/26 > 1/4` at `E(11) = 157`), All-Order Chebyshev (`n = 4j - 1`), Elliptic Duplication (`E(15) = 187`), and Binomial-Block / Erdős #364 (`E(3) = 94`), plus `Q_syz = 1` sharpness negative controls (`belyi_syzygy_sharpness_at_boundary`, `boundary_witnesses_Q_eq_one`).

## Verification Receipt
- **Lean `v4.36.0` (`-DwarningAsError=true`):** 4 modules, **139 public theorems** (`72 + 32 + 24 + 11`; +34 private lemmas), 0 errors, 0 warnings, 0 `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`partial`, **0 modified files** in upstream `lsernau/abc-lean@6b1a33c`.
- **`leanchecker` v4.36.0:** `-v` PASS on all 4 modules (`DiscreteGumbelProjective`, `Sub74ProjectiveAbc`, `BelyiSyzygyAbcFusion`, `Sub75ExactCertificateInit`); `--fresh` PASS on standalone Pure-`Init` `Sub75ExactCertificateInit` (full Mathlib+`abc-lean` `--fresh` exceeds 55m single-core).
- **Axiom audit (`CheckAxioms.lean`):** `139/139` unique public theorems audited, union `['Classical.choice', 'Quot.sound', 'propext']`, `BAD=0`.
- **Exact-$\mathbb{Q}$ Python oracle (`verify_sub75_projective_abc.py`):** 3× R4 PASS (`-I -B`, `-I -O -B`, `-I -B -W error`, byte-identical stdout SHA-256 `93dd319e3418214e039387769d7ee4ed4394fbb84f22fc0d0483e1d69a73e695`, `ast_asserts=0`, `float_refs=0`).
- **SHA-256 Checksums:**
  - `DiscreteGumbelProjective.lean`: `c46cf41ec9aa1d8322100c87dee5afc5e79f46ac7adac67905c5bf721278992d`
  - `Sub74ProjectiveAbc.lean`: `320986e307444ccd89688f165621f6ef99d2c0752a71bc6546e5b20ba55ab201`
  - `BelyiSyzygyAbcFusion.lean`: `112b2ea2a39e75dc5be400573945cdb4b645c656963fee8c684b303430b641c9`
  - `Sub75ExactCertificateInit.lean`: `0798497d2e717223bf1ed560f4e6a37f11044ce43c9a05ae988a0b3bfac388c1`
  - `CheckAxioms.lean`: `da0796f4fc440a6b514c71c946547c7616e8954305806075cacaafa04ab3df35`
  - `verify_sub75_projective_abc.py`: `1fe9f5c506c57974b7ee419956de9f54e51a21349e8cfd4e5b4601cd4497e5de`

## Staged Local PR (UNPUSHED)
- **Repo:** `/tmp/pr_math0_sub75_abc_breakthrough`
- **Branch:** `feat/sub-7-5-rational-abc-and-threshold-decoupling`
- **Commit:** `9e77947bd89665434668bdd572991a8454ed4137` (`Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`, 17 files, 0 `.olean`, 0 leaks, `check_freeze` PASS, `check_records=[]`)
- **Study dir:** `studies/sub-7-5-rational-abc-and-threshold-decoupling/`
- **Companion files:** `PR_BODY.md`, `HEADLINER_ENTRY.json`, `FINDINGS.md` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi173_blitz/neon_duo_sub765_abc/`.

## Remaining Wall (`LPI174_ESCALATE: YES`)
- Pushing `E(42)` below `300` (or breaking below slope `~7.0` / `~5.7`) requires either modifying the stock `OneDenominator` / `JetElimination` `O(m^2)` inner-exponent coupling identified by `threshold_quadratic_m_wall`, or moving beyond a 2-variable single projective polynomial to higher-dimensional / non-product-Gibbs auxiliary ensembles.
