## Summary

One-variable affine auxiliary polynomials on $\mathbb{P}^1 \setminus \{0, 1, \infty\}$ hit an intrinsic ceiling at slope `7.644214` (linear-tail weighting) and `7.552559` (exact Gumbel weighting), even after infinity deduplication collapses the four pole series to three punctures at `12233/1600 = 7.645625`. This PR adds a self-contained study (`studies/sub-7-5-rational-abc-and-threshold-decoupling/`) that breaks strictly below `7.5` on stock, unmodified [`lsernau/abc-lean`](https://github.com/lsernau/abc-lean) (`6b1a33c`), peels the `FormBounds.threshold` wrapper via a direct `ℚ`-projective atlas, and fuses the resulting unconditional bounds with the Belyi–Syzygy criterion across classical Diophantine families.

### What is proved (`139` public Lean 4.36.0 theorems across `4` modules)

1. **Sub-7.375 projective `abc` (`DiscreteGumbelProjective.lean`, `Sub74ProjectiveAbc.lean`):**
   - Lifts the auxiliary polynomial to an $S_3$-symmetric two-variable homogeneous projective polynomial $P(X, Y)$ weighted by a product discrete Gumbel measure, closing a six-block rational certificate (`40121/12500 < 256863/80000`, exact positive margin `443/400000`) at exact rational slope **`11799/1600 = 7.374375 < 59/8 < 37/5 < 15/2`**.
   - Proves the universal bound
     $$\log c \le \left(1 + \frac{1}{n+1}\right)\log\operatorname{rad}(abc) + 2^{2^{\lfloor 11799n/1600 \rfloor + 3\lfloor\log_2(n+2)\rfloor + 74}}$$
     (`abc_log_le_exact_slope_11799_1600`), along with linear envelopes `⌊59n/8⌋ + 108`, `⌊37n/5⌋ + 92`, and `⌊15n/2⌋ + 85` (strictly tighter than upstream `12n + 89` for every $n \in \mathbb{N}$).
2. **`FormBounds.threshold` decoupling & $O(m^2)$ obstruction (`Sub74ProjectiveAbc.lean`):**
   - Constructs a direct `ℚ`-projective atlas (`projAtlas`, width `15r + 13` independent of $m = 2^\ell$) calling stock `Atlas.affineAbsLogHeight_lt` directly with zero modified upstream files.
   - Cuts finite-index cutoffs across every benchmark index: **`E(42) = 390`** (down from `415` at the three-puncture wall and `593` upstream), **`E(41) = 383`** (`408` / `581`), **`E(15) = 187`** (`269`), **`E(11) = 157`** (`221`), **`E(5) = 110`** (`149`), **`E(3) = 94`** (`125`), **`E(1) = 77`** (`101`), and **`E(0) = 68`** (`89`).
   - Formalizes the exact quadratic $\Omega(n^2 \log(n N))$ depth wall inside stock `DigitHeight.HeightScales` / `WittVanishing.hasVanishing_of_smallInterpolants` (`threshold_quadratic_m_wall`).
3. **Unconditional Belyi–Syzygy fusion & sharpness controls (`BelyiSyzygyAbcFusion.lean`):**
   - Proves $Q_{\mathrm{syz}} = d/w > 1 \iff s + 2g_X > 2 + R_{\mathrm{out}}$ (`Q_syz_gt_one_iff`), canonical `abc` index admissibility (`canonicalN_admissible`), and unconditional cutoffs discharging the analytic `abc` height hypothesis for generalized Fermat–Catalan (`E(41) = 383`), generalized and pure Beal (`E(11) = 157`), Pillai–Tijdeman and Catalan (`E(5) = 110`), effective Hall's conjecture (all $n \ge 5$, plus `7/26 > 1/4` at `E(11) = 157`), all-order Chebyshev (`n = 4j - 1`), elliptic duplication (`E(15) = 187`), and binomial-block / Erdős #364 triples (`E(3) = 94`).
   - Proves exact boundary sharpness negative controls at $Q_{\mathrm{syz}} \le 1$ (`belyi_syzygy_sharpness_at_boundary`, `boundary_witnesses_Q_eq_one`), confirming that no `abc` bound of slope $\ge 1$ can bound the scale $L$ at Beal $(3,3,3)$, Fermat–Catalan $(2,3,6)$ / $(2,4,4)$, Hall $\beta = 1/2$, or van Doorn $\theta = 1/2$.
4. **Standalone Pure-`Init` exact rational certificate (`Sub75ExactCertificateInit.lean`):**
   - Zero Mathlib or upstream imports (`11` public theorems); verifies the six-block margin, slope chain, point cutoffs, threshold separation, universal reciprocal gaps (`41/42`, `11/12`, `5/6`), and Belyi–Syzygy algebra directly under Lean 4 `Init`.

## Scope and attribution

Zero files of upstream `lsernau/abc-lean@6b1a33c` are modified or copied. All unconditional `abc` bounds and Diophantine cutoffs inherit the stock upstream `Atlas.affineAbsLogHeight_lt` engine from `lsernau/abc-lean@6b1a33c` (a Lean 4 rewriting of the public Alpöge et al. release) and do not constitute an independent peer-reviewed proof of `abc`. Licensed Apache-2.0 with full upstream attribution in `NOTICE`.

## Verification

- **Lean `v4.36.0` (`-DwarningAsError=true`):** all `4` modules (`DiscreteGumbelProjective`, `Sub74ProjectiveAbc`, `BelyiSyzygyAbcFusion`, `Sub75ExactCertificateInit`) compile with `0` errors and `0` warnings; `0` occurrences of `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, or `partial`.
- **Kernel replay (`leanchecker` v4.36.0):** `leanchecker -v` passes on all `4` modules; `leanchecker --fresh` passes on `Sub75ExactCertificateInit`.
- **Axiom audit (`lean/CheckAxioms.lean`):** all `139/139` public theorems depend exclusively on standard Lean axioms (`[propext, Classical.choice, Quot.sound]`).
- **Exact-$\mathbb{Q}$ Python oracle (`scripts/verify_sub75_projective_abc.py`):** float-free (`float_refs=0`), assert-free (`ast_asserts=0`), byte-identical stdout across `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` (SHA-256 `93dd319e3418214e039387769d7ee4ed4394fbb84f22fc0d0483e1d69a73e695`).
- Full checksums and replay commands are recorded in `studies/sub-7-5-rational-abc-and-threshold-decoupling/VERIFICATION_RECEIPT.md`.
