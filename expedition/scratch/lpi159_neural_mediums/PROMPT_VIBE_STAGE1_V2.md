# LPI-159 Stage-1 v2: SOP-25 Prototype-Bug Autopsy & True Steelmanned Benchmark

## Context (DO NOT Modify v1 Files)
Keep `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi159_neural_mediums/probe_lpi159_mediums.py` and `STAGE1_MEDIUMS_VERDICT.json` untouched as immutable v1 receipts.
In v1, `1B` (`BorderedBessel`) already hit **AUROC 1.0000 ± 0.0000** vs `PairwiseMLP` `0.5993`, and `1A` (`SchurGreen`) held **1.009x** ratio at ~2x lower MSE than Softmax and 10.4x lower than LinearAttn.
HOWEVER, exact mathematical inspection of v1 caught **3 prototype bugs** (`SOP-25` + `Law 2` steelmanning):
1. **Exp 3A Symmetry Bug:** `SymmetricEuclidean` scored `0.838` (forward) + `0.868` (reversed) = `1.706 > 1.0`! A truly symmetric model `f(u,v) = f(v,u)` mathematically CANNOT exceed `acc(fwd) + acc(rev) <= 1.0`! Clearly `v1`'s `SymmetricEuclidean` was NOT symmetric (or node IDs leaked order).
2. **Exp 2A Under-Capacity & Scalar-Wrap Collapse:** All 4 models got identical `0.682291667` on `v3_sum` (pure majority-class collapse `v_3=0`!) and ~8% on `mod36_mul` — tiny `700`-param ReLU MLPs with scalar/wrapped residues barely trained at all, and didn't implement the actual **Pontryagin character / Haar-ultrametric ring medium** where modular addition `a+b mod p^k` is exact complex-phase multiplication `chi(a)*chi(b)`.
3. **Exp 1A & 3B Fairness/Precision:** In `1A`, `SoftmaxAttn` had terrible `r=1` MSE (`9.32`) because its outputs are trapped in the convex hull of `y_i` — test BOTH linear-Gaussian conditioning AND bounded target interpolation where `SoftmaxAttn` is strong at `r=1` before testing `r=16` distractor duplication! In `3B`, correct the Euclidean tripod squared distortion floor to exact `4/3` (`(2/sqrt(3))^2 / 1^2 = 4/3`, matching `TapTripod.lean`, not `9/4`).

## Deliverables
1. First inspect `probe_lpi159_mediums.py` briefly (targeted grep) to record the exact 3 root causes of v1's bugs in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi159_neural_mediums/SUMMARY_VIBE_STAGE1_V2.md`.
2. Write and run `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi159_neural_mediums/probe_lpi159_mediums_v2.py` using `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B` with `CUDA_VISIBLE_DEVICES=""` (deterministic CPU run, total runtime `<= 45s`, **0 bare `assert`s**, verified under `3x R4`: `-I -B`, `-I -O -B`, `-I -B -W error` all exit `0` with identical metric values).
3. Save structured JSON to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi159_neural_mediums/STAGE1_V2_VERDICT.json`.
4. Write crisp `<=30L` summary to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi159_neural_mediums/SUMMARY_VIBE_STAGE1_V2.md`.

## Steelmanned v2 Experimental Design (3 seeds, matched params, strict OOD, zero leakage)

### Exp 1 — Data Medium (Fair Softmax + Schur-Green + Bordered-Bessel)
- **1A-linear (Unbounded Gaussian Field):** Same correlated-key conditioning (`r=1` train, `r in {1, 4, 16}` OOD distractor duplication) comparing `SchurGreen` vs `SoftmaxAttn` vs `LinearAttn` (matched params).
- **1A-bounded (Convex-Hull Fair Softmax Test):** Values `y_i = k_i^T Y` with query `k_q` inside the convex hull of unique context keys (so `SoftmaxAttn` actually learns well at `r=1`!), then duplicate a single non-matching distractor key `r=16` times OOD. Show how `SoftmaxAttn` degrades sharply under distractor duplication while `SchurGreen` stays ~1.0x invariant!
- **1B (Bordered-Bessel Global Contradiction):** Keep `K_4`-style pairwise-valid vs globally inconsistent OOD detection (`BorderedBessel` vs parameter-matched `PairwiseMLP`).

### Exp 2 — Number Medium (True Pontryagin-Haar Ultrametric Residue-Tower vs Steelmanned Baselines)
- Train ONLY on integers `a, b in [1, 2000]`; test strictly OOD on `a, b in [10_000, 1_000_000]` (and check that class balance is reported cleanly!).
- Tasks: (i) `v_3(a + b)` clipped to `{0, 1, 2, 3+}`, (ii) `(a * b) mod 36`, (iii) `gcd(a, b, 30) > 1`.
- Give ALL 4 models **proper matched capacity (~8,000-12,000 params, exact counts logged) and sufficient training steps** so none collapse trivially on the training set (log BOTH train accuracy and OOD test accuracy!):
  1. **`AdelicHaarCharacterTower`:** Encodes `n` via exact prime-power Pontryagin characters `(cos(2*pi*n/p^k), sin(2*pi*n/p^k))` for `p^k in {2,4,8, 3,9,27, 5,25}` (Haar-weighted!) + explicit **group-character bilinear/complex-product layer** (`chi(a)*chi(b)` and `chi(a)*conj(chi(b))` plus learned projection) + `log(1+|n|)`. Note: NO hardcoded formula for `v_3(a+b)` or `mod 36` — the network learns the task purely from the medium's representations & character product!
  2. **`ValuationOnlyAblation` (STRICT NEGATIVE CONTROL):** Only `v_p(n)` depths (`p in {2,3,5}`) + `log(1+|n|)` with matched-param MLP (NO residue classes — must FAIL on `v_3(a+b)` carries per our proved `1+1=2` vs `1+2=3` kill!).
  3. **`EuclideanSinusoidalMLP`:** Standard `log(1+|n|)` + standard continuous Fourier/sinusoidal features `sin/cos(2^k * pi * x)` (dyadic/random real frequencies, NOT prime-power integers) + matched-param MLP.
  4. **`BinaryBitsMLP`:** Standard 20-bit binary vector of `a, b` + matched-param MLP (bits 11..19 are unseen in training `[1, 2000]`).

### Exp 3 — Logic Medium (Strictly Verified Symmetry + True Monotone Strassen Cone + Krein Skew)
- Build transitive DAGs + negated nodes (random node indices, ZERO order leakage into initial features! Learned node embeddings trained ONLY on edge pairs at distance `d <= 2` plus non-edge negative samples).
- Test OOD on: (i) deep transitive pairs `d in {3, 4, 5, 6}`, (ii) reversed pairs `(Z, A)` (strict asymmetry), (iii) cycle contradiction detection (is adding edge `v -> u` or `v -> not u` inconsistent with existing directed closure?).
- Compare **3 strictly matched-parameter models**:
  1. **`KreinStrassenMedium`:** Each node has embedding `(x_u, phi_u)`. Score combines **monotone Strassen order cone** `-\sum_j ReLU(phi_u,j - phi_v,j)^2` (provably transitive & asymmetric!) + **Regime-III Krein skew bilinear** `x_u^T J x_v` (`J = A - A^T`, strictly skew-symmetric!) + symmetric SPD part `x_u^T S x_v`.
  2. **`StrictSymmetricEuclidean`:** Programmatically verified `|f(u,v) - f(v,u)| < 1e-6` for all pairs! Uses symmetric `u^T S v` + `||u - v||^2` + symmetric MLP on `[u+v, |u-v|, u*v]`. Must obey `acc(fwd) + acc(rev) <= 1.0` mathematically!
  3. **`UnconstrainedBilinear`:** General unconstrained `u^T W v + w_1^T u + w_2^T v` (can fit `d <= 2` asymmetry, but lacks the monotone Strassen cone transitive geometry — test whether it degrades on OOD deep chains `d >= 4` and contradiction detection!).
- **Exp 3B (Exact-Q Tripod Wall):** Exact `fractions.Fraction` proof that unit tripod grounded-Green `G = I_3` has distortion `1`, whereas squared Euclidean `C_o = 2I_3 - 11^T` has `det = -4`, min eigenvalue `-1`, and exact equilateral Euclidean circumradius squared distortion `4/3` (matching `TapTripod.lean`).

## Honesty Guarantee
Report BOTH train and OOD test metrics honestly across 3 seeds, exact parameter counts, `3x R4` exit codes, and any failure or surprise.

## Addendum from Astra Blueprint (Incorporate Directly & Keep Script Concise/Fast <= 40s CPU)
- Write `probe_lpi159_mediums_v2.py` cleanly and run it early (do not over-think before writing).
- **Exp 1:** Verify Astra's exact `O(d^2)` streaming Woodbury Bessel slack identity `Q_T = (v^T v - b^T P b) / lambda` matches the exact `N x N` matrix `v^T (K K^T + lambda I)^{-1} v` to `< 1e-9`!
- **Exp 3:** Use strict monotone potential `u_j - u_i >= eps` (so any cycle sums to `0 >= k*eps`, an exact impossibility witness!) + skew bilinear `x^T Omega y` (`Omega = -Omega^T`), and note Strassen exact consistency `delta = min pi(R^c) = 0` (zero forbidden mass, not just zero duality gap).
- Keep total CPU runtime of `probe_lpi159_mediums_v2.py` strictly `<= 35s` so `3x R4` finishes cleanly in `< 2` minutes total.
