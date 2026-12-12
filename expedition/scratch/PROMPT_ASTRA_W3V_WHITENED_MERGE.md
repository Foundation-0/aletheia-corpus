# Wave 3V — Zero-Width-Overhead Two-Sided Whitened SVD Weight-Space Merging (`PC-WSC` × `Balanced-Product` Braid)

You are an autonomous frontier ML theory & systems researcher (Aletheia Method Laws 1–5, R1–R5, SOP-25 Expectation-Mismatch Inversion, SOP-27 Recursive "Why?" Peeling).

## Context & Mathematical Hypothesis
Read `[REDACTED_SECRET:unix_home_path]/Projects/astra-w3r-cayley-merge` (`048f39b02695`, read-only) and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W3R_CAYLEY_MERGE_DEC11.md` (read-only).
In Wave 3R across `120` trained models (`40` M6 checkpoints + `80` deeper `L=3,4` checkpoints):
- `Joint Balanced-Product rank 4` smashed both tasks (`0.02627` geometry CE vs `0.07465` Joint Linear; `0.19880` lookup CE vs `0.33852` Joint Linear; `38/40` wins on deep `L=2..4` pairs), **BUT required `2×` interior head width**!
- Fixed-width (`1×` width, zero inference bloat!) unweighted Frobenius `Joint SVD rank 2` ALREADY beat Joint Linear (`0.05315` geometry, `0.23968` lookup, `0.31884` on hard pair `6108/6109`), leaving a `0.0269 / 0.0409` nat gap to `2×`-width `Balanced-Product`.

**`SOP-25` Core Hypothesis (Exact Weighted Eckart–Young / Wishart-Whitened `1×`-Width Merge):**
Unweighted `Joint SVD` minimizes $\|B A - M(\alpha)\|_F^2$ instead of the **exact functional covariance-weighted error**
$$\min_{\operatorname{rank}(B A) \le r} \left\| L_{\text{out}} \bigl( B A - M(\alpha) \bigr) L_{\text{in}} \right\|_F^2,$$
where $M(\alpha) = (1-\alpha) B_0 A_0 + \alpha B_1 A_1$ is the exact rank-$2r$ Balanced-Product operator, $H_{\text{in}, a} = L_{\text{in}} L_{\text{in}}^\top = H_{\text{in}} + a I$ is the Wishart-regularized input covariance, and $G_{\text{out}, b} = L_{\text{out}}^\top L_{\text{out}} = G_{\text{out}} + b I$ is the output weight/curvature metric!
By the generalized Eckart–Young–Mirsky theorem, this has an **EXACT closed-form global optimum at `1×` native width (ZERO inference bloat, ZERO merge training!)**:
$$U \Sigma V^\top = \mathrm{SVD}_r\!\bigl(L_{\text{out}}\, M(\alpha)\, L_{\text{in}}\bigr), \qquad B^* = L_{\text{out}}^{-1} U \Sigma^{1/2}, \qquad A^* = \Sigma^{1/2} V^\top L_{\text{in}}^{-1}.$$

## Mission
Build a standalone, clean local Git repository at `[REDACTED_SECRET:unix_home_path]/Projects/astra-w3v-whitened-merge` (`CPU-only`, `CUDA_VISIBLE_DEVICES=""`, peak RSS `<300 MiB`, ZERO pushes/PRs, ZERO Lean builds) reusing the exact `120` trained checkpoints from `[REDACTED_SECRET:unix_home_path]/Projects/astra-w3r-cayley-merge` (read-only — do NOT commit checkpoint weights into the new repo!):

1. **Pre-Register & Benchmark 5 Distinct `1×`-Width Closed-Form Merge Operators Against ALL Wave 3R Baselines (`Perm`, `Joint Linear`, `Joint SVD rank-r`, AND `2×`-Width `Balanced-Product rank-2r`):**
   - **(M1) 100% Data-Free Weight-Surrogate Right-Whitened SVD:** $H_{\text{in}, a} = \frac{1}{2}(W_{\text{prev},0} W_{\text{prev},0}^\top + W_{\text{prev},1} W_{\text{prev},1}^\top) + a I$ (using ONLY upstream weights — zero data!).
   - **(M2) 100% Data-Free Two-Sided Weight-Surrogate SVD:** $L_{\text{in}}$ from upstream weights AND $L_{\text{out}}$ from downstream weights ($W_{\text{next},0}^\top W_{\text{next},0} + W_{\text{next},1}^\top W_{\text{next},1} + b I$) — ZERO data, exact downstream sensitivity weighting!
   - **(M3) Unlabeled-Activation Right-Whitened `PC-WSC` SVD:** $H_{\text{in}, a} = \frac{1}{N} X_{\text{cal}} X_{\text{cal}}^\top + a I$ computed on a **STRICTLY DISJOINT unlabeled calibration split** (ZERO labels, ZERO test-set leakage, verify exact disjointness!).
   - **(M4) Unlabeled-Activation Two-Sided Whitened SVD:** Disjoint unlabeled $L_{\text{in}}$ + downstream-weight (or unlabeled Jacobian) $L_{\text{out}}$!
   - **(M5) Joint Deep-Chain Sequential Cascade (`L = 2, 3, 4`):** On the `80` deep `L=3,4` models from Wave 3R, test sequential layer-by-layer error-compensating whitened factorization (using the already-merged layer $\ell-1$'s output covariance to whiten layer $\ell$!) vs independent layer-wise SVD and `2×`-width `Balanced-Product`!
2. **Exact Mathematical Proof & `SOP-27` Why-Peeling (Honest Obstruction Certificate!):**
   - Prove the exact algebraic optimality & invariance theorem (and exact condition-number bound showing why Wishart ridge $a > 0$ prevents rank-collapse blowup when $L_{\text{in}}^{-1}$ acts on near-null directions!).
   - Measure **exact % of the `Joint SVD → Balanced-Product` CE & accuracy gap closed at `1×` native width** across all `10 + 10` M6 pairs AND all `40` deep `L=3,4` pairs!
   - **Honest Obstruction Analysis (Law 4):** For any pairs where `1×`-width whitened SVD STILL trails `2×`-width `Balanced-Product`, compute the exact singular-value spectrum $\sigma_1 \ge \dots \ge \sigma_{2r}$ of $L_{\text{out}} M(\alpha) L_{\text{in}}$ and prove quantitatively whether the residual gap equals the **exact tail energy $\sum_{j=r+1}^{2r} \sigma_j^2$** (irreducible Eckart–Young rank obstruction!) or a nonlinear softmax/gate mismatch! Report ALL negative/mixed outcomes with zero cherry-picking.
3. **Standalone C11 `-O3` Production Kernel + R5 Adversarial Verification:**
   - Implement the winning `1×`-width whitened merge kernel in standalone C11 (`gcc -O3 -Wall -Wextra -Werror`, `ASan+UBSan` clean!), verifying numerical parity (`<= 1e-12`) against Python across all pairs, measuring exact median ms/pair vs `Joint Linear` / `Joint SVD` / `Balanced-Product` (including `1×` vs `2×` inference FLOP/latency savings!).
   - Write a `>=40`-mutant R5 mutation suite (`100%` kill rate) across `-I -B`, `-I -O -B`, `-I -B -W error` (zero bare `assert`s!), `3×` byte-identical isolated replays, and `SHA256SUMS` (`sha256sum -c SHA256SUMS`).

## Clean Public Hygiene
- ZERO internal IDs (`Wave 3*`, `Track S*`, `SOP-*`, `CS-*`, `LPI-*`, `#7xxx`), ZERO `[REDACTED_SECRET:unix_home_path]` paths in tracked repo files, ZERO model/vendor names, ZERO secrets, ZERO committed weight files (`WEIGHTS=0`).
- Write a concise (`<=30`-line) executive receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W3V_WHITENED_MERGE_DEC11.md` with repo path, commit SHA, exact comparison table (`Perm`, `Joint Linear`, `Joint SVD`, `M1..M5` `1×`-width, `Balanced-Product` `2×`-width) on both M6 tasks + `6108/6109` + deep `L=2,3,4`, exact % gap closed, C11 timings, parity, mutant kill rate, peak RSS, and `SHA256SUMS` digest.
