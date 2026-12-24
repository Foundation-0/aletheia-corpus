# LPI-153 Astra · Dirichlet–Bessel and the tripod

- Lean file `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/LPI153_UNIVERSAL_LAW/UniversalCurvatureRigidity.lean`
- SHA-256 `e9b3c69c3d2a7f77a0815ff35abb740983ba32be0b701132cccc372c52da96ad`
- 50 theorems in total, including 15 new theorems.
- Lean 4.36.0 under the K-06 lock exited 0 with 0 warnings and 0 `sorry`.
- All 53 `#print axioms` checks (50 theorems and 3 tripod instances) returned exactly `[propext, Classical.choice, Quot.sound]`.

Let $b_0=0$, $b_i=\sum_{k=1}^i d_k$, $\delta_k=I(d_k,d_k)$ and $t_i=\sum_{k=1}^i\delta_k$.
Assume pairwise Haar orthogonality, $b_m\le a$ under one full-norm envelope, and uniform $Z$ determining $V$.

1. `Astra.filtration_gram_eq_brownian` gives $G_{ij}=I(b_i,b_j)=\min(t_i,t_j)$.
2. `Astra.dirichlet_bessel` gives $\sum_k M(d_k)^2/\delta_k=\sum_k (M(b_k)-M(b_{k-1}))^2/\delta_k\le H(Z)$ for $\delta_k>0$.
3. `Astra.tripod_gram_not_psd` uses $\mathbf1^\top G_{\rm tripod}\mathbf1=-3<0$.

Equality in the entropy bound holds exactly when the lift of $\sum_k (M(d_k)/\delta_k)d_k$ equals the information point.
Nested indicators admit a direct inverse-Gram proof, including the low digits of uniform prime-power residues.
