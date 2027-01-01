# Findings: 3D Navier-Stokes, Resolution Horizon, and Dyson Spin-Glass P1 + P2 + P4 Transfer

## Verdict

PASS (7,579 exact rational checks, 3-mode byte-identical, 0 B stderr, PYCACHE=0, zero floats, standalone without `./refs/`).

## Strengthened Bare Operators

- **Upgrade 1 (`P1 + P4` Dyadic-Tree Thin-Tail, `arXiv:2612.47081v1` Apps. A.1, B.3, Thm 2):** With `q = 2^(-rho) in (1/4, 1/2)` and `p = 2q`, `beta^2 V^(n) + D_n I = sum_{a<n} w_a K_{2^(a+1)}` is exact Haar-diagonal; `R_n = S_inf - (q(2-p)/(1-p)) p^n + q^(n+1) < S_inf = q/(1-p)`; `Tail_K(n) = b^2(p^K - p^n) < b^2 p^K`; Loewner chain `0 <= K_{2^n} <= D_K <= K_{2^K} <= I`.

- **Cross-Domain Witnesses:** `q = 3/8` gives `S_inf = 3/2`, `R_4 = 29955/32768`, `Tail_2 < 135/128`; Pythagorean locking gives `C_lock = 991232/9` (MF `r = 11/14`) and `3442688/15` (non-MF `r = 41/46`). Unchanged `P124System` covers Dyson concentration, Ozaki tails (`E < 2n B^(-k)`), dwell `(32/33)^n` (`n >= 32`, `delta <= 4/81`, `P_n = 2`), and cone-tree Bessel (`gamma_hier > 2/5`).

- **Universal Non-Archimedean Gain:** `2 + 2 S_inf^Dyson < S_inf^KAS = 2 zeta(rho) < 2 + 4 S_inf^Dyson` for all `1 < rho < 2`, certified at `rho in {5/4, 4/3, 3/2, 5/3, 7/4}` (ratio `> 3.47` to `> 5.34`), expanding the Dyson `beta^2` concentration margin by `> 2x`.

- **Upgrade 2 (`P2` `HierBlock2`, `B < 0`):** `D <= D^(1) <= S^(2)` lifts Stage-13 / Hodge-Riemann coercivity (`3x3`: `0 < 1/2 < 2`, `gamma_slice = 2/3`; `5x5` minors `(-2, 5, 10, 15, 25/2)`; binary64 `d = 2^(-56)` recovers `7 d` vs `[0, 16 d]`).

- **Upgrade 2 (`P2` `HierBlock2`, `B > 0`):** For Gaussian Hessians `I + Cov_g(X)`, `gamma_Sch = alpha*beta/(alpha+beta+alpha*tau) > 0` beats Gershgorin (`2x2`: `1/6` vs `-1`; `3x3`: `3/5`, minors `(7/5, 59/25, 468/125)` vs `-1`; `8x8` perturbed Dyson Hessian gap `> 1/2`).

## Strict `NO_FORCED_LINK` Walls and Honest Scope

- **W1 (Ultrametricity):** `arXiv:2612.47081v1` disclaims Gibbs ultrametricity; 4-spin Ising ensemble has `W = 53/324, S_th = 11/81 > 0` yet breaks ultrametricity on `6/27` triples (gap `1/2`).

- **W2 (Archimedean Ring):** On `Z/4Z`, `d(0,2) = 2 > 1` and `||(K_2^ring)^2 - K_2^ring||_F^2 = 1/8` block Haar projection transfer.

- **W3 (`P5` Viscous Dissipation):** Discrete viscous decay `2^(-k^2)` refutes conservative lifts and every bounded left inverse; off-equation `T^3` modes `a' = +- nu k^2 a` share finite records. No Millennium 3D Navier-Stokes claim is made.

## Artifacts and Digests

- `PDE_SPINGLASS_P124_TRANSFER.md`: monograph and proofs.
- `verify_pde_spinglass_p124.py`: SHA-256 `93ab1a9a6df7478766082e54e5ebad1cdbda3d904d0d0214e08d9708900317fa` (3-mode stdout `83c388e7d42ecc1d4f13a0b55dabda1f0d18d69e620428fb0bde9e4ec0acd0d7`, 490 B).
