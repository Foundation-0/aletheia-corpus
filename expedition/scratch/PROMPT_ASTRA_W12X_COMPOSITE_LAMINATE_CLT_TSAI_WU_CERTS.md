# Exact Certificate & AVX-512F Verification Engine: `aska-physical/composite-laminate-clt-tsai-wu-certs`

Build, verify, and publish a brand-new, self-contained **public Apache-2.0** repository for practical composite materials and manufacturing engineering:
- GitHub repo: **`aska-physical/composite-laminate-clt-tsai-wu-certs`** (create publicly under `aska-physical` with `gh repo create aska-physical/composite-laminate-clt-tsai-wu-certs --public --description "Exact rational certificates and AVX-512F verification kernels for Classical Lamination Theory ABD matrices, thermal cure warpage, and Tsai-Wu composite failure envelopes"`).
- Local workspace: `[REDACTED_SECRET:unix_home_path]/Projects/composite-laminate-clt-tsai-wu-certs`

## Core Practical Materials & Manufacturing Certificate Domains (Exact `int`/`fractions.Fraction` Oracle — ZERO Floats in Proofs!)
1. **Exact Classical Lamination Theory (CLT) $[A, B; B, D]$ Stiffness Integration & Symmetry Laws:**
   - Exact ply transformation matrices $\bar{Q}(\theta)$ for exact rational Pythagorean fiber angles ($\cos\theta = (u^2-v^2)/(u^2+v^2), \sin\theta = 2uv/(u^2+v^2)$ plus $0^\circ, 90^\circ, \pm 45^\circ$ where $\cos^2 45^\circ = \sin^2 45^\circ = 1/2$ is EXACT rational!) and exact thickness integration:
     $A = \sum_k \bar{Q}_k (z_k - z_{k-1})$, $B = \frac{1}{2}\sum_k \bar{Q}_k (z_k^2 - z_{k-1}^2)$, $D = \frac{1}{3}\sum_k \bar{Q}_k (z_k^3 - z_{k-1}^3)$.
   - Exact **Symmetric Laminate Zero-Warpage Theorem**: every symmetric layup ($\theta_k = \theta_{N+1-k}$, $t_k = t_{N+1-k}$) satisfies $B \equiv 0$ identically, completely decoupling in-plane membrane loading from bending/twisting curvature and eliminating thermal cure warping!
   - Exact **Asymmetric `[0/90]` Cross-Ply Cure-Warpage Obstruction**: prove non-zero $B_{11} = -B_{22} \ne 0$ forces exact saddle curvature $\kappa_x = -\kappa_y \ne 0$ under uniform thermal cooldown $\Delta T < 0$ with zero external moment!
   - Exact **Quasi-Isotropic `[0/+45/-45/90]_s` Membrane Isotropy** (`A11 = A22`, `A16 = A26 = 0`, `A66 = (A11 - A12)/2`) contrasted with exact **Bending Anisotropy Obstruction** (stacking order changes $D$ dramatically even when $A$ is identical — `[0/90]_s` vs `[90/0]_s` yields exact $D_{11}/D_{22}$ inversion!).
   - Exact Positive-Definiteness (Sylvester leading minors $> 0$) of the full $6\times 6$ $[A, B; B, D]$ laminate stiffness matrix vs exact physically-inadmissible orthotropic ply violation ($\nu_{12}\nu_{21} \ge 1$ fails thermodynamic stability!).
2. **Exact Tsai–Wu Failure Envelope, Convexity Stability Wall & First-Ply-Failure (FPF) Safety Factors:**
   - Exact Tsai–Wu quadratic failure index $F_i \sigma_i + F_{ij} \sigma_i \sigma_j \le 1$ with exact cleared-denominator closed-ellipsoid stability condition $F_{12}^2 < F_{11} F_{22}$ AND **exact open-hyperboloid stability-violation obstruction** ($F_{12}^2 \ge F_{11} F_{22}$ predicts infinite biaxial strength along an unbounded ray, violating physical boundedness!).
   - Exact comparison against Maximum-Stress failure box proving exact biaxial shear-compression coupling where Maximum-Stress falsely certifies safe while Tsai–Wu certifies failure!
3. **Exact `binary32` Ill-Conditioned $[A, B; B, D]$ Cure-Stress Drift Witness & Strict C11 + ASan/UBSan + Scalar / AVX2 / AVX-512F Engine:**
   - Demonstrate exact `binary32` inversion error in thin high-modulus carbon-epoxy laminates ($E_1/E_2 \ge 20$) vs exact `Fraction` compliance $[A, B; B, D]^{-1}$.
   - Implement exact scaled-integer CLT $[A, B; B, D]$ assembly, ply stress recovery, and Tsai–Wu failure-index verification kernels in strict C11 with Scalar (`-fno-tree-vectorize`), AVX2, and AVX-512F paths.
   - Prove **0 differing bits** across Scalar, AVX2, and AVX-512F over thousands of layup schedules & stress states, kill `100%` of injected Python and native mutations, and benchmark 7-trial CPU-time medians (`OMP_NUM_THREADS=1`).

## Mandatory Build, Audit & Publishing Hygiene
- `Makefile` with `make check` running: exact Python certificate generator + verifier in all 3 strict modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`), `SHA256SUMS` byte-exact regeneration check, strict C11 + ASan + UBSan build & bit-exact SIMD + mutation suite, and 7-trial benchmark.
- Clean `README.md` (natural British technical prose, **0 internal IDs**, **0 host paths**, **0 model/vendor/CLI names**, `WEIGHTS=0`, Apache-2.0 `LICENSE`).
- Push clean `main` to `aska-physical/composite-laminate-clt-tsai-wu-certs`, verify in a fresh anonymous `/tmp` clone (`make check` with `OMP_NUM_THREADS=1`), remove `/tmp` clone, and pass `aletheia audit-check` cleanly (`0` bare assertions, `0` warnings, `0` `__pycache__`, `0` leaks).
- Write a `<=20`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W12X_COMPOSITE_LAMINATE_CLT_TSAI_WU_CERTS_DEC11.md` with repo URL, remote SHA, exact theorem/counterexample counts, mutation kill counts, SIMD speedups, and `audit-check` verdict.
