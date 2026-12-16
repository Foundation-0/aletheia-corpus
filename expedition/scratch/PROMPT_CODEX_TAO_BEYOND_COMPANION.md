# Frontier Open-Math Strike: Terence Tao ISP (arXiv:2612.21477) — Beyond-Companion Non-Normal Shielding & Exact Odd-Dimension Wall

You are an autonomous frontier mathematical researcher applying The Aletheia Method (Laws 1–5, exact-Z/Q verification, adversarial tomography, SOP-27 recursive Why-Peeling, and LPI-95 5-Lens Neighbor Excavation).

## Context & Ground Truth on Disk
Read these primary files first before deriving anything:
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_2612_21477/SOP27_WHY_PEEL_ISP_Q_I_AND_FEJER_RIESZ.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_2612_21477/verify_sop27_isp_unlocks.py`
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_2612_21477/FULL_PAPER_DOSSIER.md` (if present, or `ls` that folder)

Write ALL outputs to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/frontier_tao_beyond_companion/`.
Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (with `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1` — pure CPU exact arithmetic: `fractions.Fraction`, `sympy`, `numpy`/`scipy` for exploration only, NEVER float-only proofs!).
DO NOT run `lake build` or spawn heavy memory workloads (keep RAM < 1 GiB).

## Context of What We Already Proved (`Foundation-0/math0#135`)
- For Tao's Inverse Spectral Problem / finite-dimensional matrix realization of an integer-spectrum / near-unit-circle spectrum with perturbation budget `eps`:
  - Our **Pure-Q Companion-Block Theorem** eliminated `Q[i]`, FTA, `Classical.choice`, and `2x` real-space doubling (`D_R = D_C`), hitting `D = 38` (root-disk opt) and `D = 42` (strict `||Y_mid||_op < 2eps = 1`).
  - Our **All-M KMS Quadrinomial/Blaschke Theorem** gave the exact normal/Hermitian-Toeplitz extremal `W*(M, eps) = 2(U_M(x) - 1)` with leading asymptotic `2 r^M + 2 r^{M-2} + ...` (`C_M = 2`), hitting `20,006` (`1,499.6x` sharper than baseline).
  - Our **Surprise Discovery** (`SOP-27` peel): Non-normal companion blocks **strictly beat `W*(M, eps)`** for ALL `M >= 4` because `W_comp^strict = 2 r^M + (M/(M-1))^2 r^{M-2} + O(r^{M-3}) < 2 r^M + 2 r^{M-2}` iff `(M/(M-1))^2 < 2`, i.e., `M >= 4`! (Explicitly verified at `M=4, q=4: 131,552 < 131,591.99` and `M=6, q=10: -56,002,656` blocks strictly below `W*`!)
  - Our **All-M Schur–Cohn Odd Wall**: `D*_int(2M+1, eps) >= 2M + 4` for integer-monic odd-degree realizations.

## The Three Unsolved Open Targets (Attack ALL THREE with full mathematical rigor!)

### Target 1: Can Non-Normal Matrix Realizations Break the Leading Coefficient `C_M = 2` (i.e. Achieve `c_M r^M` with `c_M < 2` or Even Sub-`r^M`)?
- Notice that BOTH the Hermitian/normal KMS extremal `W*(M, eps) ~ 2 r^M + 2 r^{M-2}` AND the strict companion block `W_comp^strict ~ 2 r^M + (M/(M-1))^2 r^{M-2}` share the **EXACT SAME leading term `2 r^M`**!
- **OPEN QUESTION 1:** Is `C_M = 2` a **universal lower bound** for ALL non-normal real/complex matrix realizations (not just companion matrices — including general tridiagonal, Hessenberg, Toeplitz-plus-rank-1, Jordan-perturbed, and arbitrary `D x D` matrices with `||Y||_op < 2 eps`), OR can a non-normal matrix architecture (e.g., **balanced companion**, **tridiagonal Chebyshev/CMV**, **scaled Hessenberg**, or **coupled 2-block / multi-diagonal non-normal matrices**) strictly break `2 r^M` down to `c r^M` with `c < 2` (or even a smaller exponent)?!
- **Method:**
  1. Steelman BOTH directions!
  2. **Lower-bound attack:** Test Bauer–Fike / Kreiss resolvent / Carathéodory–Fejér / Schur-complement / determinant-vs-operator-norm bounds (`det(z I - A)` vs `||A||_op`) to see if `2 r^M` is forced by an exact universal inequality on the characteristic polynomial / trace / resolvent, OR locate the exact loophole where non-normality escapes `2 r^M`!
  3. **Constructive upper-bound attack:** Explicitly optimize non-normal matrix families (similarity-scaled companions `D^{-1} C D` — wait: check `||D^{-1} C D||_op` vs `||C||_op`! — Hessenberg matrices, comrade/colleague matrices in Chebyshev/orthogonal-polynomial bases, CMV unitary-perturbed matrices, rank-1 updates to orthogonal matrices `U + u v^T`!) for `M = 2, 3, 4, 5, 6` and exact rational `eps` (e.g. `q = 4, 6, 8, 10`)!
  4. **HUGE CLUE TO CHECK IMMEDIATELY:** For a companion matrix `C`, similarity scaling `S = diag(1, rho, rho^2, ..., rho^{M-1})` changes the singular values WITHOUT changing the characteristic polynomial or eigenvalues! What is the exact minimum operator norm `inf_{S invertible} ||S^{-1} Y S||_op` (which by Rota's theorem approaches the spectral radius `rho(Y)`!!)?! WAIT A SECOND: does Tao's ISP condition constrain `||Y||_op` in a FIXED orthonormal basis (because `A = A_0 + Y` must be integer/symmetric/normal in that basis, or `A` is just an arbitrary integer matrix in `M_D(Z)`?!) — CHECK THE EXACT DEFINITION IN `FULL_PAPER_DOSSIER.md` AND `SOP27_WHY_PEEL_ISP_Q_I_AND_FEJER_RIESZ.md` FIRST! Do NOT confuse arbitrary real similarity with `GL_D(Z)` unimodular similarity or symmetric/normal `A`! Check BOTH:
     - (a) Symmetric / Hermitian / normal `A` vs
     - (b) Unconstrained integer `M_D(Z)` (unimodular `GL_D(Z)` vs general integer matrices with `||Y||_op < 2 eps`!)
     Exact-Q verify every construction and bound!

### Target 2: Exact Sharpness of the `D = 38` / `D = 42` Tao `2612.21477` Benchmark (`eps = 1/2` / Specific Polynomial Target)
- In `math0#135` we beat Tao's `D = 1,933` down to `D = 42` (strict `||Y_mid||_op < 1`) and `D = 38` (root-disk opt) using Pure-Q companion blocks.
- **OPEN QUESTION 2:** Using comrade/tridiagonal/unimodular-balanced integer blocks or multi-block integer matrices, what is the **true minimum dimension `D_min`** for Tao's exact `2612.21477` benchmark? Can we push STRICT `||Y_mid||_op < 1` below `D = 42` (even below `D = 38`, say `D <= 32` or `D <= 24`?), AND can we prove an exact lower bound `D_min >= D_LB` closing the gap?!
- Certify ANY new record strictly in exact-Q (`Fraction` / Gershgorin / exact Sturm / Cholesky of `(2eps)^2 I - Y^T Y` > 0 in `Fraction`!) with ZERO floating-point trust!

### Target 3: Exact Sharpness of the Schur–Cohn Odd-Dimension Wall (`D*_int(2M+1, eps) >= 2M+4`)
- We proved `D*_int(2M+1, eps) >= 2M + 4` for all `M >= 1` (`n=3 -> D>=6`, `n=5 -> D>=8`).
- **OPEN QUESTION 3:** For `n = 3` (`M=1`), `n = 5` (`M=2`), and `n = 7` (`M=3`), is `D = 2M + 4` actually ACHIEVED by an explicit integer polynomial / matrix realization for `eps` near `1/2`, OR does the exact threshold jump even higher (and what is the exact `eps`-transition phase diagram `D*_int(2M+1, eps)` as `eps` varies over `(0, 1/2)`?)?
- Prove exact matching upper/lower bounds or explicit exact-Q witness polynomials/matrices!

## Verification, Self-Peel & Deliverable Discipline
1. Write a clean zero-shared-code exact-Z/Q verifier `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/frontier_tao_beyond_companion/verify_tao_beyond_companion.py` with **0 bare `assert`s** (explicit `if not ...: raise AssertionError(...)`), exact `Fraction`/`SymPy` proofs (for operator norm `< 2eps`, prove `(4 eps^2) I - Y^T Y` is strictly positive definite via exact rational Cholesky / Sylvester leading principal minors in `Fraction`!), and deterministic SHA-256 JSON certificate `TAO_BEYOND_COMPANION_CERT.json`.
2. Verify `3× -I` parity (`-I -B`, `-I -O -B`, `-I -B -W error`) and `$HOME/.local/bin/aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/frontier_tao_beyond_companion` (`PASS`, `PYCACHE=0`).
3. Apply full **`SOP-27` Recursive Why-Peeling (L0->L5)** + **`LPI-95` 5-Lens Neighbor Excavation (`U-1..U-5`)** to every verified breakthrough, written to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/frontier_tao_beyond_companion/REPORT_TAO_BEYOND_COMPANION.md`.
4. Write a concise final receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/frontier_tao_beyond_companion_receipt.txt` (`<= 25` lines) listing exact status of Targets 1, 2, 3, new dimension records / theorems, `VERIFY_3X_I`, `CERT_SHA256`, `AUDIT_CHECK`, and Law-4 novelty tags (`N0/N1/N2`).
