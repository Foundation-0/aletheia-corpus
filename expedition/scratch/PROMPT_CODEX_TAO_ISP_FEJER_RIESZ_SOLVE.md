You are an autonomous exact-mathematics and convex-duality researcher working off the verified full-paper dossier of Terence Tao's `arXiv:2612.21477v1` (*A motivated explanation of the negative solution to the invariant subspace problem*).

# Read-Only Source Material
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_2612_21477/FULL_PAPER_DOSSIER.md`

# Research Mission (Exact-Q / Exact-Algebraic + SDP Verification — NO Lean builds here)
Investigate and solve BOTH high-value discoveries unlocked by `arXiv:2612.21477v1`:

## Part 1: Exact Sharp Dimension Bound `D^*(d, eps)` via Fejér–Riesz Gram-SOS Dual LP (All `M >= 1`)
Recall the spectral-shielding moment problem for Tao/Hexagon's ISP inductive step:
Given `d >= 3`, let `M = floor((d-1)/2)`, and seek the minimum number `N = D - 2` of complex multipliers `u_1, ..., u_N` in the disk `|u_j| <= eps` satisfying the Newton power-sum equations:
`p_k(u) = sum_{j=1}^N u_j^k = -2 * 1_{2|k}` for `1 <= k <= d - 1`.
By placing mass `w(theta) >= 0` on the boundary circle `u = eps * exp(i theta)` (symmetric under `theta -> -theta` and `theta -> theta + pi`), the continuous relaxation lower bound is the trigonometric moment LP / Fejér–Riesz Gram-SOS dual:
`W^*(M, eps) = sup { -2 * sum_{m=1}^M c_m : P(phi) = 1 - sum_{m=1}^M c_m * eps^{2m} * cos(m phi) >= 0 for all phi }`
(where `phi = 2 theta`).

1. **Universal Asymptotic Theorem (`C_M = 2` for ALL `M >= 1`) + Exact Subleading Expansion:**
   - Verify & prove rigorously via roots-of-unity averaging `M^{-1} sum_{k=0}^{M-1} P(phi + 2 pi k / M) = 1 + a_M cos(M phi) >= 0` that `|a_M| <= 1` for ALL `M >= 1`, hence `W^*(M, eps) >= 2 * eps^{-2M}` universally AND `lim_{eps -> 0} eps^{2M} W^*(M, eps) = 2` for ALL `M >= 1`!
   - Compute the exact value of `W^*(M, eps)` numerically (to >= 12 digits using `scipy` / CVX / Gram-matrix SDP / Remez exchange in `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`) AND symbolically/algebraically for `M = 1, 2, 3, 4, 5, 6` across `eps in {1, 1/2, 1/4, 1/10, 1/100}`!
   - **DISCOVER THE EXACT CLOSED-FORM OR ALGEBRAIC EQUATION FOR `M = 3` (`d in {7, 8}`) AND THE UNIVERSAL SUBLEADING SERIES** `W^*(M, eps) = 2 eps^{-2M} + b_1(M) eps^{-2(M-2)} + ...`!
   - Check the exact primal optimal atomic measure `mu^*_{M, eps}` (what are its support angles `theta_j` and weights `w_j`? Does it concentrate near the `M` double zeros `phi_j = (2j+1) pi / M` -> `theta_j = (2j+1) pi / (2M)`, i.e. the `2M`-th primitive roots of `-1`?!)
   - **Construct EXPLICIT RATIONAL / `Q[i]` OR EXACT ALGEBRAIC DISCRETE SOLUTIONS** achieving `D(d, eps) = O(eps^{-2M})` (e.g., for `d = 4, 6, 8` and `eps = 1/q`), comparing exact `D` against:
     - Claude/Hexagon's polynomial `Q = g^mu` (`D` scaling)
     - Tao's Taylor truncation `exp(sum z^{2j}/j)` (`D` scaling — compute exact `D_Tao(d, eps)` too!)
     - Our exact Fejér–Riesz lower bound `W^*(M, eps) + 2`!
   - Verify exact zero duality gap (`primal_mass == dual_obj` in exact `Fraction` / exact algebraic arithmetic!) at explicit rational `eps` for `M = 1, 2, 3` (and `M = 4` if algebraically clean)!

## Part 2: Exact-Q / CPU Probe of Tao's Remark 5.2 Open Problem (Tridiagonal Contractions / Rank-2 Commutator Obstruction)
In Remark 5.2 (`arXiv:2612.21477`), Tao explicitly highlights the open problem of whether a **tridiagonal contraction** (band width 1, i.e., `rank([T, P_N]) <= 2` for the standard filtration `P_N`) can lack a nontrivial invariant subspace — contrasting with the unbounded bandwidth of the UHF nilpotent inductive limit.
- Build a clean exact-`Q` / high-precision probe testing the finite-step obstruction for tridiagonal / Jacobi nilpotent blocks and Krylov / non-Hermitian Lanczos breakdowns:
  1. For `n x n` tridiagonal matrices `T` with `||T|| <= 1` and `T^d = 0` (nilpotent tridiagonal!): classify ALL nilpotent tridiagonal matrices! (Wait: a tridiagonal matrix with nonzero super- AND sub-diagonal entries — can it be nilpotent? Check `n = 2, 3, 4, 5, 6` symbolically/exactly! Test whether ANY irreducible tridiagonal matrix can be nilpotent, or what its minimal spectrum / `Reach_2` / rank-2 commutator constraint forces!)
  2. Test the exact rank of `[T, P_N]` vs the block-coupling width required by Tao's endpoint-diagonal embedding `\iota(x) = (x/\sqrt{2}, 0, ..., 0, x/\sqrt{2})`: prove the exact commutator rank lower bound for Tao's inductive limit vs tridiagonal contractions!

# Deliverables (under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_2612_21477/fejer_riesz_isp/`)
1. `verify_fejer_riesz_isp.py` — clean standalone exact `int`/`Fraction` verifier (ZERO bare `assert`s, passes `3x -I` parity: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`, emits deterministic canonical SHA-256 certificate `FEJER_RIESZ_ISP_CERT.json`). Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (with `CUDA_VISIBLE_DEVICES=""`) ONLY for optional floating-point SDP/NumPy exploration script (`explore_sdp.py`), keeping `verify_fejer_riesz_isp.py` 100% pure stdlib exact `int`/`Fraction`!
2. `FEJER_RIESZ_ISP_REPORT.md` — crisp research report with all exact formulas, tables (`M=1..6`, Claude vs Tao vs Fejér–Riesz lower bound vs constructive discrete `D`), exact `M=3` result, subleading asymptotics, and Part 2 tridiagonal nilpotent / commutator-rank findings (clearly marking `exact`/`sampled` and `N0`/`N1` honesty).
3. Compact `<=20L` receipt at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/tao_isp_fejer_riesz_receipt.txt` with:
   `STATUS`, `UNIVERSAL_CM_PROVED`, `M2_EXACT`, `M3_RESULT`, `SUBLEADING_LAW`, `TAO_VS_CLAUDE_VS_LB_D6_EPS01`, `TRIDIAG_NILPOTENT_FINDING`, `EXACT_PY_CHECKS`, `THREE_X_I_PARITY`, `CERT_SHA256`, `TOP_PURE_INIT_LEAN_TARGETS`, `VERDICT`.
