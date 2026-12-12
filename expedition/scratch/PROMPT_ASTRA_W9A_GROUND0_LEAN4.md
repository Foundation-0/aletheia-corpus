# Pure-`Init` `[]`-Axiom Lean `4.36.0` Mega-Wave 4 (`Foundation-0/ground0`): `packages/exact-cert-foundations-4-lean`

You are adding a brand-new, self-contained **Pure-`Init` (`[]`-axiom, ZERO Mathlib, ZERO external dependencies)** Lean `4.36.0` formalization package to `Foundation-0/ground0`, pushing `ground0` past **`8,700+ []`** hosted Pure-`Init` theorems!

## Repository & Branch Setup (STRICT)
- Clone cleanly from `[REDACTED_SECRET:unix_home_path]/Projects/astra-w8a-ground0-lean3` (currently at `6ced7669632bf24a4f26cd2edc3afd3ba4c214e3`, branch `feat/exact-cert-foundations-3-lean`) into `[REDACTED_SECRET:unix_home_path]/Projects/astra-w9a-ground0-lean4`, and create a fresh branch:
  `feat/exact-cert-foundations-4-lean`
  directly on top of `6ced7669632bf24a4f26cd2edc3afd3ba4c214e3`.
- Set `origin` remote to `https://github.com/Foundation-0/ground0.git`.
- **Do NOT push to GitHub** (leave a clean local single-commit branch `feat/exact-cert-foundations-4-lean` on top of `6ced7669632b` so our publisher opens the stacked PR cleanly!).
- Inspect `packages/exact-cert-foundations-3-lean` (`lakefile.toml`, `lean-toolchain`, `VerifyAxioms.lean`, `axioms_manifest.txt`, `README.md`) and root `ledger.json` + `verify_ledger.py` first so your new package matches every existing `ground0` convention down to the last byte.

## Target Scope: `>=650` Public Pure-`Init` `[]`-Axiom Theorems Across 5 Disjoint Frontier Modules
Build `packages/exact-cert-foundations-4-lean` using **Lean `4.36.0` (`Init` ONLY — NO Mathlib, NO `sorry`, NO `axiom`, NO `native_decide`, NO `Lean.ofReduceBool`, NO `Lean.trustCompiler`, NO `propext`, NO `Classical.choice`, NO `Quot.sound`)**.

**CRITICAL HYGIENE RULE (ZERO UNUSED `Prop` BINDERS, ZERO WARNINGS):**
- Every single `theorem` (public and private) MUST have **ZERO unused `Prop` hypotheses** and **ZERO unused variables/warnings** under `lake build`!
- Every theorem must establish a meaningful, distinct algebraic, combinatorial, physical, or systems-certificate law — NO trivial padding!
- Every single public theorem MUST be printed & verified in `VerifyAxioms.lean` (`#print axioms ...`) and confirmed `depends on axioms: []` by both `lake env lean` AND `$HOME/.local/bin/leanchecker --fresh`!

Design 5 clean domain modules (`>=130` distinct public `[]`-axiom theorems each, total **`>=650` public theorems**) + `VerifyAxioms.lean`:

1. **`KalmanJosephSchurCore.lean`** (`>=130` public theorems):
   - Exact $2\times 2$ and $3\times 3$ symmetric quadratic-form PSD positivity via Sylvester principal minors, exact congruence invariance $M P M^\top \succeq 0$ for arbitrary $M$, exact **Joseph-form covariance update PSD preservation** $(I - K H) P (I - K H)^\top + K R K^\top \succeq 0$ over `Int` (cleared of denominators!).
   - Exact **Kalman gain optimality / orthogonality surplus identity**: $P_{\mathrm{Jos}}(K + \Delta K) - P_{\mathrm{Jos}}(K) = \Delta K\, S\, (\Delta K)^\top \succeq 0$ (exact quadratic form & trace monotonicity!).
   - Exact **Schur-complement determinant & inertia algebraic identities**: cleared-denominator $2\times 2$ and $3\times 3$ block determinant identity $\det\begin{pmatrix} a & b \\ b & d \end{pmatrix}$ and $a \cdot (a d - b^2) = a^2 d - a b^2$, exact quadratic-form completion of the square $a x^2 + 2 b x y + d y^2$, and exact **Woodbury scalar/rank-1 update identity**!

2. **`TransferMatrixChebyshevCore.lean`** (`>=130` public theorems):
   - Exact $2\times 2$ matrix algebra over `Int`: associativity, trace cyclicity $\operatorname{tr}(MN) = \operatorname{tr}(NM)$, determinant multiplicativity $\det(MN) = \det M \cdot \det N$, $\mathrm{SL}(2, \mathbb{Z})$ closure under multiplication & adjugate inverse ($M \cdot \operatorname{adj}(M) = (\det M) I$), exact **Cayley–Hamilton theorem** $M^2 - (\operatorname{tr} M) M + (\det M) I = 0$!
   - Exact **Chebyshev $T_n, U_n$ polynomial recurrences** over `Int`: $T_{n+1}(x) = 2 x T_n(x) - T_{n-1}(x)$, $U_{n+1}(x) = 2 x U_n(x) - U_{n-1}(x)$, exact **Cassini–Turán identity** $U_n(x)^2 - U_{n-1}(x) U_{n+1}(x) = 1$, exact **Pell identity** $T_n(x)^2 - (x^2 - 1) U_{n-1}(x)^2 = 1$, exact **Floquet/Kronig–Penney $N$-cell power identity** $M^N = U_{N-1}(\tau) M - U_{N-2}(\tau) I$ (for $\det M = 1, \operatorname{tr} M = 2\tau$!), and exact **band-edge Jordan growth** ($\tau = 1 \implies U_{n-1}(1) = n$)!

3. **`ShamirLagrangeVandermondeCore.lean`** (`>=130` public theorems):
   - Exact $2\times 2$, $3\times 3$, and $4\times 4$ **Vandermonde determinant product factorization** $\det V(x_0, \dots, x_{k-1}) = \prod_{i<j}(x_j - x_i)$ proved identically over `Int`, plus strict non-vanishing for pairwise-distinct evaluation points!
   - Exact cleared-denominator **Lagrange interpolation reproduction** for degree-1, degree-2, and degree-3 polynomials (exact partition of unity $\sum \ell_i(x) = 1$, exact Kronecker delta $\ell_i(x_j) = \delta_{ij}$, exact secret recovery $f(0) = \sum f(x_i)\ell_i(0)$!).
   - Exact **Shamir / BGW additive & multiplicative homomorphism** identities, exact **Newton forward/divided-difference** polynomial-degree annihilation ($\Delta^{d+1} p = 0$ for $\deg p \le d$), and exact **Schnorr 2-special soundness extraction** cleared-denominator identity $(z_1 - z_2) = (e_1 - e_2) x$!

4. **`StokesLorentzMhdCore.lean`** (`>=130` public theorems):
   - Exact **Stokes / Minkowski Lorentz light-cone algebra**: bilinear form $Q(S) = S_0^2 - S_1^2 - S_2^2 - S_3^2$, exact invariance under cleared-denominator Lorentz boosts ($(\gamma S_0 + \beta S_1)^2 - (\beta S_0 + \gamma S_1)^2 = (\gamma^2 - \beta^2)(S_0^2 - S_1^2)$) and exact Pythagorean $SO(2)/SO(3)$ Poincaré rotations, exact **reverse Cauchy–Schwarz / forward light-cone closure** ($Q(S) \ge 0 \land Q(T) \ge 0 \land S_0, T_0 \ge 0 \implies S_0 T_0 \ge S_1 T_1 + S_2 T_2 + S_3 T_3$ and $Q(S+T) \ge 0$!).
   - Exact **ideal MHD Elsässer identities** over `Int`: $\|m v + B\|^2 + \|m v - B\|^2 = 2(m^2 \|v\|^2 + \|B\|^2)$, $\|m v + B\|^2 - \|m v - B\|^2 = 4 m (v \cdot B)$, exact **Alfvénic cross-helicity bound** $4 m^2 (v \cdot B)^2 \le (m^2 \|v\|^2 + \|B\|^2)^2$, exact **Lorentz force orthogonality** $((J \times B) \cdot B = 0$ via scalar triple product antisymmetry!), and exact **fast/Alfvén/slow magnetosonic ordering discriminant** $\Delta = (a - b)^2 + 4 a b s^2 \ge 0$ and $P(b c^2) = -b^2 c^2 s^2 \le 0$!

5. **`ZeroShardFlashRingCore.lean`** (`>=130` public theorems):
   - Exact **ZeRO-1/2/3 & FSDP memory-conservation & communication-volume identities** (cleared-denominator per-rank totals summing identically to global parameter/state footprint, exact `3/2` ZeRO-3-to-DDP ring-bandwidth ratio $3(N-1) / (2(N-1)) = 3/2$!).
   - Exact **Striped Ring-Attention causal work-balance theorem**: exact arithmetic-series pairing identity showing chunk $r$ paired with $2P - 1 - r$ yields identically constant causal work across every rank $r \in \{0, \dots, P-1\}$ (`0` work variance!) vs exact contiguous imbalance gap!
   - Exact **Dr.GRPO group-centered advantage zero-sum & variance identities** ($\sum_{i=1}^G (G r_i - \sum_j r_j) = 0$, exact variance decomposition), exact **PPO clipped-surrogate pessimistic lower-bound** $\min(r A, \operatorname{clip}(r, \ell, u) A) \le r A$ across all sign/region cases, exact **W4A8 asymmetric zero-point bilinear sum factorization** $\sum (u_k - z_a)(q_k - z_g) = \sum u_k q_k - z_g \sum u_k - z_a \sum q_k + G z_a z_g$, and exact **softmax Hessian quadratic-form non-negativity** $(\sum p_i)(\sum p_i v_i^2) - (\sum p_i v_i)^2 = \sum_{i<j} p_i p_j (v_i - v_j)^2 \ge 0$!

## Strict Lean Build, Serialization & Verification Rules
- **MANDATORY FLOCK SERIALIZATION:** Wrap ALL `lake build` and `leanchecker` commands with:
  `flock /tmp/astra_lean_pool.lock bash -c '...'`
- Use `$HOME/.local/bin/leanchecker --fresh` (NEVER `leanchecker --help`!) on EVERY module + `VerifyAxioms` inside the flock.
- Confirm EVERY public theorem has `depends on axioms: []` and ZERO unused `Prop` hypotheses (`0` warnings from `lake build`!).
- Update root `ledger.json`, write crisp `apros`-clean README, run `verify_ledger.py` in all 3 strict Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`), run `aletheia audit-check` (`PASS`, `WEIGHTS=0`, `0` host paths, `0` secrets, `0` `__pycache__`).
- Commit all changes cleanly as **1 clean commit** on `feat/exact-cert-foundations-4-lean` (do NOT push to remote!).
- Write a crisp `<=24`-line verification receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W9A_GROUND0_LEAN4_DEC11.md` with exact branch name, commit SHA, module theorem counts, total `[]`-axiom count, `leanchecker --fresh` pass count, `verify_ledger.py` 3-mode pass summary, and `audit-check` verdict.
