# Pure-`Init` `[]`-Axiom Lean `4.36.0` Mega-Wave 5 (`Foundation-0/ground0`): `packages/exact-cert-foundations-5-lean`

You are adding a brand-new, self-contained **Pure-`Init` (`[]`-axiom, ZERO Mathlib, ZERO external dependencies)** Lean `4.36.0` formalization package to `Foundation-0/ground0`, pushing `ground0` from **`8,851 []`** past **`9,600+ []`** hosted Pure-`Init` theorems!

## Repository & Branch Setup (STRICT)
- Clone cleanly from `[REDACTED_SECRET:unix_home_path]/Projects/astra-w9a-ground0-lean4` (currently at `de1bd1826a76b8f09186680edc5bdcfc4a9e5969`, branch `feat/exact-cert-foundations-4-lean`) into `[REDACTED_SECRET:unix_home_path]/Projects/astra-w10a-ground0-lean5`, and create a fresh branch:
  `feat/exact-cert-foundations-5-lean`
  directly on top of `de1bd1826a76b8f09186680edc5bdcfc4a9e5969`.
- Set `origin` remote to `https://github.com/Foundation-0/ground0.git`.
- **Do NOT push to GitHub** (leave a clean local single-commit branch `feat/exact-cert-foundations-5-lean` on top of `de1bd1826a76` so our publisher opens the stacked PR cleanly!).
- Inspect `packages/exact-cert-foundations-4-lean` (`lakefile.toml`, `lean-toolchain`, `VerifyAxioms.lean`, `axioms_manifest.txt`, `README.md`) and root `ledger.json` + `verify_ledger.py` first so your new package matches every existing `ground0` convention down to the last byte.

## Target Scope: `>=750` Public Pure-`Init` `[]`-Axiom Theorems Across 5 Disjoint Frontier Modules
Build `packages/exact-cert-foundations-5-lean` using **Lean `4.36.0` (`Init` ONLY — NO Mathlib, NO `sorry`, NO `axiom`, NO `native_decide`, NO `Lean.ofReduceBool`, NO `Lean.trustCompiler`, NO `propext`, NO `Classical.choice`, NO `Quot.sound`)**.

**CRITICAL HYGIENE RULE (ZERO UNUSED `Prop` BINDERS, ZERO WARNINGS):**
- Every single `theorem` (public and private) MUST have **ZERO unused `Prop` hypotheses** and **ZERO unused variables/warnings** under `lake build`!
- Every theorem must establish a meaningful, distinct algebraic, combinatorial, physical, or systems-certificate law — NO trivial padding!
- Every single public theorem MUST be printed & verified in `VerifyAxioms.lean` (`#print axioms ...`) and confirmed `depends on axioms: []` by both `lake env lean` AND `$HOME/.local/bin/leanchecker --fresh`!

Design 5 clean domain modules (`>=150` distinct public `[]`-axiom theorems each, total **`>=750` public theorems**) + `VerifyAxioms.lean`:

1. **`ArakawaCoriolisFluidCore.lean`** (`>=150` public theorems):
   - Exact cleared-denominator discrete **Arakawa 9-point Jacobian** antisymmetry, total-vorticity conservation, discrete kinetic-energy conservation ($\sum \psi J_A(\psi, \zeta) = 0$), and discrete enstrophy conservation ($\sum \zeta J_A(\psi, \zeta) = 0$) over `Int` on finite periodic stencils (`3x3` / `4x4` exact closed-form cyclic sums!).
   - Exact **MAC staggered-grid adjoint duality** ($u^\top G p + (D u)^\top p = 0$), discrete **Helmholtz–Hodge Pythagorean decomposition** $\|u_{\text{sol}} + G p\|^2 = \|u_{\text{sol}}\|^2 + \|G p\|^2$, **Helmholtz–Stokes minimum-dissipation quadratic surplus**, exact **Coriolis energy worklessness** $\mathbf{u}\cdot(f\hat{k}\times\mathbf{u})=0$, and exact **Rossby dispersion westward-phase & group-velocity sign-reversal** polynomial laws!

2. **`MuonAdamWOptimizerCore.lean`** (`>=150` public theorems):
   - Exact cleared-denominator **cubic Newton–Schulz odd-polynomial contraction** identities over `Int`: $(2 q^3)^2 - (3 q^2 p - p^3)^2 = (q^2 - p^2)^2 (4 q^2 + p^2) \ge 0$ (sign threshold $\sqrt{3}$ & blowup threshold $\sqrt{5}$!), exact **quintic Halley/Muon odd-polynomial** identities, exact **spectral-nuclear vs Frobenius trace duality** ($\|G\|_F^2 \le (\sum \sigma_i)^2 \le r \|G\|_F^2$), and exact **orthogonal $2\times 2$ DDIM/$v$-prediction rotation** ($a^2 + b^2 = d^2 \implies$ exact inverse, unit determinant, and zero-terminal-SNR nonsingular recovery!).
   - Exact **AdamW decoupled decay vs coupled $L_2$ separation**, exact **EMA geometric-series bias-correction** cleared-denominator identities, exact **AMSGrad monotone variance-bound** laws, and exact **1F1B / GPipe / Zero-Bubble pipeline-schedule** bubble-fraction & peak-activation inequalities!

3. **`BooleanFourierBentCore.lean`** (`>=150` public theorems):
   - Exact integer **Walsh–Hadamard transform** for $n = 2, 3, 4$ ($4$-, $8$-, $16$-point exact butterfly operators over `Int`): exact **Parseval energy identity** $\sum W_f(\alpha)^2 = 2^{2n}$, exact **Walsh involution** $W(W_f) = 2^n \chi_f$, exact **Wiener–Khinchin autocorrelation identity** $W_{\Delta_f}(\alpha) = W_f(\alpha)^2$, and exact **Boolean Poincaré total-influence vs variance identity** ($I(f) \ge \operatorname{Var}(\chi_f)$, with exact equality on dictators!).
   - Exact **Rothaus bent-function maximal flatness** ($|W_f(\alpha)| = 2^{n/2}$ for even $n = 2, 4$, exact dual-bent involution, exact **balanced-bent impossibility** $W_f(0) = \pm 2^{n/2} \neq 0$) AND exact **odd-$n$ non-square integrality obstruction** ($2^{2k+1}$ is never a perfect square in `Nat`/`Int`!).

4. **`ContinuedFracPellJacobiCore.lean`** (`>=150` public theorems):
   - Exact **continued-fraction convergent matrix & determinant** identities over `Int`: $p_k q_{k-1} - p_{k-1} q_k = (-1)^{k-1}$, $\mathrm{GL}(2,\mathbb{Z})$ step product laws, exact **Farey mediant unimodularity** ($bc - ad = 1 \implies (a+c)b - a(b+d) = 1$ and $c(b+d) - (a+c)d = 1$), and exact **best-approximation bracket inequalities**!
   - Exact **Brahmagupta–Fibonacci Pell-norm multiplicativity** $(x_1^2 - D y_1^2)(x_2^2 - D y_2^2) = (x_1 x_2 + D y_1 y_2)^2 - D(x_1 y_2 + y_1 x_2)^2$, exact negative-to-positive Pell squaring ($x^2 - D y^2 = -1 \implies (x^2 + D y^2)^2 - D(2 x y)^2 = 1$), exact **Eisenstein lattice-point reciprocity identity**, and exact **Euler–Jacobi / Solovay–Strassen & Miller–Rabin square-root-of-unity factoring identity** ($x^2 \equiv 1 \pmod n \implies n \mid (x-1)(x+1)$)!

5. **`KrawtchoukMacWilliamsCore.lean`** (`>=150` public theorems):
   - Exact integer **Krawtchouk polynomial** closed forms and three-term recurrences for $q \ge 2$, exact **Krawtchouk matrix involution** $K^2 = q^n I$ (for small $n = 1, 2, 3, 4$ over general symbolic $q$!), exact **weighted orthogonality**, and exact **MacWilliams dual weight-enumerator identity**!
   - Exact **Delsarte linear-programming dual bound theorem** over `Int`: whenever $f_0 > 0$, $f_j \ge 0$ ($j \ge 1$), $A_0 = 1$, $A_i \ge 0$, $A_i = 0$ ($1 \le i < d$), $f(i) \le 0$ ($i \ge d$), and dual weights $B_j = \sum A_i K_j(i) \ge 0$, prove $f_0 \sum A_i \le f(0)$ (zero-axiom Delsarte LP soundness!!), PLUS exact **Plotkin/Singleton/Griesmer integer inequalities** and exact **Tutte deletion–contraction bridge/loop factorization laws**!

## Strict Lean Build, Serialization & Verification Rules
- **MANDATORY FLOCK SERIALIZATION:** Wrap ALL `lake build` and `leanchecker` commands with:
  `flock /tmp/astra_lean_pool.lock bash -c '...'`
- Use `$HOME/.local/bin/leanchecker --fresh` (NEVER `leanchecker --help`!) on EVERY module + `VerifyAxioms` inside the flock.
- Confirm EVERY public theorem has `depends on axioms: []` and ZERO unused `Prop` hypotheses (`0` warnings from `lake build`!).
- Update root `ledger.json`, write crisp `apros`-clean README, run `verify_ledger.py` in all 3 strict Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`), run `aletheia audit-check` (`PASS`, `WEIGHTS=0`, `0` host paths, `0` secrets, `0` `__pycache__`).
- Commit all changes cleanly as **1 clean commit** on `feat/exact-cert-foundations-5-lean` (do NOT push to remote!).
- Write a crisp `<=24`-line verification receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W10A_GROUND0_LEAN5_DEC11.md` with exact branch name, commit SHA, module theorem counts, total `[]`-axiom count, `leanchecker --fresh` pass count, `verify_ledger.py` 3-mode pass summary, and `audit-check` verdict.
