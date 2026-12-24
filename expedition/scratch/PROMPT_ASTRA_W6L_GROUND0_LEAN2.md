# Pure-`Init` `[]`-Axiom Lean `4.36.0` Mega-Wave (`Foundation-0/ground0`): `packages/exact-cert-foundations-2-lean`

You are adding a brand-new, self-contained **Pure-`Init` (`[]`-axiom, ZERO Mathlib, ZERO external dependencies)** Lean `4.36.0` formalization package to `Foundation-0/ground0`:
- Clone cleanly from `[REDACTED_SECRET:unix_home_path]/Projects/astra-w5n-ground0-lean` (or `git clone https://github.com/Foundation-0/ground0.git [REDACTED_SECRET:unix_home_path]/Projects/astra-w6l-ground0-lean2` starting from `origin/main` — do NOT modify `[REDACTED_SECRET:unix_home_path]/Projects/astra-w5n-ground0-lean`!) onto a fresh branch:
  `feat/exact-cert-foundations-2-lean`
  at `[REDACTED_SECRET:unix_home_path]/Projects/astra-w6l-ground0-lean2`
- **Do NOT push to GitHub** (leave a clean local commit on `feat/exact-cert-foundations-2-lean` so our publisher can merge/PR cleanly alongside `feat/exact-cert-foundations-lean` with zero file conflicts; keep changes cleanly additive to `packages/exact-cert-foundations-2-lean`, plus `verify_lean_packages.py` / CI matrix / `SHA256SUMS` / `verify_ground0.py` integration matching the exact pattern of existing `packages/*-lean` in `ground0`!).

## Target Scope: `>=350` Public Pure-`Init` `[]`-Axiom Theorems Across 5 Frontier Modules
Build `packages/exact-cert-foundations-2-lean` using **Lean `4.36.0` (`Init` ONLY — NO Mathlib, NO `sorry`, NO `axiom`, NO `native_decide`, NO `Lean.ofReduceBool`, NO `propext`, NO `Quot.sound`, NO `Classical.choice` — LITERAL `[]` AXIOM SET on EVERY public theorem!)**, with **ZERO unused `Prop` binders** (`0` vacuity holes, every theorem genuinely non-trivial!).

Design 5 clean domain modules + `VerifyAxioms.lean`:
1. **`CayleyOrthogonalityCore.lean`** (`>=70` public theorems):
   - Exact cleared-denominator integer/rational Cayley circle & $SO(2)$ identities: $(1-t^2)^2 + (2t)^2 = (1+t^2)^2$, exact rational-tangent composition law (tangent addition formula cleared denominators), exact $2\times 2$ orthogonality $Q^\top Q = d^2 I$ & $\det Q = d^2$, exact norm preservation $\|Q v\|_2^2 = d^2 \|v\|_2^2$, exact $3\times 3$ skew-symmetric Cayley/Rodrigues orthogonality & determinant identities, exact commuting block-$SO(2)$ merge identity, AND explicit **non-abelian $SO(3)$ holonomy commutator obstruction** ($Q_1 Q_2 \neq Q_2 Q_1$) + polar Procrustes KKT optimality trace bound!
2. **`HadamardKurtosisCore.lean`** (`>=70` public theorems):
   - Exact Sylvester Hadamard $H_2, H_4, H_8$ orthogonality $H^\top H = n I$, exact involution & norm preservation $\|H x\|_2^2 = n \|x\|_2^2$, exact **signed-mask fourth-moment kurtosis identity**:
     $$\sum_{d \in \{\pm 1\}^n} (d \cdot x)^4 = 2^n \left(3 \|x\|_2^4 - 2 \|x\|_4^4\right)$$
     proved explicitly for $n=2, 4, 8$ (and exact Cauchy–Schwarz / power-mean bounds $\|x\|_4^4 \le \|x\|_2^4 \le n \|x\|_4^4$ proving exact randomized Hadamard kurtosis bounds $1 \le \mathbb{E}[\kappa(H_n D x)] = 3 - \frac{2\kappa(x)}{n} \le 3 - \frac{2}{n} < 3$!), plus exact Paley-style / orthogonal-row zero-inner-product & spike-flattening theorems!
3. **`MlaRopeAbsorptionCore.lean`** (`>=70` public theorems):
   - Exact bilinear associativity of Multi-Head Latent Attention (MLA) key & value-output weight absorption: $(h W_Q)(c W_{UK})^\top = h (W_Q W_{UK}^\top) c^\top$ and $(\sum_t \alpha_t (c_t W_{UV})) W_O = (\sum_t \alpha_t c_t) (W_{UV} W_O)$ over exact integer/rational arrays/tuples!
   - Exact **affine RoPE key-bias equivariance** $R_m(W_k h + b_k) = R_m(W_k h) + R_m(b_k)$, exact relative-position inner-product shift invariance $\langle R_m q, R_n k \rangle = \langle q, R_{n-m} k \rangle$, exact mean-centering KV quantization orthogonal Pythagorean decomposition $\sum_t \|k_t - \hat{k}_t\|^2$, AND explicit **non-commuting coupled-RoPE naive-absorption obstruction witness** proving why decoupled RoPE is necessary!
4. **`NewtonSchulzPolarCore.lean`** (`>=70` public theorems):
   - Exact cleared-denominator cubic Newton–Schulz polar contraction identity:
     $$4\left(1 - \left(\frac{3}{2}s - \frac{1}{2}s^3\right)^2\right) = (1 - s^2)^2 (4 - s^2)$$
     and integer homogeneous version for rational $s = p/q$: exact fixed-point theorems ($s = 0, \pm 1$), exact strict monotone contraction onto $1$ on $(0, \sqrt{3})$ ($0 < p^2 < 3 q^2 \implies |1 - p_1/q_1| < |1 - p/q|$ or squared-distance decrease!), exact quadratic convergence step, exact **out-of-basin divergence witness** at $s = 7/4$ ($49 > 48 \implies p(7/4) < 0$ and unbounded blowup!), exact Kronecker product mixed-product & inverse identities $(A \otimes B)(C \otimes D) = (AC) \otimes (BD)$, plus exact **Lessard–Recht–Packard Heavy-Ball 3-cycle rational non-convergence witness**!
5. **`NumberHomologyObstructionCore.lean`** (`>=70` public theorems):
   - Exact **Bruck–Ryser / modular sum-of-two-squares obstructions** ($n \equiv 3 \pmod 4 \implies \neg \exists x\, y : \mathbb{Z},\; x^2 + y^2 = n$; $n \equiv 6 \pmod 8$ / exact $x^2 + y^2 \neq 6 z^2$ for $(x,y,z) \neq (0,0,0)$ via infinite descent or mod-3/mod-9 obstruction!),
   - Exact **Brahmagupta–Fibonacci & Pell norm multiplicativity** $(x_1^2 - D y_1^2)(x_2^2 - D y_2^2) = (x_1 x_2 + D y_1 y_2)^2 - D(x_1 y_2 + y_1 x_2)^2$ and exact negative-Pell obstruction ($D \equiv 3 \pmod 4 \implies \neg\exists x\, y : \mathbb{Z},\; x^2 - D y^2 = -1$!),
   - Exact **discrete homological / Yee-FDTD / Hodge algebraic core**: $\partial_1 \partial_2 = 0$ on discrete complexes, discrete $\nabla \cdot (\nabla \times E) = 0$ curl-divergence annihilation, discrete Hodge orthogonality $\langle \nabla \phi, \nabla^\perp \psi \rangle = 0$, exact discrete Euler–Poincaré / Farkas weak-duality obstruction, and exact $4$-divisibility Hadamard parity obstruction ($n=6$ impossibility)!

## Strict Lean Build, Serialization & Verification Rules
- **MANDATORY FLOCK SERIALIZATION:** Wrap ALL `lake build` and `leanchecker` commands with:
  `flock /tmp/astra_lean_pool.lock bash -c '...'`
  so we respect the host Lean concurrency pool and keep RSS well controlled!
- Use `$HOME/.local/bin/leanchecker --fresh` (NEVER `leanchecker --help`!) on EVERY module + `VerifyAxioms`.
- Verify **0 warnings**, **0 errors**, **literal `[]` axioms on EVERY public theorem** via `VerifyAxioms.lean` (`#print axioms`), **0 unused `Prop` binders** (run an explicit AST/regex/Lean audit matching `ground0`'s existing standards!).
- Inspect `ground0`'s `verify_ground0.py`, `verify_lean_packages.py`, `SHA256SUMS`, and `.github/workflows/` to integrate `packages/exact-cert-foundations-2-lean` cleanly so `verify_ground0.py` and `verify_lean_packages.py --build` pass `100%` under all 3 isolated Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`, zero bare `assert`s!).
- **Zero External Leaks:** ZERO internal IDs (`Wave *`, `Track S*`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `#75xx`), ZERO `[REDACTED_SECRET:unix_home_path]` paths, ZERO model/vendor names in any Lean comment, README, or commit message. `WEIGHTS=0`, clean working tree, single commit on `feat/exact-cert-foundations-2-lean`.

## Final Deliverable Receipt
Write a concise receipt (`<=30` lines: branch, commit SHA, exact public theorem count per module, `[]` axiom verification, unused `Prop` binder count `= 0`, `leanchecker --fresh` status & RSS, `verify_ground0.py` + `verify_lean_packages.py` status) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W6L_GROUND0_LEAN2_DEC11.md`
