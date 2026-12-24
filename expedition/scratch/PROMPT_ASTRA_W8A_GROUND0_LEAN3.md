# Pure-`Init` `[]`-Axiom Lean `4.36.0` Mega-Wave 3 (`Foundation-0/ground0`): `packages/exact-cert-foundations-3-lean`

You are adding a brand-new, self-contained **Pure-`Init` (`[]`-axiom, ZERO Mathlib, ZERO external dependencies)** Lean `4.36.0` formalization package to `Foundation-0/ground0` that takes our verified Pure-`Init` `[]`-axiom Lean `4.36.0` theorem total past **`5,000+`**!

## Repository & Branch Setup (STRICT)
- Clone cleanly from `[REDACTED_SECRET:unix_home_path]/Projects/astra-w6l-ground0-lean2` (currently at `fca94c0c00ea`, matching `origin/feat/exact-cert-foundations-2-lean` = PR `#33`) into `[REDACTED_SECRET:unix_home_path]/Projects/astra-w8a-ground0-lean3`, and create a fresh branch:
  `feat/exact-cert-foundations-3-lean`
  directly on top of `fca94c0c00ea` (`git clone [REDACTED_SECRET:unix_home_path]/Projects/astra-w6l-ground0-lean2 [REDACTED_SECRET:unix_home_path]/Projects/astra-w8a-ground0-lean3 && git -C [REDACTED_SECRET:unix_home_path]/Projects/astra-w8a-ground0-lean3 checkout -b feat/exact-cert-foundations-3-lean`).
  Verify `git remote -v` points cleanly to `https://github.com/Foundation-0/ground0.git` (or set `origin` to `https://github.com/Foundation-0/ground0.git`).
- **Do NOT push to GitHub** (leave a clean local single-commit branch `feat/exact-cert-foundations-3-lean` on top of `fca94c0c00ea` so our publisher opens the stacked PR cleanly!).
- Inspect `packages/exact-cert-foundations-2-lean` (`lakefile.toml`, `lean-toolchain`, `VerifyAxioms.lean`, `axioms_manifest.txt`, `README.md`) and root `ledger.json` + `verify_ledger.py` first so your new package matches every existing `ground0` convention down to the last detail.

## Target Scope: `>=520` Public Pure-`Init` `[]`-Axiom Theorems Across 5 Disjoint Frontier Modules
Build `packages/exact-cert-foundations-3-lean` using **Lean `4.36.0` (`Init` ONLY — NO Mathlib, NO `sorry`, NO `axiom`, NO `native_decide`, NO `Lean.ofReduceBool`, NO `Lean.trustCompiler`, NO `propext`, NO `Classical.choice`, NO `Quot.sound`)**.

**CRITICAL HYGIENE RULE (ZERO UNUSED `Prop` BINDERS, ZERO WARNINGS):**
- Every single `theorem` (public and private) MUST have **ZERO unused `Prop` hypotheses** and **ZERO unused variables/warnings** under `lake build` (set `warningAsError = true` or verify 0 compiler warnings!).
- Do NOT pad with trivial duplicates (`a + 0 = a` renamed 50 times) — every theorem must establish a meaningful, distinct algebraic, combinatorial, analytical-cleared-denominator, or obstruction law across our frontier domains!
- Every single public theorem MUST be printed & verified in `VerifyAxioms.lean` (`#print axioms ...`) and confirmed `depends on axioms: []` by both `lake env lean` AND `$HOME/.local/bin/leanchecker --fresh`!

Design 5 clean domain modules (`>=104` distinct public `[]`-axiom theorems each, total **`>=520` public theorems**) + `VerifyAxioms.lean`:

1. **`OnlineSoftmaxMonoidCore.lean`** (`>=104` public theorems):
   - Exact algebraic monoid & semiring structure behind streaming/FlashAttention online-softmax state merging:
     - Associativity, commutativity, idempotency, dominance, and shift-equivariance of integer/dyadic `max` (`max(a+s, b+s) = max(a,b)+s`), exact rescaling invariants for cleared-denominator weighted state tuples `(m, Z, V)` where `m` is max-logit exponent, `Z` is accumulated partition weight, and `V` is accumulated weighted value vector.
     - Exact block-partition associativity for chunked online merging (`merge(merge(A, B), C) = merge(A, merge(B, C))` with explicit scaling powers $b^{m_1 - m_2}$ over `Nat`/`Int`), exact empty-block identity, exact scale-invariance of attention ratios $(w_i / Z)$ under uniform logit shifts $x_i \mapsto x_i + c$.
     - Exact **error-free transformation (TwoSum / FastTwoSum / Kahan / Neumaier) algebraic identities** over `Int`: exact remainder recovery, exact telescoping of compensated partial sums, exact zero-drift invariant under associativity re-bracketing of integer-scaled accumulators.
     - Exact causal mask triangularity, block-diagonal composition, and prefix-partition summation identities.

2. **`SpeculativeCouplingCore.lean`** (`>=104` public theorems):
   - Exact cleared-denominator **lossless speculative decoding coupling theory** over integer-scaled distributions $p, q : \text{Fin } n \to \mathbb{Z}$ (or fixed small tuples / finite lists) with $\sum p_i = \sum q_i = Z > 0$:
     - Exact pointwise split identities: $\min(p_i, q_i) + \max(p_i - q_i, 0) = p_i$ and $\min(p_i, q_i) + \max(q_i - p_i, 0) = q_i$.
     - Exact **total-variation residual balance theorem**: $\sum_i \max(p_i - q_i, 0) = \sum_i \max(q_i - p_i, 0) = Z - \sum_i \min(p_i, q_i)$ (proved for general `List` via induction AND concrete 2/3/4-symbol kernels!).
     - Exact **cleared-denominator lossless acceptance-resampling law**: letting $R = Z - \sum_j \min(p_j, q_j)$ be the rejection mass, for every token $i$:
       $$R \cdot \min(p_i, q_i) + R \cdot \max(p_i - q_i, 0) = R \cdot p_i$$
       and exact multi-step Markov acceptance-length bounds, exact zero-rejection identity ($p = q \implies \sum \min(p_i, q_i) = Z$), exact TV triangle inequality & $L_1 = 2\,\mathrm{TV}$ identity.
     - Exact **argmax shift-invariance & positive-scale invariance** (temperature scaling & logit shifting preserve greedy/argmax ordering) + exact **top-$k$ / nucleus truncation mass-conservation & monotonicity laws**.

3. **`SymplecticStiffPadeCore.lean`** (`>=104` public theorems):
   - Exact cleared-denominator **symplectic integration & stiff $A$-/$L$-stability algebra**:
     - Exact **Störmer–Verlet / Velocity-Verlet / Symplectic Euler** Jacobian determinant identity $\det J = 1$ identically over `Int` for arbitrary linear/nonlinear kick slopes $k$, exact symplectic 2-form preservation $dq' \wedge dp' = dq \wedge dp$, exact **time-reversibility** ($\Phi_{-h} \circ \Phi_h = \mathrm{id}$ for drift-kick-drift and kick-drift-kick!).
     - Exact **discrete shadow / modified Hamiltonian invariant** of leapfrog on the harmonic oscillator: exact quadratic form $H_{\mathrm{mod}}(q, p) = 4 p^2 + (4 - h^2 \omega^2) \omega^2 q^2$ (cleared of denominators!) preserved identically step-to-step (`H_mod(q', p') = H_mod(q, p)`), plus exact stability boundary obstruction at $h\omega = 2$!
     - Exact **Padé(1,1) / Crank–Nicolson & Padé(2,2) $A$-stability identities**:
       $(2 + z)^2 - (2 - z)^2 = 8z$ (real case) and $|2 + x + iy|^2 - |2 - x - iy|^2 = 8x$ (exact complex cleared-denominator $A$-stability: $|R_{1,1}(z)| \le 1 \iff \mathrm{Re}(z) \le 0$!), exact Padé(2,2) complex squared-modulus difference $|12 + 6z + z^2|^2 - |12 - 6z + z^2|^2 = 24 x (12 + x^2 + y^2) \ge 0$ for $x \ge 0$, AND exact **Nyquist oscillation obstruction** of Crank–Nicolson at large negative $z$ vs strict $L$-stability decay of Backward Euler / Radau IA!

4. **`TropicalMatroidDualityCore.lean`** (`>=104` public theorems):
   - Exact **tropical semiring $(\mathbb{Z}, \min, +)$ / $(\mathbb{Z}, \max, +)$ & potential-shift duality**:
     - Full semiring axioms (associativity, commutativity, idempotency, distributivity of `+` over `min`/`max`), tropical matrix multiplication associativity ($2\times 2$ and $3\times 3$ exact!), tropical determinant/permanent inequalities, and exact **Johnson/Bellman–Ford potential reweighting invariance**: setting $w'(u,v) = w(u,v) + \phi(u) - \phi(v)$ leaves every closed 2-, 3-, 4-cycle weight identically unchanged and shifts every $s\to t$ path weight by $\phi(s) - \phi(t)$!
     - Exact **LP weak duality & complementary slackness certificates** over `Int` (for general finite `List` dot products and $2\times 2, 3\times 3$ primal-dual systems: $Ax \ge b \land x \ge 0 \land A^\top y \le c \land y \ge 0 \implies c^\top x \ge b^\top y$, with equality iff every complementary slackness term vanishes!).
     - Exact **matroid rank submodularity, monotonicity, cardinality-bound, and basis-exchange invariants** over concrete finite rank functions (uniform matroids $U_{k,n}$, partition matroids, graphic matroid on $K_3$/$K_4$, and exact greedy-optimality vs non-matroid greedy-failure obstruction!).

5. **`MicroscalingCodingCore.lean`** (`>=104` public theorems):
   - Exact **MXFP / block-microscaling quantization & 2:4 structured sparsity algebra**:
     - Exact shared-scale power-of-two factorization (`(2^e * q_i)`) error envelope, exact symmetric dequantization sign-equivariance, exact quantization triangle inequality, exact dot-product scale-factor associativity $\langle 2^{e_a} q_a, 2^{e_b} q_b \rangle = 2^{e_a + e_b} \langle q_a, q_b \rangle$, exact **2:4 structured sparsity** exact projection energy identities (for any 4-tuple $(x_0, x_1, x_2, x_3)$, keeping the two largest squares retains $\ge \frac{1}{2} \sum_{i=0}^3 x_i^2$ — exact sharp `1/2` bound proved in cleared-denominator `Int`, tight on $(1,1,1,1)$!).
     - Exact **$\mathbb{F}_2$ / Hamming / Reed–Solomon syndrome & parity-check algebra** over `Bool` / `Fin`:
       - Exact XOR group axioms (`Bool.xor` associativity, commutativity, self-inverse), exact Hamming distance metric axioms (non-negativity, symmetry, identity of indiscernibles, triangle inequality over arbitrary `List Bool` and fixed-width codewords!), exact linear parity-check kernel closure ($H(x \oplus y) = H(x) \oplus H(y)$), exact `[7,4,3]` Hamming code generator/parity orthogonality ($H G^\top = 0$), exact unique syndrome table for all 7 single-bit errors proving exact single-error correction and exact 2-bit error detection obstruction!

## Strict Lean Build, Serialization & Verification Rules
- **MANDATORY FLOCK SERIALIZATION:** Wrap ALL `lake build` and `leanchecker` commands with:
  `flock /tmp/astra_lean_pool.lock bash -c '...'`
  so we respect the host Lean concurrency pool and keep RSS well controlled!
- Use `$HOME/.local/bin/leanchecker --fresh` (NEVER run `leanchecker --help`!) on EVERY module + `VerifyAxioms` inside the flock.
- Confirm EVERY public theorem across all 5 modules has `depends on axioms: []` in `VerifyAxioms.lean` output AND `axioms_manifest.txt`, and verify ZERO unused `Prop` hypotheses across all theorems (`0` warnings from `lake build`!).
- Update root `ledger.json` (following the exact schema used by `exact-cert-foundations-2-lean`), update `README.md` / `packages/exact-cert-foundations-3-lean/README.md` in crisp, natural prose (`apros` style: no hype, no internal IDs, no model/vendor names, no local user paths), and run `verify_ledger.py` in all 3 strict Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`).
- Run `aletheia audit-check` on `[REDACTED_SECRET:unix_home_path]/Projects/astra-w8a-ground0-lean3` and ensure `PASS` (`0` errors, `0` host paths, `0` secrets, `WEIGHTS=0`, `0` `__pycache__`).
- Commit all changes cleanly as **1 clean commit** on `feat/exact-cert-foundations-3-lean` (do NOT push to remote!).
- Write a crisp `<=24`-line verification receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W8A_GROUND0_LEAN3_DEC11.md` with exact branch name, commit SHA, module theorem counts, total `[]`-axiom count, `leanchecker --fresh` pass count, `verify_ledger.py` 3-mode pass summary, and `audit-check` verdict.
