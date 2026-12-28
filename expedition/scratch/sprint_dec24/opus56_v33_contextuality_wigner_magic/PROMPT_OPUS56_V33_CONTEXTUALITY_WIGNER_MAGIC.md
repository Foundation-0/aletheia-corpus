# OPUS56_V33 — Pure Mathematics & Formal Verification (`Init`-Only Lean 4.37.1): Exact Algebraic Contextuality, Discrete Qutrit Wigner Negativity, Triorthogonal Transversal-Gate Complementarity, and Bravyi–Kitaev Magic-State Distillation Thresholds

You are building an independent, self-contained, zero-Mathlib (`Init`-only Lean 4.37.1) pure-mathematics formalization and exact certificate-verification study for `[REDACTED_SECRET:private_org_ref]` (`studies/contextuality-wigner-magic-thresholds/`).

**Working directory:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v33_contextuality_wigner_magic`
**Primary deliverable report:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v33_contextuality_wigner_magic/OPUS56_V33_REPORT.md`

---

## Hard Engineering & Verification Constraints (ZERO EXCEPTIONS)
1. **Pure `Init`-only Lean 4.37.1** (`lean-toolchain` = `leanprover/lean4:v4.37.1`, ZERO Mathlib, ZERO external dependencies).
2. **ZERO** `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `extern`, `native_decide`, or non-standard axioms (only `{propext, Classical.choice, Quot.sound}` — and keep purely computational/algebraic theorems axiom-free wherever natural).
3. **Keep compilation fast and modular:** Do NOT use slow `decide` over huge spaces; use algebraic ring/parity proofs and small finite proofs (`<= 64` cases) so `lake build --wfail` compiles cleanly in under 30 seconds.
4. **Verify every Lean module with BOTH:**
   - `lake build --wfail` (exit 0, zero warnings)
   - `lake env "$HOME/.local/bin/leanchecker" --fresh -v <RootModule>` (exit 0)
   - Explicit `#print axioms` audit script checking every public theorem in the package.
5. **Independent exact Python stdlib verifier** (`verify_independent.py` using ONLY `fractions.Fraction`, `int`, `itertools`, `json`, `hashlib`, `pathlib`; **ZERO floats**, **ZERO bare `assert` statements** — use explicit `if ...: raise RuntimeError(...)`!). Must run identically across all 3 R4 modes: `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` (byte-identical JSON receipt).
6. **Hygiene & `apros`:**
   - Include a study-local `.gitignore` (`/.lake/`, `/__pycache__/`, `*.pyc`).
   - Generate `SHA256SUMS` covering 100% of deliverable files (excluding `SHA256SUMS` itself) and verify `sha256sum -c SHA256SUMS` exit 0.
   - Zero internal IDs (`OPUS56_*`, `LPI-*`, `SOP-*`, `Track S*`, `EXP-Q*`, `AUDIT-*`, `CS-*`, `#45xx`), zero `/home/` host paths, zero model/agent/vendor names inside the deliverable directory `deliverable/` (you may use `OPUS56_V33_REPORT.md` outside `deliverable/` as the scratch report, while `deliverable/README.md` and `deliverable/FINDINGS.md` must pass `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` with `0/0` failures!).
   - Zero em dashes (`—`) in `deliverable/*.md` (use clean punctuation / commas / colons / parentheses instead; follow British or neutral technical prose with crisp causal density).

---

## Mathematical Pillars to Formalize, Prove & Certify (4 Interlocking Pillars + Unified Certificate Checker)

Derive EVERY formula from first principles (do NOT copy unverified folklore formulas; if a standard heuristic formula has a sign, normalization, or constant subtlety, derive the exact algebraic formula and document any corrected folklore!).

### Pillar 1 — Exact $\mathbb{F}_2$-Cohomological Contextuality & Ring-Theoretic Tsirelson Rigidity
1. **Finite $\mathbb{F}_2$ Parity-Contextuality Obstruction Theorem:**
   - Define finite parity measurement scenarios `(V, C, A, b)` over `Bool` / `ZMod 2`.
   - Prove **Obstruction Soundness**: if `y` is a parity dual witness satisfying `y^T A = 0` over $\mathbb{F}_2$ and `y^T b = 1`, then NO deterministic non-contextual value assignment `x : V -> Bool` satisfies `A x = b`.
   - Prove **Finite Completeness / Exact Gap Bounds** on the explicit canonical scenarios below.
2. **Peres–Mermin `3×3` Magic Square (Constructed from Exact 2-Qubit Pauli Multiplication!):**
   - Implement exact 2-qubit Pauli group multiplication (`{I, X, Y, Z}^2` with exact $\mathbb{Z}_4$ phase `i^k`).
   - Machine-prove that every row and column of the `3×3` Peres–Mermin grid commutes pairwise, that the 3 row products and first 2 column products equal `+II`, and that the 3rd column product equals `-II`.
   - Apply the Pillar-1 Obstruction Theorem with `y = 1_6` to prove **ZERO** non-contextual hidden-variable assignment exists, AND prove the exact tight classical ceiling: **every** assignment satisfies at most `5/6` contexts, with an explicit witness achieving `5/6`.
3. **Mermin 3-Qubit GHZ Parity Paradox (Constructed from Exact 3-Qubit Pauli Action on $|GHZ\rangle$!):**
   - Construct the exact 3-qubit Pauli action over exact Gaussian integers $\mathbb{Z}[i]^8$ on the unnormalized GHZ vector `v_GHZ = e_000 + e_111`.
   - Machine-prove exact eigenvalue equations `XXX v = +v`, `XYY v = -v`, `YXY v = -v`, `YYX v = -v`.
   - Prove that **every** deterministic assignment in `{-1, +1}^6` satisfies `|M(x)| <= 2` (and satisfies at most `3/4` contexts, tight witness achieving `3/4` and `M = 2`), whereas the exact GHZ quantum expectation achieves `M = 4` (`4/4` contexts).
4. **Ring-Theoretic Tsirelson Bound (`S^2 + T^2 = 8 * 1`) & Rational Pythagorean / Pell Approach:**
   - Prove in ANY associative unital ring `R` with elements `A0, A1, B0, B1` satisfying `A0^2 = A1^2 = B0^2 = B1^2 = 1` and `Ai * Bj = Bj * Ai` for all `i, j`:
     - Let `S = A0*(B0 + B1) + A1*(B0 - B1)` and `T = A0*(B0 - B1) - A1*(B0 + B1)`.
     - Prove the exact pure-ring identity:
       `S^2 = 4 - [A0, A1] * [B0, B1]` and **`S^2 + T^2 = 8`**!
   - Deduce the exact **Self-Testing / Rigidity Corollary**: in any positive-definite inner-product representation over $\mathbb{Q}$ (exact finite matrix/vector proof), `(⟨ψ, S ψ⟩)^2 <= 8 * ‖ψ‖^4` (strictly bounding classical `|S| <= 2`, proved over all 16 deterministic strategies, against quantum `S^2 <= 8`), AND equality `S^2 = 8 * 1` holds **iff** `T = 0`!
   - Construct an explicit **exact rational 2-qubit witness** (using Pythagorean triple `(3/5, 4/5)` on `|Φ+⟩` over $\mathbb{Q}^4$) achieving `⟨S⟩ = 14/5 = 2.8 > 2` with `(14/5)^2 = 196/25 < 8`, plus prove an explicit rational family (parametrized by Pythagorean triples `(a^2-b^2, 2ab, a^2+b^2)`) whose exact rational CHSH expectation exceeds any rational `r` with `r^2 < 8`!

### Pillar 2 — Discrete Qutrit (`d = 3`) Wigner Phase Space, Exact Rational Hudson Theorem & Magic-State Negativity Obstruction
1. **Exact Eisenstein-Rational Matrix Algebra (`3×3` over $\mathbb{Q}[\omega]$, $\omega^2 + \omega + 1 = 0$):**
   - Implement exact $\mathbb{Q}[\omega]$ arithmetic `(a, b)` representing `a + b ω` with exact conjugation `(a - b, -b)`, multiplication, trace, and `3×3` matrix algebra.
   - Define the exact single-qutrit Heisenberg–Weyl displacement operators `D_{(q,p)}` and Gross phase-point operators `A_{(q,p)}` for all 9 points `(q, p) ∈ Fin 3 × Fin 3`.
   - Machine-prove:
     - `A_u† = A_u` (Hermiticity for all 9 `u`),
     - `Tr(A_u) = 1` (unit trace for all 9 `u`),
     - `Tr(A_u * A_v) = 3 * δ_{u,v}` (exact Hilbert–Schmidt orthogonality for all 81 pairs!),
     - `(1/3) * Σ_u A_u = I_3` (exact resolution of identity).
   - Define the discrete Wigner function `W_u(ρ) = (1/3) * Tr(A_u * ρ)` and prove that for every Hermitian trace-1 `ρ`, `W_u(ρ)` has zero `ω`-component (strictly in $\mathbb{Q}$!), `Σ_u W_u(ρ) = 1`, and `Σ_u W_u(ρ) * A_u = ρ`.
2. **Discrete Hudson Forward Theorem & Clifford Covariance (`SL(2, F_3) ⋉ F_3^2`):**
   - Construct all `12` pure single-qutrit stabilizer projectors `|ψ_{m,k}⟩⟨ψ_{m,k}|` (the 4 mutually unbiased bases of $\mathbb{C}^3$, strictly in $\mathbb{Q}[\omega]^{3×3}$).
   - Machine-prove that **every** stabilizer projector has `W_u ≥ 0` for all `u ∈ Fin 3 × Fin 3` (taking exact values in `{0, 1/3}` supported on affine lines of $\mathbb{F}_3^2$) and exact `L1` norm `Σ_u |W_u| = 1`.
   - Machine-prove exact **Clifford Phase-Space Covariance** for the generators `X`, `Z`, qutrit Phase gate `S_3` (`diag(1, 1, ω)` or standard `ω^{q(q-1)/2}` — verify exact convention!), and discrete Fourier/Hadamard `F_3` (`3 * F_3† A_u F_3 = 3 * A_{M u + v}` in exact $\mathbb{Q}[\omega]$ with no `√3` needed: use `ρ ↦ (1/3) F ρ F†` where `F_{jk} = ω^{jk}` satisfies `F F† = 3 I`!): prove every Clifford generator induces an exact affine bijection on `Fin 3 × Fin 3`, thereby **preserving Wigner non-negativity and `‖W‖_1`**!
3. **Exact Magic-State Negativity Witnesses & Stabilizer-Polytope Impossibility Theorem:**
   - Prove the **Stabilizer Convex-Hull Obstruction Theorem**: any rational convex combination of Wigner-nonnegative states (and any Clifford-covariant transformation of it) has `W_u ≥ 0` for all `u` and `‖W‖_1 = 1`.
   - Certify the exact **Strange State** `ρ_S = (1/2) (|1⟩-|2⟩)(⟨1|-⟨2|)` (pure $\mathbb{Q}^{3×3}$!): prove exact `W_u(ρ_S)` across all 9 points, `W_{(0,0)}(ρ_S) = -1/3 < 0` (exact witness of negativity), and `‖W(ρ_S)‖_1 = 5/3 > 1` (sum-negativity `1/3`).
   - Certify the exact **Norrell State** `ρ_N = (1/6) (-|0⟩+2|1⟩-|2⟩)(-⟨0|+2⟨1|-⟨2|)` (pure $\mathbb{Q}^{3×3}$!) and exact **T-like diagonal magic state** (or exact rational depolarizing threshold `p_crit` for mixing `ρ_S` with `I/3`: find the exact rational depolarizing probability `p_*` where `W_{(0,0)}((1-p) ρ_S + p I/3) = 0`, proving strict negativity for `p < p_*` and exact non-negativity for `p ≥ p_*`!).

### Pillar 3 — Triorthogonality, Transversal-Gate Complementarity (`[[7,1,3]]` Steane vs `[[15,1,3]]` Punctured Reed–Muller), & Concrete Eastin–Knill Split
1. **Exact Inclusion-Exclusion Weight-Mod-8 Theorem (Pure $\mathbb{Z}$ / `Nat` Algebra):**
   - For binary bitvectors `x, y, z : Fin n -> Bool`, prove the exact integer Hamming-weight identities:
     - `w(x ⊕ y) = w(x) + w(y) - 2 * w(x ∧ y)`
     - `w(x ⊕ y ⊕ z) = w(x) + w(y) + w(z) - 2*(w(x∧y)+w(x∧z)+w(y∧z)) + 4*w(x∧y∧z)`.
   - Deduce the **Exact Triorthogonality Transversal-$T$ Theorem**: if a binary linear subspace `S` (spanned by generators `g_1, ..., g_r`) satisfies `w(g_i) ≡ 0 (mod 8)`, `w(g_i ∧ g_j) ≡ 0 (mod 4)`, and `w(g_i ∧ g_j ∧ g_k) ≡ 0 (mod 2)` for all indices, then **every** vector `s ∈ S` satisfies `w(s) ≡ 0 (mod 8)`! And if a logical vector `l` satisfies `w(l) ≡ ±1 (mod 8)`, `w(l ∧ g_i) ≡ 0 (mod 4)`, `w(l ∧ g_i ∧ g_j) ≡ 0 (mod 2)`, then every coset vector `l ⊕ s` (`s ∈ S`) has `w(l ⊕ s) ≡ ±1 (mod 8)` — proving that the diagonal `8`-th-root-of-unity phase `T^{⊗ n}` acts as `+1` on the entire `|0̄⟩` coset and as `ζ_8^{±1}` on the entire `|1̄⟩` coset (exact transversal logical `T^{±1}`)!
2. **Exact Verification of `[[7,1,3]]` Steane vs `[[15,1,3]]` Punctured Reed–Muller (`RM(1,4)*`):**
   - **`[[7,1,3]]` Steane (`H_X = H_Z = H_{Ham(7)}`):** Prove `H_X H_Z^T = 0`, exact distance `d_X = d_Z = 3`, exact self-duality (`H_X = H_Z` => transversal Hadamard `H^{⊗ 7}` preserves stabilizer space!), exact doubly-even weights (`w(g) = 4`, pairwise `2`, logical `1_7` has `w = 7 ≡ -1 (mod 4)` => transversal `S^{⊗ 7}` induces logical `S†`), **AND prove its exact triorthogonality failure**: `w(g_0 ∧ g_1 ∧ g_2) = 1 ≢ 0 (mod 2)`, and explicitly `w(g_0) = 4 ≢ 0 (mod 8)` so `T^{⊗ 7}` does NOT act uniformly on `|0̄⟩` (explicit weight-0 vs weight-4 coset phase mismatch)!
   - **`[[15,1,3]]` Punctured Reed–Muller (`RM(1,4)*`):** Construct exact `4×15` `G_X` (rows = non-zero 4-bit coordinate indicators of `1..15`, each weight 8) and `10×15` `G_Z` (complement to `RM(1,4)*` dual). Machine-prove:
     - `G_X G_Z^T = 0` over $\mathbb{F}_2$, `rank(G_X) = 4`, `rank(G_Z) = 10`, `k = 15 - 4 - 10 = 1`, exact logical `X̄ = Z̄ = 1_{15}` (`X̄ · Z̄ = 1 (mod 2)`), exact CSS distances `d_X = 7` and `d_Z = 3` (verified exactly over all `2^4 = 16` X-coset and `2^{10} = 1024` or algebraic dual Z-coset checks — note `d_Z = 3` since `RM(1,4)*` dual is Hamming `[15,11,3]`! And `d_X = 7` since `1_{15} ⊕ g` has weight `15 - 8 = 7` for every nonzero `g` in the 16-element simplex code!).
     - Exact **triorthogonality** of `G_X` + `X̄ = 1_{15}`, proving `w(s) ∈ {0, 8}` for all 16 `s ∈ row(G_X)` and `w(1_{15} ⊕ s) ∈ {7, 15}` (both `≡ 7 ≡ -1 (mod 8)`!) — machine-proving exact transversal `T^{⊗ 15} = T̄†`!
     - Exact **Transversal-Hadamard Obstruction**: prove `row(G_X) ≠ row(G_Z)` (rank `4 ≠ 10`, plus an explicit weight-4 vector `z ∈ row(G_Z) \ row(G_X)`!) so `H^{⊗ 15}` maps the stabilizer group outside itself, certifying the concrete Steane vs Reed–Muller Eastin–Knill complementarity split!

### Pillar 4 — Exact Bravyi–Kitaev Magic-State Distillation Rational Maps & Sharp Threshold Certificates
1. **Exact 15-to-1 `T`-State Distillation Map Derived Directly from `RM(1,4)*`:**
   - Compute the exact binary weight enumerator of the 16-element `RM(1,4)*` `X`-stabilizer cosets directly in Lean (`A_0 = 1, A_8 = 15` for `|0̄⟩`; `A_7 = 15, A_15 = 1` for `|1̄⟩`; and verify the exact formula for `P_succ(p)` and `P_err(p)` under independent phase-flip noise `p` on the 15 noisy `T` states — carefully derive from Bravyi–Kitaev 2005 using the exact MacWilliams dual / stabilizer projection of `|0̄⟩ + |1̄⟩`!).
   - **Check carefully!** For the 15-to-1 Bravyi–Kitaev `T`-state routine, with input phase-error probability `p` (`1 - p` fidelity to `|T⟩`):
     - `P_succ(p) = (1/16) * (1 + 15*(1 - 2*p)^8)` — wait: verify from the exact `16` stabilizers `RM(1,4)*`! Since `H_Z` has `10` checks (wait: `15` qubits, `4` X-stabilizers, `10` Z-stabilizers, projecting onto `Z`-stabilizers gives `2^{-10}` times the weight enumerator of `C_Z^⊥ = RM(1,4)*` in `(1-2p)` — wait: `RM(1,4)*` has `16` codewords: `1` of weight `0`, `15` of weight `8`, and with `1_{15}` included `32` codewords: `1, 15, 15, 1` of weights `0, 7, 8, 15`!).
     - Derive BOTH `P_succ(p)` AND `P_err(p)` **rigorously from the `32`-codeword weight enumerator of `[15, 5, 7]` punctured `RM(1,4)*` (and its dual `[15, 10, 4]` even-weight code `H_Z`)** in Lean, and verify that `p_out(p) = P_err(p) / P_succ(p)` satisfies:
       1. Exact leading cubic suppression: `p_out(p) = 35 * p^3 + O(p^4)` (prove the exact polynomial remainder `P_err(p) - 35 * p^3 * P_succ(p)` is divisible by `p^4` in $\mathbb{Z}[p]$!).
       2. Exact fixed points at `p = 0`, `p = 1/2`, and a unique non-trivial threshold `p_th ∈ (141/1000, 142/1000)` — prove in Lean over exact $\mathbb{Q}$ that `p_out(141/1000) < 141/1000` (strict contraction!) AND `p_out(142/1000) > 142/1000` (strict expansion!), AND refine the exact rational bracket to `<= 10^{-6}` width (e.g. `141477/1000000 < p_th < 141478/1000000` — verify the exact rational value!).
       3. Exact 2-round cascade certificate: starting at `p_0 = 1/100`, prove exact rational `p_1 = p_out(1/100) < 4/10^5` and `p_2 = p_out(p_1) < 2/10^{12}` (over 9 orders of magnitude suppression in 2 rounds!), contrasted with divergence above `p_U`.
2. **Exact 5-to-1 `H`-State Distillation Map (`[[5,1,3]]` Laflamme Code):**
   - Construct the exact `[[5,1,3]]` stabilizer group (`4` generators: `XZZXI, IXZZX, XIXZZ, ZXIXZ`, all weight-4, commuting, `16` stabilizers: `1` of weight `0`, `15` of weight `4`!) in Lean, derive the exact `H`-type distillation rational map `p_out^{(H)}(p)` from first principles, and prove:
     1. Exact quadratic leading suppression `p_out^{(H)}(p) = 5 * p^2 + O(p^3)` (or exact coefficient derived from the `[[5,1,3]]` weight enumerator — verify exact formula from the 16-element stabilizer group without relying on memory!).
     2. Exact algebraic threshold characterization `7 * (1 - 2*p)^2 = 1` (if exact Bravyi–Kitaev `H`-type convention applies — verify algebraically!) with exact rational bracket `p_L^{(H)} < p_th^{(H)} < p_U^{(H)}` (width `<= 10^{-5}`) certifying strict contraction below and expansion above!
     3. Exact threshold-vs-rate trade-off theorem comparing 5-to-1 (`p_th ≈ 0.173`, quadratic `O(p^2)`) vs 15-to-1 (`p_th ≈ 0.1415`, cubic `O(p^3)`): prove an explicit exact rational crossover `p_cross` where 15-to-1 overtakes 5-to-1 in single-round output error, AND a regime `p ∈ (0.142, 0.170)` where **5-to-1 succeeds while 15-to-1 fails**!

---

## Deliverable Directory Structure
Create everything inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v33_contextuality_wigner_magic/`:
- `deliverable/` (ready for direct PR into `[REDACTED_SECRET:private_org_ref]` under `studies/contextuality-wigner-magic-thresholds/`):
  - `.gitignore`
  - `lean-toolchain` (`leanprover/lean4:v4.37.1`)
  - `lakefile.toml`
  - `ContextualityWignerMagic.lean` + modular `ContextualityWignerMagic/*.lean` files:
    - `Core.lean` (exact $\mathbb{Q}$, $\mathbb{Q}[\omega]$, $\mathbb{Z}[i]$, $\mathbb{F}_2$ bitvectors, matrices)
    - `Contextuality.lean` ($\mathbb{F}_2$ coboundary obstruction, 2-qubit Peres–Mermin, 3-qubit GHZ, ring-theoretic Tsirelson `S^2 + T^2 = 8` + rational Pythagorean witnesses)
    - `QutritWigner.lean` ($\mathbb{Q}[\omega]$ `3×3` phase-point operators, Hudson forward theorem for all 12 stabilizer states, Clifford covariance, Strange & Norrell negativity witnesses + depolarizing threshold)
    - `TriorthogonalCodes.lean` (inclusion-exclusion weight mod 8, `[[7,1,3]]` Steane vs `[[15,1,3]]` `RM(1,4)*` Eastin–Knill complementarity split)
    - `MagicDistillation.lean` (15-to-1 `RM(1,4)*` & 5-to-1 `[[5,1,3]]` exact rational distillation maps, exact brackets, crossover & regime separation, 2-round cascade)
    - `Certificates.lean` (unified exact certificate data types + verified soundness & tamper-rejection theorems)
  - `verify_independent.py` (0-shared-code exact stdlib Python oracle + mutation suite; 0 floats; 0 bare `assert`s; 3-mode byte-identical receipt `verifier_receipt.json`)
  - `README.md` (`apros` clean, verified `0/0` with `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py`)
  - `FINDINGS.md` (`apros` clean, verified `0/0`, crisp exact numbers/theorems/falsifiers)
  - `verifier_receipt.json`
  - `lean_axioms_receipt.txt`
  - `SHA256SUMS` (`sha256sum -c SHA256SUMS` exit 0 covering 100% of files in `deliverable/`)
- Outside `deliverable/` (in study root):
  - `OPUS56_V33_REPORT.md` — concise executive report summarizing exact theorem counts, axiom audit, `leanchecker --fresh` exit 0, exact numerical discoveries & brackets, falsified folklore items, 3-mode Python verifier output, `SHA256SUMS` status, and `verify_apros_gate.py` `0/0` receipts.
