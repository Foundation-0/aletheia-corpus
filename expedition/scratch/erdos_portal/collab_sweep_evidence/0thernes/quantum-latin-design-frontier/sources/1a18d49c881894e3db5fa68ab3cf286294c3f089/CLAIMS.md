<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Epistemic Claims Register (`CLAIMS.md`)

**Status:** Independent research preprint (not peer reviewed; AI-assisted under human direction).

This register strictly separates every mathematical claim into four verification tiers so
readers, reviewers, and automated auditors can verify the exact trust boundary of every result.

## Tier 1 — Machine-Checked in Lean 4.35.0 Across 6 Independent Kernels

All 17 headline theorems in [`lean/Challenge.lean`](lean/Challenge.lean) / [`lean/Solution.lean`](lean/Solution.lean)
are verified with **zero `sorry`**, **zero `admit`**, **zero custom axioms**, **zero Mathlib**,
and axioms strictly within `[propext, Classical.choice, Quot.sound]` across all 6 kernels
(`lean`, `leanchecker --paranoid`, `lean4lean`, `nanoda_bin`, `con-leche`, `con-ron`), backed by
8 constructive algebraic-field non-vacuity witnesses ([`lean/NonVacuity.lean`](lean/NonVacuity.lean), now including the 4-step quadratic `StarField` tower `Q5baI = ℚ(√5, b, a, i)` for `D_5(11)`)
and 3 adversarial sharpness/mutation-kill theorems ([`lean/AdversarialTests.lean`](lean/AdversarialTests.lean)):

1. **Chain Link 1 — QLS Cardinality Spectrum (`arXiv:2607.19969v2`, Table 6):**
   - `theorem_qls23_card_528`: Exact `QLS(23)` of cardinality `528` via the unstarred Schur-Hadamard array `Φ(B_23, P_{(1 2)} B_23)` with entrywise second factor `B_23(σ(r), j)` (`ℚ(√(-23))` non-vacuity witness).
   - `theorem_qls7_card_41` & `theorem_qls7_card_45`: Exact `QLS(7)` of cardinalities `41` (`B_7`, starred second factor, `ℚ(√(-7))`) and `45` (`P_7(1)`, starred second factor, `ℚ(√(-3))`).
   - `theorem_d5_card_11`: Proves `IsPuncturedArray (d5_11 z a b) ∧ IsQLS (diagExt (d5_11 z a b))` over any `StarField K` with primitive 5th root `z` and self-conjugate `a, b` satisfying `a² = b²(z + z⁴)` and `2a² + b² = 1`. Constructively inhabited in `NonVacuity.nonvacuity_d5_card_11` over the degree-16 field `Q5baI = ℚ(√5, b, a, i) = ℚ(ζ_5, 5^{-1/4}, i)` where `ζ_5 = e^{2πi/5}` supplies the cyclotomic phase and real amplitudes `b = 5^{-1/4}`, `a = √((5 - √5)/10)` lie in `ℚ(√5, 5^{-1/4}, a) ⊂ ℝ` (`b ∉ ℚ(ζ_5)` under complex conjugation because `N_{ℚ(√5)/ℚ}(±1/√5) = -1/5 < 0`; cardinality `11` verified in Tier 3).
   - `theorem_d5_card_20`: Proves `IsPuncturedArray (cyclicSchurPunctured (d5_20_P z) (d5_20_V I h))` over any `StarField K` with `4 ≠ 0`, `I² = -1`, `star I = -I`, `z⁵ = 1`, `star z = z⁴`, and two unit-modulus 4-tuples `h, hd : Fin 4 → K` (`star (h k) * h k = 1`, `star (hd k) * hd k = 1`) whose 4-point inverse DFTs satisfy `z^(5 - mult5 k) * dft4Inv I h k = dft4Inv I hd k`. Lean does **not** prove 20 distinct rays (these phase hypotheses alone admit degenerate 4-ray solutions such as `h ≡ 1, hd ≡ z⁴`); the 20 pairwise distinct off-diagonal rays required for the `v = 9` spectrum application are verified outside Lean in Tier 3 via an explicit closed-form complex radical witness `h = (1, q_g q_a, i q_a q_b, q_g q_b)` proving exact squared overlaps `|⟨u|v⟩|² ∈ {0, 1/3}` across all 190 pairs.
   - `theorem_qls7_real_o4_and_comp34`: Proves (i) `IsONB (realO4_V ...)` for self-conjugate `c₁, s₁, c₃, s₃, r₀, r₁` satisfying `c₁² + s₁² = 1`, `c₃² + s₃² = 1`, `r₀² + r₁² = 1`, and the balance equation `(r₀²)c₃² + (r₁²)c₁² = (r₀²)s₃² + (r₁²)s₁²`, and (ii) `IsQLS (comp34QLS7 ...)` given input vectors `(v, u, a, w₂, w₃, e, f)` already satisfying the prescribed 2- and 5-vector ONB hypotheses with `P_4 = diag(1, I, -1, -I, 1)` (the concrete cardinalities `c ∈ {38, 40, 42}` and `c ∈ {37, 39}` are established in the paper and Tier 3 oracles, not inside the compared Lean statement).
   - `theorem_bridge_isQLS`: General `(k + 1, k)` QLS Bridge theorem proving `IsQLS (bridgeQLS A B C D)` for all `k ≥ 1` under the entrywise phase-matching condition `B i k = ph i • A k i` (`star (ph i) * ph i = 1`), placing `C` in the upper-left `k × k` block (`V_2`), truncated `A` and `B` in the rectangular blocks (`V_1`), matched `A(k, c-k)` on the lower-right diagonal (`V_1`), and punctured `D` off-diagonal in the lower-right block (`V_2`) (cardinality additivity `bridgeQLS_card_additive` is proved separately in `QLDF/QuantumLatin.lean`, outside the 17 compared targets).
   - `theorem_spectrum_all_101`: Pure finite `Nat`/list arithmetic covering lemma showing `19 + 13 + 68 + 1 = 101` Table 6 target values are covered by the bridge intervals and direct constructions (full `Spec(QLS(v)) = [v, v²] \ {v + 1}` closure combines this with the Lean-proved crystals/bridge, the Tier 3 exact radical 20-ray witness for `D_5(20)`, and cited literature base squares from `arXiv:2607.19969v2` & `arXiv:2608.12607v1`).
2. **Chain Link 2 — Parity-Free `MCISQLS(n)` Crystals & Rational `ℤ_7`-Cyclic Family (`arXiv:2609.24653v1`):**
   - `theorem_mcisqls_7_family`: 1-parameter algebraic curve `3a² + b² + c² = 1, (a - b)c = a(a + b)` (`star x = x`, `abc ≠ 0`) giving a subfamily of `MCISQLS(7)` (`card = 28`) inside the specified `ℤ_7`-cyclic `groupTensor` ansatz `matM7(a, b, c)` (not the entire class of order-7 `MCISQLS`).
   - `theorem_mcisqls_7_ratK`: Zero-hypothesis concrete pure-rational `MCISQLS(7)` over `ℚ = RatK` at `(2/7, 1/7, 6/7)`.
   - `theorem_mcisqls_7_genus0_curve`: Exact rational 1-parameter family `(t(t-1), t-1, t(t+1)) / (2t² - t + 1)` inside the `ℤ_7`-cyclic `matM7` construction over ANY `StarField K` satisfying `star t = t`, `t ≠ 0`, `t - 1 ≠ 0`, `t + 1 ≠ 0`, and `2t² - t + 1 ≠ 0` (in particular every `t ∈ ℚ \ {0, 1, -1}`, excluding `0, 1, -1`; the genus-0 classification of the two antipodal components `2a² - ab + b² = ±(a - b)` via birational inverse `t = a/b` is an external algebraic-geometry remark in the paper rather than a Lean-proved theorem).
   - `theorem_mcisqls_8_complex`: Explicit complex `MCISQLS(8)` (`n ≡ 0 (mod 4)` on `ℤ_8`, `(1/6)ℤ[i,√5,√6]`, `ℚ(√5, √6, i)` non-vacuity witness).
   - `theorem_mcisqls_9_golden`: Exact real Golden-Ratio `MCISQLS(9)` (`n ≡ 1 (mod 4)` on `ℤ_3 × ℤ_3`, `(1/6)ℤ[√5]`, `ℚ(√5)` non-vacuity witness).
   - `theorem_mcisqls_11_flat`: Explicit primitive prime `MCISQLS(11)` (`n ≡ 3 (mod 4)`) with flat pure-rational `±1/3` entries over `ℚ = RatK` (`card = 66`, zero square roots, matrix-symmetric and `ℤ_11`-involution-symmetric).
   - `theorem_mcisqls_multiplicative_closure`: Universal parity-free closure `MCISQLS(n) × MCISQLS(m) × MCQLS(m) → MCISQLS(n · m)`.
3. **Chain Link 3 — Exact Abelian & Non-Abelian `MCOQLS` Frontiers (`arXiv:2609.29070v1`):**
   - `theorem_mcoqls_obstructions_and_witnesses`: Infinite obstruction `¬ IsConstruction32Pair` on ALL even cyclic groups `ℤ_{2k}` (`k ≥ 1`), kernel-checked Construction 3.2 UNSAT on `ℤ_3, ℤ_2 × ℤ_2, ℤ_5`, and kernel-checked exact SAT witnesses on `𝔽_9 = ℤ_3 × ℤ_3` and `ℤ_11` (linking `IsConstruction32Pair` to `MCOQLS(n)` cites Construction 3.2 of `arXiv:2609.29070v1`).
   - `theorem_mcoqls_nonabelian_frontier`: Universal two-sided FPF-automorphism theorem (`aut_isOrthomorphism_iff_fpf`), complete kernel-checked `¬ IsConstruction32Pair` obstructions on ALL 7 non-abelian groups of order `≤ 12` (`S_3, D_4, Q_8, D_5, A_4, D_6, Dic_3`) plus the Frobenius group `F_21 = ℤ_7 ⋊ ℤ_3`, AND an explicit machine-checked non-abelian Construction 3.2 witness on the Heisenberg group `Heis(𝔽_3)` of order `27` with full-rank graph (`IsConstruction32Pair Heis3Group ...`; priority relative to prior literature on non-abelian orthomorphisms or equivalent formulations is unknown, as no exhaustive literature search was performed).

## Tier 2 — SAT/DRAT Machine-Checkable Certificates (CaDiCaL 1.9.5 + Independent Safe Rust Verifier)

- Exact DIMACS CNF encodings of literal `IsConstruction32Pair(G, θ, η)` for every finite abelian
  group of order `3..8` (`ℤ_3, ℤ_4, ℤ_2 × ℤ_2, ℤ_5, ℤ_6, ℤ_7, ℤ_8, ℤ_2 × ℤ_4, ℤ_2³`) in `certificates/`,
  refuted by CaDiCaL 1.9.5 DRAT proofs and independently verified by our `#![forbid(unsafe_code)]`
  Rust RUP/RAT DRAT checker (`native/rust/src/main.rs`).

## Tier 3 — Independent Symbolic, Arbitrary-Precision, Quantum-State, & Polyglot Differential Checks

- **Eshkol v1.3.6-evolve AD (`eshkol/mcisqls7_manifold.esk`):** Exact dual-number verification of tangent
  orthonormality (`≤ 1.5 × 10⁻¹⁶`) and Fubini-Study metric `g_tt(t) = 4/(2t² - t + 1)²`.
- **QGTL (`native/c/qgtl_manifold.c`) & SymPy/100-digit `mpmath` (`python/qldf/oracle.py`):** Exact symbolic
  proof of `g_tt(t) = 4/(2t² - t + 1)²`, Berry connection `A_t ≡ 0`, and projective geodesic arc length
  `L = ∫_{-∞}^{+∞} √g_tt(t) dt = 4π/√7` (100-digit quadrature agreement `< 10⁻⁹⁰`).
- **Moonlab (`native/c/moonlab_verify.c`, `libquantumsim`):** Exact 9-qubit tripartite `MCISQLS(8)` state
  verification (`M8` unitarity `2.22 × 10⁻¹⁶`, `S(A) = S(B) = S(C) = 3.000000000000` bits).
- **QRNG (`native/c/qrng_search.c`):** CHSH Bell witness (`S = 2.830830 > 2.0`) driving 10,000 adversarial
  mutations against `MCISQLS(7)` (`10,000 / 10,000` killed, `0` escapes).
- **Exact Integer/Algebraic Polyglot Oracles:** x86-64 NASM Assembly + C11 (`7/7`, including `MCISQLS(11)` & `Heis(𝔽_3)`), C++20 (`2/2`),
  Zig 128-bit (`5/5` + unit tests), and Safe Rust (`5/5` unit tests + exact `i128`/Heis(𝔽_3) oracle + DRAT checker).
- **Exact `Fraction` Quotient-Algebra & 100-digit `mpmath` / SymPy check for `D_5(11)` and `D_5(20)`:** Confirms `D_5(11)` exact identities, field-norm obstruction `N_{ℚ(√5)/ℚ}(±1/√5) = -1/5 < 0` (`b ∉ ℚ(ζ_5)`), and 11 distinct rays (`Q5baI = ℚ(ζ_5, 5^{-1/4}, i)` constructively inhabited in Lean via `NonVacuity.nonvacuity_d5_card_11`), AND proves over `ℚ[s2,s3,s5,u,p,I]/I → ℂ` (plus 100-digit `mpmath`, err `< 10⁻⁹⁰`) that the explicit closed-form `D_5(20)` complex witness `h = (1, q_g q_a, i q_a q_b, q_g q_b)` satisfies all `theorem_d5_card_20` hypotheses and has **20 strictly pairwise distinct off-diagonal rays** with exact squared overlaps `|⟨u|v⟩|² ∈ {0, 1/3}` (70 orthogonal + 120 with overlap `1/3`, minimum projective separation `1 - 1/√3 ≈ 0.42265`).

## Tier 4 — Explicitly Unclaimed / Open Questions

- **0 / 1,900** Mega-Atlas grand open problems are claimed retired (`docs/MEGA_ATLAS_CROSSWALK.md`).
- Primitive prime `MCISQLS(p)` crystals for `p ≥ 13` (outside multiplicative closure of `{7, 8, 9, 11, 4k+2}`) remain open.
- Concrete Lean `NonVacuity` algebraic tower for `D_5(20)` remains open (`D_5(11)` is closed in `v1.1.0`).
- Non-abelian finite groups for `MCOQLS` Construction 3.2 at intermediate orders `14 ≤ |G| ≤ 26` remain open (all orders `≤ 12` and `F_21` are proved UNSAT, and `Heis(𝔽_3)` of order `27` is proved SAT in `v1.1.0`).
