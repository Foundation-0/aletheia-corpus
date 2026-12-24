<!-- SPDX-License-Identifier: CC-BY-4.0 -->
# Limitations and Open Questions (`LIMITATIONS.md`)

In accordance with Defensible Independent AI Research Playbook v1.3, we explicitly list
every scope boundary, limitation, and remaining open question of this work:

1. **Not Peer Reviewed (AI-Assisted Preprint):** This repository accompanies an independent
   research preprint produced under human direction with AI assistance. All mathematical
   trust rests on reproducible machine verification rather than journal refereeing.
2. **Concrete Lean `NonVacuity` & 20-Ray Cardinality Proof for `D_5(20)` (`D_5(11)` Tower Closed in `v1.1.0`):**
   While `theorem_d5_card_11` has a full constructive 4-step quadratic `StarField` tower
   witness `NonVacuity.nonvacuity_d5_card_11` over `Q5baI = ℚ(√5, b, a, i) = ℚ(ζ_5, 5^{-1/4}, i)`
   inside Lean 4.35.0, constructing a concrete algebraic `StarField` tower and formal Lean
   `HasCardinality ... 20` proof for `D_5(20)` remains open inside `NonVacuity.lean`.
   Specifically, `theorem_d5_card_20` proves `IsPuncturedArray` conditionally over ANY
   `StarField K` satisfying `4 ≠ 0`, `I² = -1`, `star I = -I`, `z⁵ = 1`, `star z = z⁴`, and
   given two unit-modulus 4-tuples `h, hd : Fin 4 → K` (`star (h k) * h k = 1`,
   `star (hd k) * hd k = 1`) whose 4-point inverse DFTs satisfy
   `z^(5 - mult5 k) * dft4Inv I h k = dft4Inv I hd k`. Those phase hypotheses alone do **not**
   force 20 distinct rays (degenerate complex solutions such as `h ≡ 1, hd ≡ z⁴` collapse to 4
   coordinate rays); instead, the 20 pairwise distinct off-diagonal rays needed for the `v = 9`
   spectrum closure are proved outside Lean via our explicit closed-form complex radical witness
   `h = (1, q_g q_a, i q_a q_b, q_g q_b)` over `ℚ(√2, √3, √5, √(2√5), √(√5+2), i) ⊂ ℂ`
   (`|⟨u|v⟩|² ∈ {0, 1/3}` across all 190 pairs, minimum projective separation `1 - 1/√3 ≈ 0.42265`,
   verified exactly via `Fraction` quotient-algebra arithmetic and at 100-digit `mpmath`
   precision in `python/qldf/oracle.py`).
3. **Bridge Spectrum Assembly, Input Hypotheses & Cardinality Boundaries (`theorem_spectrum_all_101`, `theorem_bridge_isQLS`, `theorem_d5_*`, `theorem_qls7_real_o4_and_comp34`):**
   Among the 17 compared Palomar targets: (i) `theorem_bridge_isQLS` verifies `IsQLS (bridgeQLS A B C D)` requiring the entrywise phase-matching compatibility hypothesis `B i k = ph i • A k i` with unit-modulus `ph i` (`star (ph i) * ph i = 1`) and exact block layout (`C` upper-left in `V_2`, truncated `A`/`B` in `V_1`, matched diagonal `A(k, c-k)` in `V_1`, punctured `D` off-diagonal in lower-right `V_2`), while cardinality additivity `bridgeQLS_card_additive` is proved separately in `QLDF/QuantumLatin.lean`; (ii) `theorem_qls23_card_528` (using the unstarred entrywise second factor `B_23(σ(r), j)`), `theorem_qls7_card_41` (`B_7*`), and `theorem_qls7_card_45` (`P_7(1)*`) prove both `IsQLS` and exact `HasCardinality` over abstract `StarField K`, whereas `theorem_d5_card_11`, `theorem_d5_card_20`, and `theorem_qls7_real_o4_and_comp34` (which requires `(r₀²)c₃² + (r₁²)c₁² = (r₀²)s₃² + (r₁²)s₁²` for `realO4_V` and pre-existing 2- and 5-vector ONB inputs for `comp34QLS7`) verify `IsPuncturedArray`/`IsONB`/`IsQLS` without asserting `HasCardinality` inside those compared Lean statements (their specific cardinalities `11`, `20`, `{37,38,39,40,42}` are verified in the paper and exact/100-digit oracles); and (iii) `theorem_spectrum_all_101` is a pure finite `Nat`/list arithmetic covering lemma over cited literature base cardinalities (`Spec(QLS(5))`, `D_6` from `arXiv:2607.19969v2`; `QLS(6)` `c = 29` from `arXiv:2608.12607v1`), which are cited rather than re-constructed inside Lean. Similarly, connecting `IsConstruction32Pair` to `MCOQLS(n)` cites Construction 3.2 of `arXiv:2609.29070v1`.
4. **Scope of the Order-7 `MCISQLS(7)` Rational Family & External Genus-0 Remark:**
   `theorem_mcisqls_7_family` and `theorem_mcisqls_7_genus0_curve` describe a rational 1-parameter family inside the specified `ℤ_7`-cyclic `groupTensor` ansatz `matM7(a, b, c)` (not the entire class of order-7 `MCISQLS`), requiring `star t = t`, `t ≠ 0`, `t - 1 ≠ 0`, `t + 1 ≠ 0`, and `2t² - t + 1 ≠ 0` over an abstract `StarField K` (excluding integer/rational values `t ∈ {0, 1, -1}`). Classifying the defining curve `3a² + b² + c² = 1, (a - b)c = a(a + b)` (two antipodal irreducible components `2a² - ab + b² = ±(a - b)`) as genus 0 via birational inverse `t = a/b` is an external algebraic-geometry remark in the paper rather than a formalized Lean theorem.
5. **Erratum — `D_5(11)` Coefficient Field:**
   An earlier draft loosely attributed `D_5(11)` to `ℚ(ζ_5)`. Because `2a² + b² = 1` and `a² = b²(z + z⁴)` force `b² = ±1/√5` with `ℚ(√5)/ℚ` norm `-1/5 < 0`, no self-conjugate `b` can lie in `ℚ(ζ_5)` under ordinary complex conjugation; `ζ_5 = e^{2πi/5}` supplies the cyclotomic phase, while `(a, b) = (√((5-√5)/10), 5^{-1/4})` generate the degree-16 composite field `ℚ(ζ_5, a, b) = ℚ(ζ_5, 5^{-1/4}, i) = ℚ(√5, b, a, i)` matching Lean's `NonVacuity.Q5baI` (see [`ERRATA.md`](ERRATA.md)).
6. **DRAT vs. Lean Kernel Boundary for `MCOQLS` Orders 7 and 8:**
   Obstructions for `ℤ_{2k}`, `ℤ_3`, `ℤ_2 × ℤ_2`, `ℤ_5` and witnesses for `𝔽_9`, `ℤ_11` are
   proved inside all 6 Lean kernels. Obstructions for `ℤ_7`, `ℤ_2 × ℤ_4`, and `ℤ_2³` are
   certified by CaDiCaL 1.9.5 DRAT proofs verified by our independent `#![forbid(unsafe_code)]`
   Rust RUP/RAT checker (not yet replayed inside Lean via LRAT).
7. **Remaining Open Orders for `MCISQLS(n)`:**
   Our four crystals (`n = 7, 8, 9, 11`) plus universal multiplicative closure generate an infinite
   family across ALL residue classes `n mod 4 ∈ {0, 1, 2, 3}` (e.g. `49, 56, 63, 64, 72, 77, 81, 121, ...`),
   breaking the `n ≡ 2 (mod 4)` barrier completely. However, existence of `MCISQLS(n)` for
   primitive primes `p ≥ 13` (`p = 13, 17, 19, ...`) and arbitrary odd integers not divisible
   by `7, 8, 9, 11` or `4k + 2` remains open.
8. **Non-Abelian Groups in `MCOQLS` Construction 3.2 & Priority Unknown:**
   `v1.1.0` proves complete kernel-checked obstructions on ALL 7 non-abelian groups of order `≤ 12`
   (`S_3, D_4, Q_8, D_5, A_4, D_6, Dic_3`) plus `F_21 = ℤ_7 ⋊ ℤ_3`, and provides an explicit
   machine-checked non-abelian Construction 3.2 witness on `Heis(𝔽_3)` of order `27`. Priority
   of this `Heis(𝔽_3)` witness relative to prior literature on non-abelian orthomorphisms,
   complete mappings, or equivalent formulations is **unknown** (no exhaustive literature search
   was performed). Classification of intermediate non-abelian groups of orders `14 ≤ |G| ≤ 26`
   remains open.
9. **Windows `lake comparator` Sandbox Flag:**
   On Windows hosts (where Linux `bwrap` namespaces do not exist), local replay uses
   `lake comparator --config comparator.json --paranoid --inadvisably-no-sandbox`.
   Full bubblewrap-sandboxed 6-kernel replay (`lake comparator --config comparator.json --paranoid`)
   runs automatically on Ubuntu Linux in `.github/workflows/ci.yml`.
