import Ising.PaperII.Cubic.Lattices.Bridge

/-!
# Finite coefficient formulas: definitions (stage AG)

Definitions of Section 7 (`bulk:coefficients`, tex 1332-1704) of
`manuscript/cubic_ising_ams.tex`.

* Boxes (tex 1339-1369): `cubAG_Pm m = P_m(z) = P_{C_m}(z, z, z)` (a polynomial over `ℤ`),
  `cubAG_v m = v_m = m₁ m₂ m₃`, `cubAG_M m = M_m`, the labelling `cubAG_label m = ρ`, the binary
  digits `cubAG_digit r s = b_r(s)`, the labelled edge set `cubAG_edgeLabels m = E_m` and the cut
  number `cubAG_q m s = q_m(s)`.
* `cubAG_A m j = A_j(m)` (eq. `bulk:Aj`, tex 1376-1386) and the series
  `cubAG_Au m = A_m(u) = 1 + Σ_{j ≥ 1} A_j(m) u^j` of the proof of Theorem 7.5.
* `cubAG_logP m = log P_m(z)`, its extension by zero `cubAG_logPext` to `ℤ³`, the difference
  operators `cubAG_Delta i = Δ_i`, `cubAG_W ℓ = W_ℓ` (eq. `bulk:W-definition`, tex 1421-1432)
  and the minimal-box contributions `cubAG_U ℓ = U_ℓ` (proof of Lemma 7.2, tex 1453-1458).
* The shell (Theorem 7.3, tex 1500-1514): `cubAG_t n m = t_m`, `cubAG_shell n = 𝒮_n`,
  `cubAG_beta n m = β_n(m)`.
* The Newton matrix `cubAG_newtonMat n a = 𝒩_n(a₁, …, a_n)` (eq. `bulk:newton-matrix`,
  tex 1564-1583), with the convention `a₀ = 1`, `a_j = 0` for `j < 0` (`cubAG_seqExt`), and
  `cubAG_Aser a = A(u) = 1 + Σ_{j ≥ 1} a_j u^j` (Lemma 7.4).
* The partition polynomial (tex 1667-1690): `cubAG_Kset n = 𝒦_n`, `cubAG_Ktot k = K(k)`,
  `cubAG_Qcoeff n k = (-1)^{K-1} n (K-1)! / Π_j k_j!` and `cubAG_Q n a = 𝒬_n(a₁, …, a_n)`.

Conventions. A box side vector is `m : Fin 3 → ℕ` (the paper's `m ∈ ℤ_{>0}³`; sides `0` give
the empty box and are harmless where allowed); the Lean direction `i : Fin 3` is the paper's
direction `i + 1`, so `m 0, m 1, m 2` are `m₁, m₂, m₃`. Indices of the finite-difference
calculus are `ℓ, m : Fin 3 → ℤ`. Matrix and tuple indices `i : Fin n` are the paper's `i + 1`.
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open Finset

/-! ### Boxes, labels, binary digits and cut numbers (tex 1339-1369) -/

/-- The isotropic box polynomial `P_m(z) = P_{C_m}(z, z, z)` (tex 1339-1341): the directional box
polynomial `P_{C_m}(t₁, t₂, t₃)` of stage AB evaluated at `t₁ = t₂ = t₃ = z`. -/
def cubAG_Pm (m : Fin 3 → ℕ) : Polynomial ℤ :=
  MvPolynomial.aeval (fun _ : Fin 3 ↦ (Polynomial.X : Polynomial ℤ)) (cubAB_boxPoly 3 m)

/-- The number of vertices `v_m = m₁ m₂ m₃` of the box `C_m` (tex 1343). -/
def cubAG_v (m : Fin 3 → ℕ) : ℕ := m 0 * m 1 * m 2

/-- The number of edges `M_m = (m₁-1) m₂ m₃ + m₁ (m₂-1) m₃ + m₁ m₂ (m₃-1)` of the box `C_m`
(tex 1344-1345). -/
def cubAG_M (m : Fin 3 → ℕ) : ℕ :=
  (m 0 - 1) * m 1 * m 2 + m 0 * (m 1 - 1) * m 2 + m 0 * m 1 * (m 2 - 1)

/-- The vertex labelling `ρ(i, j, k) = i + m₁ j + m₁ m₂ k` of the box `C_m` (tex 1347); the
vertex is `x = (x 0, x 1, x 2) ∈ ℤ³`, and the label is a natural number on the box. -/
def cubAG_label (m : Fin 3 → ℕ) (x : Fin 3 → ℤ) : ℕ :=
  (x 0 + m 0 * x 1 + m 0 * m 1 * x 2).toNat

/-- The binary digit `b_r(s) = ⌊s / 2^r⌋ - 2 ⌊s / 2^{r+1}⌋` of `s` (tex 1349-1354); the
subtraction never truncates. -/
def cubAG_digit (r s : ℕ) : ℕ := s / 2 ^ r - 2 * (s / 2 ^ (r + 1))

/-- The set `E_m` of unordered pairs of vertex labels of the nearest-neighbour edges of the box
`C_m` (tex 1355-1356). -/
def cubAG_edgeLabels (m : Fin 3 → ℕ) : Finset (Sym2 ℕ) :=
  (cubAB_boxEdges 3 m).image (Sym2.map (cubAG_label m))

/-- The summand `b_u(s) + b_v(s) - 2 b_u(s) b_v(s)` of the cut number at the pair `{u, v}` of
labels (it is `1` if the two digits differ and `0` otherwise). -/
def cubAG_cutTerm (s : ℕ) : Sym2 ℕ → ℕ :=
  Sym2.lift ⟨fun u v ↦ cubAG_digit u s + cubAG_digit v s - 2 * (cubAG_digit u s * cubAG_digit v s),
    fun u v ↦ by dsimp only; rw [add_comm (cubAG_digit u s), mul_comm (cubAG_digit u s)]⟩

/-- The cut number `q_m(s) = Σ_{{u,v} ∈ E_m} (b_u(s) + b_v(s) - 2 b_u(s) b_v(s))`
(eq. `bulk:cut-number`, tex 1357-1364). -/
def cubAG_q (m : Fin 3 → ℕ) (s : ℕ) : ℕ :=
  ∑ e ∈ cubAG_edgeLabels m, cubAG_cutTerm s e

/-- The explicit box coefficient (eq. `bulk:Aj`, tex 1376-1386)
`A_j(m) = 2^{-v_m} Σ_{s=0}^{2^{v_m}-1} Σ_{ℓ=0}^{2j} (-1)^ℓ C(q_m(s), ℓ) C(M_m - q_m(s), 2j - ℓ)`,
with `C(a, b) = 0` for `b > a` (`Nat.choose`). -/
def cubAG_A (m : Fin 3 → ℕ) (j : ℕ) : ℚ :=
  ((2 : ℚ) ^ cubAG_v m)⁻¹ * ∑ s ∈ range (2 ^ cubAG_v m), ∑ l ∈ range (2 * j + 1),
    (-1 : ℚ) ^ l * ((cubAG_q m s).choose l : ℚ) *
      ((cubAG_M m - cubAG_q m s).choose (2 * j - l) : ℚ)

/-! ### Logarithms, differences, minimal boxes (tex 1421-1498) -/

/-- The formal logarithm `log P_m(z) = Σ_{r ≥ 1} (-1)^{r+1} (P_m(z) - 1)^r / r ∈ ℚ[[z]]`. -/
def cubAG_logP (m : Fin 3 → ℕ) : PowerSeries ℚ :=
  (PowerSeries.log ℚ).subst
    ((((cubAG_Pm m).map (Int.castRingHom ℚ) : Polynomial ℚ) : PowerSeries ℚ) - 1)

/-- `log P_m` extended by zero to `m ∈ ℤ³` with at least one nonpositive coordinate
(tex 1421-1423). -/
def cubAG_logPext (m : Fin 3 → ℤ) : PowerSeries ℚ :=
  if ∀ i, 0 < m i then cubAG_logP fun i ↦ (m i).toNat else 0

/-- The backward difference `Δ_i U_m = U_m - U_{m - e_i}` of an integer-indexed function
(tex 1423-1425). -/
def cubAG_Delta {M : Type*} [AddCommGroup M] (i : Fin 3) (U : (Fin 3 → ℤ) → M) :
    (Fin 3 → ℤ) → M :=
  fun m ↦ U m - U (m - cubAB_unit 3 i)

/-- `W_ℓ(z) = Δ₁² Δ₂² Δ₃² log P_ℓ(z)` (eq. `bulk:W-definition`, tex 1426-1432); the Lean
directions `0, 1, 2` are the paper's `1, 2, 3`. Defined for every `ℓ ∈ ℤ³`. -/
def cubAG_W (ℓ : Fin 3 → ℤ) : PowerSeries ℚ :=
  cubAG_Delta 0 (cubAG_Delta 0 (cubAG_Delta 1 (cubAG_Delta 1
    (cubAG_Delta 2 (cubAG_Delta 2 cubAG_logPext))))) ℓ

open Classical in
/-- The minimal-box contribution `U_ℓ(z)` (proof of Lemma 7.2, tex 1453-1458): the sum of
`λ([ν]) z^{|ν|}` over the translation classes `[ν]` of nonempty connected even multiplicities
whose minimal rectangular box has side lengths `ℓ = (s₁ + 1, s₂ + 1, s₃ + 1)`, coefficientwise. -/
def cubAG_U (ℓ : Fin 3 → ℤ) : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ ∑ᶠ c : cubAB_Orbit 3,
    if cubAB_IsCEClass c ∧ (cubAB_orbitAlpha c).degree = n ∧
        ∀ i, (cubAB_orbitSpan c i : ℤ) + 1 = ℓ i then cubAB_orbitLam c else 0

/-! ### The finite shell (tex 1500-1514) -/

/-- `t_m = n + 3 - m₁ - m₂ - m₃` (tex 1503-1504). -/
def cubAG_t (n : ℕ) (m : Fin 3 → ℕ) : ℤ := (n : ℤ) + 3 - (m 0 + m 1 + m 2)

/-- The shell `𝒮_n = {m ∈ ℤ_{>0}³ : 0 ≤ t_m ≤ 5}` (tex 1505-1508), as a finite set of positive
side vectors (`cubAG_mem_shell`). -/
def cubAG_shell (n : ℕ) : Finset (Fin 3 → ℕ) :=
  (Fintype.piFinset fun _ ↦ Icc 1 (n + 3)).filter
    fun m ↦ 0 ≤ cubAG_t n m ∧ cubAG_t n m ≤ 5

/-- The shell weight `β_n(m) = (-1)^{t_m} C(5, t_m)` (tex 1509-1512). -/
def cubAG_beta (n : ℕ) (m : Fin 3 → ℕ) : ℤ :=
  (-1) ^ (cubAG_t n m).toNat * ((Nat.choose 5 (cubAG_t n m).toNat : ℕ) : ℤ)

/-! ### Newton matrices and partition polynomials (tex 1564-1704) -/

/-- The sequence `a₁, a₂, …` extended to integer indices by the convention `a₀ = 1` and
`a_j = 0` for `j < 0` (tex 1579-1580); the value `a 0` of the given sequence is not used. -/
def cubAG_seqExt {R : Type*} [CommRing R] (a : ℕ → R) (k : ℤ) : R :=
  if k < 0 then 0 else if k = 0 then 1 else a k.toNat

/-- The Newton matrix `𝒩_n(a₁, …, a_n)` (eq. `bulk:newton-matrix`, tex 1564-1583), with entries
`(𝒩_n)_{i1} = i a_i` and `(𝒩_n)_{ij} = a_{i-j+1}` (`j ≥ 2`, convention `cubAG_seqExt`); the Lean
indices `i, j : Fin n` are the paper's `i + 1, j + 1`. -/
def cubAG_newtonMat {R : Type*} [CommRing R] (n : ℕ) (a : ℕ → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if (j : ℕ) = 0 then ((i : ℕ) + 1 : R) * a ((i : ℕ) + 1)
    else cubAG_seqExt a ((i : ℤ) - (j : ℤ) + 1)

/-- The series `A(u) = 1 + Σ_{j ≥ 1} a_j u^j` of a sequence `a₁, a₂, …` (Lemma 7.4,
tex 1585-1589); the value `a 0` is not used. -/
def cubAG_Aser {R : Type*} [CommRing R] (a : ℕ → R) : PowerSeries R :=
  PowerSeries.mk fun j ↦ if j = 0 then 1 else a j

/-- `A_m(u) = 1 + Σ_{j ≥ 1} A_j(m) u^j` (proof of Theorem 7.5, tex 1652-1655). -/
def cubAG_Au (m : Fin 3 → ℕ) : PowerSeries ℚ := cubAG_Aser (cubAG_A m)

/-- The index set `𝒦_n = {(k₁, …, k_n) ∈ ℕⁿ : Σ_j j k_j = n}` (tex 1669-1673); the Lean component
`k j`, `j : Fin n`, is the paper's `k_{j+1}`, and `k_{j+1} ≤ n` is automatic. -/
def cubAG_Kset (n : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ ↦ range (n + 1)).filter
    fun k ↦ ∑ j : Fin n, ((j : ℕ) + 1) * k j = n

/-- `K(k) = Σ_j k_j` (tex 1673). -/
def cubAG_Ktot {n : ℕ} (k : Fin n → ℕ) : ℕ := ∑ j, k j

/-- The coefficient `(-1)^{K-1} n (K-1)! / Π_j k_j!` of the partition polynomial
(eq. `bulk:partition-polynomial`, tex 1675-1682), `K = K(k)`. -/
def cubAG_Qcoeff (n : ℕ) (k : Fin n → ℕ) : ℚ :=
  (-1) ^ (cubAG_Ktot k - 1) *
    ((n : ℚ) * ((cubAG_Ktot k - 1).factorial : ℚ) / ∏ j, ((k j).factorial : ℚ))

/-- The partition polynomial `𝒬_n(a₁, …, a_n) = Σ_{k ∈ 𝒦_n} (-1)^{K-1} n (K-1)! / Π_j k_j! ·
Π_j a_j^{k_j}` (eq. `bulk:partition-polynomial`, tex 1675-1682), over a `ℚ`-algebra. -/
def cubAG_Q {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) (a : ℕ → R) : R :=
  ∑ k ∈ cubAG_Kset n, algebraMap ℚ R (cubAG_Qcoeff n k) * ∏ j : Fin n, a ((j : ℕ) + 1) ^ k j

/-! ### Basic membership lemmas -/

/-- Membership in the shell: `m ∈ 𝒮_n` iff all sides are positive and `0 ≤ t_m ≤ 5`. -/
theorem cubAG_mem_shell {n : ℕ} {m : Fin 3 → ℕ} :
    m ∈ cubAG_shell n ↔ (∀ i, 0 < m i) ∧ 0 ≤ cubAG_t n m ∧ cubAG_t n m ≤ 5 := by
  rw [cubAG_shell, Finset.mem_filter, Fintype.mem_piFinset]
  simp only [Finset.mem_Icc, cubAG_t]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun i ↦ (h1 i).1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun i ↦ ⟨h1 i, ?_⟩, h2, h3⟩
    have h0 := h1 0
    have h1' := h1 1
    have h2' := h1 2
    fin_cases i <;> simp <;> omega

/-- Membership in `𝒦_n`: `Σ_j j k_j = n`. -/
theorem cubAG_mem_Kset {n : ℕ} {k : Fin n → ℕ} :
    k ∈ cubAG_Kset n ↔ ∑ j : Fin n, ((j : ℕ) + 1) * k j = n := by
  simp only [cubAG_Kset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro h j
  have : ((j : ℕ) + 1) * k j ≤ ∑ j : Fin n, ((j : ℕ) + 1) * k j :=
    Finset.single_le_sum (f := fun j : Fin n ↦ ((j : ℕ) + 1) * k j)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  nlinarith

end

end Ising3D
