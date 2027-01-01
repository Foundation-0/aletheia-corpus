import Ising.Shared.Criticality.BubbleDivergence.LatticeDefs
import Ising.Shared.Criticality.Peierls.Separate

/-!
# Low-temperature germ of the magnetization, part 1: the plus-boundary polynomials

A configuration of the cube `cube M` with plus boundary condition is given by its set
`T ⊆ cube M` of minus spins; all the spins of the shell `cube (M + 1) \ cube M` are `+`, and the
broken bonds are the edge boundary `peierlsCut (cube (M + 1)) T` of `T` inside `cube (M + 1)`.

* `magGerm_even_card_cut`: this edge boundary has an even number of bonds (every site of `T`
  has its six neighbours in `cube (M + 1)`);
* `magGerm_cut_injective`: the configuration is determined by its broken bonds;
* `magGermZ M`, `magGermZp M`: the polynomials `Σ_T u^{|∂T|/2}` and `Σ_T σ_0(T) u^{|∂T|/2}` in
  `ℤ[X]`, in the variable `u = e^{-4β}`;
* `magGermZ_coeff_zero`: the first one has constant coefficient `1`;
* `magGermZ_eval_sq`, `magGermZp_eval_sq`: their values at `u = x²` are `Σ_T x^{|∂T|}` and
  `Σ_T σ_0(T) x^{|∂T|}`.
-/

open Finset
open scoped Polynomial

namespace Ising3D

/-! ### Parity of an edge boundary -/

/-- The edge boundary of the empty set is empty. -/
theorem magGerm_cut_empty (Λ : Finset Site) : peierlsCut Λ ∅ = ∅ := by
  ext b
  simp [mem_peierlsCut]

/-- If all six neighbours of every site of `T ⊆ Λ` lie in `Λ`, the edge boundary of `T` in `Λ`
has an even number of bonds: modulo `2` it is the number `6 |T|` of pairs (site of `T`,
bond at that site). -/
theorem magGerm_even_card_cut_of_nbrs {Λ T : Finset Site} (hTΛ : T ⊆ Λ)
    (hT : ∀ x ∈ T, ∀ d : Fin 3, x + unitVec d ∈ Λ ∧ x - unitVec d ∈ Λ) :
    Even (peierlsCut Λ T).card := by
  have hA : (bonds Λ).filter (fun b ↦ b.1 ∈ T) = T ×ˢ (Finset.univ : Finset (Fin 3)) := by
    ext b
    simp only [Finset.mem_filter, mem_bonds_iff, Finset.mem_product, Finset.mem_univ, and_true]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨hTΛ h, (hT b.1 h b.2).1⟩, h⟩⟩
  have hB : ((bonds Λ).filter (fun b ↦ b.1 + unitVec b.2 ∈ T)).card =
      (T ×ˢ (Finset.univ : Finset (Fin 3))).card := by
    refine Finset.card_nbij' (fun b ↦ (b.1 + unitVec b.2, b.2))
      (fun c ↦ (c.1 - unitVec c.2, c.2)) ?_ ?_ ?_ ?_
    · intro b hb
      have h := (Finset.mem_filter.1 (Finset.mem_coe.1 hb)).2
      simpa using h
    · intro c hc
      have h : c.1 ∈ T := by simpa using hc
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨mem_bonds_iff.2 ⟨(hT c.1 h c.2).2, ?_⟩, ?_⟩)
      · simpa using hTΛ h
      · simpa using h
    · intro b _
      simp
    · intro c _
      simp
  have hcast : ((peierlsCut Λ T).card : ZMod 2) =
      (((bonds Λ).filter (fun b ↦ b.1 ∈ T)).card : ZMod 2) +
        (((bonds Λ).filter (fun b ↦ b.1 + unitVec b.2 ∈ T)).card : ZMod 2) := by
    simp only [peierlsCut, Finset.card_filter, Nat.cast_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases h1 : b.1 ∈ T <;> by_cases h2 : b.1 + unitVec b.2 ∈ T <;>
      simp [h1, h2, one_add_one_eq_two, peierls_two_eq_zero]
  rw [← ZMod.natCast_eq_zero_iff_even, hcast, hA, hB, ← two_mul, peierls_two_eq_zero, zero_mul]

/-- **Parity.** The edge boundary inside `cube (M + 1)` of a set `T ⊆ cube M` has an even number
of bonds. -/
theorem magGerm_even_card_cut {M : ℕ} {T : Finset Site} (hT : T ⊆ cube M) :
    Even (peierlsCut (cube (M + 1)) T).card :=
  magGerm_even_card_cut_of_nbrs (hT.trans (cube_subset_cube (Nat.le_succ M))) fun _ hx d ↦
    ⟨bubbleNbrs_subset_cube (hT hx) (mem_bubbleNbrs.2 ⟨d, Or.inl rfl⟩),
      bubbleNbrs_subset_cube (hT hx) (mem_bubbleNbrs.2 ⟨d, Or.inr rfl⟩)⟩

/-! ### The configuration is determined by its broken bonds -/

/-- The segment from a site `y` of `cube M` in the direction `e₀` up to the shell stays in
`cube (M + 1)`. -/
theorem magGerm_line_mem {M : ℕ} {y : Site} (hy : y ∈ cube M) (t : ℕ)
    (ht : t ≤ (M + 1 - y 0).toNat) : y + t • unitVec 0 ∈ cube (M + 1) := by
  rw [mem_cube_iff_abs_le] at hy ⊢
  intro i
  have hi := hy i
  have h0 := hy 0
  rw [abs_le] at hi h0 ⊢
  have ht' : (t : ℤ) ≤ M + 1 - y 0 := by omega
  by_cases hi0 : i = 0
  · subst hi0
    have e : (y + t • unitVec 0) 0 = y 0 + t := by simp [unitVec]
    rw [e]
    push_cast
    constructor <;> linarith
  · have e : (y + t • unitVec 0) i = y i := by simp [unitVec, hi0]
    rw [e]
    push_cast
    constructor <;> linarith

/-- **Injectivity.** Two sets `T, T' ⊆ cube M` with the same edge boundary inside
`cube (M + 1)` are equal: the symmetric difference has empty edge boundary, hence is constant
along the segment from any site of `cube M` to the shell, where it is empty. -/
theorem magGerm_cut_injective {M : ℕ} {T T' : Finset Site} (hT : T ⊆ cube M)
    (hT' : T' ⊆ cube M) (h : peierlsCut (cube (M + 1)) T = peierlsCut (cube (M + 1)) T') :
    T = T' := by
  have hempty : peierlsCut (cube (M + 1)) (symmDiff T T') = ∅ := by
    rw [peierlsCut_symmDiff, h, symmDiff_self, Finset.bot_eq_empty]
  ext y
  by_cases hy : y ∈ cube M
  · set m := (M + 1 - y 0).toNat with hm
    have hline := peierls_mem_iff_of_line (Λ := cube (M + 1)) (A := symmDiff T T') y 0 m
      (fun t ht ↦ magGerm_line_mem hy t ht)
      (fun t _ ↦ by rw [hempty]; exact Finset.notMem_empty _)
    have hout : y + m • unitVec 0 ∉ cube M := by
      intro hmem
      rw [mem_cube_iff_abs_le] at hmem hy
      have h1 := hmem 0
      have h2 := hy 0
      rw [abs_le] at h1 h2
      have e : (y + m • unitVec 0) 0 = y 0 + m := by simp [unitVec]
      rw [e] at h1
      have : (m : ℤ) = M + 1 - y 0 := by omega
      linarith [h1.2]
    have hnot : y ∉ symmDiff T T' := by
      rw [hline]
      intro hmem
      rcases Finset.mem_symmDiff.1 hmem with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact hout (hT h1)
      · exact hout (hT' h1)
    rw [Finset.mem_symmDiff] at hnot
    tauto
  · exact ⟨fun h1 ↦ absurd (hT h1) hy, fun h1 ↦ absurd (hT' h1) hy⟩

/-! ### The polynomials -/

/-- The plus-boundary partition polynomial of `cube M` in the variable `u = e^{-4β}`:
`Σ_{T ⊆ cube M} u^{|∂T|/2}`, where `∂T` is the edge boundary of the set `T` of minus spins
inside `cube (M + 1)` (an even number of bonds). -/
noncomputable def magGermZ (M : ℕ) : ℤ[X] :=
  ∑ T ∈ (cube M).powerset, Polynomial.X ^ ((peierlsCut (cube (M + 1)) T).card / 2)

/-- The numerator polynomial of the plus-boundary magnetization of `cube M` at the origin:
`Σ_{T ⊆ cube M} σ_0(T) u^{|∂T|/2}`, with `σ_0(T) = -1` if `0 ∈ T` and `1` otherwise. -/
noncomputable def magGermZp (M : ℕ) : ℤ[X] :=
  ∑ T ∈ (cube M).powerset, Polynomial.C (if (0 : Site) ∈ T then -1 else 1) *
    Polynomial.X ^ ((peierlsCut (cube (M + 1)) T).card / 2)

/-- **Constant term.** The partition polynomial has constant coefficient `1`: only the
configuration without minus spins has no broken bond. -/
theorem magGermZ_coeff_zero (M : ℕ) : (magGermZ M).coeff 0 = 1 := by
  rw [magGermZ, Polynomial.finsetSum_coeff, Finset.sum_eq_single ∅]
  · simp [magGerm_cut_empty]
  · intro T hT hne
    rw [Polynomial.coeff_X_pow]
    have hT' := Finset.mem_powerset.1 hT
    have hpos : (peierlsCut (cube (M + 1)) T).card ≠ 0 := by
      intro h0
      refine hne (magGerm_cut_injective hT' (Finset.empty_subset _) ?_)
      rw [Finset.card_eq_zero.1 h0, magGerm_cut_empty]
    obtain ⟨k, hk⟩ := magGerm_even_card_cut hT'
    have hne' : ¬ (0 = (peierlsCut (cube (M + 1)) T).card / 2) := by omega
    simp only [hne', ↓reduceIte]
  · intro h
    exact absurd (Finset.empty_mem_powerset _) h

/-- The value of the partition polynomial at `u = x²` is `Σ_T x^{|∂T|}`. -/
theorem magGermZ_eval_sq {K : Type*} [CommRing K] (M : ℕ) (x : K) :
    ((magGermZ M).map (Int.castRingHom K)).eval (x ^ 2) =
      ∑ T ∈ (cube M).powerset, x ^ (peierlsCut (cube (M + 1)) T).card := by
  rw [magGermZ, Polynomial.map_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  rw [Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_pow, Polynomial.eval_X, ← pow_mul,
    Nat.two_mul_div_two_of_even (magGerm_even_card_cut (Finset.mem_powerset.1 hT))]

/-- The value of the numerator polynomial at `u = x²` is `Σ_T σ_0(T) x^{|∂T|}`. -/
theorem magGermZp_eval_sq {K : Type*} [CommRing K] (M : ℕ) (x : K) :
    ((magGermZp M).map (Int.castRingHom K)).eval (x ^ 2) =
      ∑ T ∈ (cube M).powerset,
        (if (0 : Site) ∈ T then -1 else 1) * x ^ (peierlsCut (cube (M + 1)) T).card := by
  rw [magGermZp, Polynomial.map_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, ← pow_mul,
    Nat.two_mul_div_two_of_even (magGerm_even_card_cut (Finset.mem_powerset.1 hT))]
  split_ifs <;> simp

end Ising3D
