import Ising.Shared.HighField.LatticeGas.GasClusterDefs

/-!
# The bulk cluster weights are `e^{-12Kn}` times a rational polynomial in `e^{4K}`
-/

open scoped Polynomial PowerSeries

namespace Ising3D

/-- The formal logarithm commutes with a coefficient ring hom `φ` into `ℝ` followed by the
rescaling `z ↦ c z`: the `n`-th coefficient picks up the factor `cⁿ`. -/
theorem coeff_log_subst_rescale_map {R : Type*} [CommRing R] [Algebra ℚ R] (φ : R →+* ℝ)
    (c : ℝ) (q : R⟦X⟧) (hq : PowerSeries.constantCoeff q = 0) (n : ℕ) :
    PowerSeries.coeff n ((PowerSeries.log ℝ).subst (PowerSeries.rescale c (PowerSeries.map φ q)))
      = c ^ n * φ (PowerSeries.coeff n ((PowerSeries.log R).subst q)) := by
  have h1 : PowerSeries.HasSubst q := PowerSeries.HasSubst.of_constantCoeff_zero' hq
  have h2 : PowerSeries.HasSubst (PowerSeries.map φ q) := by
    refine PowerSeries.HasSubst.of_constantCoeff_zero' ?_
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hq, map_zero]
  have h3 : PowerSeries.map φ ((PowerSeries.log R).subst q) =
      (PowerSeries.map φ (PowerSeries.log R)).subst (PowerSeries.map φ q) :=
    PowerSeries.map_subst h1 _
  rw [PowerSeries.rescale_eq_subst, ← PowerSeries.subst_comp_subst_apply h2
    (PowerSeries.HasSubst.smul_X' c), ← PowerSeries.rescale_eq_subst, PowerSeries.coeff_rescale,
    ← PowerSeries.map_log φ, ← h3, PowerSeries.coeff_map]

/-- Bulk cut formula: every site of `S ⊆ T` lies on six bonds of `nbhd T`, so a set `S` with
`i` internal bonds cuts `6|S| - 2i` bonds of `nbhd T`. -/
theorem cutCount_nbhd_add_two_mul (T S : Finset Site) (hS : S ⊆ T) :
    cutCount (nbhd T) S + 2 * (bonds S).card = 6 * S.card := by
  have hmem : ∀ x ∈ S, x ∈ nbhd T := fun x hx ↦ Finset.mem_union_left _ (hS hx)
  have hnb : ∀ x ∈ S, ∀ d : Fin 3, x + unitVec d ∈ nbhd T ∧ x - unitVec d ∈ nbhd T :=
    fun x hx d ↦ by
      constructor <;> refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, hS hx,
        Finset.mem_biUnion.mpr ⟨d, Finset.mem_univ _, by simp⟩⟩)
  have hsplit : cutCount (nbhd T) S + 2 * ((bonds (nbhd T)).filter fun b ↦
      b.1 ∈ S ∧ b.1 + unitVec b.2 ∈ S).card =
      ((bonds (nbhd T)).filter fun b ↦ b.1 ∈ S).card +
      ((bonds (nbhd T)).filter fun b ↦ b.1 + unitVec b.2 ∈ S).card := by
    simp only [cutCount, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hA : b.1 ∈ S <;> by_cases hB : b.1 + unitVec b.2 ∈ S <;> simp [hA, hB]
  have hboth : ((bonds (nbhd T)).filter fun b ↦ b.1 ∈ S ∧ b.1 + unitVec b.2 ∈ S) =
      bonds S := by
    ext b
    simp only [bonds, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨-, h1, h2⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨hmem _ h1, hmem _ h2⟩, h1, h2⟩
  have hfst : ((bonds (nbhd T)).filter fun b ↦ b.1 ∈ S) = S ×ˢ Finset.univ := by
    ext b
    simp only [bonds, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨-, h⟩
      exact h
    · intro h
      exact ⟨⟨hmem _ h, (hnb _ h _).1⟩, h⟩
  have hsnd : ((bonds (nbhd T)).filter fun b ↦ b.1 + unitVec b.2 ∈ S).card =
      (S ×ˢ (Finset.univ : Finset (Fin 3))).card := by
    refine Finset.card_nbij' (fun b ↦ (b.1 + unitVec b.2, b.2))
      (fun b ↦ (b.1 - unitVec b.2, b.2)) ?_ ?_ ?_ ?_
    · intro b hb
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hb
      simp [hb.2]
    · intro b hb
      simp only [Finset.coe_product, Finset.coe_univ, Set.mem_prod, Finset.mem_coe,
        Set.mem_univ, and_true] at hb
      simp only [bonds, Finset.coe_filter, Finset.mem_filter, Finset.mem_product,
        Finset.mem_univ, and_true, sub_add_cancel, Set.mem_ofPred_eq]
      exact ⟨⟨(hnb _ hb _).2, hmem _ hb⟩, hb⟩
    · intro b _
      simp
    · intro b _
      simp
  rw [hboth, hfst, hsnd, Finset.card_product, Finset.card_univ, Fintype.card_fin] at hsplit
  omega

/-- In the bulk a set `S` of `|S|` sites with `i` internal bonds cuts `6|S| - 2i` bonds, so the
coefficient of `zⁿ` in a bulk cluster weight is `e^{-12Kn} B(e^{4K})` with `B ∈ ℚ[X]`. -/
theorem exists_poly_coeff_bulkWeight (T : Finset Site) (n : ℕ) :
    ∃ B : ℚ[X], ∀ K : ℝ, PowerSeries.coeff n (bulkWeight K T) =
      Real.exp (-12 * K * n) * (B.map (algebraMap ℚ ℝ)).eval (Real.exp (4 * K)) := by
  set Q : Finset Site → ℚ[X]⟦X⟧ := fun T' ↦
    ∑ S ∈ T'.powerset, PowerSeries.monomial S.card (Polynomial.X ^ (bonds S).card) with hQ
  have hQ0 : ∀ T', PowerSeries.constantCoeff (Q T' - 1) = 0 := by
    intro T'
    rw [map_sub, map_one, sub_eq_zero, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hQ,
      map_sum, Finset.sum_eq_single ∅]
    · simp [bonds]
    · intro S _ hS
      rw [PowerSeries.coeff_monomial,
        ite_eq_right fun h ↦ hS (Finset.card_eq_zero.mp h.symm)]
    · exact fun h ↦ absurd (Finset.empty_mem_powerset T') h
  refine ⟨∑ T' ∈ T.powerset, (-1 : ℚ) ^ (T \ T').card •
    PowerSeries.coeff n ((PowerSeries.log ℚ[X]).subst (Q T' - 1)), fun K ↦ ?_⟩
  set φ : ℚ[X] →+* ℝ := Polynomial.eval₂RingHom (algebraMap ℚ ℝ) (Real.exp (4 * K)) with hφ
  have hpoly : ∀ T' ⊆ T, ((subGasPoly (nbhd T) K T' : ℝ[X]) : ℝ⟦X⟧) - 1 =
      PowerSeries.rescale (Real.exp (-12 * K)) (PowerSeries.map φ (Q T' - 1)) := by
    intro T' hT'
    rw [map_sub, map_one, map_sub, map_one]
    congr 1
    ext m
    rw [Polynomial.coeff_coe, subGasPoly, Polynomial.finsetSum_coeff, PowerSeries.coeff_rescale,
      PowerSeries.coeff_map, hQ, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [PowerSeries.coeff_monomial]
    by_cases hm : S.card = m
    · subst hm
      have hc := cutCount_nbhd_add_two_mul T S
        ((Finset.mem_powerset.mp hS).trans hT')
      have hc' : (cutCount (nbhd T) S : ℝ) = 6 * S.card - 2 * (bonds S).card := by
        have := congrArg (Nat.cast (R := ℝ)) hc
        push_cast at this
        linarith
      simp only [Polynomial.coeff_monomial_same, ite_true, hφ, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_X_pow]
      rw [hc', ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add]
      congr 1
      ring
    · simp [Ne.symm hm]
  have hlog : ∀ T' ⊆ T, PowerSeries.coeff n (subGasLog (nbhd T) K T') =
      Real.exp (-12 * K) ^ n *
        φ (PowerSeries.coeff n ((PowerSeries.log ℚ[X]).subst (Q T' - 1))) := by
    intro T' hT'
    rw [subGasLog, hpoly T' hT']
    exact coeff_log_subst_rescale_map φ _ _ (hQ0 T') n
  have hexp : Real.exp (-12 * K * n) = Real.exp (-12 * K) ^ n := by
    rw [← Real.exp_natCast_mul]
    ring_nf
  rw [bulkWeight, gasClusterWeight, map_sum, Polynomial.eval_map,
    ← Polynomial.coe_eval₂RingHom, ← hφ, map_sum, hexp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T' hT' ↦ ?_
  rw [map_rat_smul, map_rat_smul, hlog T' (Finset.mem_powerset.mp hT'), mul_smul_comm]

end Ising3D
