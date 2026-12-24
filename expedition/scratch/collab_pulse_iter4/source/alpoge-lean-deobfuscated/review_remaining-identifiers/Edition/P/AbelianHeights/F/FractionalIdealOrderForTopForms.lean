/- Reading edition
Find an element of a fractional ideal with controlled order at a prime. Apply
base change for top forms and lift a Gauss valuation to choose a multiplier in
the ideal for which the local form norm times its absolute value is at least one.
-/

module
public import P.AbelianHeights.M.ModularHypothesisChainStatements
public import P.AbelianHeights.M.MultiplierIdealCounts
public import P.AbelianHeights.C.ChartsFromTranscendenceBases

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Dual
open scoped nonZeroDivisors NNReal ENNReal

namespace FormIdealOrderBound
open NumberField IsDedekindDomain FractionalIdeal Neron2 Neron2.faltingsComparisonAssembly

theorem is_transcendence_basis_of_finite_basis {L K : Type} [Field L] [Field K] [Algebra L K] {n : ℕ} {y : Fin n → K}
    (h : IsFiniteTranscendenceBasis2 L y) : IsTranscendenceBasis L y := by
  refine h.1.isTranscendenceBasis_iff_isAlgebraic.mpr ?_
  rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
  haveI := h.2
  infer_instance

theorem triple_form_neg2 {L F : Type} [Field L] [Field F] [Algebra L F] {g : ℕ} (φ : F) (x : Fin g → F) :
    tripleForm L (-φ) x = -tripleForm L φ x := by
  unfold tripleForm
  exact neg_smul _ _

theorem exists_mem_order_le_count {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))
    {I : FractionalIdeal (𝓞 L)⁰ L} (hI : I ≠ 0) : ∃ c ∈ I, c ≠ 0 ∧ placeOrder2 w c ≤ count L w I := by
  classical
  set W : FractionalIdeal (𝓞 L)⁰ L := (w.asIdeal : FractionalIdeal (𝓞 L)⁰ L)
  have hWNe : W ≠ 0 := coeIdeal_ne_zero.2 w.ne_bot
  have hIWLe : I * W ≤ I := by
    calc I * W ≤ I * 1 := mul_right_mono coeIdeal_le_one
      _ = I := mul_one I
  have hIWNe : I * W ≠ I := fun h => by
    have := congrArg (count L w) h
    rw [count_mul L w hI hWNe, count_self] at this
    omega
  obtain ⟨c, hcMem, hcNotMem⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hIWLe hIWNe)
  have hc0 : c ≠ 0 := fun h => hcNotMem (h ▸ zero_mem _)
  refine ⟨c, hcMem, hc0, not_lt.1 fun hlt => hcNotMem ?_⟩
  have hJ1 : spanSingleton (𝓞 L)⁰ c * I⁻¹ ≤ 1 := by
    calc spanSingleton (𝓞 L)⁰ c * I⁻¹ ≤ I * I⁻¹ := mul_left_mono (spanSingleton_le_iff_mem.2 hcMem)
      _ = 1 := mul_inv_cancel₀ hI
  obtain ⟨J, hJEq⟩ := le_one_iff_exists_coeIdeal.1 hJ1
  have hJFracNe : (J : FractionalIdeal (𝓞 L)⁰ L) ≠ 0 := by
    rw [hJEq]; exact mul_ne_zero (spanSingleton_ne_zero_iff.2 hc0) (inv_ne_zero hI)
  have hJNe2 : J ≠ 0 := fun h => hJFracNe (by rw [h]; simp)
  have hCountJ : count L w (J : FractionalIdeal (𝓞 L)⁰ L) = placeOrder2 w c - count L w I := by
    rw [hJEq, count_mul L w (spanSingleton_ne_zero_iff.2 hc0) (inv_ne_zero hI), count_spanSingleton_eq_placeOrder w hc0,
      count_inv]
    ring
  rw [count_coe L w hJNe2] at hCountJ
  have hdvd : w.asIdeal ∣ J := (Associates.count_ne_zero_iff_dvd hJNe2 w.irreducible).1 (by omega)
  have hSpanEq : spanSingleton (𝓞 L)⁰ c = (J : FractionalIdeal (𝓞 L)⁰ L) * I := by
    rw [hJEq, mul_assoc, inv_mul_cancel₀ hI, mul_one]
  rw [← spanSingleton_le_iff_mem, hSpanEq, mul_comm (J : FractionalIdeal (𝓞 L)⁰ L) I]
  exact mul_right_mono ((coeIdeal_le_coeIdeal L).2 (Ideal.le_of_dvd hdvd))

end FormIdealOrderBound

open FormIdealOrderBound NumberField IsDedekindDomain FractionalIdeal Neron2 Neron2.faltingsComparisonAssembly in
public theorem ideal_order_bound_spec : idealOrderBoundStep := by
  intro hPartitionAux hStep hSL hU L K F _ _ _ _ _ _ a ψ hClosed g φ x I hx hI0 hIdealCond s
  classical
  obtain ⟨w, hw⟩ := (hSL L a).2.1 s
  obtain ⟨O, hOSpec, hOCompat, hOValuation⟩ := multiplier_count_le_order L K g (tripleForm L φ x) I hI0 hIdealCond w
  obtain ⟨T, hT⟩ := exists_chart_of_transcendence_basis L K g w O x (is_transcendence_basis_of_finite_basis hx) hOSpec hOCompat
  have hIndepT : IsFiniteTranscendenceBasis2 L T := ((hPartitionAux L K g x).2.2 hx).2.1 T hT.indep
  obtain ⟨v, hAdmissible, hFamily, hValuation⟩ := hU L K F a ψ hClosed g s w O T hw hT hIndepT
  obtain ⟨f₀, hf₀, -⟩ := ((hPartitionAux L K g T).2.2 hIndepT).1 (tripleForm L φ x)
  have hTripleEq : tripleForm AlgebraicNumbers3 (ψ φ) (ψ ∘ x) = tripleForm AlgebraicNumbers3 (ψ f₀) (ψ ∘ T) := by
    have h := (hStep L K AlgebraicNumbers3 F a ψ g 2 ![φ, -f₀] ![x, T] hClosed.1).1 (by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      rw [hf₀, triple_form_neg2, add_neg_cancel])
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, map_neg] at h
    rwa [triple_form_neg2, add_neg_eq_zero] at h
  have hnorm : ((v (ψ f₀) : ℝ≥0) : ℝ≥0∞) ≤ localFormNorm s (ψ φ) (ψ ∘ x) := by
    unfold localFormNorm
    exact le_iSup₂_of_le v (v (ψ f₀)) (le_iSup_of_le ⟨hAdmissible, ψ ∘ T, ψ f₀, hFamily, hTripleEq, rfl⟩ le_rfl)
  have hconst : ∀ c : L, v (ψ (algebraMap L K c)) = s.v (a c) := fun c => by
    rw [← RingHom.comp_apply ψ (algebraMap L K), hClosed.1, RingHom.comp_apply, hAdmissible.const]
  obtain ⟨c₁, hcOneMem, hc1Spec, hc₁⟩ := exists_mem_order_le_count w hI0
  by_cases hf : f₀ = 0
  · exfalso
    have hNormNe := absNorm_cast_ne_zero w
    have hc0 : c₁ * (Ideal.absNorm w.asIdeal : L)⁻¹ ≠ 0 := mul_ne_zero hc1Spec (inv_ne_zero hNormNe)
    have hreg : RegularOn2 L O (algebraMap L K (c₁ * (Ideal.absNorm w.asIdeal : L)⁻¹) • tripleForm L φ x) := by
      rw [hf₀, hf]
      refine ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, ?_⟩
      simp [tripleForm]
    have h := hOValuation _ hc0 hreg
    rw [placeOrder_mul w hc1Spec (inv_ne_zero hNormNe), placeOrder_inv] at h
    have := placeOrder_absNorm_pos w
    omega
  obtain ⟨e, he0, hfe, hef⟩ := exists_constant_associate L K w O hOSpec hOCompat f₀ hf
  have hreg : RegularOn2 L O (algebraMap L K e⁻¹ • tripleForm L φ x) := by
    refine ⟨1, fun _ => algebraMap L K e⁻¹ * f₀, fun _ => T, fun _ => ⟨?_, hT.mem⟩, ?_⟩
    · rw [map_inv₀, inv_mul_eq_div]; exact hfe
    · rw [hf₀, Fin.sum_univ_one, tripleForm, smul_smul]
  have hle := hOValuation e⁻¹ (inv_ne_zero he0) hreg
  rw [placeOrder_inv] at hle
  refine ⟨c₁, hcOneMem, ?_⟩
  have hCeNe : c₁ * e ≠ 0 := mul_ne_zero hc1Spec he0
  have hint : algebraMap L K (c₁ * e)⁻¹ ∈ O := (hOCompat _).2 ((valuation_le_one_iff_order_nonneg4 w (inv_ne_zero hCeNe)).2
    (by rw [placeOrder_inv, placeOrder_mul w hc1Spec he0]; omega))
  have hc' : algebraMap L K c₁ ≠ 0 := (_root_.map_ne_zero _).2 hc1Spec
  have hEImgNe : algebraMap L K e ≠ 0 := (_root_.map_ne_zero _).2 he0
  have hy0 : algebraMap L K c₁ * f₀ ≠ 0 := mul_ne_zero hc' hf
  have hInvMem : (algebraMap L K c₁ * f₀)⁻¹ ∈ O := by
    have h : (algebraMap L K c₁ * f₀)⁻¹ = algebraMap L K (c₁ * e)⁻¹ * (algebraMap L K e / f₀) := by
      rw [map_inv₀, map_mul]; field_simp
    rw [h]; exact O.mul_mem hint hef
  have hv1 : 1 ≤ v (ψ (algebraMap L K c₁ * f₀)) := by
    have h1 := (hValuation _).1 hInvMem
    rw [map_inv₀, map_inv₀] at h1
    have hpos : 0 < v (ψ (algebraMap L K c₁ * f₀)) :=
      pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero ψ).2 hy0))
    exact (inv_le_one₀ hpos).1 h1
  rw [map_mul, map_mul, hconst] at hv1
  calc (1 : ℝ≥0∞) ≤ ((s.v (a c₁) * v (ψ f₀) : ℝ≥0) : ℝ≥0∞) := by exact_mod_cast hv1
    _ = (s.v (a c₁) : ℝ≥0∞) * (v (ψ f₀) : ℝ≥0∞) := ENNReal.coe_mul _ _
    _ ≤ (s.v (a c₁) : ℝ≥0∞) * localFormNorm s (ψ φ) (ψ ∘ x) := by gcongr

end ArithmeticCore.AbelianHeights2.Dual
