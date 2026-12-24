/- Reading edition
Proves that s·dt is regular at a place exactly when s divided by the derivative of a
uniformizer with respect to t lies in the valuation ring, using a rank one differential
basis.
-/

module
public import P.Arithmetic.R.RegularDifferentialTraceStatements
public import P.Arithmetic.D.DifferentialsRankOneOverCurve

@[expose] public section

noncomputable section
namespace ArithmeticCore.HankelDeterminantsAndCurves
namespace RegularDifferentialCriterion

open Polynomial IntermediateField

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem trdeg_eq_one_of_finite_dimensional_adjoin3 (t : K) (ht : Transcendental k t) (hfin : FiniteDimensional k⟮t⟯ K) :
    Algebra.trdeg k K = 1 := by
  have hb : IsTranscendenceBasis k (fun _ : Unit => t) := by
    refine ((algebraicIndependent_singleton_iff ()).2 ht).isTranscendenceBasis_iff_isAlgebraic.2 ?_
    rw [Set.range_const, ← IntermediateField.isAlgebraic_adjoin_iff_top]
    infer_instance
  simpa using hb.cardinalMk_eq_trdeg.symm

theorem uniformizer_transcendental3 {O : ValuationSubring K} {π : K} (hO : ContainsConstants k K O)
    (hπ : IsUniformizer K O π) : Transcendental k π := by
  intro halg
  let A : Subalgebra k K := { O.toSubring with algebraMap_mem' := hO }
  have hinv : π⁻¹ ∈ O := Subalgebra.inv_mem_of_algebraic (A := A) (x := ⟨π, hπ.1⟩) halg
  have hlt : O.valuation 1 < 1 :=
    (hπ.2.2 1 O.one_mem).2 ⟨π⁻¹, hinv, (mul_inv_cancel₀ hπ.2.1).symm⟩
  rw [map_one] at hlt
  exact lt_irrefl _ hlt

theorem d_eq_directional_derivative_smul {t u : K}
    (h : ∃ s : K, KaehlerDifferential.D k K u = s • KaehlerDifferential.D k K t) :
    KaehlerDifferential.D k K u = differentialRatio k K t u • KaehlerDifferential.D k K t := by
  simp only [differentialRatio, h, ↓reduceDIte]
  exact h.choose_spec

theorem eq_repr_smul_basis (b : Module.Basis Unit K Ω[K⁄k]) (w : Ω[K⁄k]) : w = b.repr w () • b () := by
  conv_lhs => rw [← b.sum_repr w]
  simp

end RegularDifferentialCriterion

open RegularDifferentialCriterion in
theorem regular_differential_criterion : RegularDifferentialCriterion := by
  intro hderiv k K _ _ _ _ t ht hfin O π hO hπ s
  have hStepError := trdeg_eq_one_of_finite_dimensional_adjoin3 t ht hfin
  obtain ⟨hDvdT, hbt⟩ := DifferentialsRankOne.exists_pair_det_eq_vanishingProduct hStepError t ht
  obtain ⟨hDvdPr, hbProp⟩ := DifferentialsRankOne.exists_pair_det_eq_vanishingProduct hStepError π (uniformizer_transcendental3 hO hπ)
  have hdt : KaehlerDifferential.D k K t ≠ 0 := hbt ▸ hDvdT.ne_zero ()
  have hDPiNe : KaehlerDifferential.D k K π ≠ 0 := hbProp ▸ hDvdPr.ne_zero ()
  have hq : KaehlerDifferential.D k K π = differentialRatio k K t π • KaehlerDifferential.D k K t :=
    d_eq_directional_derivative_smul ⟨hDvdT.repr _ (), hbt ▸ eq_repr_smul_basis hDvdT _⟩
  have hDetNe : differentialRatio k K t π ≠ 0 := by
    intro h
    rw [h, zero_smul] at hq
    exact hDPiNe hq
  have hu : ∀ u : K, KaehlerDifferential.D k K u = differentialRatio k K π u • KaehlerDifferential.D k K π :=
    fun u => d_eq_directional_derivative_smul ⟨hDvdPr.repr _ (), hbProp ▸ eq_repr_smul_basis hDvdPr _⟩
  have key : ∀ w ∈ Submodule.span k {r | ∃ c ∈ O, ∃ u ∈ O, r = c • KaehlerDifferential.D k K u},
      ∃ r ∈ O, w = r • KaehlerDifferential.D k K π := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨c, hc, u, hu', rfl⟩ := hw
      exact ⟨c * differentialRatio k K π u, mul_mem hc (hderiv k K t ht hfin O π hO hπ u hu'),
        by rw [hu u, smul_smul]⟩
    | zero => exact ⟨0, O.zero_mem, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      exact ⟨a + b, add_mem ha hb, (add_smul _ _ _).symm⟩
    | smul a x _ hx =>
      obtain ⟨b, hb, rfl⟩ := hx
      exact ⟨algebraMap k K a * b, mul_mem (hO a) hb, by rw [algebra_compatible_smul K a, smul_smul]⟩
  constructor
  · intro hreg
    obtain ⟨r, hr, hsr⟩ := key _ hreg
    rw [hq, smul_smul] at hsr
    rw [smul_left_injective K hdt hsr, mul_div_cancel_right₀ _ hDetNe]
    exact hr
  · intro h
    refine Submodule.subset_span ⟨s / differentialRatio k K t π, h, π, hπ.1, ?_⟩
    rw [hq, smul_smul, div_mul_cancel₀ _ hDetNe]

end ArithmeticCore.HankelDeterminantsAndCurves
