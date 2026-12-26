/- Reading edition
Shows that the Gauss valuation property descends to an integrality criterion over a number
field prime. It combines this with model descent to produce integral chart models for
frames.
-/

module
public import P.AbelianHeights.D.DescentToNumberFieldModels
public import P.AbelianHeights.C.ChartFromGaussValuation

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Dual
namespace ExistsBelowPlace
open NumberField IsDedekindDomain Polynomial
open scoped NNReal

variable {L' K' F : Type} [Field L'] [NumberField L'] [Field K'] [Algebra L' K'] [Field F] [Algebra AlgebraicNumbers3 F]

theorem gauss_valuation_descends {g : ℕ} (s : FinitePlace5) (v : Valuation F ℝ≥0) (a' : L' →+* AlgebraicNumbers3) (ψ' : K' →+* F)
    (w' : HeightOneSpectrum (𝓞 L')) (T' : Fin g → K')
    (hsq : ∀ c : L', ψ' (algebraMap L' K' c) = algebraMap AlgebraicNumbers3 F (a' c)) (hw' : s.RationalPairAbove a' w')
    (hG : IsGaussValuation s.v v (ψ' ∘ T')) : integralAtPlace w' T' (v.comap ψ').valuationSubring := by
  intro P
  rw [Valuation.mem_valuationSubring_iff, Valuation.comap_apply]
  have hAevalComp : ψ' (MvPolynomial.aeval T' P) = MvPolynomial.aeval (ψ' ∘ T') (P.map a') := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    congr 1
    ext c
    exact hsq c
  rw [hAevalComp, hG, Finset.sup_le_iff, MvPolynomial.support_map_of_injective _ a'.injective]
  constructor
  · intro h d
    by_cases hd : d ∈ P.support
    · rw [← hw']
      simpa [MvPolynomial.coeff_map] using h d hd
    · rw [MvPolynomial.notMem_support_iff.1 hd, map_zero]
      exact zero_le_one
  · intro h d _
    rw [MvPolynomial.coeff_map, hw']
    exact h d

end ExistsBelowPlace

open ExistsBelowPlace Polynomial in
theorem ExistsBelowPlace.integral_chart_model_of_descent (hL : ValuedModelDescentProp) : chartCoverStep := by
  classical
  intro hNormInput hFiberInput hExtInput L K F _ _ _ _ _ _ a ψ hClosure28 g s v T φ hE
  obtain ⟨L', K', _, _, _, _, _, b, a', ψ', hcomp, hab, hClosure, hψ, hS, hValueGroupDescent⟩ :=
    hL hNormInput hExtInput L K F a ψ hClosure28 g s v T (insert φ (Finset.univ.image T)) hE.place hE.frame.basis
  obtain ⟨w', hw'⟩ := (hFiberInput L' a').2.1 s
  have hTRange : ∀ i, T i ∈ Set.range ψ' := fun i => hS (by simp)
  choose T' hT' using hTRange
  obtain ⟨φ', hφ'⟩ := hS (Finset.mem_insert_self _ _)
  have hCompEq : ψ' ∘ T' = T := funext hT'
  have hsq : ∀ c : L', ψ' (algebraMap L' K' c) = algebraMap AlgebraicNumbers3 F (a' c) := fun c => congrArg (· c) hClosure.1
  set O := (v.comap ψ').valuationSubring with hODef
  have hO : ∀ x, x ∈ O ↔ v (ψ' x) ≤ 1 := fun x => by
    rw [hODef, Valuation.mem_valuationSubring_iff, Valuation.comap_apply]
  have hValEquiv := Valuation.isEquiv_valuation_valuationSubring (v.comap ψ')
  have hbasis : IsFiniteTranscendenceBasis2 L' T' := ((hNormInput L' K' F a' ψ' hClosure g φ' T').1).2 (by rw [hCompEq]; exact hE.frame.basis)
  have hRestrictData : integralAtPlace w' T' O :=
    gauss_valuation_descends s v a' ψ' w' T' hsq hw' (by rw [hCompEq]; exact hE.auxiliaryValue2)
  have hValuationLift : ∀ x : K', ∃ c : L', O.valuation x = O.valuation (algebraMap L' K' c) := by
    intro x
    obtain ⟨c, hc⟩ := hValueGroupDescent x
    refine ⟨c, (hValEquiv.val_eq).1 ?_⟩
    rw [Valuation.comap_apply, Valuation.comap_apply, hsq, hE.place.const, hc]
  have hres : ∀ x ∈ O, ∃ q : K'[X], (∀ i, q.coeff i ∈ O ∧
      q.coeff i ∈ IntermediateField.adjoin L' (Set.range T')) ∧
      O.valuation (q.eval x) < 1 ∧ O.valuation (q.derivative.eval x) = 1 := by
    intro x hx
    obtain ⟨q, hqc, hqVal, hqProp⟩ := hE.unitLift (ψ' x) ((hO x).1 hx)
    have hClosure28 : Subfield.closure (Set.range T) = (Subfield.closure (Set.range T')).map ψ' := by
      rw [RingHom.map_field_closure, ← Set.range_comp, hCompEq]
    have hlift : q ∈ Polynomial.lifts ψ' := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      have h := (hqc n).1
      rw [hClosure28] at h
      obtain ⟨d, -, hd⟩ := h
      exact ⟨d, hd⟩
    obtain ⟨q', rfl⟩ := Polynomial.mem_lifts _ |>.1 hlift
    refine ⟨q', fun i => ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [hO, ← Polynomial.coeff_map]
      exact (hqc i).2
    · have h := (hqc i).1
      rw [Polynomial.coeff_map, hClosure28] at h
      obtain ⟨d, hd, hde⟩ := h
      rw [← ψ'.injective hde]
      exact (Subfield.closure_le.2 fun y hy => IntermediateField.subset_adjoin L' _ hy) hd
    · rw [← map_one O.valuation, ← hValEquiv.lt_iff_lt, Valuation.comap_apply, Valuation.comap_apply, map_one,
        ← Polynomial.eval₂_at_apply, ← Polynomial.eval_map]
      rwa [map_one]
    · rw [← map_one O.valuation, ← hValEquiv.val_eq, Valuation.comap_apply, Valuation.comap_apply, map_one,
        ← Polynomial.eval₂_at_apply, ← Polynomial.eval_map, ← Polynomial.derivative_map]
      rwa [map_one]
  obtain ⟨O', hOSub, hORestrict⟩ :=
    Neron2.chart_of_gauss_valuation L' K' g w' O T' hbasis.1 hbasis.2 hRestrictData hValuationLift hres
  refine ⟨L', K', _, _, _, _, _, b, a', ψ', w', O', T', φ', hcomp, hab, hClosure, hψ, hw', hORestrict, hCompEq, hφ', fun x => ?_⟩
  rw [← SetLike.mem_coe, hOSub]
  exact hO x

public theorem exists_integral_chart_model : chartCoverStep := ExistsBelowPlace.integral_chart_model_of_descent ExistsBelowPlace.number_field_model_descent

end ArithmeticCore.AbelianHeights2.Dual
