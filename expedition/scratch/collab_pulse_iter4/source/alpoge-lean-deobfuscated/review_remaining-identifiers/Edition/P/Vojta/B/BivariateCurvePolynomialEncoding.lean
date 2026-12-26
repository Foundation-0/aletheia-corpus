/- Reading edition
Encodes degree-bounded irreducible bivariate polynomials vanishing on a curve by
coefficient sequences, extends parameter families by such curves, and proves curve
definability rules hold under these encodings.
-/

import P.Vojta.C.CurveFunctionFieldDefinabilityInterface

noncomputable section

namespace ArithmeticCore.Vojta

open MvPolynomial ValuedFunctionFields

namespace CurvePolynomialEncoding

def IsBoundedIrreducibleEquation (n : ℕ) (C : PlaneCurveField) (y : ℕ × ℕ → ℂ) : Prop :=
  (Irreducible (coordinateForm n y) ∧ (coordinateForm n y).totalDegree ≤ n) ∧ aeval C.z (coordinateForm n y) = 0

theorem exists_coeffs_of_totalDegree_le (pl : PlaneCurveCoordinateFacts) {G : MvPolynomial (Fin 2) ℂ} {n : ℕ} (h : G.totalDegree ≤ n) : ∃ y, coordinateForm n y = G :=
  ⟨_, pl.degree_bound3 G n fun j => (degreeOf_le_totalDegree G j).trans h⟩

theorem exists_encoding_of_filtrationScore (pl : PlaneCurveCoordinateFacts) {n : ℕ} {C : PlaneCurveField} (h : C.HasBoundedRelation3 n) : ∃ y, IsBoundedIrreducibleEquation n C y := by
  obtain ⟨G, h0, hd, hG⟩ := h
  obtain ⟨G', hi, hDvd47, hG'⟩ := pl.irreducible_factor2 C G h0 hG
  have hd' : G'.totalDegree ≤ n := (totalDegree_le_of_dvd_of_isDomain hDvd47 h0).trans hd
  obtain ⟨y, rfl⟩ := exists_coeffs_of_totalDegree_le pl hd'
  exact ⟨y, ⟨hi, hd'⟩, hG'⟩

theorem IsBoundedIrreducibleEquation.indexWeight {n : ℕ} {C : PlaneCurveField} {y} (h : IsBoundedIrreducibleEquation n C y) : C.HasBoundedRelation3 n := ⟨_, h.1.1.ne_zero, h.1.2, h.2⟩

abbrev extByScoredCurves (pl : PlaneCurveCoordinateFacts) (Γ : GaussianRayAgreement) (n : Γ.P → ℕ) : GaussianRayAgreement :=
  Γ.ext (fun π _ => {C : PlaneCurveField // C.HasBoundedRelation3 (n π)}) (fun _ => ℕ × ℕ) (fun π _ a y => IsBoundedIrreducibleEquation (n π) a.1 y)
    fun _ _ a => exists_encoding_of_filtrationScore pl a.2

def swap (pl : PlaneCurveCoordinateFacts) (Γ : GaussianRayAgreement) (n : Γ.P → ℕ) :
    Hom ((extByScoredCurves pl Γ n).adjoinCoordinates fun _ => Fin 2) (extByScoredCurves pl (Γ.adjoinCoordinates fun _ => Fin 2) n) :=
  ⟨fun p => p, ShiftChainCondition.id', fun x => ⟨(x.1.1, x.2), x.1.2⟩,
    fun _ => Sum.elim (Sum.elim (fun v => .inl (.inl v)) .inr) (fun w => .inl (.inr w)),
    fun _ _ _ hy => ⟨⟨hy.1.1, hy.2⟩, hy.1.2⟩⟩

theorem pullback5 (dl : DefinableLogic) (hComplex : DefinableComplexFunctions) (pl : PlaneCurveCoordinateFacts) (Γ : GaussianRayAgreement) {n : Γ.P → ℕ} (hShift34 : ShiftChainCondition n) :
    UniformlyFilteredDefinable (extByScoredCurves pl Γ n) fun _ x => x.2.1 := by
  refine ⟨⟨n, hShift34, fun _ x => x.2.2⟩, ?_⟩
  have E := dl.forallFiber (Γ := Γ.adjoinCoordinates fun _ => Fin 2) (Y := fun π _ => {C : PlaneCurveField // C.HasBoundedRelation3 (n π)})
    (W := fun _ => ℕ × ℕ) (r := fun π _ a y => IsBoundedIrreducibleEquation (n π) a.1 y) (h := fun _ _ a => exists_encoding_of_filtrationScore pl a.2)
    (R := fun _ x a => a.1.IsCompatible5 x.2) (R' := fun π x y => eval x.2 (coordinateForm (n π) y) = 0) ?_ ?_
  · exact UniformlyDefinable.pull E (swap pl Γ n)
  · exact hComplex.eq (pl.liftData5 (Γ := (Γ.adjoinCoordinates fun _ => Fin 2).adjoinCoordinates fun _ => ℕ × ℕ) hShift34 (dl.var _)
      ((dl.var (Γ := Γ) fun _ => Fin 2).pull (Hom.adjoinProj (Γ.adjoinCoordinates fun _ => Fin 2) fun _ => ℕ × ℕ))) hComplex.zero
  · intro π x a y hr
    exact pl.on a.1 _ hr.1.1 hr.2 _

theorem invariance_under_change_of_realization (dl : DefinableLogic) (hComplex : DefinableComplexFunctions) (pl : PlaneCurveCoordinateFacts) {G : MvPolynomial (Fin 2) ℂ} (hi : Irreducible G)
    {C C' : PlaneCurveField} (h : aeval C.z G = 0) (h' : aeval C'.z G = 0) (Γ : GaussianRayAgreement) (R) (hR : IsUniformCurveRelation Γ R) (π x) :
    R π x C ↔ R π x C' := by
  obtain ⟨y, hy⟩ := exists_coeffs_of_totalDegree_le pl (le_refl G.totalDegree)
  have N : IsBoundedIrreducibleEquation G.totalDegree C y := by unfold IsBoundedIrreducibleEquation; rw [hy]; exact ⟨⟨hi, le_rfl⟩, h⟩
  have N' : IsBoundedIrreducibleEquation G.totalDegree C' y := by unfold IsBoundedIrreducibleEquation; rw [hy]; exact ⟨⟨hi, le_rfl⟩, h'⟩
  obtain ⟨c, -, hc⟩ := hR (extByScoredCurves pl Γ fun _ => G.totalDegree) (Hom.extProj Γ _ _ _ _) _
    (pullback5 dl hComplex pl Γ (.const G.totalDegree))
  obtain ⟨R', -, hR'⟩ := hc π
  obtain ⟨hyPos, h0⟩ := Γ.ex π x
  exact (hR' ⟨x, ⟨C, N.indexWeight⟩⟩ (Sum.elim hyPos y) ⟨h0, N⟩).trans (hR' ⟨x, ⟨C', N'.indexWeight⟩⟩ (Sum.elim hyPos y) ⟨h0, N'⟩).symm

end CurvePolynomialEncoding

open CurvePolynomialEncoding

theorem curve_rules_of_inputs : CurveFamiliesStatement := by
  intro dl hComplex pl
  constructor
  · intro Γ R n hShift34 hR
    refine UniformlyDefinable.congr (dl.existsFiber (Γ := Γ) (Y := fun π _ => {C : PlaneCurveField // C.HasBoundedRelation3 (n π)})
      (W := fun _ => ℕ × ℕ) (r := fun π _ a y => IsBoundedIrreducibleEquation (n π) a.1 y) (h := fun _ _ a => exists_encoding_of_filtrationScore pl a.2)
      (R := fun π x a => R π x a.1) ?_ ?_)
      fun π x => ⟨fun ⟨C, hC, h⟩ => ⟨⟨C, hC⟩, h⟩, fun ⟨a, h⟩ => ⟨a.1, a.2, h⟩⟩
    · refine UniformlyDefinable.congr (pl.subst2 (Γ := Γ.adjoinCoordinates fun _ => ℕ × ℕ) hShift34 (dl.var _))
        fun π x => ⟨fun ⟨_, h⟩ => h.1, fun h => ?_⟩
      obtain ⟨C, hC⟩ := pl.saturated_of_lift_base _ h.1
      exact ⟨⟨C, IsBoundedIrreducibleEquation.indexWeight ⟨h, hC⟩⟩, h, hC⟩
    · exact hR (extByScoredCurves pl Γ n) (Hom.extProj Γ _ _ _ _) _ (pullback5 dl hComplex pl Γ hShift34)
  · intro G h0
    let l := (UniqueFactorizationMonoid.factors G).toList
    have hl : ∀ i : Fin l.length, Irreducible (l.get i) := fun i =>
      UniqueFactorizationMonoid.irreducible_of_factor _ (Multiset.mem_toList.1 (List.get_mem l i))
    choose T hT using fun i => pl.saturated_of_lift_base _ (hl i)
    refine ⟨l.length, T, fun C hC => ?_⟩
    obtain ⟨G', hi, hDvd47, hG'⟩ := pl.irreducible_factor2 C G h0 hC
    obtain ⟨q, hq, ha⟩ := UniqueFactorizationMonoid.exists_mem_factors_of_dvd h0 hi hDvd47
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 (Multiset.mem_toList.2 hq : q ∈ l)
    obtain ⟨u, hu⟩ := ha
    exact ⟨i, invariance_under_change_of_realization dl hComplex pl (hl i) (by rw [← hu, map_mul, hG', zero_mul]) (hT i)⟩
  · intro P _ n hShift34
    exact ⟨extByScoredCurves pl (.base_proof P) n, Hom.extProj _ _ _ _ _, _, pullback5 dl hComplex pl (.base_proof P) hShift34, fun π => π, ShiftChainCondition.id',
      fun _ => rfl, fun π C₀ h => ⟨⟨PUnit.unit, ⟨C₀, h⟩⟩, rfl⟩⟩

end ArithmeticCore.Vojta
