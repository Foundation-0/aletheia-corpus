/- Reading edition
Establishes definability of grid polynomials built from definable coefficients, their ring
operations, vanishing at curve coordinates, and equalities between ratios and coefficient
represented function field elements.
-/

import P.Vojta.C.CurveFunctionFieldDefinabilityInterface
noncomputable section
namespace ArithmeticCore.Vojta
namespace GradedExistence
open MvPolynomial ValuedFunctionFields
open scoped Classical

abbrev B := Bool × ℕ × ℕ

def mapStepIndex (Γ : GaussianRayAgreement) {W W' : Γ.P → Type} (f : ∀ π, W π → W' π) : Hom (Γ.parameterExtension W) (Γ.parameterExtension W') :=
  ⟨fun p => ⟨p.1, f p.1 p.2⟩, ShiftChainCondition.of_sz_le ShiftChainCondition.id' fun _ => le_rfl, fun x => x, fun _ v => v, fun _ _ _ h => h⟩

theorem definable_family_precomp {Γ : GaussianRayAgreement} {W W' : Γ.P → Type} {a : ∀ π, Γ.X π → W' π → ℂ} (h : IsDefinableFamily Γ W' a)
    (f : ∀ π, W π → W' π) : IsDefinableFamily Γ W fun π x w => a π x (f π w) := IsDefinableValue.pull h (mapStepIndex Γ f)

theorem definable_forall_ext (hD : DefinableLogic) {Γ : GaussianRayAgreement} {W : Γ.P → Type} {R : ∀ π, Γ.X π → (W π → ℂ) → Prop}
    (h : UniformlyDefinable (Γ.adjoinCoordinates W) fun π x => R π x.1 x.2) : UniformlyDefinable Γ fun π x => ∀ a, R π x a :=
  hD.existsFunction fun _ ρ _ ha => hD.subst (R := fun π x b => R (ρ.par π) (ρ.pt x) b) (h.pull (ρ.adjoinCoordinates W)) ha

theorem definable_exists_ext (hD : DefinableLogic) {Γ : GaussianRayAgreement} {W : Γ.P → Type} {R : ∀ π, Γ.X π → (W π → ℂ) → Prop}
    (h : UniformlyDefinable (Γ.adjoinCoordinates W) fun π x => R π x.1 x.2) : UniformlyDefinable Γ fun π x => ∃ a, R π x a :=
  hD.forallFunction fun _ ρ _ ha => hD.subst (R := fun π x b => R (ρ.par π) (ρ.pt x) b) (h.pull (ρ.adjoinCoordinates W)) ha

abbrev HasDefinableBivariateEvaluation (Γ : GaussianRayAgreement) (p : ∀ π, Γ.X π → MvPolynomial (Fin 2) ℂ) : Prop :=
  IsDefinableValue (Γ.adjoinCoordinates fun _ => Fin 2) fun π x => eval x.2 (p π x.1)

section
variable {Γ : GaussianRayAgreement}

theorem definablePoly_gridPoly (hD : DefinableLogic) (hP : PlaneCurveCoordinateFacts) {D : Γ.P → ℕ} (hShiftChain7 : ShiftChainCondition D) {y : ∀ π, Γ.X π → ℕ × ℕ → ℂ}
    (hy : IsDefinableFamily Γ (fun _ => ℕ × ℕ) y) : HasDefinableBivariateEvaluation Γ fun π x => coordinateForm (D π) (y π x) :=
  hP.liftData5 (Γ := Γ.adjoinCoordinates fun _ => Fin 2) hShiftChain7 (IsDefinableFamily.pull hy (Hom.adjoinProj Γ _)) (hD.var _)

theorem definablePoly_gridPoly_slice (hD : DefinableLogic) (hP : PlaneCurveCoordinateFacts) {D : Γ.P → ℕ} (hShiftChain7 : ShiftChainCondition D) {y : ∀ π, Γ.X π → B → ℂ}
    (hy : IsDefinableFamily Γ (fun _ => B) y) (b : Bool) : HasDefinableBivariateEvaluation Γ fun π x => coordinateForm (D π) fun m => y π x (b, m) :=
  definablePoly_gridPoly hD hP hShiftChain7 (definable_family_precomp hy fun _ m => (b, m))

theorem definablePoly_mul (hT : DefinableComplexFunctions) {p q} (hp : HasDefinableBivariateEvaluation Γ p) (hq : HasDefinableBivariateEvaluation Γ q) : HasDefinableBivariateEvaluation Γ fun π x => p π x * q π x :=
  IsDefinableValue.congr (hT.mul hp hq) fun _ _ => map_mul _ _ _

theorem definable_bivariate_eval_add (hT : DefinableComplexFunctions) {p q} (hp : HasDefinableBivariateEvaluation Γ p) (hq : HasDefinableBivariateEvaluation Γ q) : HasDefinableBivariateEvaluation Γ fun π x => p π x + q π x :=
  IsDefinableValue.congr (hT.add hp hq) fun _ _ => map_add _ _ _

theorem definablePoly_sub (hT : DefinableComplexFunctions) {p q} (hp : HasDefinableBivariateEvaluation Γ p) (hq : HasDefinableBivariateEvaluation Γ q) : HasDefinableBivariateEvaluation Γ fun π x => p π x - q π x :=
  IsDefinableValue.congr (hT.sub hp hq) fun _ _ => map_sub _ _ _

theorem definable_bivariate_eval_C {a : ∀ π, Γ.X π → ℂ} (ha : IsDefinableValue Γ a) : HasDefinableBivariateEvaluation Γ fun π x => MvPolynomial.C (a π x) :=
  IsDefinableValue.congr (IsDefinableValue.pull ha (Hom.adjoinProj Γ _)) fun _ _ => eval_C _

theorem definable_aeval_eq_zero (hD : DefinableLogic) (hT : DefinableComplexFunctions) (hP : PlaneCurveCoordinateFacts) {C : ∀ π, Γ.X π → PlaneCurveField} (hC : UniformlyFilteredDefinable Γ C) {p}
    (hp : HasDefinableBivariateEvaluation Γ p) : UniformlyDefinable Γ fun π x => aeval (C π x).z (p π x) = 0 :=
  UniformlyDefinable.congr (definable_forall_ext hD (R := fun π x a => (C π x).IsCompatible5 a → eval a (p π x) = 0) (hD.imp hC.2 (hT.eq hp hT.zero)))
    fun π x => hP.null _ _

theorem div_eq_div_iff_cases {K : Type} [Field K] (a b c d : K) : a / b = c / d ↔ (b = 0 ∧ d = 0) ∨
    (b = 0 ∧ d ≠ 0 ∧ c = 0) ∨ (b ≠ 0 ∧ d = 0 ∧ a = 0) ∨ (b ≠ 0 ∧ d ≠ 0 ∧ a * d - c * b = 0) := by
  rcases eq_or_ne b 0 with hb | hb <;> rcases eq_or_ne d 0 with hd | hd
  · simp [hb, hd]
  · simp [hb, hd, eq_comm (a := (0 : K)), div_eq_zero_iff]
  · simp [hb, hd, div_eq_zero_iff]
  · simp [hb, hd, div_eq_div_iff hb hd, sub_eq_zero]

theorem definable_ratio_eq (hD : DefinableLogic) (hT : DefinableComplexFunctions) (hP : PlaneCurveCoordinateFacts) {C : ∀ π, Γ.X π → PlaneCurveField} (hC : UniformlyFilteredDefinable Γ C)
    {p q p' q'} (hp : HasDefinableBivariateEvaluation Γ p) (hq : HasDefinableBivariateEvaluation Γ q) (hp' : HasDefinableBivariateEvaluation Γ p') (hq' : HasDefinableBivariateEvaluation Γ q') :
    UniformlyDefinable Γ fun π x => aeval (C π x).z (p π x) / aeval (C π x).z (q π x) =
      aeval (C π x).z (p' π x) / aeval (C π x).z (q' π x) := by
  have Z := fun {r} (hr : HasDefinableBivariateEvaluation Γ r) => definable_aeval_eq_zero hD hT hP hC hr
  refine UniformlyDefinable.congr (hD.or (hD.and (Z hq) (Z hq')) (hD.or (hD.and (Z hq) (hD.and (hD.not (Z hq')) (Z hp')))
    (hD.or (hD.and (hD.not (Z hq)) (hD.and (Z hq') (Z hp)))
      (hD.and (hD.not (Z hq)) (hD.and (hD.not (Z hq')) (Z (definablePoly_sub hT (definablePoly_mul hT hp hq') (definablePoly_mul hT hp' hq))))))))
    fun π x => ?_
  rw [div_eq_div_iff_cases]
  simp only [map_sub, map_mul, ne_eq]

theorem definable_fromCoeffs_eq (hD : DefinableLogic) (hT : DefinableComplexFunctions) (hP : PlaneCurveCoordinateFacts) {C : ∀ π, Γ.X π → PlaneCurveField} (hC : UniformlyFilteredDefinable Γ C)
    {D D' : Γ.P → ℕ} (hShiftChain7 : ShiftChainCondition D) (hChainPrime : ShiftChainCondition D') {y y' : ∀ π, Γ.X π → B → ℂ} (hy : IsDefinableFamily Γ (fun _ => B) y)
    (hy' : IsDefinableFamily Γ (fun _ => B) y') : UniformlyDefinable Γ fun π x => (C π x).rationalEval (D π) (y π x) = (C π x).rationalEval (D' π) (y' π x) :=
  definable_ratio_eq hD hT hP hC (definablePoly_gridPoly_slice hD hP hShiftChain7 hy true) (definablePoly_gridPoly_slice hD hP hShiftChain7 hy false) (definablePoly_gridPoly_slice hD hP hChainPrime hy' true)
    (definablePoly_gridPoly_slice hD hP hChainPrime hy' false)

theorem definable_eq_fromCoeffs (hD : DefinableLogic) {C : ∀ π, Γ.X π → PlaneCurveField} {φ : ∀ π x, (C π x).K} (h : definableFunctionFamily Γ C φ) {D : Γ.P → ℕ}
    (hShiftChain7 : ShiftChainCondition D) {y : ∀ π, Γ.X π → B → ℂ} (hy : IsDefinableFamily Γ (fun _ => B) y) :
    UniformlyDefinable Γ fun π x => φ π x = (C π x).rationalEval (D π) (y π x) :=
  hD.subst (R := fun π x v => φ π x = (C π x).rationalEval (D π) v) (h.2.pull (((Hom.identity4 Γ).liftWithNat hShiftChain7).adjoinCoordinates _)) hy

end

theorem gridPoly_zero_coeffs (D : ℕ) : coordinateForm D (fun _ => 0) = 0 := by simp [coordinateForm]

theorem exists_coeffs_nonzero_denom (hR : FiltrationDegreeBounds) (hP : PlaneCurveCoordinateFacts) (C : PlaneCurveField) (n : ℕ) (hn : C.HasBoundedRelation3 n) (f : C.K) (D : ℕ)
    (hD : functionDegree ℂ f + (n + 1) ^ 2 ≤ D) : ∃ y, f = C.rationalEval D y ∧ aeval C.z (coordinateForm D fun m => y (false, m)) ≠ 0 := by
  by_cases hf : f = 0
  · refine ⟨fun q : B => if q.1 then 0 else (1 : MvPolynomial (Fin 2) ℂ).coeff
      (Finsupp.equivFunOnFinite.symm ![q.2.1, q.2.2]), ?_⟩
    have h1 : coordinateForm D (fun m => (1 : MvPolynomial (Fin 2) ℂ).coeff (Finsupp.equivFunOnFinite.symm ![m.1, m.2])) = 1 :=
      hP.degree_bound3 1 D fun j => by rw [← C_1, degreeOf_C]; exact Nat.zero_le _
    simp only [Bool.false_eq_true, ite_false, ite_true, PlaneCurveField.rationalEval, h1, gridPoly_zero_coeffs, map_zero, map_one, zero_div, hf]
    exact ⟨trivial, one_ne_zero⟩
  · obtain ⟨y, hy⟩ := (hR C n hn).2 f D hD
    refine ⟨y, hy, fun h0 => hf ?_⟩
    rw [hy, PlaneCurveField.rationalEval, h0, div_zero]

end GradedExistence
end ArithmeticCore.Vojta
