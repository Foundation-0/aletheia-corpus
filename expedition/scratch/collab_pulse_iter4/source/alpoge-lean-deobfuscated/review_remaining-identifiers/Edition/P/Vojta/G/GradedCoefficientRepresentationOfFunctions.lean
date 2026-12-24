/- Reading edition
Represents function field elements through coefficient vectors of bivariate grid
polynomials, proving existence of common representations with nonvanishing denominators
and definability of constants, coordinates and equalities.
-/

import P.Vojta.D.DefinableGridPolynomialsOnCurves
noncomputable section
namespace ArithmeticCore.Vojta
namespace GradedExistence
open MvPolynomial ValuedFunctionFields
open scoped Classical

abbrev withNatAndVariables (Γ : GaussianRayAgreement) : GaussianRayAgreement := Γ.withNat.adjoinCoordinates fun _ => B

def polyMapProj (Γ : GaussianRayAgreement) : Hom (withNatAndVariables Γ) Γ := (Hom.adjoinProj Γ.withNat _).trans (Hom.natProj Γ)

abbrev pairCoeffContext (Γ : GaussianRayAgreement) : GaussianRayAgreement := (withNatAndVariables Γ).adjoinCoordinates fun _ => Bool × B

def pairCoeffProj (Γ : GaussianRayAgreement) : Hom (pairCoeffContext Γ) Γ := (Hom.adjoinProj (withNatAndVariables Γ) _).trans (polyMapProj Γ)

theorem gridPoly_zero_degree (y : ℕ × ℕ → ℂ) : coordinateForm 0 y = MvPolynomial.C (y (0, 0)) := by simp [coordinateForm]

theorem div_add_div_eq_iff {K : Type} [Field K] {a b c d t : K} (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b + c / d = t ↔ (a * d + c * b) / (b * d) = t := by
  rw [div_add_div _ _ hb hd, mul_comm b c]

theorem exists_common_coeff_rep (hR : FiltrationDegreeBounds) (hP : PlaneCurveCoordinateFacts) {C0 : PlaneCurveField} {n : ℕ} (hn : C0.HasBoundedRelation3 n) {f g : C0.K} {D : ℕ}
    (hf : functionDegree ℂ f + (n + 1) ^ 2 ≤ D) (hg : functionDegree ℂ g + (n + 1) ^ 2 ≤ D) :
    ∃ v : Bool × B → ℂ, f = C0.rationalEval D (fun w => v (true, w)) ∧ g = C0.rationalEval D (fun w => v (false, w)) ∧
      aeval C0.z (coordinateForm D fun m => v (true, false, m)) ≠ 0 ∧ aeval C0.z (coordinateForm D fun m => v (false, false, m)) ≠ 0 := by
  obtain ⟨v1, e1, hSpecF⟩ := exists_coeffs_nonzero_denom hR hP _ _ hn _ _ hf
  obtain ⟨v2, e2, hSpecG⟩ := exists_coeffs_nonzero_denom hR hP _ _ hn _ _ hg
  exact ⟨fun q => cond q.1 (v1 q.2) (v2 q.2), e1, e2, hSpecF, hSpecG⟩

def variableExponentPair (i : Fin 2) : ℕ × ℕ := if i = 0 then (1, 0) else (0, 1)

theorem fromCoeffs_coord_eq (C0 : PlaneCurveField) (i : Fin 2) :
    C0.rationalEval 1 (fun q => if q = (true, variableExponentPair i) ∨ q = (false, 0, 0) then 1 else 0) = C0.z i := by
  fin_cases i <;> simp [PlaneCurveField.rationalEval, coordinateForm, Finset.sum_product, Finset.sum_range_succ, variableExponentPair]

section
variable (hD : DefinableLogic) (hT : DefinableComplexFunctions) (hDegreeAxioms : degreeAxiomsHold) (hP : PlaneCurveCoordinateFacts) (hR : FiltrationDegreeBounds)
variable {Γ : GaussianRayAgreement} {C : ∀ π, Γ.X π → PlaneCurveField}
include hD hT hP hR

theorem definableFunction_fromCoeffs (hC : UniformlyFilteredDefinable Γ C) {D : Γ.P → ℕ} (hShiftChain7 : ShiftChainCondition D) {y : ∀ π, Γ.X π → B → ℂ} (hy : IsDefinableFamily Γ (fun _ => B) y) :
    definableFunctionFamily Γ C fun π x => (C π x).rationalEval (D π) (y π x) := by
  obtain ⟨n, hnSpec, hn⟩ := hC.1
  exact ⟨⟨fun π => 4 * D π * n π, ((ShiftChainCondition.const 4).mul hShiftChain7).mul hnSpec, fun π x => (hR _ _ (hn π x)).1 _ _⟩,
    definable_fromCoeffs_eq hD hT hP (hC.pull (polyMapProj Γ)) (hShiftChain7.comp (polyMapProj Γ).components2) (ShiftChainCondition.snd ShiftChainCondition.id') (IsDefinableFamily.pull hy (polyMapProj Γ))
      (hD.var _)⟩

theorem exists_common_filtration_bound (hC : UniformlyFilteredDefinable Γ C) {φ ψ : ∀ π x, (C π x).K} (hφ : definableFunctionFamily Γ C φ) (hψ : definableFunctionFamily Γ C ψ) :
    ∃ D : Γ.P → ℕ, ShiftChainCondition D ∧ (∀ π x, functionDegree ℂ (φ π x) + (hC.1.choose π + 1) ^ 2 ≤ D π) ∧
      ∀ π x, functionDegree ℂ (ψ π x) + (hC.1.choose π + 1) ^ 2 ≤ D π := by
  obtain ⟨hnSpec, -⟩ := hC.1.choose_spec
  obtain ⟨e, heChain, he⟩ := hφ.1
  obtain ⟨e', hePrimeChain, hePrimeSpec⟩ := hψ.1
  exact ⟨_, (heChain.add hePrimeChain).add ((hnSpec.add (ShiftChainCondition.const 1)).pow (ShiftChainCondition.const 2)),
    fun π x => Nat.add_le_add_right (Nat.le_add_right_of_le (he π x)) _,
    fun π x => Nat.add_le_add_right ((hePrimeSpec π x).trans (Nat.le_add_left _ _)) _⟩

theorem definable_eq_of_definableFunctions (hC : UniformlyFilteredDefinable Γ C) {φ ψ : ∀ π x, (C π x).K} (hφ : definableFunctionFamily Γ C φ) (hψ : definableFunctionFamily Γ C ψ) :
    UniformlyDefinable Γ fun π x => φ π x = ψ π x := by
  obtain ⟨D, hShiftChain7, hDSpec, -⟩ := exists_common_filtration_bound hD hT hP hR hC hφ hψ
  have hn := hC.1.choose_spec.2
  have hChainPrime := hShiftChain7.comp (Hom.adjoinProj Γ fun _ => B).components2
  refine UniformlyDefinable.congr (definable_exists_ext hD (R := fun π x v => φ π x = (C π x).rationalEval (D π) v ∧ ψ π x = (C π x).rationalEval (D π) v)
    (hD.and (definable_eq_fromCoeffs hD (hφ.pull (Hom.adjoinProj Γ _)) hChainPrime (hD.var _))
      (definable_eq_fromCoeffs hD (hψ.pull (Hom.adjoinProj Γ _)) hChainPrime (hD.var _)))) fun π x => ⟨fun h => ?_, fun ⟨_, h1, h2⟩ => h1.trans h2.symm⟩
  obtain ⟨v, hvSpec⟩ := (hR _ _ (hn π x)).2 _ _ (hDSpec π x)
  exact ⟨v, hvSpec, h ▸ hvSpec⟩

theorem definableFunction_algebraMap (hC : UniformlyFilteredDefinable Γ C) {a : ∀ π, Γ.X π → ℂ} (ha : IsDefinableValue Γ a) :
    definableFunctionFamily Γ C fun π x => algebraMap ℂ _ (a π x) := by
  have hy : IsDefinableFamily Γ (fun _ => B) fun π x q => if q = (true, 0, 0) then a π x else if q = (false, 0, 0) then 1 else 0 :=
    hT.ite (hD.pure (Γ := Γ.parameterExtension fun _ => B) fun p => p.2 = (true, 0, 0)) (IsDefinableValue.pull ha (Hom.sigmaProj Γ _))
      (hT.ite (hD.pure (Γ := Γ.parameterExtension fun _ => B) fun p => p.2 = (false, 0, 0)) hT.one hT.zero)
  exact definableFunctionFamily.congr (definableFunction_fromCoeffs hD hT hP hR hC (ShiftChainCondition.const 0) hy) fun π x => by simp [PlaneCurveField.rationalEval, gridPoly_zero_degree]

theorem definableFunction_coord (hC : UniformlyFilteredDefinable Γ C) (j : Γ.P → Fin 2) : definableFunctionFamily Γ C fun π x => (C π x).z (j π) := by
  have hy : IsDefinableFamily Γ (fun _ => B) fun π _ q => if q = (true, variableExponentPair (j π)) ∨ q = (false, 0, 0) then 1 else 0 :=
    hT.ite (hD.pure (Γ := Γ.parameterExtension fun _ => B) fun p => p.2 = (true, variableExponentPair (j p.1)) ∨ p.2 = (false, 0, 0)) hT.one hT.zero
  exact definableFunctionFamily.congr (definableFunction_fromCoeffs hD hT hP hR hC (ShiftChainCondition.const 1) hy) fun π x => (fromCoeffs_coord_eq (C π x) (j π)).symm

end
end GradedExistence
end ArithmeticCore.Vojta
