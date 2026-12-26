/- Reading edition
Builds parameter-family extensions by graded function-field elements and regrouping
morphisms, then shows existential statements over bounded-degree graded families remain
definable when witnesses admit uniformly bounded representatives.
-/

import P.Vojta.G.GradedCoefficientRepresentationOfFunctions
noncomputable section
namespace ArithmeticCore.Vojta
namespace GradedExistence
open MvPolynomial ValuedFunctionFields
open scoped Classical

abbrev StructuralData {Γ : GaussianRayAgreement} (C : ∀ π, Γ.X π → PlaneCurveField) (W : Γ.P → Type) (D : Γ.P → ℕ) (π : Γ.P) (x : Γ.X π) : Type 1 :=
  ULift.{1} {f : W π → (C π x).K // ∀ w, ∃ y, f w = (C π x).rationalEval (D π) y}

def gradedRep {Γ : GaussianRayAgreement} (C : ∀ π, Γ.X π → PlaneCurveField) (W : Γ.P → Type) (D : Γ.P → ℕ) (π : Γ.P) (x : Γ.X π)
    (a : StructuralData C W D π x) (v : W π × B → ℂ) : Prop :=
  ∀ w, a.down.1 w = (C π x).rationalEval (D π) fun m => v (w, m)

theorem exists_gradedRep {Γ : GaussianRayAgreement} (C : ∀ π, Γ.X π → PlaneCurveField) (W : Γ.P → Type) (D : Γ.P → ℕ) (π : Γ.P) (x : Γ.X π)
    (a : StructuralData C W D π x) : ∃ v, gradedRep C W D π x a v := by
  choose y hy using a.down.2
  exact ⟨fun q => y q.1 q.2, hy⟩

abbrev extGraded (Γ : GaussianRayAgreement) (C : ∀ π, Γ.X π → PlaneCurveField) (W : Γ.P → Type) (D : Γ.P → ℕ) : GaussianRayAgreement :=
  Γ.ext (StructuralData C W D) (fun π => W π × B) (gradedRep C W D) (exists_gradedRep C W D)

abbrev sigmaNatAdjoin (Γ : GaussianRayAgreement) (W : Γ.P → Type) : GaussianRayAgreement := (Γ.parameterExtension W).withNat.adjoinCoordinates fun _ => B

abbrev extGradedOverSigma (Γ : GaussianRayAgreement) (C : ∀ π, Γ.X π → PlaneCurveField) (W : Γ.P → Type) (D : Γ.P → ℕ) : GaussianRayAgreement :=
  (sigmaNatAdjoin Γ W).ext (fun q x => StructuralData C W D q.1.1 x.1) (fun q => W q.1.1 × B)
    (fun q x a v => gradedRep C W D q.1.1 x.1 a v) (fun q x a => exists_gradedRep C W D q.1.1 x.1 a)

def regroupHom (Γ : GaussianRayAgreement) (C : ∀ π, Γ.X π → PlaneCurveField) (W : Γ.P → Type) (D : Γ.P → ℕ) :
    Hom (((extGraded Γ C W D).parameterExtension W).withNat.adjoinCoordinates fun _ => B) (extGradedOverSigma Γ C W D) :=
  ⟨fun q => q, ShiftChainCondition.id', fun s => ⟨(s.1.1, s.2), s.1.2⟩,
    fun _ => Sum.elim (Sum.elim (fun g => .inl (.inl g)) .inr) (fun w => .inl (.inr w)),
    fun _ _ _ h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩

def sigmaNatProjHom (Γ : GaussianRayAgreement) (W : Γ.P → Type) (W' : (sigmaNatAdjoin Γ W).P → Type) : Hom ((sigmaNatAdjoin Γ W).adjoinCoordinates W') Γ :=
  (Hom.adjoinProj _ _).trans ((Hom.adjoinProj _ _).trans ((Hom.natProj _).trans (Hom.sigmaProj Γ W)))

section
variable (hD : DefinableLogic) (hT : DefinableComplexFunctions) (hP : PlaneCurveCoordinateFacts) (hR : FiltrationDegreeBounds)
variable {Γ : GaussianRayAgreement} {C : ∀ π, Γ.X π → PlaneCurveField}
include hD hT hP hR

theorem definable_of_bounded_graph (hC : UniformlyFilteredDefinable Γ C) {φ : ∀ π x, (C π x).K} {e : Γ.P → ℕ} (heShift : ShiftChainCondition e) (he : ∀ π x, functionDegree ℂ (φ π x) ≤ e π)
    (h : ∀ (Γ' : GaussianRayAgreement) (ρ : Hom Γ' Γ) ψ, definableFunctionFamily Γ' (ρ.pullback5 C) ψ → UniformlyDefinable Γ' fun π x => ψ π x = φ (ρ.par π) (ρ.pt x)) :
    definableFunctionFamily Γ C φ :=
  ⟨⟨e, heShift, he⟩, UniformlyDefinable.congr (h _ (polyMapProj Γ) _ (definableFunction_fromCoeffs hD hT hP hR (hC.pull (polyMapProj Γ)) (ShiftChainCondition.snd ShiftChainCondition.id')
    (hD.var (Γ := Γ.withNat) fun _ => B))) fun _ _ => eq_comm⟩

theorem gradedFamily_definable (hC : UniformlyFilteredDefinable Γ C) {W : Γ.P → Type} {D : Γ.P → ℕ} (hShiftChain7 : ShiftChainCondition D) :
    uniformlyDefinableFunctions (extGraded Γ C W D) ((Hom.extProj Γ _ _ _ _).pullback5 C) W fun _ x => x.2.down.1 := by
  obtain ⟨n, hnSpec, hn⟩ := hC.1
  refine ⟨⟨fun p => 4 * D p.1 * n p.1, (((ShiftChainCondition.const 4).mul hShiftChain7).mul hnSpec).comp (ShiftChainCondition.sigma2 ShiftChainCondition.id'), fun p x => ?_⟩, ?_⟩
  · show functionDegree ℂ (x.2.down.1 p.2) ≤ 4 * D p.1 * n p.1
    obtain ⟨y, hy⟩ := x.2.down.2 p.2
    rw [hy]
    exact (hR _ _ (hn p.1 x.1)).1 _ _
  have hb : UniformlyDefinable ((sigmaNatAdjoin Γ W).adjoinCoordinates fun q => W q.1.1 × B) fun q x =>
      (C q.1.1 x.1.1).rationalEval (D q.1.1) (fun m => x.2 (q.1.2, m)) = (C q.1.1 x.1.1).rationalEval q.2 x.1.2 :=
    definable_fromCoeffs_eq hD hT hP (hC.pull (sigmaNatProjHom Γ W fun q => W q.1.1 × B))
      (hShiftChain7.comp (sigmaNatProjHom Γ W fun q => W q.1.1 × B).components2) (ShiftChainCondition.snd ShiftChainCondition.id')
      (definable_family_precomp (hD.var (Γ := sigmaNatAdjoin Γ W) fun q => W q.1.1 × B) fun q m => (q.1.2, m))
      (IsDefinableFamily.pull (hD.var (Γ := (Γ.parameterExtension W).withNat) fun _ => B) (Hom.adjoinProj (sigmaNatAdjoin Γ W) _))
  have he : UniformlyDefinable (extGradedOverSigma Γ C W D) fun q x => x.2.down.1 q.1.2 = (C q.1.1 x.1.1).rationalEval q.2 x.1.2 :=
    hD.forallFiber (Γ := sigmaNatAdjoin Γ W) (Y := fun q x => StructuralData C W D q.1.1 x.1) (W := fun q => W q.1.1 × B)
      (r := fun q x a v => gradedRep C W D q.1.1 x.1 a v) (h := fun q x a => exists_gradedRep C W D q.1.1 x.1 a)
      (R := fun q x a => a.down.1 q.1.2 = (C q.1.1 x.1).rationalEval q.2 x.2)
      (R' := fun q x v => (C q.1.1 x.1).rationalEval (D q.1.1) (fun m => v (q.1.2, m)) = (C q.1.1 x.1).rationalEval q.2 x.2) hb
      fun q x a v he2 => by rw [he2 q.1.2]
  exact UniformlyDefinable.congr (he.pull (regroupHom Γ C W D)) fun _ _ => Iff.rfl

theorem definable_exists_of_bounded_witness (hC : UniformlyFilteredDefinable Γ C) {W : Γ.P → Type} {R : ∀ π x, (W π → (C π x).K) → Prop} (e : Γ.P → ℕ) (heShift : ShiftChainCondition e)
    (hb : ∀ π x f, R π x f → ∃ f', (∀ w, functionDegree ℂ (f' w) ≤ e π) ∧ R π x f')
    (hPullback14 : ∀ (Γ' : GaussianRayAgreement) (ρ : Hom Γ' Γ) f, uniformlyDefinableFunctions Γ' (ρ.pullback5 C) (fun π => W (ρ.par π)) f →
      UniformlyDefinable Γ' fun π x => R (ρ.par π) (ρ.pt x) (f π x)) : UniformlyDefinable Γ fun π x => ∃ f, R π x f := by
  obtain ⟨n, hnSpec, hn⟩ := hC.1
  obtain ⟨D, hShiftChain7, hDBound⟩ : ∃ D : Γ.P → ℕ, ShiftChainCondition D ∧ ∀ π k, k ≤ e π → k + (n π + 1) ^ 2 ≤ D π :=
    ⟨_, heShift.add ((hnSpec.add (ShiftChainCondition.const 1)).pow (ShiftChainCondition.const 2)), fun π k hk => Nat.add_le_add_right hk _⟩
  have h1 : UniformlyDefinable (Γ.adjoinCoordinates fun π => W π × B) fun π x => ∃ a, gradedRep C W D π x.1 a x.2 :=
    UniformlyDefinable.congr (hD.pure fun _ => True) fun π x => iff_true_intro
      ⟨⟨⟨fun w => (C π x.1).rationalEval (D π) fun m => x.2 (w, m), fun _ => ⟨_, rfl⟩⟩⟩, fun _ => rfl⟩
  have h2 : UniformlyDefinable (extGraded Γ C W D) fun π x => R π x.1 x.2.down.1 :=
    hPullback14 (extGraded Γ C W D) (Hom.extProj Γ (StructuralData C W D) (fun π => W π × B) (gradedRep C W D) (exists_gradedRep C W D))
      (fun _ x => x.2.down.1) (gradedFamily_definable hD hT hP hR hC hShiftChain7)
  refine UniformlyDefinable.congr (hD.existsFiber (Γ := Γ) (Y := StructuralData C W D) (W := fun π => W π × B) (r := gradedRep C W D)
    (h := exists_gradedRep C W D) (R := fun π x a => R π x a.down.1) h1 h2) fun π x =>
    ⟨fun ⟨f, hf⟩ => ?_, fun ⟨a, ha⟩ => ⟨_, ha⟩⟩
  obtain ⟨f', hf', hr⟩ := hb π x f hf
  exact ⟨⟨⟨f', fun w => (hR _ _ (hn π x)).2 _ _ (hDBound π _ (hf' w))⟩⟩, hr⟩

end
end GradedExistence
end ArithmeticCore.Vojta
