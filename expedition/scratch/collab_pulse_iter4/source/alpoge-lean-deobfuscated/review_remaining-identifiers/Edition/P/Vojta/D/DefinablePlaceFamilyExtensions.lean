/- Reading edition
Extends a curve parameter space by families of places represented through functions with
prescribed unique zeros and establishes definability of the resulting place family.
-/

import P.Vojta.D.DefinableUniquePlaceDetection
noncomputable section
namespace ArithmeticCore.Vojta.PlaceFamilyExtensions
open ValuedFunctionFields

abbrev liftedPlaceFamily (Γ : GaussianRayAgreement) (C : ∀ π, Γ.X π → PlaneCurveField) (W : Γ.P → Type) : ∀ π, Γ.X π → Type 1 :=
  fun π x => ULift.{1} (W π → Place5 ℂ (C π x).K)

abbrev placeCoefficientIndex (Γ : GaussianRayAgreement) (W : Γ.P → Type) : Γ.P → Type := fun π => W π × (Bool × ℕ × ℕ)

def prob (Γ : GaussianRayAgreement) (C : ∀ π, Γ.X π → PlaneCurveField) (W : Γ.P → Type) (D : Γ.P → ℕ) :
    ∀ π x, liftedPlaceFamily Γ C W π x → (placeCoefficientIndex Γ W π → ℂ) → Prop :=
  fun π x a y => ∀ w (Q : Place5 ℂ (C π x).K),
    Q.OrderAtLeast3 1 ((C π x).rationalEval (D π) fun m => y (w, m)) ↔ Q = ULift.down a w

theorem exists_place_family_coefficients (fd : frameDifferentialAxiomsHold) (rep : FiltrationDegreeBounds) {Γ : GaussianRayAgreement} {C : ∀ π, Γ.X π → PlaneCurveField}
    {W : Γ.P → Type} {n g : Γ.P → ℕ} (hn : ∀ π x, (C π x).HasBoundedRelation3 (n π))
    (hg : ∀ π x, genus2 ℂ (C π x).K ≤ g π) :
    ∀ π x a, ∃ y, prob Γ C W (fun π => rationalTestDegree (g π) (n π)) π x a y := by
  intro π x a
  have : ∀ w, ∃ coeffFun3 : Bool × ℕ × ℕ → ℂ, ∀ Q : Place5 ℂ (C π x).K,
      Q.OrderAtLeast3 1 ((C π x).rationalEval (rationalTestDegree (g π) (n π)) coeffFun3) ↔ Q = ULift.down a w := by
    intro w
    obtain ⟨f, hfd, hf⟩ := (fd ℂ (C π x).K).single (ULift.down a w)
    obtain ⟨coeffFun3, rfl⟩ := (rep (C π x) (n π) (hn π x)).2 f (rationalTestDegree (g π) (n π))
      (Nat.add_le_add_right (hfd.trans (Nat.add_le_add_right (hg π x) 1)) _)
    exact ⟨coeffFun3, hf⟩
  choose coeffFun3 hyw using this
  exact ⟨fun p => coeffFun3 p.1 p.2, hyw⟩

abbrev placeFamilyExtension (Γ : GaussianRayAgreement) (C : ∀ π, Γ.X π → PlaneCurveField) (W : Γ.P → Type) (D : Γ.P → ℕ)
    (h : ∀ π x a, ∃ y, prob Γ C W D π x a y) : GaussianRayAgreement :=
  Γ.ext (liftedPlaceFamily Γ C W) (placeCoefficientIndex Γ W) (prob Γ C W D) h

abbrev extendByPlaceCoefficients (Γ : GaussianRayAgreement) (C : ∀ π, Γ.X π → PlaneCurveField) (W : Γ.P → Type) (D : Γ.P → ℕ)
    (h : ∀ π x a, ∃ y, prob Γ C W D π x a y) : GaussianRayAgreement :=
  (((Γ.parameterExtension W).withNat).adjoinCoordinates fun _ => Bool × ℕ × ℕ).ext (fun p x => liftedPlaceFamily Γ C W p.1.1 x.1)
    (fun p => placeCoefficientIndex Γ W p.1.1) (fun p x a y => prob Γ C W D p.1.1 x.1 a y) fun p x a => h p.1.1 x.1 a

def reorderPlaceExtension (Γ : GaussianRayAgreement) (C : ∀ π, Γ.X π → PlaneCurveField) (W : Γ.P → Type) (D : Γ.P → ℕ)
    (h : ∀ π x a, ∃ y, prob Γ C W D π x a y) :
    Hom ((((placeFamilyExtension Γ C W D h).parameterExtension W).withNat).adjoinCoordinates fun _ => Bool × ℕ × ℕ) (extendByPlaceCoefficients Γ C W D h) :=
  ⟨fun p => p, ShiftChainCondition.id', fun x => ⟨(x.1.1, x.2), x.1.2⟩,
    fun _ => Sum.elim (Sum.elim (fun v => .inl (.inl v)) .inr) (fun w => .inl (.inr w)),
    fun _ _ _ hy => ⟨⟨hy.1.1, hy.2⟩, hy.1.2⟩⟩

abbrev hG7 (Γ : GaussianRayAgreement) (W : Γ.P → Type) : GaussianRayAgreement := ((Γ.parameterExtension W).withNat).adjoinCoordinates fun _ => Bool × ℕ × ℕ

abbrev liftedPlaceCoefficientIndex (Γ : GaussianRayAgreement) (W : Γ.P → Type) : (hG7 Γ W).P → Type := fun p => placeCoefficientIndex Γ W p.1.1

abbrev hRhoPositive (Γ : GaussianRayAgreement) (W : Γ.P → Type) : Hom ((hG7 Γ W).adjoinCoordinates (liftedPlaceCoefficientIndex Γ W)) Γ :=
  (Hom.adjoinProj _ _).trans ((Hom.adjoinProj _ _).trans ((Hom.natProj _).trans (Hom.sigmaProj Γ W)))

theorem definable_extended_place_family (dl : DefinableLogic) (complexDefinable : DefinableComplexFunctions) (rel : CommonZeroAndDerivativeCriterion) (kl : DefinableFieldArithmetic) {Γ : GaussianRayAgreement}
    {C : ∀ π, Γ.X π → PlaneCurveField} {W : Γ.P → Type} {D : Γ.P → ℕ} (hc : UniformlyFilteredDefinable Γ C) (hShiftChain8 : ShiftChainCondition D)
    (h : ∀ π x a, ∃ y, prob Γ C W D π x a y) :
    uniformlyDefinablePlaces (placeFamilyExtension Γ C W D h) ((Hom.extProj Γ _ _ _ h).pullback5 C) W fun π x => ULift.down x.2 := by
  have E := dl.forallFiber (Γ := hG7 Γ W)
    (Y := fun p x => liftedPlaceFamily Γ C W p.1.1 x.1) (W := liftedPlaceCoefficientIndex Γ W)
    (r := fun p x a y => prob Γ C W D p.1.1 x.1 a y) (h := fun p x a => h p.1.1 x.1 a)
    (R := fun p x a => (ULift.down a p.1.2).OrderAtLeast3 1 ((C p.1.1 x.1).rationalEval p.2 x.2))
    (R' := fun p x y => Z ((C p.1.1 x.1).rationalEval (D p.1.1) fun m => y (p.1.2, m))
      ((C p.1.1 x.1).rationalEval p.2 x.2)) ?_ ?_
  · exact UniformlyDefinable.pull E (reorderPlaceExtension Γ C W D h)
  · have hc0 := hc.pull (hRhoPositive Γ W)
    have hu := kl.el hc0 (hShiftChain8.comp (hRhoPositive Γ W).components2)
      (definableFamily_reindex (V := fun _ => Bool × ℕ × ℕ) (dl.var (liftedPlaceCoefficientIndex Γ W)) fun p m => (p.1.2, m))
    have hWitness := kl.el (D := fun p : (Σ π, W π) × ℕ => p.2) hc0 (ShiftChainCondition.snd ShiftChainCondition.id')
      ((dl.var (Γ := (Γ.parameterExtension W).withNat) fun _ => Bool × ℕ × ℕ).pull (Hom.adjoinProj (hG7 Γ W) (liftedPlaceCoefficientIndex Γ W)))
    exact definable_common_zero dl complexDefinable rel kl hc0 hu hWitness
  · intro p x a y hr
    exact ⟨fun h' => ⟨_, (hr _ _).2 rfl, h'⟩, fun ⟨Q, hQ, hWitness⟩ => (hr _ _).1 hQ ▸ hWitness⟩

end ArithmeticCore.Vojta.PlaceFamilyExtensions
