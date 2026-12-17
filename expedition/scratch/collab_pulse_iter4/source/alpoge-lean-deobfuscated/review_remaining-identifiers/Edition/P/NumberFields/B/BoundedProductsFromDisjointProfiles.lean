/- Reading edition
Combines a geodesic profile with zero error and an entropy cost family on disjoint
coordinates to obtain a joint profile and establish bounded product expansion.
-/

import P.NumberFields.B.BoundedSlopeProofDependencies
import P.NumberFields.A.AdmissibleValueContextInequalitiesPart3
import P.Arithmetic.W.WittCoordinateLawAssembly
import P.Auxiliary.L.LocalLawsAndBoxCouplings

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels
open ArithmeticCore.E (IntegerObservable JointLawApproximation HasEntropyCost)
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

private theorem isGeodesicProfile_of_hasEntropyCost {β : Type} [Fintype β] {V : β → IntegerObservable} {w : β → ℝ} {I : Finset CoordSlot}
    (h : HasEntropyCost V w I) : JointLawApproximation V w 0 :=
  ⟨fun b => ⟨I, h.1 b⟩, le_of_eq (by rw [h.2, total_variation_self])⟩

private theorem geodesic_profile_sum_of_disjoint {α β : Type} [Fintype α] [Fintype β] {U : α → IntegerObservable} {V : β → IntegerObservable} {u : α → ℝ} {v : β → ℝ}
    {I I' : Finset CoordSlot} (hU : JointLawApproximation U u 0) (hDepends11 : ∀ a, DependsOn (U a) (I : Set CoordSlot)) (hV : HasEntropyCost V v I')
    (hDisjoint7 : Disjoint I I') : JointLawApproximation (Sum.elim U V) (Sum.elim u v) 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, hCoordLaw, -⟩ := ArithmeticCore.E.witt_coordinate_laws
  simpa using hCoordLaw U u 0 0 V (fun _ _ => 0) v (fun _ => 0) I I' hV hDisjoint7 (fun _ _ _ _ => rfl) hDepends11 hU
    (fun _ => le_rfl) (by simp [AuxiliaryTheory.PrimeCoordinates.prob])

theorem bounded_product_expansion_exists : BoundedProductExpansionReduction := by
  intro initialInput hStepStage hBaseStage replicate A n ι _ _ K dep τ hDerivAux hKey
  obtain ⟨hFirstLaw, -, -, -, -, -, -, existsDisjointBox, -⟩ := ArithmeticCore.E.witt_coordinate_laws
  have hBase := initialInput K dep τ hDerivAux.num hKey
  obtain ⟨halfSupport, I₀, -, hSumAux⟩ := existsDisjointBox (∅ : Finset CoordSlot) (K.flipFirstBlock (budget K dep τ))
  obtain ⟨famLeft, I₁, d₁, hYAux⟩ := existsDisjointBox I₀ fun x : DigitLayerIndex K dep => K.flipFirstBlock (budget K dep τ) (.inl x, ∅)
  obtain ⟨famRight, I₂, d₂, hZAux⟩ := existsDisjointBox (I₀ ∪ I₁) fun x : IsPlaneNorm dep => K.flipFirstBlock (budget K dep τ) (.inr x, ∅)
  have left : ∀ {V : IntegerObservable} {I : Finset CoordSlot} (J : Finset CoordSlot), DependsOn V (I : Set CoordSlot) →
      DependsOn V ((I ∪ J : Finset CoordSlot) : Set CoordSlot) := fun _ h => h.mono (Finset.coe_subset.2 Finset.subset_union_left)
  have right : ∀ {V : IntegerObservable} (I : Finset CoordSlot) {J : Finset CoordSlot}, DependsOn V (J : Set CoordSlot) →
      DependsOn V ((I ∪ J : Finset CoordSlot) : Set CoordSlot) := fun _ _ h => h.mono (Finset.coe_subset.2 Finset.subset_union_right)
  have hComb := geodesic_profile_sum_of_disjoint (geodesic_profile_sum_of_disjoint (isGeodesicProfile_of_hasEntropyCost hSumAux) hSumAux.1 hYAux d₁)
    (Sum.rec (fun l => left I₁ (hSumAux.1 l)) fun x => right I₀ (hYAux.1 x)) hZAux d₂
  let e : LayeredIndex K dep × K.C → (LayeredIndex K dep × K.C ⊕ DigitLayerIndex K dep) ⊕ IsPlaneNorm dep := fun l =>
    if l.2 = ∅ then Sum.map Sum.inr id l.1 else .inl (.inl l)
  have he : Function.Injective e := Function.LeftInverse.injective
    (g := Sum.elim (Sum.elim id fun x => (.inl x, ∅)) fun x => (.inr x, ∅)) (by
      rintro ⟨x | x, c⟩ <;> by_cases hc : c = ∅ <;> simp [e, hc])
  obtain ⟨Z, hZDef⟩ : ∃ Z, Z = Sum.elim (Sum.elim halfSupport famLeft) famRight ∘ e := ⟨_, rfl⟩
  have hZProfile : JointLawApproximation Z (K.flipFirstBlock (budget K dep τ)) 0 := by
    convert hFirstLaw _ _ _ hComb ⟨e, he⟩ using 1
    funext ⟨x, c⟩
    rcases x with x | x <;> by_cases hc : c = ∅ <;> simp [e, hc]
  have hDepI0 : ∀ x c, c ≠ ∅ → DependsOn (Z (x, c)) (I₀ : Set CoordSlot) := fun x c hc => by simpa [hZDef, e, hc] using hSumAux.1 (x, c)
  have hDepI1 : ∀ x, DependsOn (Z (.inl x, ∅)) (I₁ : Set CoordSlot) := fun x => by simpa [hZDef, e] using hYAux.1 x
  have hDepI2 : ∀ x, DependsOn (Z (.inr x, ∅)) (I₂ : Set CoordSlot) := fun x => by simpa [hZDef, e] using hZAux.1 x
  have hProfileInl : JointLawApproximation (Z ∘ Prod.map Sum.inl id) (K.flipFirstBlock (budget K dep τ ∘ Sum.inl)) 0 :=
    hFirstLaw _ _ _ hZProfile ⟨Prod.map Sum.inl id, Sum.inl_injective.prodMap Function.injective_id⟩
  have hProfileBase : JointLawApproximation (Z ∘ Prod.map (base_proof K dep τ) id) (K.flipFirstBlock (budget K dep τ ∘ base_proof K dep τ)) 0 :=
    hFirstLaw _ _ _ hZProfile ⟨Prod.map (base_proof K dep τ) id, hBase.injective9.prodMap Function.injective_id⟩
  obtain ⟨y₀, -, hy₀, -⟩ := hStepStage K hDerivAux (Z ∘ Prod.map Sum.inl id) (budget K dep τ ∘ Sum.inl) (activeLayerWeight K dep τ)
    hProfileInl (fun x => (hBase.size (.inl x)).1) hBase.card.2.1 hBase.sum.1
  obtain ⟨yp, hYp2, hyp, -⟩ := hStepStage K hDerivAux Z (budget K dep τ) (action2 K dep τ) hZProfile
    (fun x => (hBase.size x).1) hBase.card.1 hBase.sum.2.1
  have hIntBound : ∀ α : IsPlaneNorm dep, K.Size2 (IndexIntegrality.int α) ((budget K dep τ ∘ base_proof K dep τ) α) := fun α => by
    rw [← hBase.kind.2 α]
    exact (hBase.size _).1
  choose Θ hΘ using fun ω => hStepStage K hDerivAux (Z ∘ Prod.map (base_proof K dep τ) id) (budget K dep τ ∘ base_proof K dep τ)
    (exceptionRateNNReal K dep τ ω) hProfileBase hIntBound hBase.card.2.2 (hBase.sum.2.2 ω)
  have ha0 : ∀ x : LayeredIndex K dep × Fin n, x.1 ∉ Set.range Sum.inl → prodA K dep τ x = 0 := by
    rintro ⟨x | x, j⟩ h
    · exact absurd ⟨x, rfl⟩ h
    · rfl
  have hZBound : K.WittRepresentable Z (K.indexedBlockRow _) (prodA K dep τ) y₀ (K.invLogPow 60) 100 1 :=
    hBaseStage K hDerivAux.num Sum.inl Z _ _ _ _ _ _ hZProfile.1 Sum.inl_injective (fun _ => rfl)
      (fun _ _ => rfl) ha0 hy₀
  obtain ⟨U, h, hUProp, hU⟩ := replicate K hDerivAux.num Z (budget K dep τ) I₀ (I₁ ∪ I₂) (prodA K dep τ) y₀ hZProfile hBase.card.1
    (Finset.disjoint_union_right.2 ⟨d₁, (Finset.disjoint_union_left.1 d₂).1⟩) hDepI0
    (Sum.rec (fun x => left I₂ (hDepI1 x)) fun x => right I₁ (hDepI2 x)) hZBound
  exact ⟨{
    I₀ := I₀
    I := I₀ ∪ I₁
    I' := I₂
    Z := Z
    y₀ := y₀
    yp := yp
    Θ := Θ
    U := U
    h := h
    hDisjoint7 := d₂
    hBasis16 := fun x c => if hc : c = ∅ then hc ▸ right I₀ (hDepI1 x) else left I₁ (hDepI0 _ c hc)
    hFinrankEq7 := hDepI2
    side := ⟨Finset.subset_union_left, hDepI0, hUProp⟩
    hCoordFamily := hZProfile
    hFrameFixed2 := hProfileBase
    hBase45 := hy₀
    extension9 := hZBound
    hYp := ⟨hYp2, hyp⟩
    thetaProp := fun ω => (hΘ ω).2.1
    consistency := fun ω => hBaseStage K hDerivAux.num (base_proof K dep τ) Z _ _ _ _ _ _ hZProfile.1 hBase.injective9
      hBase.kind.2 (hBase.weightSpec3 ω).1 (hBase.weightSpec3 ω).2 (hΘ ω).2.1
    replicate2 := hU }⟩

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
