/- Reading edition
Derives a geodesic profile with zero error from an entropy cost condition and propagates a
uniform lower bound on weights to establish bounded product expansion.
-/

import P.NumberFields.P.ProofStepStatementRegistryPart2
import P.NumberFields.A.AdmissibleValueContextInequalitiesPart4
import P.Arithmetic.W.WittCoordinateLawAssemblyPart3
import P.Auxiliary.T.TotalVariationAndBoxLawLemmas

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels
open ArithmeticCore.E (IntegerObservable JointLawApproximation HasEntropyCost)
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

private theorem isGeodesicProfile_of_hasEntropyCost {β : Type} [Fintype β] {V : β → IntegerObservable} {w : β → ℝ} {I : Finset CoordSlot}
    (h : HasEntropyCost V w I) : JointLawApproximation V w 0 :=
  ⟨fun b => ⟨I, h.1 b⟩, le_of_eq (by rw [h.2, total_variation_self])⟩

private theorem threshold_le_combined_weight {A : LocalExpansionData} {n : ℕ} {K : ValueContext A n} (hK : K.Admissible6) {σ : Type} {z : σ → ℝ}
    (hz : ∀ α, K.hXAux ≤ z α) (l : σ × K.C) : K.hXAux ≤ K.flipFirstBlock z l := by
  have hI : (l.2.card : ℝ) ≤ K.r := by
    exact_mod_cast (Finset.card_le_univ l.2).trans_eq (Fintype.card_fin _)
  have hoff : 0 ≤ freeCoordinateCost K.x l.2 :=
    mul_nonneg (mul_nonneg zero_le_two hK.xs2.2.2.2.2.2) (sub_nonneg.2 hI)
  exact (hz l.1).trans (le_add_of_nonneg_right hoff)

theorem bounded_product_expansion_exists : BoundedProductExpansionReduction := by
  intro initialInput hStepStage hBaseStage replicate A n ι _ _ K dep τ hDerivAux hKey
  obtain ⟨hEmbedBound, -, -, -, -, -, -, hDisjointBoxes, hBoxCombine, -⟩ := ArithmeticCore.E.witt_coordinate_laws
  have hInitial := initialInput K dep τ hDerivAux.num hKey
  obtain ⟨firstBox, I₁, -, hFirstBox⟩ := hDisjointBoxes (∅ : Finset CoordSlot) (K.flipFirstBlock (budget K dep ∘ Sum.inl))
  obtain ⟨secondBox, I₂, hdisj, hSecondBox⟩ := hDisjointBoxes I₁ (K.flipFirstBlock (budget K dep ∘ Sum.inr))
  have hCombined := hBoxCombine firstBox (K.flipFirstBlock (budget K dep ∘ Sum.inl)) 0 0 secondBox (fun _ _ => 0)
    (K.flipFirstBlock (budget K dep ∘ Sum.inr)) (fun _ => 0) I₁ I₂ hSecondBox hdisj (by intro b x y h; rfl) hFirstBox.1
    (isGeodesicProfile_of_hasEntropyCost hFirstBox) (fun _ => le_rfl) (by simp [AuxiliaryTheory.PrimeCoordinates.prob])
  set Z : LayeredIndex K dep × K.C → IntegerObservable := Sum.elim firstBox secondBox ∘ Equiv.sumProdDistrib _ _ _ with hDataZ
  have hGeodesic2 : JointLawApproximation Z (K.flipFirstBlock (budget K dep)) 0 := by
    have := hEmbedBound _ _ _ hCombined (Equiv.sumProdDistrib (DigitLayerIndex K dep) (IsPlaneNorm dep) K.C).toEmbedding
    convert this using 1
    · funext l ω
      rcases l with ⟨x | x, c⟩ <;> simp [hDataZ]
    · funext l
      rcases l with ⟨x | x, c⟩ <;> rfl
    · simp
  have hGeodesicLeft : JointLawApproximation (Z ∘ Prod.map Sum.inl id) (K.flipFirstBlock (budget K dep ∘ Sum.inl)) 0 :=
    hEmbedBound _ _ _ hGeodesic2 ⟨Prod.map Sum.inl id, Sum.inl_injective.prodMap Function.injective_id⟩
  have hGeodesicTau : JointLawApproximation (Z ∘ Prod.map (base_proof K dep τ) id) (K.flipFirstBlock (budget K dep ∘ base_proof K dep τ)) 0 :=
    hEmbedBound _ _ _ hGeodesic2 ⟨Prod.map (base_proof K dep τ) id, hInitial.injective9.prodMap Function.injective_id⟩
  obtain ⟨y₀, -, hy₀, -⟩ := hStepStage K hDerivAux (Z ∘ Prod.map Sum.inl id) (budget K dep ∘ Sum.inl) (activeLayerWeight K dep τ)
    hGeodesicLeft (fun x => (hInitial.size (.inl x)).1) hInitial.card.2.1 hInitial.sum.1
  obtain ⟨yp, hYpSpec, hyp, -⟩ := hStepStage K hDerivAux Z (budget K dep) (action2 K dep τ) hGeodesic2
    (fun x => (hInitial.size x).1) hInitial.card.1 hInitial.sum.2.1
  have hIntAtom : ∀ α : IsPlaneNorm dep, K.Size2 (IndexIntegrality.int α) ((budget K dep ∘ base_proof K dep τ) α) := fun α => by
    rw [← hInitial.kind.2 α]
    exact (hInitial.size _).1
  choose Θ hΘ using fun ω => hStepStage K hDerivAux (Z ∘ Prod.map (base_proof K dep τ) id) (budget K dep ∘ base_proof K dep τ)
    (exceptionRateNNReal K dep τ ω) hGeodesicTau hIntAtom hInitial.card.2.2 (hInitial.sum.2.2 ω)
  have ha0 : ∀ x : LayeredIndex K dep × Fin n, x.1 ∉ Set.range Sum.inl → prodA K dep τ x = 0 := by
    rintro ⟨x | x, j⟩ h
    · exact absurd ⟨x, rfl⟩ h
    · rfl
  have hZBound : K.WittRepresentable Z (K.indexedBlockRow _) (prodA K dep τ) y₀ (K.invLogPow 60) 100 1 :=
    hBaseStage K hDerivAux.num Sum.inl Z _ _ _ _ _ _ hGeodesic2.1 Sum.inl_injective (fun _ => rfl)
      (fun _ _ => rfl) ha0 hy₀
  have hcard : Fintype.card (LayeredIndex K dep × K.C) ≤ K.Q ^ 15 * 2 ^ K.r := by
    rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin]
    exact Nat.mul_le_mul_right _ hInitial.card.1
  obtain ⟨U, h, hU⟩ := replicate K hDerivAux.num Z (K.flipFirstBlock (budget K dep)) (K.indexedBlockRow _) (prodA K dep τ) y₀ hGeodesic2
    (threshold_le_combined_weight hDerivAux.num fun x => (hInitial.size x).2) hcard hZBound
  exact ⟨{
    I := I₁
    I' := I₂
    Z := Z
    y₀ := y₀
    yp := yp
    Θ := Θ
    U := U
    h := h
    hDisjoint7 := hdisj
    hBasis16 := fun x c => hFirstBox.1 (x, c)
    hFinrankEq7 := fun x c => hSecondBox.1 (x, c)
    hCoordFamily := hGeodesic2
    hFrameFixed2 := hGeodesicTau
    hBase45 := hy₀
    extension9 := hZBound
    hYp := ⟨hYpSpec, hyp⟩
    thetaProp := fun ω => (hΘ ω).2.1
    consistency := fun ω => hBaseStage K hDerivAux.num (base_proof K dep τ) Z _ _ _ _ _ _ hGeodesic2.1 hInitial.injective9
      hInitial.kind.2 (hInitial.weightSpec3 ω).1 (hInitial.weightSpec3 ω).2 (hΘ ω).2.1
    replicate2 := hU }⟩

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
