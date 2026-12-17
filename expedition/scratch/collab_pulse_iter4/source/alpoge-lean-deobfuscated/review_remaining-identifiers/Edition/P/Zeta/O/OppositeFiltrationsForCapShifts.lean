/- Reading edition
Constructs a signed digit expansion with opposite reduced filtrations whose top filtration
decomposes using the tail partition and each shifted pair.
-/

module

public import P.Zeta.S.SmallDigitCapData
public import P.Zeta.H.HeightTransferSiteReductionLaws

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ZetaTheory.SmallDigitFold.CapShiftDecomposition
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : Setup2 L} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {bound12 indexType2 : Type} [Fintype bound12] [DecidableEq bound12] [Fintype indexType2] [DecidableEq indexType2] {N : ℕ} [NeZero N]
  {AlgNumbers : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgNumbers γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : PermutingSymmetry w.toExt} {p : Place2 L}
  {S : ImportedHeightTransferSite w.toLocalExpansionData cp p}

theorem exists_opposite_expansion_for_shifts (D : SphereCapData w sc g c σ₀ bound12 indexType2 N AlgNumbers C S) :
    ∃ B : SignedDigitExpansion, B.Is (fun o => (D.transfer16.X o, D.transfer16.T₀ o, D.Y o)) ∧
      Filtration2.IsOpposite (S.reduce2 (B.top w.W)) (S.reduce2 (B.neg2 w.W)) ∧
      ∀ v, D.stepFiber D.Y ⊞₂ D.stepFiber (fun o => (D.shiftedX v o, D.transfer16.T₀ o)) = S.reduce2 (B.top w.W) := by
  classical
  have hDataProperty := D.transfer16.exists_uniform_multiplier_of_lifts
  have hE : Uniform2 (pair2 (fun o => (D.transfer16.X o, D.transfer16.T₀ o)) D.transfer16.T₁) :=
    Locality.nondegenerate_comp_equiv hDataProperty (Equiv.prodAssoc (ResidueVector w.D N) bound12 indexType2).symm
  obtain ⟨hNondegXTZero, -, hind⟩ := nondegenerate_pair_iff.1 hE
  have hNondegY : Uniform2 D.Y := D.transfer16.uniformBound2 (.inr ())
  have hIndepPairY : AuxiliaryTheory.PrimeCoordinates.Indep (fun o => (D.transfer16.X o, D.transfer16.T₀ o)) D.Y :=
    hind.mono (fun _ _ h => h) (D.transfer16.factorsThrough ())
  have hP : Uniform2 (pair2 (fun o => (D.transfer16.X o, D.transfer16.T₀ o)) D.Y) := nondegenerate_pair_iff.2 ⟨hNondegXTZero, hNondegY, hIndepPairY⟩
  have hT : Uniform2 fun o => (D.transfer16.X o, D.transfer16.T₀ o, D.Y o) :=
    Locality.nondegenerate_comp_equiv hP (Equiv.prodAssoc (ResidueVector w.D N) bound12 (ResidueVector w.D (AlgNumbers (.inr ()))))
  obtain ⟨B, hB, -⟩ := Uniform2.exists_representative_of_blocks hT (FiniteProbability.indep_const_unit hT.1)
  refine ⟨B, hB, ?_, ?_⟩
  · simpa only [one_smul] using ZetaTheory.ImportedHeightTransferSite.is_opposite_reduce_smul_top_neg S B 1
  · intro v
    let e : ResidueVector w.D (AlgNumbers (.inr ())) → (ResidueVector w.D N × bound12) ≃ (ResidueVector w.D N × bound12) := fun y =>
      (Equiv.addRight (coordReduce (w.galoisConjugateBasis 1) N (D.ul v * lift2 (w.galoisConjugateBasis 1) y))).prodCongr (Equiv.refl bound12)
    obtain ⟨hNondegV, hIndepVY⟩ := Indep.shearMatrix hNondegXTZero hIndepPairY e
    have hV : (fun o => e (D.Y o) (D.transfer16.X o, D.transfer16.T₀ o)) = fun o => (D.shiftedX v o, D.transfer16.T₀ o) := by
      funext o
      simp [e, SphereCapData.shiftedX, Setup2.shiftByIntegralVector, shiftByElement]
    rw [hV] at hNondegV hIndepVY
    have hNondegPairYV : Uniform2 (pair2 D.Y fun o => (D.shiftedX v o, D.transfer16.T₀ o)) := nondegenerate_pair_iff.2 ⟨hNondegY, hNondegV, hIndepVY.symm⟩
    rw [← (ZetaTheory.ImportedHeightTransferSite.reduced_pair_eq_boxAdd_and_gram_zero S hNondegPairYV).1]
    show S.reduce2 (partitionValue w.toLocalExpansionData.W _) = S.reduce2 (B.top w.W)
    rw [SignedDigitExpansion.Is.top hB]
    congr 1
    apply partitionElement_eq_of_refines
    · intro o o' h
      simp only [Prod.mk.injEq] at h
      obtain ⟨hX, h0, hY⟩ := h
      simp only [pair2, Prod.mk.injEq]
      refine ⟨hY, ?_, h0⟩
      simp only [SphereCapData.shiftedX, Setup2.shiftByIntegralVector, Setup2.galoisIntegerLift, shiftByElement, hX, hY]
    · intro o o' h
      simp only [pair2, Prod.mk.injEq] at h
      obtain ⟨hY, hX, h0⟩ := h
      refine Prod.ext ?_ (Prod.ext h0 hY)
      simp only [SphereCapData.shiftedX, Setup2.shiftByIntegralVector, Setup2.galoisIntegerLift, shiftByElement, hY] at hX
      exact (add_right_cancel hX : D.transfer16.X o = D.transfer16.X o')

end ZetaTheory.SmallDigitFold.CapShiftDecomposition
