/- Reading edition
Shows lifted residue rows are independent of the base variables and mutually independent,
and that reduction at a prime commutes with mixing rows plus the top element for good
configurations.
-/

module

public import P.AuxiliaryBounds.G.GoodConfigurationDefinitions
public import P.AuxiliaryBounds.N.NumberFieldExtensionLatticeData
public import P.AuxiliaryBounds.F.FiltrationReductionOrthogonality
public import P.AuxiliaryBounds.P.PathApproximationScalingBounds
public import P.AuxiliaryBounds.M.MixedRowEntropyAndStabilizers
public import P.ZeroEstimates.I.IntegerLiftResidueFibers
public import P.AuxiliaryBounds.B.BalancedMapsAndIndependence
public import P.AuxiliaryBounds.C.CenteredPartitionsAndIndependentGram
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
public import P.PrimeCoordinates.C.CoordinateBlocksAndIndependentCopies

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal

namespace ZeroEstimates.Field.Quantitative2.LowerBound.GlobalEstimates.MixRowsIndependence
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound ZeroEstimates.Field.Quantitative2.LowerBound.GlobalEstimates

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem firstMoment_mixRows {K : Type} [Field K] (V : EquivariantModel K) {ι : Type} [Fintype ι] {Γ : ι → Type}
    {Z : ∀ j, SampleDomain → Γ j} (hL : ∀ j, Loc (Z j)) (t : ι → ℝ≥0) : (mixRows V Z t).mean2 = 0 := by
  have key : ∀ l : List V.M.F, (∀ x ∈ l, x.mean2 = 0) → (l.foldr (· ⊞₂ ·) 0).mean2 = 0 := by
    intro l
    induction l with
    | nil => intro _; simpa using Filtration2.first_moment_eq_zero2
    | cons x l ih =>
      intro h
      rw [List.foldr_cons, Filtration2.degree_box, h x List.mem_cons_self,
        ih fun z hz => h z (List.mem_cons_of_mem _ hz), add_zero]
  unfold mixRows coneSum
  apply key
  intro x hx
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
  rw [Filtration2.degree_smul, ZeroEstimates.firstMoment_partitionElement V (hL j), mul_zero]

theorem residue_lift_indep_and_mutual (w : Setup2 L) (p : Place2 L) {κ : Type} [Fintype κ] [DecidableEq κ] {ν : Type} [Fintype ν]
    [DecidableEq ν] {AlgNumbers : ν → ℕ} [∀ γ, NeZero (AlgNumbers γ)] {X : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ)} {ω : ℕ} [NeZero ω]
    {W : κ → SampleDomain → ResidueVector w.D ω} (hNondeg24 : Uniform2 (fun o => ((fun γ => X γ o), (fun α => W α o))))
    (hP : underlyingPrime p ∣ ω) (s : (∀ γ, ResidueVector w.D (AlgNumbers γ)) → κ → 𝓞 L) :
    Indep (fun o α => p.1.ι (s (fun γ => X γ o) α) + residueLiftMap p (W α) o) (fun o γ => X γ o) ∧
      mutuallyIndep (fun α o => p.1.ι (s (fun γ => X γ o) α) + residueLiftMap p (W α) o) := by
  obtain ⟨R, _, e, he⟩ := ZeroEstimates.Field.IntegerLiftResidues.exists_equiv_quotient_prod (w.galoisConjugateBasis 1) p.1.ι hP
  classical
  letI : Fintype (𝓞 L ⧸ RingHom.ker p.1.ι) := Fintype.ofSurjective (fun x => (e x).1) fun c => by
    obtain ⟨x, hx⟩ := e.surjective (c, (e 0).2)
    exact ⟨x, by simp only [hx]⟩
  obtain ⟨-, hW, hWIndep⟩ := nondegenerate_pair_iff.1 hNondeg24
  have hE : Uniform2 fun o => (Equiv.piCongrRight fun _ : κ => e) (fun α => W α o) :=
    AuxiliaryTheory.PrimeCoordinates.Locality.nondegenerate_comp_equiv hW _
  have hIndepEW : Indep (fun o => (Equiv.piCongrRight fun _ : κ => e) (fun α => W α o)) (fun o γ => X γ o) :=
    hWIndep.symm.mono (fun o o' h => by simp only [h]) (AuxiliaryTheory.PrimeCoordinates.Locality.factors_through_self _)
  have hS := Indep.shearMatrix hE hIndepEW fun x => Equiv.piCongrRight fun α =>
    Equiv.prodCongr (Equiv.addLeft (Ideal.Quotient.mk (RingHom.ker p.1.ι) (s x α))) (Equiv.refl R)
  have key : ∀ o α, p.1.ι (s (fun γ => X γ o) α) + residueLiftMap p (W α) o = RingHom.kerLift p.1.ι
      ((Equiv.piCongrRight fun α => Equiv.prodCongr (Equiv.addLeft (Ideal.Quotient.mk (RingHom.ker p.1.ι)
        (s (fun γ => X γ o) α))) (Equiv.refl R)) ((Equiv.piCongrRight fun _ : κ => e) (fun α => W α o)) α).1 := by
    intro o α
    show _ = RingHom.kerLift p.1.ι (Ideal.Quotient.mk _ (s (fun γ => X γ o) α) + (e (W α o)).1)
    rw [he, map_add, RingHom.kerLift_mk, RingHom.kerLift_mk]
    first | rfl | simp [residueLiftMap, Setup2.galoisIntegerLift]
  refine ⟨hS.2.mono (fun o o' h => funext fun α => by
    rw [key o α, key o' α]
    exact congrArg (fun v => RingHom.kerLift p.1.ι (v α).1) h)
    (AuxiliaryTheory.PrimeCoordinates.Locality.factors_through_self _), ?_⟩
  have hF := (nondegenerate_family_iff.1 hS.1).2
  have hc := mutuallyIndep_comp hF fun _ z => RingHom.kerLift p.1.ι z.1
  convert hc using 1
  funext α o
  exact key o α

theorem reduce_mix_rows_add_top {w : Setup2 L} {c cF : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {cardBound : ℝ} {σ : L ≃ₐ[ℚ] L} {p : Place2 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : PrimePowerSetup w c cF sc g cardBound σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {AlgNumbers : ν → ℕ} [∀ γ, NeZero (AlgNumbers γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {tolerance2 : ℝ}
    {Λ : w.StructuralData sc ν AlgNumbers a tolerance2} {X : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → SampleDomain → ResidueVector w.D ω} (hG : GoodConfiguration K AlgNumbers a Λ X pos ω W) {blockX : SignedDigitExpansion} (hBX : blockX.Is (fun o α => X (pos α) o))
    (t : κ → ℝ≥0) (Y : κ → SampleDomain → algClosureZMod p.1.P)
    (hY : Y = (fun α o => residueLiftMap p (X (pos α)) o + residueLiftMap p (W α) o) ∨ Y = fun α => residueLiftMap p (W α)) :
    w.toLocalExpansionData.restrictValue p (mixRows w.W Y t ⊞₂ blockX.top w.W) = mixRows (w.A.res p.1.P) Y t ⊞₂ blockX.top (w.A.res p.1.P) := by
  have hIndepLoc : Indep (fun o α => Y α o) (fun o γ => X γ o) ∧ mutuallyIndep Y := by
    rcases hY with rfl | rfl
    · have := residue_lift_indep_and_mutual w p hG.nondegeneratePair hG.dvd fun x α => lift2 (w.galoisConjugateBasis 1) (x (pos α))
      simpa only [residueLiftMap, Setup2.galoisIntegerLift] using this
    · have := residue_lift_indep_and_mutual w p hG.nondegeneratePair hG.dvd fun _ _ => 0
      simpa only [map_zero, zero_add] using this
  obtain ⟨hI, hF⟩ := hIndepLoc
  have hLocY : ∀ α, Loc (Y α) := hF.1
  have hIndepPos : Indep (fun o α => Y α o) (fun o α => X (pos α) o) :=
    hI.mono (AuxiliaryTheory.PrimeCoordinates.Locality.factors_through_self _) fun o o' h => funext fun α => by
      simp only [congrFun h (pos α)]
  have htop : blockX.top w.W = partitionValue w.W (fun o α => X (pos α) o) := by
    unfold SignedDigitExpansion.top partitionValue
    rw [hBX]
  have hTopEq : blockX.top (w.A.res p.1.P) = partitionValue (w.A.res p.1.P) (fun o α => X (pos α) o) := by
    unfold SignedDigitExpansion.top partitionValue
    rw [hBX]
  rw [htop, hTopEq, PositionwiseLiftCorrection.reduceFiltration_boxAdd_of_indep w p (ZeroEstimates.Field.Quantitative2.admissibleDefect.mixRows_fixedByStabilizer w.toLocalExpansionData Y t hLocY)
    (firstMoment_mixRows w.W hLocY t) hIndepPos hBX.compare_of_coordinate_dependence, ZeroEstimates.Field.Quantitative2.reduceFiltration_mixRows (w := w) p hF hLocY t]

end ZeroEstimates.Field.Quantitative2.LowerBound.GlobalEstimates.MixRowsIndependence

namespace ZeroEstimates.Field.Quantitative2.LowerBound.GlobalEstimates.ReductionOfMixedRows
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound ZeroEstimates.Field.Quantitative2.LowerBound.GlobalEstimates

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem reduce_mix_rows_add_top {w : Setup2 L} {c cF : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {cardBound : ℝ} {σ : L ≃ₐ[ℚ] L} {p : Place2 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : PrimePowerSetup w c cF sc g cardBound σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {AlgNumbers : ν → ℕ} [∀ γ, NeZero (AlgNumbers γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {tolerance2 : ℝ}
    {Λ : w.StructuralData sc ν AlgNumbers a tolerance2} {X : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → SampleDomain → ResidueVector w.D ω} (hG : GoodConfiguration K AlgNumbers a Λ X pos ω W) {blockX : SignedDigitExpansion} (hBX : blockX.Is (fun o α => X (pos α) o)) (t : κ → ℝ≥0)
    (Y : κ → SampleDomain → algClosureZMod p.1.P)
    (hY : Y = (fun α o => residueLiftMap p (X (pos α)) o + residueLiftMap p (W α) o) ∨ Y = fun α => residueLiftMap p (W α)) :
    w.toLocalExpansionData.restrictValue p (mixRows w.W Y t ⊞₂ blockX.top w.W) = mixRows (w.A.res p.1.P) Y t ⊞₂ blockX.top (w.A.res p.1.P) :=
  MixRowsIndependence.reduce_mix_rows_add_top hG hBX t Y hY

end ZeroEstimates.Field.Quantitative2.LowerBound.GlobalEstimates.ReductionOfMixedRows
