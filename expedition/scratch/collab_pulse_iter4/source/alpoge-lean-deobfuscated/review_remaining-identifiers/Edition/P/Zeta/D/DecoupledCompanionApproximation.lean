/- Reading edition
Constructs for each index in a paired setup a level-r residue map jointly nondegenerate
with the shifted lifts and remaining base maps that approximates the level-r companion off
a small set.
-/

module

public import P.Zeta.P.PairedShiftConstructionsAndBudget
public import P.Zeta.P.PairedSetupShiftLiftDecomposition
public import P.Zeta.L.LowDigitResidueCoupling
public import P.PrimeCoordinates.F.FiniteProbabilityRenamingCouplings
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory.PairedSumDecoupling

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_decoupled_companion : ∀ integerShift : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (matrixBlock : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → SampleDomain → ResidueVector E.w.D q) (blockPoints : ι → SampleDomain → ResidueVector E.w.D q'),
      E.HasPairedSetup integerShift matrixBlock m q q' X blockPoints →
    ∀ r : ℕ, E.AdmissibleModulus m r q' → ∀ k : κ, ∃ Ê : SampleDomain → ResidueVector E.w.D (E.P ^ r),
      Uniform2 (fun o => (Ê o, (fun k' => E.shiftByLift matrixBlock X blockPoints k' o), fun b : {b : ι // b ≠ matrixBlock k} => blockPoints b.1 o)) ∧
      prob (fun o => Ê o ≠ E.upper_companion r (X k) o) ≤ E.sc.τ / 8 := by
  intro integerShift
  obtain ⟨c, hc⟩ := ZeroDensityData2.exists_low_digits_coupling (L := L)
  refine ⟨c, ?_⟩
  intro E hE ι κ _ _ _ _ matrixBlock m q q' _ _ X blockPoints hF r hS k
  obtain ⟨hU, hV⟩ := coordinateVectors E matrixBlock m q q' X blockPoints integerShift hF
  have hU' : Uniform2 (fun o => (blockPoints (matrixBlock k) o, ((fun k' => E.shiftByLift matrixBlock X blockPoints k' o),
      fun b : {b : ι // b ≠ matrixBlock k} => blockPoints b.1 o))) := by
    have h1 := AuxiliaryTheory.PrimeCoordinates.Locality.nondegenerate_comp_equiv hU
      ((Equiv.prodCongr (Equiv.piSplitAt (matrixBlock k) fun _ : ι => ResidueVector E.w.D q') (Equiv.refl _)).trans
        ((Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _))))
    exact h1
  obtain ⟨W, hWU, hW⟩ := hc E hE r q' (blockPoints (matrixBlock k))
    (fun o => ((fun k' => E.shiftByLift matrixBlock X blockPoints k' o), fun b : {b : ι // b ≠ matrixBlock k} => blockPoints b.1 o)) hU' hS.2.1
  let G : ((κ → ResidueVector E.w.D q) × ({b : ι // b ≠ matrixBlock k} → ResidueVector E.w.D q')) → ResidueVector E.w.D (E.P ^ r) :=
    fun v => coordReduce (E.w.galoisConjugateBasis 1) (E.P ^ r) (lift2 (E.w.galoisConjugateBasis 1) (v.1 k))
  let e : ResidueVector E.w.D (E.P ^ r) × ((κ → ResidueVector E.w.D q) × ({b : ι // b ≠ matrixBlock k} → ResidueVector E.w.D q')) ≃
      ResidueVector E.w.D (E.P ^ r) × ((κ → ResidueVector E.w.D q) × ({b : ι // b ≠ matrixBlock k} → ResidueVector E.w.D q')) :=
    { toFun := fun p => (p.1 + G p.2, p.2)
      invFun := fun p => (p.1 - G p.2, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  refine ⟨fun o => W o + E.upper_companion r (E.shiftByLift matrixBlock X blockPoints k) o, ?_, ?_⟩
  · exact AuxiliaryTheory.PrimeCoordinates.Locality.nondegenerate_comp_equiv hWU e
  · have hk := (hV k).2.2 r
    have h0 := AuxiliaryTheory.PrimeCoordinates.FiniteProbability.prob_nonneg fun o => W o ≠ E.upper_companion r (blockPoints (matrixBlock k)) o
    have hle := AuxiliaryTheory.PrimeCoordinates.FiniteProbability.event_measure_le_add_of_imp_or (A := fun o => W o + E.upper_companion r (E.shiftByLift matrixBlock X blockPoints k) o ≠ E.upper_companion r (X k) o)
      (B := fun o => W o ≠ E.upper_companion r (blockPoints (matrixBlock k)) o)
      (C := fun o => E.upper_companion r (X k) o ≠ E.upper_companion r (blockPoints (matrixBlock k)) o + E.upper_companion r (E.shiftByLift matrixBlock X blockPoints k) o)
      (fun o hB hC hA => by
        push_neg at hB hC
        exact hA (by rw [hB, hC]))
    linarith

end ZetaTheory.PairedSumDecoupling

end
