/- Reading edition
Constructs an invertible lower coordinate shift determined by the remaining coordinates
and bounds its effect on reweighted families using an entropy error.
-/

module

public import P.Zeta.A.ActionReweightingAndCarryDefinitions
public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
public import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
public import P.PrimeCoordinates.R.RationalFiniteDegreeElements
public import P.PrimeCoordinates.N.NondegeneratePairsAndEquivariantFamilies
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
public import P.ZeroEstimates.V.VanishingWeightShiftStability
public import P.ZeroEstimates.I.IndependentDigitFamiliesAndEntropy
public import P.ZeroEstimates.B.BinaryEntropySquareRootEstimates
public import P.ZeroEstimates.L.LevelApproximantSumsAndRenamings

@[expose] public section

open scoped NNReal

noncomputable section

namespace ZetaTheory.WeightedStepFiberCompatibility.ScaledBoxTransfer.SingleLowerShift

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility

section ExtendedIndex
variable {σ Pl Rest : Type} (e : PairDecomposition Pl Rest σ)

theorem symm_lo (π : Pl) : e.symm (e.lo π) = Sum.inl (π, 1) := by
  simp [PairDecomposition.lo]

theorem symm_up (π : Pl) : e.symm (e.up π) = Sum.inl (π, 0) := by
  simp [PairDecomposition.up]

theorem up_not_low (π : Pl) : ¬ e.isLower (e.up π) := by
  rintro ⟨π', h⟩
  have := congrArg e.symm h
  simp [PairDecomposition.lo, PairDecomposition.up] at this

theorem eq_of_lo_eq {π π' : Pl} (h : e.lo π' = e.lo π) : π' = π := by
  have := congrArg e.symm h
  simpa [PairDecomposition.lo] using this

variable {M : σ → ℕ}

theorem translate_lo_apply_lo (c : Pl → ℤ) (b : Box M) (π : Pl) :
    translateSlot e 1 c b (e.lo π) = b (e.lo π) + ((c π : ℤ) : ZMod (M (e.lo π))) := by
  simp [translateSlot, symm_lo]

theorem translate_lo_apply_of_not_low (c : Pl → ℤ) (b : Box M) {α : σ} (hα : ¬ e.isLower α) : translateSlot e 1 c b α = b α := by
  unfold translateSlot
  rcases h : e.symm α with ⟨π, j⟩ | i
  · simp only
    split_ifs with hj
    · subst hj
      exact absurd ⟨π, by rw [PairDecomposition.lo, ← h, Equiv.apply_symm_apply]⟩ hα
    · rfl
  · rfl

theorem erase_low_translate_lo (c : Pl → ℤ) (b : Box M) : e.nonLowerPart (translateSlot e 1 c b) = e.nonLowerPart b := by
  funext α
  unfold PairDecomposition.nonLowerPart
  split_ifs with hα
  · rfl
  · exact translate_lo_apply_of_not_low e c b hα

theorem translate_lo_apply_up (c : Pl → ℤ) (b : Box M) (π : Pl) : translateSlot e 1 c b (e.up π) = b (e.up π) :=
  translate_lo_apply_of_not_low e c b (up_not_low e π)

theorem translate_lo_zero (b : Box M) : translateSlot e 1 (0 : Pl → ℤ) b = b := by
  funext α
  unfold translateSlot
  rcases e.symm α with ⟨π, j⟩ | i
  · simp
  · rfl

theorem translate_lo_translate_lo (c c' : Pl → ℤ) (b : Box M) :
    translateSlot e 1 c' (translateSlot e 1 c b) = translateSlot e 1 (c + c') b := by
  funext α
  unfold translateSlot
  rcases e.symm α with ⟨π, j⟩ | i
  · simp only
    split_ifs <;> simp [add_assoc]
  · rfl

end ExtendedIndex

section Step
variable {σ Pl Rest : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] (e : PairDecomposition Pl Rest σ)
  {M m : σ → ℕ}

def shiftSingleLow (π : Pl) (integerShift : Box M × Box m → ℤ) (b : Box M) (d : Box m) : Box M :=
  translateSlot e 1 (fun π' => if π' = π then integerShift (e.nonLowerPart b, e.nonLowerPart d) else 0) b

omit [Fintype σ] [DecidableEq σ] [Fintype Pl] in
theorem shift_single_low_neg_cancel (π : Pl) (integerShift : Box M × Box m → ℤ) (b : Box M) (d : Box m) :
    shiftSingleLow e π (fun c => -integerShift c) (shiftSingleLow e π integerShift b d) d = b := by
  unfold shiftSingleLow
  rw [erase_low_translate_lo, translate_lo_translate_lo]
  convert translate_lo_zero e b using 2
  funext π'
  simp only [Pi.add_apply, Pi.zero_apply]
  split_ifs <;> simp

def shiftSingleLowEquiv (π : Pl) (integerShift : Box M × Box m → ℤ) : Box M × Box m ≃ Box M × Box m where
  toFun c := (shiftSingleLow e π integerShift c.1 c.2, c.2)
  invFun c := (shiftSingleLow e π (fun c' => -integerShift c') c.1 c.2, c.2)
  left_inv c := by simp only [shift_single_low_neg_cancel]
  right_inv c := by
    have := shift_single_low_neg_cancel e π (fun c' => -integerShift c') c.1 c.2
    simp only [neg_neg] at this
    simp only [this]

theorem shift_single_low_nondegenerate [∀ α, NeZero (M α)] [∀ α, NeZero (m α)] {B : SampleDomain → Box M} {X : SampleDomain → Box m} (hBX : Uniform2 (pair2 B X)) (π : Pl)
    (integerShift : Box M × Box m → ℤ) : Uniform2 (pair2 (fun o => shiftSingleLow e π integerShift (B o) (X o)) X) :=
  Uniform2.comp hBX (TransferCertificate.uniform_fibers_equiv (shiftSingleLowEquiv e π integerShift))

omit [Fintype σ] [DecidableEq σ] [Fintype Pl] in
theorem shift_single_low_apply_self (π : Pl) (integerShift : Box M × Box m → ℤ) (b : Box M) (d : Box m) :
    shiftSingleLow e π integerShift b d (e.lo π) = b (e.lo π) + ((integerShift (e.nonLowerPart b, e.nonLowerPart d) : ℤ) : ZMod (M (e.lo π))) := by
  simp [shiftSingleLow, translate_lo_apply_lo]

omit [Fintype σ] [DecidableEq σ] [Fintype Pl] in
theorem shift_single_low_apply_ne (π : Pl) (integerShift : Box M × Box m → ℤ) (b : Box M) (d : Box m) {α : σ} (hα : α ≠ e.lo π) :
    shiftSingleLow e π integerShift b d α = b α := by
  by_cases h : e.isLower α
  · obtain ⟨π', rfl⟩ := h
    have hπ : π' ≠ π := fun h' => hα (h' ▸ rfl)
    simp [shiftSingleLow, translate_lo_apply_lo, hπ]
  · exact translate_lo_apply_of_not_low e _ b h

end Step

section BoxIndependence
variable {w : ZeroEstimates.Setup2} {Γ₁ LeftCodomain RightCodomain : Type}

theorem box_regroup_of_indep_and_fixed {Z₁ : SampleDomain → Γ₁} {leftVar : SampleDomain → LeftCodomain} {rightVar2 : SampleDomain → RightCodomain} (hind : Indep Z₁ (pair2 leftVar rightVar2))
    (hbx : Indep leftVar rightVar2) {L otherSum QuasiperiodicLift y rightElem : w.A.M.F} (hLPolar : InFixedPolar L) (fL : PrimeCoordinates.Invariant2 Z₁ L) (hSecondPolar : InFixedPolar otherSum)
    (hPartitionPolarB : InFixedPolar QuasiperiodicLift) (hBoxPolar : InFixedPolar (otherSum ⊞₂ QuasiperiodicLift)) (hOtherCoordsFixed : PrimeCoordinates.Invariant2 leftVar otherSum) (hPartitionFixedB : PrimeCoordinates.Invariant2 leftVar QuasiperiodicLift)
    (compatibility_of_successive_data : PrimeCoordinates.Invariant2 rightVar2 y) (hPartitionFixedX : PrimeCoordinates.Invariant2 rightVar2 rightElem) :
    L ⊞₂ otherSum ⊞₂ QuasiperiodicLift ⊞₂ (y ⊞₂ rightElem) = L ⊞₂ (QuasiperiodicLift ⊞₂ rightElem) ⊞₂ (otherSum ⊞₂ y) := by
  have fb : ∀ {v : w.A.M.F}, PrimeCoordinates.Invariant2 leftVar v → PrimeCoordinates.Invariant2 (pair2 leftVar rightVar2) v := fun h =>
    Invariant2.mono h fun _ _ hh => congrArg Prod.fst hh
  have fx : ∀ {v : w.A.M.F}, PrimeCoordinates.Invariant2 rightVar2 v → PrimeCoordinates.Invariant2 (pair2 leftVar rightVar2) v := fun h =>
    Invariant2.mono h fun _ _ hh => congrArg Prod.snd hh
  have hPairFirst := (stabilizer_fixed_closed_subcone (X := w.A.M.F) (pair2 leftVar rightVar2)).1
  rw [← (dist_box_and_assoc_of_indep hind hLPolar fL (fb hOtherCoordsFixed) (fb hPartitionFixedB)).2,
    ← (dist_box_and_assoc_of_indep hind hLPolar fL (hPairFirst.box _ (fb hOtherCoordsFixed) _ (fb hPartitionFixedB)) (hPairFirst.box _ (fx compatibility_of_successive_data) _ (fx hPartitionFixedX))).2,
    ← (indep_product_formulas hbx hSecondPolar hPartitionPolarB hBoxPolar hOtherCoordsFixed hPartitionFixedB compatibility_of_successive_data hPartitionFixedX).2.2, box_comm (otherSum ⊞₂ y),
    (dist_box_and_assoc_of_indep hind hLPolar fL (hPairFirst.box _ (fb hPartitionFixedB) _ (fx hPartitionFixedX)) (hPairFirst.box _ (fb hOtherCoordsFixed) _ (fx compatibility_of_successive_data))).2]

end BoxIndependence

section FixedPolar2
variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {σ Pl Rest : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
  (e : PairDecomposition Pl Rest σ) {M m : σ → ℕ} [∀ α, NeZero (M α)] [∀ α, NeZero (m α)]

theorem shift_single_low_dist_le {st' : σ → ℕ → ℝ → ℝ≥0} (J' : ∀ α, w.VanishingWeights sc (M α) (st' α)) (y₀ : StructuralData w (Box m))
    {B : SampleDomain → Box M} {X : SampleDomain → Box m} (hBX : Uniform2 (pair2 B X)) (π : Pl) (integerShift : Box M × Box m → ℤ)
    (hκ : ∀ c, |(integerShift c : ℝ)| ≤ 1) (hM : 4 ≤ M (e.lo π))
    (hH : H (pair2 (fun o => e.nonLowerPart (B o)) (fun o => e.nonLowerPart (X o))) ≤ sc.G) :
    dist ((reweight 1 e.nonLowerPart (StructuralData.stack fun α => (J' α).toRationalApproximantFamily.toStructuralData)).Y B ⊞₂ (reweight 1 e.nonLowerPart y₀).Y X)
      ((reweight 1 e.nonLowerPart (StructuralData.stack fun α => (J' α).toRationalApproximantFamily.toStructuralData)).Y (fun o => shiftSingleLow e π integerShift (B o) (X o)) ⊞₂
        (reweight 1 e.nonLowerPart y₀).Y X) ≤
      50 * sc.e + 20 * entropyScale (2 * (1 / (M (e.lo π) : ℝ)) + 2 * sc.τ) sc.T := by
  classical
  set β := e.lo π with hβ
  set B' : SampleDomain → Box M := fun o => shiftSingleLow e π integerShift (B o) (X o) with hB'
  have hB'X : Uniform2 (pair2 B' X) := shift_single_low_nondegenerate e hBX π integerShift
  have hB : Uniform2 B := hBX.toPaired
  have hX : Uniform2 X := hBX.snd
  have hB' : Uniform2 B' := hB'X.toPaired
  let otherWithBox : SampleDomain → (∀ γ : {γ // γ ≠ β}, ZMod (M γ)) × Box m := fun o => (fun γ => B o γ, X o)
  let otherCoords : SampleDomain → ∀ γ : {γ // γ ≠ β}, ZMod (M γ) := fun o γ => B o γ
  let sp : Box M × Box m ≃ ZMod (M β) × ((∀ γ : {γ // γ ≠ β}, ZMod (M γ)) × Box m) :=
    ((Equiv.piSplitAt β fun α => ZMod (M α)).prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)
  have hPairNondeg : Uniform2 (pair2 (fun o => B o β) otherWithBox) := Uniform2.comp hBX (TransferCertificate.uniform_fibers_equiv sp)
  have hOtherEq : (fun o => ((fun γ : {γ // γ ≠ β} => B' o γ), X o)) = otherWithBox := by
    funext o
    refine Prod.ext ?_ rfl
    funext γ
    exact shift_single_low_apply_ne e π integerShift (B o) (X o) γ.2
  have hPairNondegB : Uniform2 (pair2 (fun o => B' o β) otherWithBox) := by
    have := Uniform2.comp hB'X (TransferCertificate.uniform_fibers_equiv sp)
    rw [← hOtherEq]
    exact this
  have hind : Indep (fun o => B o β) otherWithBox := hPairNondeg.linear_independent_of_cover
  have hIndepB : Indep (fun o => B' o β) otherWithBox := hPairNondegB.linear_independent_of_cover
  have hCoordNondeg : Uniform2 (fun o => B o β) := hPairNondeg.toPaired
  have hBetaNondegenerate : Uniform2 (fun o => B' o β) := hPairNondegB.toPaired
  have hBc := (nondegenerate_family_iff (E := fun α o => B o α)).1 hB
  have hBPrimeAux := (nondegenerate_family_iff (E := fun α o => B' o α)).1 hB'
  have hbx : Indep otherCoords X := Indep.mono hBX.linear_independent_of_cover (fun ω ω' h => by simp only [otherCoords, h]) fun _ _ h => h
  have hDetermined : determinedBy (fun o => e.nonLowerPart (B o)) otherCoords := by
    intro ω ω' h
    funext α
    unfold PairDecomposition.nonLowerPart
    dsimp only
    split_ifs with hα
    · rfl
    · exact congrFun h ⟨α, fun h' => hα ⟨π, h'.symm⟩⟩
  have hDeterminedByX : determinedBy (fun o => e.nonLowerPart (X o)) X := fun _ _ h => by simp only [h]
  have hLocB : Loc (fun o => e.nonLowerPart (B o)) := hB.1.comp e.nonLowerPart
  have hLocX : Loc (fun o => e.nonLowerPart (X o)) := hX.1.comp e.nonLowerPart
  have hIndepImage : Indep (fun o => e.nonLowerPart (B o)) (fun o => e.nonLowerPart (X o)) :=
    Indep.mono hBX.linear_independent_of_cover (fun _ _ h => by simp only [h]) hDeterminedByX
  have hW' : (fun o => e.nonLowerPart (B' o)) = fun o => e.nonLowerPart (B o) := funext fun o => erase_low_translate_lo e _ _
  have hPairDetermined : determinedBy (pair2 (fun o => e.nonLowerPart (B o)) (fun o => e.nonLowerPart (X o))) otherWithBox := by
    intro ω ω' h
    have h1 : otherCoords ω = otherCoords ω' := congrArg Prod.fst h
    have h2 : X ω = X ω' := congrArg Prod.snd h
    exact Prod.ext (hDetermined ω ω' h1) (hDeterminedByX ω ω' h2)
  have galois_level_statement_of_inputs : ∀ α (hα : α ≠ β), PrimeCoordinates.Invariant2 otherCoords ((J' α).Y fun o => B o α) := fun α hα =>
    Invariant2.mono ((J' α).toRationalApproximantFamily.fix _ (hBc.1 α)) fun _ _ h => congrFun h ⟨α, hα⟩
  have hBoxSumEq : coneSum (Finset.univ.erase β) (fun α => (J' α).Y fun o => B' o α) =
      coneSum (Finset.univ.erase β) (fun α => (J' α).Y fun o => B o α) := by
    unfold coneSum
    congr 1
    refine List.map_congr_left fun α hα => ?_
    have hαβ : α ≠ β := Finset.ne_of_mem_erase (Finset.mem_toList.1 hα)
    have : (fun o => B' o α) = fun o => B o α := funext fun o => shift_single_low_apply_ne e π integerShift (B o) (X o) hαβ
    rw [this]
  have split : ∀ (B₀ : SampleDomain → Box M), Uniform2 B₀ → coneSum Finset.univ (fun α => (J' α).Y fun o => B₀ o α) =
      (J' β).Y (fun o => B₀ o β) ⊞₂ coneSum (Finset.univ.erase β) (fun α => (J' α).Y fun o => B₀ o α) := by
    intro B₀ hB₀
    have hc := (nondegenerate_family_iff (E := fun α o => B₀ o α)).1 hB₀
    obtain ⟨K, hK, hxK, -⟩ := exists_flatSubcone_of_indep (W := w.A.toEquivariantModel) hc.2
      (x := fun α => (J' α).Y fun o => B₀ o α) fun α =>
        ⟨(J' α).toRationalApproximantFamily.outputNode w (hc.1 α), (J' α).toRationalApproximantFamily.fix _ (hc.1 α)⟩
    conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ β)]
    exact finset_box_sum_insert_of_flat hK (Finset.notMem_erase β _) fun i _ => hxK i
  set otherSum := coneSum (Finset.univ.erase β) (fun α => (J' α).Y fun o => B o α) with hSumEq25
  have hOtherCoordsFixed : PrimeCoordinates.Invariant2 otherCoords otherSum := (stabilizer_fixed_closed_subcone otherCoords).1.coneSum fun α hα => galois_level_statement_of_inputs α (Finset.ne_of_mem_erase hα)
  have hMeanZero4 : Filtration2.mean2 otherSum = 0 :=
    boxSum_firstMoment_zero _ _ fun α _ => (J' α).toRationalApproximantFamily.mean _ (hBc.1 α)
  have hPartitionPolarB := polar_partitionElement (W := w.A.toEquivariantModel) hLocB
  have hPartitionPolarX := polar_partitionElement (W := w.A.toEquivariantModel) hLocX
  have hBoxPolar : InFixedPolar (otherSum ⊞₂ partitionValue w.A.toEquivariantModel fun o => e.nonLowerPart (B o)) :=
    polar_of_firstMoment_eq_zero (by rw [Filtration2.degree_box, hMeanZero4, hPartitionPolarB.mean2, add_zero])
  have hPartitionFixedB : PrimeCoordinates.Invariant2 otherCoords (partitionValue w.A.toEquivariantModel fun o => e.nonLowerPart (B o)) := Invariant2.mono (partitionElement_fixedByStabilizer hLocB) hDetermined
  have hPartitionFixedX : PrimeCoordinates.Invariant2 X (partitionValue w.A.toEquivariantModel fun o => e.nonLowerPart (X o)) := Invariant2.mono (partitionElement_fixedByStabilizer hLocX) hDeterminedByX
  have compatibility_of_successive_data : PrimeCoordinates.Invariant2 X (y₀.Y X) := y₀.fix X hX
  have hTransfer := box_regroup_of_indep_and_fixed (leftVar := otherCoords) (rightVar2 := X) hind hbx ((J' β).toRationalApproximantFamily.outputNode w hCoordNondeg)
    ((J' β).toRationalApproximantFamily.fix _ hCoordNondeg) (polar_of_firstMoment_eq_zero hMeanZero4) hPartitionPolarB hBoxPolar hOtherCoordsFixed hPartitionFixedB compatibility_of_successive_data hPartitionFixedX
  have hTransferB := box_regroup_of_indep_and_fixed (leftVar := otherCoords) (rightVar2 := X) hIndepB hbx ((J' β).toRationalApproximantFamily.outputNode w hBetaNondegenerate)
    ((J' β).toRationalApproximantFamily.fix _ hBetaNondegenerate) (polar_of_firstMoment_eq_zero hMeanZero4) hPartitionPolarB hBoxPolar hOtherCoordsFixed hPartitionFixedB compatibility_of_successive_data hPartitionFixedX
  rw [← (partitionElement_pair_of_indep hIndepImage).1] at hTransfer hTransferB
  have hshift : (fun o => B' o β) = shift2 (fun o => B o β)
      (integerShift ∘ pair2 (fun o => e.nonLowerPart (B o)) (fun o => e.nonLowerPart (X o))) := by
    funext o
    exact shift_single_low_apply_self e π integerShift (B o) (X o)
  show dist ((coneSum Finset.univ (fun α => (J' α).Y fun o => B o α) ⊞₂
        (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel fun o => e.nonLowerPart (B o)) ⊞₂
      (y₀.Y X ⊞₂ (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel fun o => e.nonLowerPart (X o)))
    ((coneSum Finset.univ (fun α => (J' α).Y fun o => B' o α) ⊞₂
        (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel fun o => e.nonLowerPart (B' o)) ⊞₂
      (y₀.Y X ⊞₂ (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel fun o => e.nonLowerPart (X o))) ≤ _
  simp only [one_smul]
  rw [split B hB, split B' hB', hBoxSumEq, hW', hTransfer, hTransferB]
  refine le_trans (dist_box_eq_of_compatible _ _ _ _) ?_
  rw [dist_self, add_zero, dist_comm, hshift]
  refine Setup2.VanishingWeights.dist_shift_box_le_with_entropy w (J' β) hCoordNondeg (hLocB.pair2 hLocX)
    (Indep.mono hind (fun _ _ h => h) hPairDetermined) hH integerShift ?_ ?_
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (4 : ℝ) ≤ M β := by exact_mod_cast hM
    linarith
  · intro c
    have h4 : (4 : ℝ) ≤ M β := by exact_mod_cast hM
    have hMPos : (0 : ℝ) < M β := by linarith
    rw [one_div, inv_mul_cancel₀ hMPos.ne']
    exact hκ c


end FixedPolar2
end ZetaTheory.WeightedStepFiberCompatibility.ScaledBoxTransfer.SingleLowerShift
