/- Reading edition
Establishes support preservation under centering and step indicators, then bounds centered
reduced indicator pairings for disjoint supports and proves vanishing first moments of
first components.
-/

module

public import P.Zeta.L.LocalIndependenceSetupData
public import P.Zeta.R.RenamingInvarianceAndSupportTransfer
public import P.Zeta.B.BoolIndicatorPairingAndHeight
public import P.Zeta.D.DisjointCopyAveragingConstruction
public import P.ZeroEstimates.F.FiltrationHeightAndDiscretization
public import P.ZeroEstimates.G.GaussianTruncationLocalApproximation
public import P.PrimeCoordinates.B.BoundedFiltrationNormEstimates
public import P.PrimeCoordinates.F.FiltrationBoundsAndGaussianTruncation
public import P.Auxiliary.C.CenteredFiltrationDistanceSplitting

@[expose] public section

noncomputable section

namespace ZetaTheory.ScalarExtensionEquiv.CenteredIndicatorEstimates

open AuxiliaryTheory AuxiliaryTheory.MetricCone AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field ZetaTheory.ScalarExtensionEquiv.Closed2
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : LocalExpansionData L} {p : Place2 L} {ι : Type}
  {ℓ : ι → h.W.M.F × h.W.M.F} {A : ℝ≥0} {ρ o : ℝ}

private theorem supportedOn_step_indicator {J : Finset CoordSlot} {x : h.W.M.F} (hx : SupportedOn J x) (a : ℝ) :
    SupportedOn J (Filtration2.indicator2 (x.step a)) := by
  intro g I' hg hd
  have e : h.W.modularAction g x = x := hx g I' hg hd
  show h.W.modularAction g (Filtration2.indicator2 (x.step a)) = Filtration2.indicator2 (x.step a)
  refine Filtration2.ext (funext fun b => ?_)
  rw [EquivariantModel.actOn_step, Filtration2.step_indicator]
  split_ifs
  · simp
  · rw [← EquivariantModel.actOn_step, e]
  · simp

private theorem supportedOn_centered2 {J : Finset CoordSlot} {w : h.W.M.F} (hw : SupportedOn J w) : SupportedOn J w.center2 := by
  intro g I' hg hd
  have e : h.W.modularAction g w = w := hw g I' hg hd
  show h.W.modularAction g w.center2 = w.center2
  unfold Filtration2.center2
  rw [EquivariantModel.actOn_shift, e]

private theorem upperRay_centered (n : (h.matrixBlock p).T.toMeasuredLattice.X) (z : h.W.M.F) :
    upperRay (h.matrixBlock p) n z.center2 = upperRay (h.matrixBlock p) n z := by
  unfold upperRay
  split_ifs with hb
  · simp only [IndexSet.nu2, Filtration2.truncation_idempotent (ZeroEstimates.Field.Discretization.mass_eq_one h.toExt)]
  · rfl

private theorem exists_common_list_support (l : List h.W.M.F) (hl : ∀ x ∈ l, ∃ I : Finset CoordSlot, SupportedOn I x) :
    ∃ J₀ : Finset CoordSlot, ∀ x ∈ l, SupportedOn J₀ x := by
  classical
  induction l with
  | nil => exact ⟨∅, by simp⟩
  | cons a l ih =>
    obtain ⟨I, hI⟩ := hl a (by simp)
    obtain ⟨J, hIndexJ⟩ := ih (fun x hx => hl x (by simp [hx]))
    refine ⟨I ∪ J, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hI.mono Finset.subset_union_left
    · exact (hIndexJ x hx).mono Finset.subset_union_right

theorem gram_centered_reduced_indicator_le (U : LocalApproximationData h p ℓ A ρ o) (i : ι) {J : Finset CoordSlot} (hIndexJ : Disjoint U.I₀ J)
    {x : h.W.M.F} (hx : SupportedOn J x) (a : ℝ) :
    pairing2 (U.s.toReductionData7.reduce2 (U.pointPairs i).1).center2 (Filtration2.indicator2 (U.s.toReductionData7.res.red (x.step a))).center2 ≤ U.e := by
  have hm1 := ZeroEstimates.Field.Discretization.mass_eq_one h.toExt
  rw [← ZetaTheory.ImportedHeightTransferSite.b_nu_boolIndicator_eq_gram_centered U.s.toReductionData7.res (U.pointPairs i).1 (x.step a)]
  have hStepIndicatorEqZero : U.s.toReductionData7.volume3 (U.s.toReductionData7.nu2 (Filtration2.indicator2 (x.step a))) = 0 := ZeroEstimates.Field.Quantitative2.GaussianTruncationApproximation.volume_stageMap_zero _ _
  change U.s.toReductionData7.b (U.pointPairs i).1 (U.s.toReductionData7.nu2 (Filtration2.indicator2 (x.step a))) ≤ U.e
  rw [U.s.selectedShiftedBase_b_eq (U.pointPairs i).1 hStepIndicatorEqZero, U.s.translateWitt_shifted_nu]
  obtain ⟨J₀, hJ₀⟩ := exists_common_list_support U.s.elems (fun z hz => let ⟨I', _, hI'⟩ := U.s.eventually_low_gap_top z hz; ⟨I', hI'⟩)
  obtain ⟨σ, hSigma, hScaledAdmissible, weights, hIdentity, -, hSigmaMulLower⟩ := exists_fixing_shift_to_fresh_support U.s J₀ hJ₀ hIndexJ
  have hind : SupportedOn J (Filtration2.indicator2 (x.step a)) := supportedOn_step_indicator hx a
  have e1 := ZetaTheory.ScalarExtensionEquiv.RayAdditionTransfer.increment_ray_renaming_of_fixed U.s σ hSigma ((permutingSymmetry h.toExt).φ (U.pointPairs i).1) ((permutingSymmetry h.toExt).φ (Filtration2.indicator2 (x.step a)))
  rw [hScaledAdmissible _ (U.supported3 i).1] at e1
  obtain ⟨hStepAux5, hg0⟩ := (permutingSymmetry h.toExt).spec J
  have hφ : (permutingSymmetry h.toExt).φ (Filtration2.indicator2 (x.step a)) = hStepAux5 • Filtration2.indicator2 (x.step a) := hg0 _ hind
  have hI1 : IsBoundedBy (Filtration2.indicator2 (x.step a)) 1 := by
    refine ⟨by rw [Filtration2.step_indicator, if_pos (by norm_num)], fun b hb => ?_⟩
    rw [Filtration2.step_indicator, if_neg (by linarith), if_neg (by linarith)]
  have hScaledIndicatorAtOne : IsBoundedBy (σ • (permutingSymmetry h.toExt).φ (Filtration2.indicator2 (x.step a))) 1 := by
    rw [hφ, EquivariantModel.smul_eq_actOn, EquivariantModel.smul_eq_actOn]
    exact ZeroEstimates.Field.Discretization.boundedBy_modularAction h.toExt σ (ZeroEstimates.Field.Discretization.boundedBy_modularAction h.toExt hStepAux5 hI1)
  have hScaledIndicatorNormLeOne : norm2 (σ • (permutingSymmetry h.toExt).φ (Filtration2.indicator2 (x.step a))) ≤ 1 := by
    rw [hφ, ZetaTheory.ImportedHeightTransferSite.DisjointCopyAveraging.norm_from_zero_smul_renaming3, ZetaTheory.ImportedHeightTransferSite.DisjointCopyAveraging.norm_from_zero_smul_renaming3]
    exact AuxiliaryTheory.PrimeCoordinates.GenericFiberSampling.norm_from_zero_bool_indicator_le_one hm1 _
  have hA : (σ • (permutingSymmetry h.toExt).φ (Filtration2.indicator2 (x.step a))).center2 ∈ admissibleLocalDirections h.toExt U.r' := by
    refine ⟨Filtration2.degree_truncation hm1 _, ⟨_, hScaledIndicatorAtOne.translate2 _⟩, ?_, weights, hIdentity, supportedOn_centered2 (hSigmaMulLower _ hind)⟩
    exact (Filtration2.norm_truncation_le hm1 _).trans (hScaledIndicatorNormLeOne.trans U.one_le)
  have hμ : (IntegralModelData.rayGeometry (h.matrixBlock p)).R U.s.point2 (σ • (permutingSymmetry h.toExt).φ (Filtration2.indicator2 (x.step a))).center2 ∈
      (IntegralModelData.rayGeometry (h.matrixBlock p)).reachableWithin (admissibleLocalDirections h.toExt U.r') U.s.point2 2 :=
    Or.inl (Or.inr ⟨U.s.point2, Set.mem_singleton _, _, hA, rfl⟩)
  have key := U.bounded_images_form_sublattice.extensionBound _ hμ _ (U.mem i).1
  have hScaledIndicatorREq : (IntegralModelData.rayGeometry (h.matrixBlock p)).R U.s.point2 (σ • (permutingSymmetry h.toExt).φ (Filtration2.indicator2 (x.step a))).center2 =
      (IntegralModelData.rayGeometry (h.matrixBlock p)).R U.s.point2 (σ • (permutingSymmetry h.toExt).φ (Filtration2.indicator2 (x.step a))) :=
    upperRay_centered _ _
  rw [hScaledIndicatorREq, e1] at key
  exact key

theorem firstMoment_fst_eq_zero (U : LocalApproximationData h p ℓ A ρ o) (i : ι) : (U.pointPairs i).1.mean2 = 0 := by
  have hc : ((permutingSymmetry h.toExt).φ (U.pointPairs i).1).mean2 = 0 := (U.covers3.1 _ (U.mem i).1).1
  obtain ⟨hStepAux5, hg0⟩ := (permutingSymmetry h.toExt).spec U.I₀
  rw [hg0 _ (U.supported3 i).1, EquivariantModel.smul_eq_actOn, EquivariantModel.degree_actOn] at hc
  exact hc

end ZetaTheory.ScalarExtensionEquiv.CenteredIndicatorEstimates
