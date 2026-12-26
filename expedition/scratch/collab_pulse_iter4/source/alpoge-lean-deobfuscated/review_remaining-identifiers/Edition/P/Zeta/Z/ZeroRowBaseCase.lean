/- Reading edition
Handles the base case with zero rows, showing zero is fixed and bounded, digit shifts are
bijective and balanced, and the homogeneous representation is controlled by the top path.
-/

module
public import P.Zeta.D.DigitLiftConstantExistence
public import P.Zeta.C.ControlledApproximationStability
public import P.Zeta.C.ChartFiberAverageEstimates
public import P.PrimeCoordinates.C.CoordinateBlocksAndIndependentCopies
public import P.PrimeCoordinates.S.ScaleBudgetsAndStabilizerApproximation
public import P.PrimeCoordinates.F.FiltrationBoundsAndGaussianTruncation
public import P.PrimeCoordinates.R.RationalLiftsForThreePointInterpolation
public import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
public import P.PrimeCoordinates.L.LocalEntropyAndDisagreementBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.BlockIndex3.Supply.MonotoneStep

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

section Origin

variable {w : ZeroEstimates.Setup2}

private lemma normFromZero_eq_dist (p : w.A.M.F) : norm2 p = dist p 0 := by
  rw [← dist_self_box (0 : w.A.M.F) p, zero_box, dist_comm]

private lemma H_restrict_empty_eq_zero : H (restrictTo (∅ : Finset CoordSlot)) = 0 := by
  unfold H
  have hs : ∀ c : ((n : ↥(∅ : Finset CoordSlot)) → Fin (SizedIndex.size (n : CoordSlot))),
      (prob fun ω => restrictTo (∅ : Finset CoordSlot) ω = c) = 1 := by
    intro c
    have : (fun ω => restrictTo (∅ : Finset CoordSlot) ω = c) = fun _ => True :=
      funext fun ω => propext ⟨fun _ => trivial, fun _ => Subsingleton.elim _ _⟩
    rw [this]
    simp [prob]
  simp [hs]

private lemma fixed_zero {Γ : Type} (Z : SampleDomain → Γ) : Invariant2 Z (0 : w.A.M.F) := AuxiliaryTheory.PrimeCoordinates.ImportedChain.fixedByStabilizer_zero Z

private lemma normFromZero_cut_zero (θ : ℝ≥0) : norm2 (cut2 w.A.toEquivariantModel θ (0 : w.A.M.F)) = 0 := by
  have hB : (SignedDigitExpansion.copySupport (∅ : Finset CoordSlot)).Is (restrictTo (∅ : Finset CoordSlot)) := by
    rw [Locality.copySupport_is_iff_ker_eq_agreeOn]
    ext a b
    unfold AuxiliaryTheory.agreeOn
    exact Iff.rfl
  rw [signedStep_eq hB (fixed_zero _) θ]
  have hneg : norm2 (indexElement w.A.toEquivariantModel (∅ : Finset CoordSlot)) = 0 := by
    have h2 := (indexElement_moments_and_norm_sq (W := w.A.toEquivariantModel) (∅ : Finset CoordSlot)).2
    rw [H_restrict_empty_eq_zero] at h2
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2
  have hB' : SignedDigitExpansion.neg2 w.A.toEquivariantModel (SignedDigitExpansion.copySupport (∅ : Finset CoordSlot)) = indexElement w.A.toEquivariantModel ∅ := by
    simp [SignedDigitExpansion.neg2, SignedDigitExpansion.copySupport]
  refine le_antisymm ?_ (normOf_nonneg _)
  calc norm2 (stabilizerProj (restrictTo ∅) (0 ⊞₂ θ • SignedDigitExpansion.neg2 w.A.toEquivariantModel (SignedDigitExpansion.copySupport ∅)))
      ≤ norm2 (0 ⊞₂ θ • SignedDigitExpansion.neg2 w.A.toEquivariantModel (SignedDigitExpansion.copySupport (∅ : Finset CoordSlot))) := Lift.norm_stabilizerProj_le _ _
    _ ≤ norm2 (0 : w.A.M.F) + norm2 (θ • SignedDigitExpansion.neg2 w.A.toEquivariantModel (SignedDigitExpansion.copySupport (∅ : Finset CoordSlot))) :=
        AuxiliaryTheory.PrimeCoordinates.ImportedChain.norm_box_le_add _ _
    _ = 0 := by rw [normOf_zero, normOf_smul, hB', hneg]; simp

private lemma zero_isBoundedBy (R : ℝ) (hR : 0 ≤ R) : IsBoundedBy (0 : w.A.M.F) R := by
  refine ⟨?_, ?_⟩
  · simp [Filtration2.zero_step, show -R ≤ 0 by linarith]
  · intro a ha
    simp [Filtration2.zero_step, show ¬ a ≤ 0 by intro h; linarith]

private lemma admissiblePoint_one_zero : TransferCertificate.admissiblePoint (![0, 1, 2] : Fin 3 → ℤ) (1, 0) :=
  ⟨by decide, fun v => by simp⟩

private lemma graded_family_ext {Γ : Type} [Fintype Γ] {y y' : StructuralData w Γ} (h : y.Y = y'.Y) : y = y' := by
  cases y
  cases y'
  cases h
  rfl

private lemma smul_filterFamily_zero_rows {Γ Φ : Type} [Fintype Γ] (c : ℝ≥0) (v : IntegralProjectivePoint)
    (T : Γ → Φ × Fin (0 + 1) → ℤ) : StructuralData.smul c (filterFamily (w := w) 0 v T) = TransferCertificate.topPath := by
  apply graded_family_ext
  funext X
  show c • filterSum (w := w) v T X = 0
  simp [filterSum, coneSum]

end Origin

section AuxiliaryResults12

variable {w : ZeroEstimates.Setup2} {κ secondaryModulus : ℕ} [NeZero secondaryModulus] {ϖ : ℝ≥0} {R : ℕ}

private lemma dist_homogeneous_rep_zero_le (hϖ : 0 < ϖ) (X : SampleDomain → weightedSimplex ({0} : Finset (CoordIndex2 κ 0 → ℤ)) secondaryModulus) (hX : Uniform2 X) :
    dist ((simplexFamily (w := w) ({0} : Finset (CoordIndex2 κ 0 → ℤ)) secondaryModulus ϖ R).Y X) 0 ≤ 66 / ϖ := by
  have hl : (fun i : Fin 3 => StructuralData.smul (nodeWeight (nodeChoices i))
      (filterFamily (w := w) 0 (nodeChoices i) (gridLiftInt ({0} : Finset (CoordIndex2 κ 0 → ℤ)) secondaryModulus))) =
      fun _ => (TransferCertificate.topPath : StructuralData w (weightedSimplex ({0} : Finset (CoordIndex2 κ 0 → ℤ)) secondaryModulus)) :=
    funext fun i => smul_filterFamily_zero_rows _ _ _
  have h2 : TransferCertificate.ControlledApprox (TransferCertificate.averagedStructuralData three_injective (1, 0) ϖ R
      fun _ => (TransferCertificate.topPath : StructuralData w (weightedSimplex ({0} : Finset (CoordIndex2 κ 0 → ℤ)) secondaryModulus))) TransferCertificate.topPath (2 * 0 + 22 / ϖ) := by
    refine TransferCertificate.averaged_const_close three_injective admissiblePoint_one_zero (by norm_num) hϖ TransferCertificate.topPath (fun Y hY => ?_)
    exact ⟨0, zero_isBoundedBy _ (by positivity), by simp [TransferCertificate.topPath]⟩
  have e2 := h2 X hX
  have hz : (TransferCertificate.topPath : StructuralData w (weightedSimplex ({0} : Finset (CoordIndex2 κ 0 → ℤ)) secondaryModulus)).Y X = 0 := rfl
  rw [hz] at e2
  show dist ((3 : ℝ≥0) • (TransferCertificate.averagedStructuralData three_injective (1, 0) ϖ R fun i => StructuralData.smul (nodeWeight (nodeChoices i))
      (filterFamily (w := w) 0 (nodeChoices i) (gridLiftInt ({0} : Finset (CoordIndex2 κ 0 → ℤ)) secondaryModulus))).Y X) 0 ≤ _
  rw [hl, ← normFromZero_eq_dist, normOf_smul, normFromZero_eq_dist]
  have hSixtySixSplit : (66 : ℝ) / ϖ = 3 * (22 / ϖ) := by ring
  rw [hSixtySixSplit]
  push_cast
  linarith

private lemma homogeneous_rep_zero_controlled (hϖ : 0 < ϖ) :
    TransferCertificate.ControlledApprox (simplexFamily (w := w) ({0} : Finset (CoordIndex2 κ 0 → ℤ)) secondaryModulus ϖ R) TransferCertificate.topPath (66 / ϖ) :=
  fun X hX => dist_homogeneous_rep_zero_le hϖ X hX

private lemma dist_truncated_span_zero_le (hϖ : 0 < ϖ) (X : SampleDomain → weightedSimplex ({0} : Finset (CoordIndex2 κ 0 → ℤ)) secondaryModulus) (hX : Uniform2 X) :
    dist ((truncatedSimplexFamily (w := w) ({0} : Finset (CoordIndex2 κ 0 → ℤ)) secondaryModulus ϖ R).Y X) 0 ≤ 66 / ϖ := by
  have h1 : dist ((truncatedSimplexFamily (w := w) ({0} : Finset (CoordIndex2 κ 0 → ℤ)) secondaryModulus ϖ R).Y X)
      ((TransferCertificate.cutOutInWeight (5 * ((0 : ℕ) : ℝ≥0)) (TransferCertificate.topPath : StructuralData w (weightedSimplex ({0} : Finset (CoordIndex2 κ 0 → ℤ)) secondaryModulus))).Y X) ≤
      66 / ϖ :=
    TransferCertificate.ControlledApprox.cutOutInWeight _ (homogeneous_rep_zero_controlled hϖ) X hX
  have h0 : dist ((TransferCertificate.cutOutInWeight (5 * ((0 : ℕ) : ℝ≥0))
      (TransferCertificate.topPath : StructuralData w (weightedSimplex ({0} : Finset (CoordIndex2 κ 0 → ℤ)) secondaryModulus))).Y X) 0 = 0 := by
    show dist (cut2 w.A.toEquivariantModel _ 0) 0 = 0
    rw [← normFromZero_eq_dist]
    exact normFromZero_cut_zero _
  have h3 := dist_triangle ((truncatedSimplexFamily (w := w) ({0} : Finset (CoordIndex2 κ 0 → ℤ)) secondaryModulus ϖ R).Y X)
    ((TransferCertificate.cutOutInWeight (5 * ((0 : ℕ) : ℝ≥0)) (TransferCertificate.topPath : StructuralData w (weightedSimplex ({0} : Finset (CoordIndex2 κ 0 → ℤ)) secondaryModulus))).Y X) 0
  exact (le_trans h3 (add_le_add h1 h0.le)).trans_eq (add_zero _)

private lemma bijective_eval_of_singleton_zero {N₁ : ℕ} (D : CoordIndex2 κ 0 → ZMod N₁) :
    Function.Bijective fun a : weightedSimplex ({0} : Finset (CoordIndex2 κ 0 → ℤ)) secondaryModulus => residualShiftAct a D := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun b => (b.1, fun α => b.2 α - ((D α).val : ZMod secondaryModulus)), fun a => ?_, fun b => ?_⟩
  · simp [residualShiftAct, liftAdd]
  · refine Prod.ext rfl (funext fun α => ?_)
    show b.2 α - ((D α).val : ZMod secondaryModulus) + ((D α).val : ZMod secondaryModulus) = b.2 α
    ring

private lemma digitShift_pair_isBalanced {N₁ : ℕ} [NeZero N₁] :
    isBalancedMap fun p : weightedSimplex ({0} : Finset (CoordIndex2 κ 0 → ℤ)) secondaryModulus × (CoordIndex2 κ 0 → ZMod N₁) => residualShiftAct p.1 p.2 := by
  intro c
  have e : {p : weightedSimplex ({0} : Finset (CoordIndex2 κ 0 → ℤ)) secondaryModulus × (CoordIndex2 κ 0 → ZMod N₁) // residualShiftAct p.1 p.2 = c} ≃
      (CoordIndex2 κ 0 → ZMod N₁) :=
    { toFun := fun p => p.1.2
      invFun := fun d => ⟨((c.1, fun α => c.2 α - ((d α).val : ZMod secondaryModulus)), d),
        Prod.ext rfl (funext fun α => by
          show c.2 α - ((d α).val : ZMod secondaryModulus) + ((d α).val : ZMod secondaryModulus) = c.2 α
          ring)⟩
      left_inv := fun p => by
        obtain ⟨⟨x, d⟩, h⟩ := p
        subst h
        apply Subtype.ext
        simp [residualShiftAct, liftAdd]
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, mul_comm]
  exact (Fintype.card_prod _ _).symm

end AuxiliaryResults12

theorem zero_rows_base_case {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {κ secondaryModulus N₁ : ℕ} [NeZero secondaryModulus] [NeZero N₁] {ϖ : ℝ≥0}
    {R i₀ kl logTwoSteps : ℕ} {o : ℝ} (hϖ : 0 < ϖ) (ho : 1000 / (ϖ : ℝ) ≤ o) :
    TransferCertificate.ControlledApprox (simplexFamily (w := w) ({0} : Finset (CoordIndex2 κ 0 → ℤ)) secondaryModulus ϖ R)
        (TransferCertificate.reweight (5 * ((0 : ℕ) : ℝ≥0)) id (truncatedSimplexFamily ({0} : Finset (CoordIndex2 κ 0 → ℤ)) secondaryModulus ϖ R)) o ∧
    ∀ ζ : ∀ α : CoordIndex2 κ 0, CellStableFamily w sc N₁ (windowIndicatorSum g i₀ kl logTwoSteps α),
      Le (residualShiftAct (𝓔 := ({0} : Finset (CoordIndex2 κ 0 → ℤ))) (N₁ := N₁)) (truncatedSimplexFamily (w := w) ({0} : Finset (CoordIndex2 κ 0 → ℤ)) secondaryModulus ϖ R)
        (StructuralData.smul (5 * ((0 : ℕ) : ℝ≥0)) (StructuralData.stack fun α => (ζ α).toStructuralData)) o := by
  have hp : (0 : ℝ) ≤ 1 / (ϖ : ℝ) := by positivity
  have hSixtySixMul : (66 : ℝ) / ϖ = 66 * (1 / ϖ) := by ring
  have hDivVarpiEq : (1000 : ℝ) / ϖ = 1000 * (1 / ϖ) := by ring
  have h5 : (5 * ((0 : ℕ) : ℝ≥0)) = 0 := by simp
  refine ⟨fun X hX => ?_, fun ζ => ⟨fun D => bijective_eval_of_singleton_zero D, fun A X hX2 => ?_⟩⟩
  · show dist ((simplexFamily (w := w) ({0} : Finset (CoordIndex2 κ 0 → ℤ)) secondaryModulus ϖ R).Y X)
      ((truncatedSimplexFamily (w := w) ({0} : Finset (CoordIndex2 κ 0 → ℤ)) secondaryModulus ϖ R).Y X ⊞₂
        (5 * ((0 : ℕ) : ℝ≥0)) • partitionValue w.A.toEquivariantModel fun o => id (X o)) ≤ o
    rw [h5, MetricCone.zero_smul2, box_zero]
    have h1 := dist_homogeneous_rep_zero_le (w := w) (R := R) hϖ X hX
    have h2 := dist_truncated_span_zero_le (w := w) (R := R) hϖ X hX
    have h3 := dist_triangle ((simplexFamily (w := w) ({0} : Finset (CoordIndex2 κ 0 → ℤ)) secondaryModulus ϖ R).Y X) 0
      ((truncatedSimplexFamily (w := w) ({0} : Finset (CoordIndex2 κ 0 → ℤ)) secondaryModulus ϖ R).Y X)
    rw [dist_comm (0 : w.A.M.F)] at h3
    rw [hSixtySixMul] at h1 h2
    rw [hDivVarpiEq] at ho
    linarith
  · have hy : ∀ Z, (StructuralData.smul (5 * ((0 : ℕ) : ℝ≥0)) (StructuralData.stack fun α => (ζ α).toStructuralData)).Y Z = 0 := fun Z => by
      show (5 * ((0 : ℕ) : ℝ≥0)) • _ = 0
      rw [h5, MetricCone.zero_smul2]
    rw [hy, box_zero, box_zero]
    have hA : Uniform2 A := TransferCertificate.nondegenerate_comp_balanced TransferCertificate.fst_isBalanced _ hX2
    have hA' : Uniform2 fun o => residualShiftAct (A o) (X o) :=
      TransferCertificate.nondegenerate_comp_balanced (f := fun p : weightedSimplex ({0} : Finset (CoordIndex2 κ 0 → ℤ)) secondaryModulus × (CoordIndex2 κ 0 → ZMod N₁) =>
        residualShiftAct p.1 p.2) digitShift_pair_isBalanced _ hX2
    have h1 := dist_truncated_span_zero_le (w := w) (R := R) hϖ A hA
    have h2 := dist_truncated_span_zero_le (w := w) (R := R) hϖ _ hA'
    have h3 := dist_triangle ((truncatedSimplexFamily (w := w) ({0} : Finset (CoordIndex2 κ 0 → ℤ)) secondaryModulus ϖ R).Y A) 0
      ((truncatedSimplexFamily (w := w) ({0} : Finset (CoordIndex2 κ 0 → ℤ)) secondaryModulus ϖ R).Y fun o => residualShiftAct (A o) (X o))
    rw [dist_comm (0 : w.A.M.F)] at h3
    rw [hSixtySixMul] at h1 h2
    rw [hDivVarpiEq] at ho
    linarith

end ZetaTheory.BlockIndex3.Supply.MonotoneStep
