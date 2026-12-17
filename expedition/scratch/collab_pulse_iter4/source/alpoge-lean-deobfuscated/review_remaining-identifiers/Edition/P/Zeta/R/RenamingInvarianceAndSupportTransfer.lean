/- Reading edition
Shows that finite renamings preserve filtration geometry and ray increments at fixed state
points, then uses them to relocate supported inputs while retaining the relevant
difference.
-/

module

public import P.Zeta.L.LocalIndependenceSetupData
public import P.Zeta.H.HeightTransferSiteEquivariance
public import P.ZeroEstimates.S.StageEquivarianceAndCenteredPairings

@[expose] public section

noncomputable section

namespace ZetaTheory.ScalarExtensionEquiv.RayAdditionTransfer

open AuxiliaryTheory AuxiliaryTheory.MetricCone AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field ZetaTheory.ScalarExtensionEquiv ZetaTheory.ScalarExtensionEquiv.Closed2
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem supported_on_smul2 {h : Ext L} {I : Finset CoordSlot} {x : h.W.M.F} (c : ℝ≥0) (hx : SupportedOn I x) :
    SupportedOn I (c • x) := by
  intro g I' hg hd
  have e : h.W.modularAction g x = x := hx g I' hg hd
  show h.W.modularAction g (c • x) = c • x
  rw [h.W.actOn_smul, e]

theorem supportedOn_add {h : Ext L} {I : Finset CoordSlot} {x x' : h.W.M.F} (hx : SupportedOn I x)
    (hx' : SupportedOn I x') : SupportedOn I (x ⊞₂ x') := by
  intro g I' hg hd
  have e : h.W.modularAction g x = x := hx g I' hg hd
  have e' : h.W.modularAction g x' = x' := hx' g I' hg hd
  show h.W.modularAction g (x ⊞₂ x') = x ⊞₂ x'
  rw [h.W.actOn_add, e, e']

theorem dist_renaming {h : Ext L} (g : finiteRenamingGroup CoordSlot) (x x' : h.W.M.F) : dist (g • x) (g • x') = dist x x' :=
  (h.W.isometry_actOn g).dist_eq x x'

theorem normFromZero_renaming {h : Ext L} (g : finiteRenamingGroup CoordSlot) (x : h.W.M.F) : norm2 (g • x) = norm2 x := by
  show dist (h.W.modularAction g x) 0 = dist x 0
  calc dist (h.W.modularAction g x) 0 = dist (h.W.modularAction g x) (h.W.modularAction g 0) := by rw [h.W.actOn_zero]
    _ = dist x 0 := (h.W.isometry_actOn g).dist_eq x 0

theorem firstMoment_renaming {h : Ext L} (g : finiteRenamingGroup CoordSlot) (x : h.W.M.F) : (g • x).mean2 = x.mean2 := h.W.degree_actOn g x

theorem renaming_smul_box2 {h : Ext L} (g : finiteRenamingGroup CoordSlot) (c : ℝ≥0) (a b : h.W.M.F) :
    g • (c • (a ⊞₂ b)) = c • (g • a ⊞₂ g • b) := by
  show h.W.modularAction g (c • (a ⊞₂ b)) = c • (h.W.modularAction g a ⊞₂ h.W.modularAction g b)
  rw [h.W.actOn_smul, h.W.actOn_add]

theorem renaming_smul {h : Ext L} (g : finiteRenamingGroup CoordSlot) (c : ℝ≥0) (a : h.W.M.F) : g • (c • a) = c • (g • a) :=
  h.W.actOn_smul g c a

theorem exists_common_support_list2 {h : Ext L} (l : List h.W.M.F) (H : ∀ x ∈ l, ∃ I : Finset CoordSlot, SupportedOn I x) :
    ∃ J₀ : Finset CoordSlot, ∀ x ∈ l, SupportedOn J₀ x := by
  induction l with
  | nil => exact ⟨∅, fun x hx => by simp at hx⟩
  | cons a l ih =>
    obtain ⟨Ia, ha⟩ := H a (by simp)
    obtain ⟨J₀, hJZeroSpec⟩ := ih fun x hx => H x (by simp [hx])
    refine ⟨Ia ∪ J₀, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ha.mono Finset.subset_union_left
    · exact (hJZeroSpec x hx).mono Finset.subset_union_right

theorem increment_ray_renaming_of_fixed {h : LocalExpansionData L} {p : Place2 L} (s : SumProductState h p) (σ : finiteRenamingGroup CoordSlot)
    (hσ : (h.localAction p).actOnChains σ s.point2 = s.point2) (Y X : h.W.M.F) :
    (IntegralModelData.rayGeometry (h.matrixBlock p)).busemannDifference s.point2 (σ • Y) ((IntegralModelData.rayGeometry (h.matrixBlock p)).R s.point2 (σ • X)) =
      (IntegralModelData.rayGeometry (h.matrixBlock p)).busemannDifference s.point2 Y ((IntegralModelData.rayGeometry (h.matrixBlock p)).R s.point2 X) := by
  have hUpperRayEquivariant : (h.localAction p).actOnChains σ (upperRay (h.matrixBlock p) s.point2 X) = upperRay (h.matrixBlock p) s.point2 (h.W.modularAction σ X) := by
    rw [actOnChains_upperRay (h.matrixBlock p) (h.localAction p) (⟨h.W.act, h.W.hActDim⟩ : FiniteRankModel.GroupAction2 (finiteRenamingGroup CoordSlot) h.W.M)
      (h.action_frobenius_lift_comm p) σ s.point2 X, hσ] <;> rfl
  have e1 := Pairing4.pairing_action_invariant h p σ Y (upperRay (h.matrixBlock p) s.point2 X)
  have e2 := Pairing4.pairing_action_invariant h p σ Y s.point2
  rw [hUpperRayEquivariant] at e1
  rw [hσ] at e2
  show (h.stageFactor p).b (h.W.modularAction σ Y) (upperRay (h.matrixBlock p) s.point2 (h.W.modularAction σ X)) - (h.stageFactor p).b (h.W.modularAction σ Y) s.point2 =
    (h.stageFactor p).b Y (upperRay (h.matrixBlock p) s.point2 X) - (h.stageFactor p).b Y s.point2
  rw [e1, e2]

theorem exists_move_weighted_copies {h : LocalExpansionData L} {p : Place2 L} {ι : Type} {ℓ : ι → h.W.M.F × h.W.M.F} {A : ℝ≥0}
    {ρ o : ℝ} (U : LocalApproximationData h p ℓ A ρ o) {y u : h.W.M.F} (hMem49 : (y, u) ∈ centeredPairOrbitNeighborhood h.toExt ℓ o)
    {z w : h.W.M.F} (hz : Small2 h.toExt ρ z) (hw : Small2 h.toExt ρ w)
    (hap : IsSeparatedSupport h.toExt {u} {z, w}) :
    ∃ (i : ι) (u₁ z₁ w₁ : h.W.M.F) (J : Finset CoordSlot), AvoidsZeroDirection J ∧ SupportedOn J z₁ ∧ SupportedOn J w₁ ∧
      HasZeroFirstMoment u₁ ∧ HasZeroFirstMoment z₁ ∧ HasZeroFirstMoment w₁ ∧ norm2 z₁ ≤ ρ ∧ norm2 w₁ ≤ ρ ∧
      dist u₁ ((permutingSymmetry h.toExt).φ (U.pointPairs i).2) ≤ U.θ ∧ norm2 ((permutingSymmetry h.toExt).φ (U.pointPairs i).2) ≤ ρ ∧
      U.s.toReductionData7.b z (U.s.toReductionData7.nu2 (A • (u ⊞₂ w))) - U.s.toReductionData7.b z (U.s.toReductionData7.nu2 (A • w)) =
        (IntegralModelData.rayGeometry (h.matrixBlock p)).busemannDifference U.s.point2 z₁ ((IntegralModelData.rayGeometry (h.matrixBlock p)).R U.s.point2 (A • (u₁ ⊞₂ w₁))) -
          (IntegralModelData.rayGeometry (h.matrixBlock p)).busemannDifference U.s.point2 z₁ ((IntegralModelData.rayGeometry (h.matrixBlock p)).R U.s.point2 (A • w₁)) := by
  obtain ⟨-, hu0, i, g, -, hdu⟩ := hMem49
  have hFirstMomentZero : u.mean2 = 0 := hu0
  have hDistUSmulLe : dist u (g • (ℓ i).2) ≤ o := hdu
  obtain ⟨k, I, J, hJDisjoint, -, hKAction, hSmulSupportedOnJ⟩ := exists_disjoint_uniform_copy h.toExt hap g⁻¹ U.I₀
  have hku := hKAction u (Set.mem_singleton u)
  have hKZSupportedOnJ : SupportedOn J (k • z) := hSmulSupportedOnJ z (by simp)
  have hKWSupportedOnJ : SupportedOn J (k • w) := hSmulSupportedOnJ w (by simp)
  obtain ⟨g1, hg1⟩ := (permutingSymmetry h.toExt).spec (I ∪ J ∪ U.I₀)
  have hISubsetUnion : I ⊆ I ∪ J ∪ U.I₀ := Finset.subset_union_left.trans Finset.subset_union_left
  have hJSubsetUnion : J ⊆ I ∪ J ∪ U.I₀ := Finset.subset_union_right.trans Finset.subset_union_left
  have s0 : U.I₀ ⊆ I ∪ J ∪ U.I₀ := Finset.subset_union_right
  have hPhiKUEq : (permutingSymmetry h.toExt).φ (k • u) = g1 • (k • u) := hg1 _ (hku.2.mono hISubsetUnion)
  have hPhiKZEq : (permutingSymmetry h.toExt).φ (k • z) = g1 • (k • z) := hg1 _ (hKZSupportedOnJ.mono hJSubsetUnion)
  have hφw : (permutingSymmetry h.toExt).φ (k • w) = g1 • (k • w) := hg1 _ (hKWSupportedOnJ.mono hJSubsetUnion)
  have hPhiScaledFormEq : (permutingSymmetry h.toExt).φ (U.pointPairs i).2 = g1 • (U.pointPairs i).2 := hg1 _ ((U.supported3 i).2.mono s0)
  have hφ1 : (permutingSymmetry h.toExt).φ (A • (k • u ⊞₂ k • w)) =
      A • ((permutingSymmetry h.toExt).φ (k • u) ⊞₂ (permutingSymmetry h.toExt).φ (k • w)) := by
    rw [hg1 _ (supported_on_smul2 A (supportedOn_add (hku.2.mono hISubsetUnion) (hKWSupportedOnJ.mono hJSubsetUnion))), hPhiKUEq, hφw, renaming_smul_box2]
  have hφ2 : (permutingSymmetry h.toExt).φ (A • (k • w)) = A • (permutingSymmetry h.toExt).φ (k • w) := by
    rw [hg1 _ (supported_on_smul2 A (hKWSupportedOnJ.mono hJSubsetUnion)), hφw, renaming_smul]
  obtain ⟨J₀, hJ₀⟩ := exists_common_support_list2 U.s.elems fun x hx => (U.s.eventually_low_gap_top x hx).imp fun _ hI => hI.2
  obtain ⟨σ, hSigmaAction, hSigmaSpec, weights, hIdentity, -, hSigmaMulLower⟩ := exists_fixing_shift_to_fresh_support U.s J₀ hJ₀ hJDisjoint.symm
  have hσ := increment_ray_renaming_of_fixed U.s σ hSigmaAction
  have hk : ∀ x, U.s.toReductionData7.b z (U.s.toReductionData7.nu2 x) = U.s.toReductionData7.b (k • z) (U.s.toReductionData7.nu2 (k • x)) := by
    intro x
    rw [ZetaTheory.ImportedHeightTransferSite.nu_action, ZetaTheory.ImportedHeightTransferSite.pairing_action_invariant]
  have hB : ∀ x, U.s.toReductionData7.b (k • z) (U.s.toReductionData7.nu2 x) =
      (IntegralModelData.rayGeometry (h.matrixBlock p)).busemannDifference U.s.point2 ((permutingSymmetry h.toExt).φ (k • z))
        ((IntegralModelData.rayGeometry (h.matrixBlock p)).R U.s.point2 ((permutingSymmetry h.toExt).φ x)) := by
    intro x
    rw [SumProductState.selectedShiftedBase_b_eq U.s (k • z) (m := U.s.toReductionData7.nu2 x) (U.s.toReductionData7.stageFactor.center_properties x x).2.1,
      SumProductState.translateWitt_shifted_nu] <;> rfl
  refine ⟨i, σ • (permutingSymmetry h.toExt).φ (k • u), σ • (permutingSymmetry h.toExt).φ (k • z),
    σ • (permutingSymmetry h.toExt).φ (k • w), weights, hIdentity, hSigmaMulLower _ hKZSupportedOnJ, hSigmaMulLower _ hKWSupportedOnJ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (σ • (permutingSymmetry h.toExt).φ (k • u)).mean2 = 0
    rw [hPhiKUEq, firstMoment_renaming, firstMoment_renaming, firstMoment_renaming]
    exact hFirstMomentZero
  · show (σ • (permutingSymmetry h.toExt).φ (k • z)).mean2 = 0
    rw [hPhiKZEq, firstMoment_renaming, firstMoment_renaming, firstMoment_renaming]
    exact hz.1
  · show (σ • (permutingSymmetry h.toExt).φ (k • w)).mean2 = 0
    rw [hφw, firstMoment_renaming, firstMoment_renaming, firstMoment_renaming]
    exact hw.1
  · rw [hPhiKZEq, normFromZero_renaming, normFromZero_renaming, normFromZero_renaming]
    exact hz.2
  · rw [hφw, normFromZero_renaming, normFromZero_renaming, normFromZero_renaming]
    exact hw.2
  · rw [← hSigmaSpec _ (U.supported3 i).2, dist_renaming, hPhiKUEq, hPhiScaledFormEq, dist_renaming, hku.1]
    have e : dist (g⁻¹ • u) (U.pointPairs i).2 = dist u (g • (U.pointPairs i).2) := by
      rw [← dist_renaming g, smul_inv_smul]
    rw [e]
    have t := dist_triangle u (g • (ℓ i).2) (g • (U.pointPairs i).2)
    rw [dist_renaming] at t
    have hDistBound := (U.controlled_approx_of_same_point i).2
    rw [dist_comm] at hDistBound
    linarith
  · rw [hPhiScaledFormEq, normFromZero_renaming]
    exact (U.norm_le i).2
  · calc U.s.toReductionData7.b z (U.s.toReductionData7.nu2 (A • (u ⊞₂ w))) - U.s.toReductionData7.b z (U.s.toReductionData7.nu2 (A • w))
        = U.s.toReductionData7.b (k • z) (U.s.toReductionData7.nu2 (A • (k • u ⊞₂ k • w))) -
            U.s.toReductionData7.b (k • z) (U.s.toReductionData7.nu2 (A • (k • w))) := by
          rw [hk (A • (u ⊞₂ w)), hk (A • w), renaming_smul_box2 k A u w, renaming_smul k A w]
      _ = (IntegralModelData.rayGeometry (h.matrixBlock p)).busemannDifference U.s.point2 ((permutingSymmetry h.toExt).φ (k • z))
            ((IntegralModelData.rayGeometry (h.matrixBlock p)).R U.s.point2 ((permutingSymmetry h.toExt).φ (A • (k • u ⊞₂ k • w)))) -
          (IntegralModelData.rayGeometry (h.matrixBlock p)).busemannDifference U.s.point2 ((permutingSymmetry h.toExt).φ (k • z))
            ((IntegralModelData.rayGeometry (h.matrixBlock p)).R U.s.point2 ((permutingSymmetry h.toExt).φ (A • (k • w)))) := by
          rw [hB, hB]
      _ = (IntegralModelData.rayGeometry (h.matrixBlock p)).busemannDifference U.s.point2 ((permutingSymmetry h.toExt).φ (k • z))
            ((IntegralModelData.rayGeometry (h.matrixBlock p)).R U.s.point2
              (A • ((permutingSymmetry h.toExt).φ (k • u) ⊞₂ (permutingSymmetry h.toExt).φ (k • w)))) -
          (IntegralModelData.rayGeometry (h.matrixBlock p)).busemannDifference U.s.point2 ((permutingSymmetry h.toExt).φ (k • z))
            ((IntegralModelData.rayGeometry (h.matrixBlock p)).R U.s.point2 (A • (permutingSymmetry h.toExt).φ (k • w))) := by
          rw [hφ1, hφ2]
      _ = _ := by
          rw [← renaming_smul_box2 σ A, ← renaming_smul σ A, hσ, hσ]

end ZetaTheory.ScalarExtensionEquiv.RayAdditionTransfer
