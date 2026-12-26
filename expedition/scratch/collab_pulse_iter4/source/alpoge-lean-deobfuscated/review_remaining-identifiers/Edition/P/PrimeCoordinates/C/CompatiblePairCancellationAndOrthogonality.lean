/- Reading edition
Derives cancellation and Gram orthogonality between compatible filtration pairs, then
shows orthogonality to profile generators is preserved by box sums, scaling and congruence
elements.
-/

module

public import P.PrimeCoordinates.B.BoundedProfileRealizations
public import P.PrimeCoordinates.F.FinitaryActionTransitivityAndReindexing

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.ProfileRealizations
open MetricCone CompleteCATZeroSpace EquivariantFiltrationPair WeightedCopies
theorem eq_of_norm_le_and_sq_le_gram {E : Type*} [MetricSpace E] [MetricCone E] {x y : E} (h : norm2 x ^ 2 ≤ norm2 y ^ 2)
    (h' : norm2 y ^ 2 ≤ pairing2 x y) : x = y := by
  rw [pairing2] at h'
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _)))

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M}
  {b : GroupAction2 (finitaryGL p) N}
section Basics
variable {X Y A A' C D T : EquivariantFiltrationPair a}
private theorem isOpposite_f_h_of_pair (X : EquivariantFiltrationPair a) (i : ℕ) : Filtration2.IsOpposite (X.f i) (X.h i) :=
  X.filtration_compatible (admissible_coordForm i) (by simp)
theorem cancelsAt_f_of_compatible2 (h : Compatible3 X Y) (i j : ℕ) : Y.cancelsAt i (X.f j) :=
  h.cancelsOnSteps_F (admissible_coordForm i) (by simp) (e_ne_zero2 j) <| by
    rcases eq_or_ne i j with rfl | hij; exacts [.inr ⟨1, (one_smul _ _).symm⟩, .inl (by simp [hij])]
theorem cancelsAt_h_of_compatible2 (h : Compatible3 X Y) (i j : ℕ) : Y.cancelsAt i (X.h j) :=
  h.cancelsOnSteps_H (admissible_coordForm i) (by simp) (admissible_coordForm j) <| by
    rcases eq_or_ne i j with rfl | hij
    exacts [.inr ⟨1, (one_smul _ _).symm⟩, .inl (by simp [hij.symm])]
theorem gram_h_f_eq_zero_of_ne (h : Compatible3 X Y) {i j : ℕ} (hij : i ≠ j) : pairing2 (X.h i) (Y.f j) = 0 := by
  rw [inner_comm, h.symm.gram_F_H_of_ne_zero (admissible_coordForm i) (e_ne_zero2 j)]; simp [hij]
theorem gram_f_f_eq_zero_of_ne (h : Compatible3 X Y) {i j : ℕ} (hij : i ≠ j) : pairing2 (X.f i) (Y.f j) = 0 := by
  simpa [h.gram_F_H_of_ne_zero (admissible_coordForm j) (e_ne_zero2 i), hij.symm] using
    ((isOpposite_f_h_of_pair Y j).compatible_iff_inner_add_eq_zero _).1 (cancelsAt_f_of_compatible2 h j i)
theorem f_box_h_eq_of_sumCertificate (hC : IsCompatibleSum A D C) (hT : IsCompatibleSum A' D T) (i : ℕ) :
    C.f i ⊞₂ T.h i = A.f i ⊞₂ A'.h i := by
  have o := isOpposite_f_h_of_pair D i
  rw [show C.f i = _ from hC.F (e_ne_zero2 i), show T.h i = _ from hT.H (admissible_coordForm i)]
  have hx := cancelsAt_f_of_compatible2 hC.1 i i
  have hy := cancelsAt_h_of_compatible2 hT.1 i i
  rw [← o.symm.box_add_assoc (o.compatible_box hx o.compatible_left).symm hy.symm, box_comm (A.f i ⊞₂ D.f i),
    ← o.box_add_assoc hy hx, o.box_opposite_cancel (o.compatible_box hy hx), box_comm]
theorem sumCertificate_transfer (h : IsCompatibleSum X Y C) (i : EquivariantEmbedding a b) : IsCompatibleSum (X.transfer3 i) (Y.transfer3 i) (C.transfer3 i) :=
  ⟨(transfer_compatible_iff i).2 h.1, (congrArg i.toFiltration3 h.2.1).trans (isoTransfer_add i.hom (i.size2 Unit) _ _),
    (congrArg i.toFiltration3 h.2.2).trans (isoTransfer_add i.hom (i.size2 Unit) _ _)⟩
theorem transfer_filtrations (X : EquivariantFiltrationPair a) (i : EquivariantEmbedding a b) :
    (X.transfer3 i).V = i.toFiltration3 X.V ∧ (X.transfer3 i).V' = i.toFiltration3 X.V' :=
  ⟨(isoTransfer_add i.hom (i.size2 Unit) _ _).symm, (isoTransfer_add i.hom (i.size2 Unit) _ _).symm⟩
theorem filtration_eq_of_rel {d : EquivariantDimensionMap a b} {X' : EquivariantFiltrationPair b} (h : d.AffineCompatible X X') :
    d.toFiltration3 X.V = X'.V ∧ d.toFiltration3 X.V' = X'.V' := by
  have f₁ : X'.f 1 = d.toFiltration3 (X.f 1) := h.F (e_ne_zero2 1)
  have h₁ : X'.h 1 = d.toFiltration3 (X.h 1) := h.H (admissible_coordForm 1)
  exact ⟨(toFiltration_box_of_gram_le d.toDimensionPreservingMap ((congrArg₂ pairing2 h.1 f₁).symm.trans
    (X'.gram_F_F_eq_zero.trans X.gram_F_F_eq_zero.symm)).le).trans (congrArg₂ (· ⊞₂ ·) h.1 f₁).symm,
    (toFiltration_box_of_gram_le d.toDimensionPreservingMap ((congrArg₂ pairing2 h.2 h₁).symm.trans
    (X'.gram_H_H_eq_zero.trans X.gram_H_H_eq_zero.symm)).le).trans (congrArg₂ (· ⊞₂ ·) h.2 h₁).symm⟩

end Basics

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] {X : EquivariantFiltrationPair a}
  (B : ProfileRealization X)
def IsOrthogonalWithZeroGram (i : ℕ) (u : M.F) : Prop := ∀ δ, (B.weight3 δ).cancelsAt i u ∧ pairing2 u ((B.weight3 δ).f i) = 0
variable {B} {i j : ℕ} {u v : M.F}
theorem IsOrthogonalWithZeroGram.gram_h_eq_zero (h : IsOrthogonalWithZeroGram B i u) (δ) : pairing2 u ((B.weight3 δ).h i) = 0 := by
  rw [(isOpposite_f_h_of_pair (B.weight3 δ) i).inner_opposite_eq_neg (h δ).1, (h δ).2, neg_zero]
theorem IsOrthogonalWithZeroGram.box (h : IsOrthogonalWithZeroGram B i u) (h' : IsOrthogonalWithZeroGram B i v) : IsOrthogonalWithZeroGram B i (u ⊞₂ v) := fun δ => by
  have o := isOpposite_f_h_of_pair (B.weight3 δ) i
  refine ⟨o.compatible_box (h δ).1 (h' δ).1, ?_⟩
  rw [inner_comm, o.inner_box_of_compatible (h δ).1 (h' δ).1, inner_comm, (h δ).2, inner_comm, (h' δ).2, add_zero]
theorem IsOrthogonalWithZeroGram.smul (h : IsOrthogonalWithZeroGram B i u) (t : ℝ≥0) : IsOrthogonalWithZeroGram B i (t • u) := fun δ =>
  ⟨(isOpposite_f_h_of_pair (B.weight3 δ) i).compatible_smul (h δ).1 t, by rw [inner_smul_left2, (h δ).2, mul_zero]⟩
theorem isolatedAt_f_of_ne (B : ProfileRealization X) (γ) (h : j ≠ i) : IsOrthogonalWithZeroGram B i ((B.weight3 γ).f j) := fun δ =>
  ⟨cancelsAt_f_of_compatible2 (B.realizations_compatible γ δ) i j, gram_f_f_eq_zero_of_ne (B.realizations_compatible γ δ) h⟩
theorem isolatedAt_h_of_ne (B : ProfileRealization X) (γ) (h : j ≠ i) : IsOrthogonalWithZeroGram B i ((B.weight3 γ).h j) := fun δ =>
  ⟨cancelsAt_h_of_compatible2 (B.realizations_compatible γ δ) i j, gram_h_f_eq_zero_of_ne (B.realizations_compatible γ δ) h⟩
theorem isolatedAt_principal_of_ne (B : ProfileRealization X) (γ γ') (h : j ≠ i) : IsOrthogonalWithZeroGram B i (B.level2 γ γ' j) :=
  (isolatedAt_f_of_ne B γ h).box (isolatedAt_h_of_ne B γ' h)
theorem IsOrthogonalWithZeroGram.level2 (h : IsOrthogonalWithZeroGram B i u) (γ γ') :
    Filtration2.CancelsOnSteps (B.level2 γ γ' i) (B.level2 γ' γ i) u ∧ pairing2 u (B.level2 γ γ' i) = 0 := by
  have o' := (isOpposite_f_h_of_pair (B.weight3 γ') i).symm
  have k₁ := (cancelsAt_f_of_compatible2 (B.realizations_compatible γ γ') i i).symm
  refine ⟨?_, ?_⟩
  · rw [ProfileRealization.level2, ProfileRealization.level2, box_comm ((B.weight3 γ').f i)]
    exact o'.cancels_on_steps_box (isOpposite_f_h_of_pair _ i) k₁ (cancelsAt_h_of_compatible2 (B.realizations_compatible γ γ') i i).symm (h γ').1.symm (h γ).1
  · rw [ProfileRealization.level2, o'.inner_box_left_of_compatible k₁ (h γ').1.symm, (h γ).2, h.gram_h_eq_zero, add_zero]
theorem f_box_h_scale_eq_principal (B : ProfileRealization X) (γ : GaloisWeightFamily (p := p)) (i : ℕ) :
    (B.weight3 γ.roundedProfile).f i ⊞₂ (((p : ℝ≥0) + 1) / 2) • (B.weight3 γ).h i = B.level2 γ.extendedProfile3 γ.roundingDeficit i := by
  have hC := B.add γ.extendedProfile3 (γ.roundedProfile.weightTruncatedSub γ.extendedProfile3) γ.roundedProfile fun _ =>
    (add_tsub_cancel_of_le tsub_le_self).symm
  have hT := B.add γ.roundingDeficit (γ.roundedProfile.weightTruncatedSub γ.extendedProfile3) (γ.smul ((p + 1) / 2)) fun μ => by
    change _ = _ - _ + (_ - (_ - _))
    rw [tsub_tsub_eq_min, min_comm, tsub_add_min]
  rw [← smul_H, ← (B.smul _ γ (γ.smul _) fun _ => rfl).H (admissible_coordForm i), f_box_h_eq_of_sumCertificate hC hT i]
  rfl
theorem transfer_principal_one_zero (B : ProfileRealization X) (γ γ') :
    a.toFiltration3 (swapCoords p 0 1) (B.level2 γ γ' 1) = B.level2 γ γ' 0 := by
  have hf : a.toFiltration3 (swapCoords p 0 1) ((B.weight3 γ).f 1) = (B.weight3 γ).f 0 := by
    rw [(B.weight3 γ).F_equivariant2 _ _ (e_ne_zero2 1), swapCoords_e, Equiv.swap_apply_right]
  have hh : a.toFiltration3 (swapCoords p 0 1) ((B.weight3 γ').h 1) = (B.weight3 γ').h 0 :=
    ((B.weight3 γ').H_equivariant _ _ (admissible_coordForm 1)).trans
      (congrArg _ ((dualAction_swapCoords_coordForm 0 1 1).trans (by rw [Equiv.swap_apply_right])))
  rw [ProfileRealization.level2, ProfileRealization.level2, action_box, hf, hh]

end AuxiliaryTheory.PrimeCoordinates.ProfileRealizations
