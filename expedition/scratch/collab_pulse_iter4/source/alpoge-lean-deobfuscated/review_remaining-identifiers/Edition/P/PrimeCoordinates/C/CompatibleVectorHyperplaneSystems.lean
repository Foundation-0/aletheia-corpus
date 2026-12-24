/- Reading edition
Defines finitaryGL-equivariant vector and hyperplane filtration systems, proves
2-plane box-sum invariance and Gram identities under compatibility, and relates
projective midpoints to plane box sums and limits of averaged coordinate swaps.
-/

module

public import P.PrimeCoordinates.S.SwapSymmetricMeansAndAsymptoticMaps
public import P.PrimeCoordinates.F.FinitaryLinearActionsAndDuality
import P.PrimeCoordinates.A.AdmissibleFramesAndPlaneInvariance
import P.PrimeCoordinates.O.OrthogonalBoxSumsAndGeodesicMeans
import P.Auxiliary.O.OrthogonalBoxCancellation
import P.Filtrations.O.OppositeFiltrationSumCompatibility
import P.Auxiliary.F.FiltrationRelativeIntegralBounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : FiniteRankModel.{0} K}
structure EquivariantFiltrationPair (a : GroupAction2 (finitaryGL p) M) where
  F : CoordSpace p → M.F
  H : CoordDual p → M.F
  F_equivariant : ∀ (g : finitaryGL p) d, d ≠ 0 → a.toFiltration3 g (F d) = F (g.1 d)
  G_equivariant : ∀ (g : finitaryGL p) φ, IsAdmissibleForm p φ → a.toFiltration3 g (H φ) = H (φ ∘ₗ g.1.symm.toLinearMap)
  F_smul_invariant : ∀ (c : ZMod p) d, c ≠ 0 → F (c • d) = F d
  H_smul_invariant : ∀ (c : ZMod p) φ, c ≠ 0 → H (c • φ) = H φ
  mean : (F (e p 0)).firstMoment = 0
  isOpposite_base : Filtration2.IsOpposite (F (e p 0)) (H (coordForm2 p 0))
  inner_zero_left3 : pairing2 (F (e p 0)) (F (e p 1)) = 0
  inner_zero_middle : pairing2 (F (e p 0)) (H (coordForm2 p 1)) = 0
  inner_zero_right3 : pairing2 (H (coordForm2 p 0)) (H (coordForm2 p 1)) = 0
  F_add_box_eq : F (e p 0 + e p 1) ⊞₂ F (e p 1) = F (e p 0) ⊞₂ F (e p 1)
  G_add_box_eq : H (coordForm2 p 0 + coordForm2 p 1) ⊞₂ H (coordForm2 p 1) = H (coordForm2 p 0) ⊞₂ H (coordForm2 p 1)
structure VectorFiltrationSystem (a : GroupAction2 (finitaryGL p) M) where
  F : CoordSpace p → M.F
  F_equivariant : ∀ (g : finitaryGL p) d, d ≠ 0 → a.toFiltration3 g (F d) = F (g.1 d)
  F_smul_invariant : ∀ (c : ZMod p) d, c ≠ 0 → F (c • d) = F d
  mean : (F (e p 0)).firstMoment = 0
  inner_zero_left3 : pairing2 (F (e p 0)) (F (e p 1)) = 0
  F_add_box_eq : F (e p 0 + e p 1) ⊞₂ F (e p 1) = F (e p 0) ⊞₂ F (e p 1)
variable {a : GroupAction2 (finitaryGL p) M} {b : GroupAction2 (finitaryGL p) N}
namespace EquivariantFiltrationPair
abbrev f (X : EquivariantFiltrationPair a) (i : ℕ) : M.F := X.F (e p i)
abbrev h (X : EquivariantFiltrationPair a) (i : ℕ) : M.F := X.H (coordForm2 p i)
abbrev cancelsAt (X : EquivariantFiltrationPair a) (i : ℕ) (z : M.F) : Prop := Filtration2.CancelsOnSteps (X.f i) (X.h i) z
def Eqv (X Y : EquivariantFiltrationPair a) : Prop := X.f 0 = Y.f 0 ∧ X.h 0 = Y.h 0
def Compatible3 (X Y : EquivariantFiltrationPair a) : Prop :=
  Y.cancelsAt 0 (X.f 0) ∧ Y.cancelsAt 0 (X.h 0) ∧ Y.cancelsAt 0 (X.f 1) ∧ Y.cancelsAt 0 (X.h 1)
def projectiveHalfBoxSum (X : EquivariantFiltrationPair a) (s : OnePoint (ZMod p)) : M.F := (1 / 2 : ℝ≥0) • (X.F (projectiveVector s) ⊞₂ X.H (projectiveForm2 s))
abbrev pairing4 (X Y : EquivariantFiltrationPair a) : ℝ := pairing2 (X.f 0) (Y.f 0)
def V (X : EquivariantFiltrationPair a) : M.F := X.f 0 ⊞₂ X.f 1
def V' (X : EquivariantFiltrationPair a) : M.F := X.h 0 ⊞₂ X.h 1
variable {X Y Z : EquivariantFiltrationPair a}

section PairingTheory
open FrameGeometry
variable {u v : CoordSpace p} {φ ψ : CoordDual p}
private theorem action_f (X : EquivariantFiltrationPair a) (g : finitaryGL p) (i : ℕ) : a.toFiltration3 g (X.f i) = X.F (g.1 (e p i)) :=
  X.F_equivariant g _ (e_ne_zero2 i)
private theorem action_h (X : EquivariantFiltrationPair a) (g : finitaryGL p) (i : ℕ) : a.toFiltration3 g (X.h i) = X.H (dualAction g (coordForm2 p i)) :=
  X.G_equivariant g _ (admissible_coordForm i)
private structure IsTransportedPair (a : GroupAction2 (finitaryGL p) M) (g : finitaryGL p) (u v : CoordSpace p) (φ ψ : CoordDual p) : Prop where
  f₀ : ∀ X : EquivariantFiltrationPair a, X.F u = a.toFiltration3 g (X.f 0)
  f₁ : ∀ X : EquivariantFiltrationPair a, X.F v = a.toFiltration3 g (X.f 1)
  h₀ : ∀ X : EquivariantFiltrationPair a, X.H φ = a.toFiltration3 g (X.h 0)
  h₁ : ∀ X : EquivariantFiltrationPair a, X.H ψ = a.toFiltration3 g (X.h 1)
private theorem exists_action_realizing_frame (a : GroupAction2 (finitaryGL p) M) (h : Frame2 u v φ ψ) : ∃ g, IsTransportedPair a g u v φ ψ := by
  have normed : Frame2 u v ((φ u)⁻¹ • φ) ((ψ v)⁻¹ • ψ) :=
    ⟨h.admissiblePhi.smul (inv_ne_zero h.hPhiUNeZero), h.admissiblePsi.smul (inv_ne_zero h.hPsiVNeZero), by simp [h.hPhiUNeZero], by simp [h.hPsiVNeZero],
      by simp [h.eq₁], by simp [h.eq₂]⟩
  obtain ⟨g, e₀, e₁, s₀, s₁⟩ := normed.exists_finitaryGL_of_normalized (by simp [h.hPhiUNeZero]) (by simp [h.hPsiVNeZero])
  exact ⟨g, fun X => by rw [action_f, e₀], fun X => by rw [action_f, e₁],
    fun X => by rw [action_h, s₀, X.H_smul_invariant _ _ (inv_ne_zero h.hPhiUNeZero)],
    fun X => by rw [action_h, s₁, X.H_smul_invariant _ _ (inv_ne_zero h.hPsiVNeZero)]⟩
private theorem gram_action (g : finitaryGL p) (x y : M.F) : pairing2 (a.toFiltration3 g x) (a.toFiltration3 g y) = pairing2 x y := gram_mapFiltration _ _ x y
private theorem cancelsOnSteps_action2 (g : finitaryGL p) {x y z : M.F} (h : Filtration2.CancelsOnSteps x y z) :
    Filtration2.CancelsOnSteps (a.toFiltration3 g x) (a.toFiltration3 g y) (a.toFiltration3 g z) := (mapFiltration_cancelsOnSteps_iff _ _).2 h
private theorem exists_action_realizing_vector (a : GroupAction2 (finitaryGL p) M) (hu : u ≠ 0) : ∃ g, ∀ X : EquivariantFiltrationPair a, X.F u = a.toFiltration3 g (X.f 0) := by
  obtain ⟨_, _, _, fr⟩ := exists_frame_of_vector_ne_zero hu
  exact (exists_action_realizing_frame a fr).imp fun _ m => m.f₀
private theorem exists_action_realizing_form (a : GroupAction2 (finitaryGL p) M) (hφ : IsAdmissibleForm p φ) :
    ∃ g, ∀ X : EquivariantFiltrationPair a, X.H φ = a.toFiltration3 g (X.h 0) := by
  obtain ⟨_, _, _, fr⟩ := exists_frame_of_admissible_form hφ
  exact (exists_action_realizing_frame a fr).imp fun _ m => m.h₀
private theorem exists_action_realizing_pair (a : GroupAction2 (finitaryGL p) M) (hφ : IsAdmissibleForm p φ) (h : φ u ≠ 0) :
    ∃ g, ∀ X : EquivariantFiltrationPair a, X.F u = a.toFiltration3 g (X.f 0) ∧ X.H φ = a.toFiltration3 g (X.h 0) := by
  obtain ⟨_, _, fr⟩ := exists_frame_of_eval_ne_zero hφ h
  exact (exists_action_realizing_frame a fr).imp fun _ m X => ⟨m.f₀ X, m.h₀ X⟩
end PairingTheory
open FrameGeometry

theorem Eqv.F (h : Eqv X Y) {d} (hd : d ≠ 0) : X.F d = Y.F d := by
  obtain ⟨g, m⟩ := exists_action_realizing_vector a hd
  rw [m, m, h.1]
theorem Eqv.H (h : Eqv X Y) {φ} (hφ : IsAdmissibleForm p φ) : X.H φ = Y.H φ := by
  obtain ⟨g, m⟩ := exists_action_realizing_form a hφ
  rw [m, m, h.2]
theorem isOpposite_F_H (X : EquivariantFiltrationPair a) {d φ} (hφ : IsAdmissibleForm p φ) (h : φ d ≠ 0) : Filtration2.IsOpposite (X.F d) (X.H φ) := by
  obtain ⟨g, m⟩ := exists_action_realizing_pair a hφ h
  rw [(m X).1, (m X).2]
  exact (mapFiltration_isOpposite_iff _ _).2 X.isOpposite_base
theorem firstMoment_F_eq_zero (X : EquivariantFiltrationPair a) {d} (hd : d ≠ 0) : (X.F d).firstMoment = 0 := by
  obtain ⟨g, m⟩ := exists_action_realizing_vector a hd
  rw [m]
  exact (firstMoment_mapFiltration _ _ _).trans X.mean
theorem firstMoment_H_eq_zero (X : EquivariantFiltrationPair a) {φ} (hφ : IsAdmissibleForm p φ) : (X.H φ).firstMoment = 0 := by
  obtain ⟨d, hd⟩ := exists_eval_ne_zero_of_admissible hφ
  rw [(X.isOpposite_F_H hφ hd).firstMoment, X.firstMoment_F_eq_zero fun e => hd (by simp [e]), neg_zero]
theorem norm_F_eq (X : EquivariantFiltrationPair a) {d} (hd : d ≠ 0) : norm2 (X.F d) = norm2 (X.f 0) := by
  obtain ⟨g, m⟩ := exists_action_realizing_vector a hd
  rw [m]
  exact norm_mapFiltration _ _ _
theorem norm_H_eq (X : EquivariantFiltrationPair a) {φ} (hφ : IsAdmissibleForm p φ) : norm2 (X.H φ) = norm2 (X.f 0) := by
  obtain ⟨d, hd⟩ := exists_eval_ne_zero_of_admissible hφ
  rw [(X.isOpposite_F_H hφ hd).norm_eq2, X.norm_F_eq fun e => hd (by simp [e])]

private theorem exists_action_swapping_frame (a : GroupAction2 (finitaryGL p) M) : ∃ g, IsTransportedPair a g (e p 1) (e p 0) (coordForm2 p 1) (coordForm2 p 0) :=
  exists_action_realizing_frame a (frame_coord one_ne_zero)
private theorem gram_f_one_h_zero (X : EquivariantFiltrationPair a) : pairing2 (X.f 1) (X.h 0) = 0 := by
  obtain ⟨g, m⟩ := exists_action_swapping_frame a
  rw [f, h, m.f₀, m.h₁, gram_action, X.inner_zero_middle]
theorem compatible_refl (X : EquivariantFiltrationPair a) : Compatible3 X X :=
  ⟨X.isOpposite_base.compatible_left, X.isOpposite_base.compatible_right,
    (X.isOpposite_base.compatible_iff_inner_add_eq_zero _).2 (by rw [inner_comm _ (X.F _), X.inner_zero_left3, X.gram_f_one_h_zero, add_zero]),
    (X.isOpposite_base.compatible_iff_inner_add_eq_zero _).2 (by rw [inner_comm _ (X.F _), X.inner_zero_middle, inner_comm, X.inner_zero_right3, add_zero])⟩
private theorem Compatible3.cancelsOnSteps_frame (h : Compatible3 X Y) {u v φ ψ} (fr : Frame2 u v φ ψ) :
    Filtration2.CancelsOnSteps (Y.F u) (Y.H φ) (X.F u) ∧ Filtration2.CancelsOnSteps (Y.F u) (Y.H φ) (X.H φ) ∧
      Filtration2.CancelsOnSteps (Y.F u) (Y.H φ) (X.F v) ∧ Filtration2.CancelsOnSteps (Y.F u) (Y.H φ) (X.H ψ) := by
  obtain ⟨g, m⟩ := exists_action_realizing_frame a fr
  simp only [m.f₀, m.f₁, m.h₀, m.h₁]
  exact ⟨cancelsOnSteps_action2 g h.1, cancelsOnSteps_action2 g h.2.1, cancelsOnSteps_action2 g h.2.2.1, cancelsOnSteps_action2 g h.2.2.2⟩
theorem Compatible3.symm (h : Compatible3 X Y) : Compatible3 Y X := by
  have hSwapCancels := cancelsOnSteps_swap_opposite_pairs X.isOpposite_base Y.isOpposite_base h.1 h.2.1
  have hFrameCancels := h.cancelsOnSteps_frame (frame_coord one_ne_zero)
  have hSwapCancelsOne := cancelsOnSteps_swap_opposite_pairs X.isOpposite_base (Y.isOpposite_F_H (admissible_coordForm 1) (by simp)) hFrameCancels.2.2.1 hFrameCancels.2.2.2
  exact ⟨hSwapCancels.1, hSwapCancels.2, hSwapCancelsOne.1, hSwapCancelsOne.2⟩
theorem Compatible3.congr {X' Y'} (h : Compatible3 X Y) (hX : Eqv X X') (hY : Eqv Y Y') : Compatible3 X' Y' := by
  have f₁ : X.f 1 = X'.f 1 := hX.F (e_ne_zero2 1)
  have h₁ : X.h 1 = X'.h 1 := hX.H (admissible_coordForm 1)
  rw [Compatible3, cancelsAt, cancelsAt, cancelsAt, cancelsAt, ← hX.1, ← hX.2, ← hY.1, ← hY.2, ← f₁, ← h₁]
  exact h
theorem Compatible3.cancelsOnSteps_F (h : Compatible3 X Y) {d φ v} (hφ : IsAdmissibleForm p φ) (hd : φ d ≠ 0) (hWitness : v ≠ 0)
    (hf : φ v = 0 ∨ ∃ c : ZMod p, v = c • d) : Filtration2.CancelsOnSteps (Y.F d) (Y.H φ) (X.F v) := by
  obtain hf | ⟨c, rfl⟩ := hf
  · obtain ⟨_, fr⟩ := exists_frame_second_form hφ hd hWitness hf
    exact (h.cancelsOnSteps_frame fr).2.2.1
  · obtain ⟨_, _, fr⟩ := exists_frame_of_eval_ne_zero hφ hd
    rw [X.F_smul_invariant c d (left_ne_zero_of_smul hWitness)]
    exact (h.cancelsOnSteps_frame fr).1
theorem Compatible3.cancelsOnSteps_H (h : Compatible3 X Y) {d φ ψ} (hφ : IsAdmissibleForm p φ) (hd : φ d ≠ 0) (hψ : IsAdmissibleForm p ψ)
    (hf : ψ d = 0 ∨ ∃ c : ZMod p, ψ = c • φ) : Filtration2.CancelsOnSteps (Y.F d) (Y.H φ) (X.H ψ) := by
  obtain hf | ⟨c, rfl⟩ := hf
  · obtain ⟨_, fr⟩ := exists_frame_second_vector hφ hd hψ hf
    exact (h.cancelsOnSteps_frame fr).2.2.2
  · obtain ⟨_, _, fr⟩ := exists_frame_of_eval_ne_zero hφ hd
    rw [X.H_smul_invariant c φ (left_ne_zero_of_smul hψ.1)]
    exact (h.cancelsOnSteps_frame fr).2.1
theorem partialBoxSum_norm_sq (X : EquivariantFiltrationPair a) (ι : ℕ ↪ ℕ) (n) :
    norm2 (partialBoxSum (fun i => X.f (ι i)) n) ^ 2 = norm2 (X.f 0) ^ 2 * n ∧
      norm2 (partialBoxSum (fun i => X.h (ι i)) n) ^ 2 = norm2 (X.f 0) ^ 2 * n := by
  have hOppositeReindexed : ∀ i, Filtration2.IsOpposite (X.f (ι i)) (X.h (ι i)) := fun i => X.isOpposite_F_H (admissible_coordForm _) (by simp)
  have fr : ∀ {i k}, i < k → Frame2 (e p (ι k)) (e p (ι i)) (coordForm2 p (ι k)) (coordForm2 p (ι i)) :=
    fun hik => frame_coord (ι.injective.ne hik.ne')
  refine ⟨norm_partialBoxSum_sq hOppositeReindexed (fun i => X.norm_F_eq (e_ne_zero2 _)) (fun i k hik => ?_) n,
    norm_partialBoxSum_sq (fun i => (hOppositeReindexed i).symm) (fun i => X.norm_H_eq (admissible_coordForm _)) (fun i k hik => ?_) n⟩
  · obtain ⟨g, m⟩ := exists_action_realizing_frame a (fr hik)
    exact ⟨(hOppositeReindexed k).pairingSumZero_of_cancelsOnSteps (X.compatible_refl.cancelsOnSteps_frame (fr hik)).2.2.1, by rw [f, f, m.f₀, m.f₁, gram_action, X.inner_zero_left3]⟩
  · obtain ⟨g, m⟩ := exists_action_realizing_frame a (fr hik)
    exact ⟨((hOppositeReindexed k).pairingSumZero_of_cancelsOnSteps (X.compatible_refl.cancelsOnSteps_frame (fr hik)).2.2.2).symm, by rw [h, h, m.h₀, m.h₁, gram_action, X.inner_zero_right3]⟩

private theorem cross_gram_nonpos (X Y : EquivariantFiltrationPair a) : (pairing2 (X.f 1) (Y.f 0) ≤ 0 ∧ pairing2 (X.f 1) (Y.h 0) ≤ 0) ∧
    pairing2 (X.h 1) (Y.f 0) ≤ 0 ∧ pairing2 (X.h 1) (Y.h 0) ≤ 0 := by
  choose g m using fun i : ℕ => exists_action_realizing_frame a (frame_coord (p := p) (Nat.succ_ne_zero i).symm)
  have lines := fun n => (X.partialBoxSum_norm_sq succEmbedding n).1.le
  have hyps := fun n => (X.partialBoxSum_norm_sq succEmbedding n).2.le
  refine ⟨⟨inner_lower_bound_nonpos_of_growth (ξ := Y.f 0) lines fun i => ?_, inner_lower_bound_nonpos_of_growth (ξ := Y.h 0) lines fun i => ?_⟩,
    inner_lower_bound_nonpos_of_growth (ξ := Y.f 0) hyps fun i => ?_, inner_lower_bound_nonpos_of_growth (ξ := Y.h 0) hyps fun i => ?_⟩
  · rw [← gram_action (g i), ← (m i).f₁, ← (m i).f₀]; rfl
  · rw [← gram_action (g i), ← (m i).f₁, ← (m i).h₀]; rfl
  · rw [← gram_action (g i), ← (m i).h₁, ← (m i).f₀]; rfl
  · rw [← gram_action (g i), ← (m i).h₁, ← (m i).h₀]; rfl
private structure FrameGramIdentities (X Y : EquivariantFiltrationPair a) (u v : CoordSpace p) (φ ψ : CoordDual p) : Prop where
  gramFFPairing : pairing2 (X.F u) (Y.F u) = pairing4 X Y
  gramFHNegPairing : pairing2 (X.F u) (Y.H φ) = -pairing4 X Y
  HF : pairing2 (X.H φ) (Y.F u) = -pairing4 X Y
  HH : pairing2 (X.H φ) (Y.H φ) = pairing4 X Y
  gramFFZero : pairing2 (X.F v) (Y.F u) = 0
  gramFHZero : pairing2 (X.F v) (Y.H φ) = 0
  gramHFZero : pairing2 (X.H ψ) (Y.F u) = 0
  gramHHZero : pairing2 (X.H ψ) (Y.H φ) = 0
private theorem Compatible3.frameGramIdentities (h : Compatible3 X Y) {u v φ ψ} (fr : Frame2 u v φ ψ) : FrameGramIdentities X Y u v φ ψ := by
  obtain ⟨g, m⟩ := exists_action_realizing_frame a fr
  obtain ⟨⟨n₁, n₂⟩, n₃, n₄⟩ := cross_gram_nonpos X Y
  have k₁ := (Y.isOpposite_base.compatible_iff_inner_add_eq_zero _).1 h.1
  have k₂ := (Y.isOpposite_base.compatible_iff_inner_add_eq_zero _).1 h.2.1
  have k₃ := (Y.isOpposite_base.compatible_iff_inner_add_eq_zero _).1 h.2.2.1
  have k₄ := (Y.isOpposite_base.compatible_iff_inner_add_eq_zero _).1 h.2.2.2
  have hInnerRelation := (X.isOpposite_base.compatible_iff_inner_add_eq_zero _).1 h.symm.1
  rw [inner_comm _ (X.F _), inner_comm _ (X.H _)] at hInnerRelation
  constructor <;> simp only [m.f₀, m.f₁, m.h₀, m.h₁, gram_action] <;> linarith
theorem Compatible3.gram_F_F_same (h : Compatible3 X Y) {d} (hd : d ≠ 0) : pairing2 (X.F d) (Y.F d) = pairing4 X Y := by
  obtain ⟨_, _, _, fr⟩ := exists_frame_of_vector_ne_zero hd
  exact (h.frameGramIdentities fr).gramFFPairing
theorem Compatible3.gram_H_H_same (h : Compatible3 X Y) {φ} (hφ : IsAdmissibleForm p φ) : pairing2 (X.H φ) (Y.H φ) = pairing4 X Y := by
  obtain ⟨_, _, _, fr⟩ := exists_frame_of_admissible_form hφ
  exact (h.frameGramIdentities fr).HH
theorem Compatible3.gram_F_H_of_ne_zero (h : Compatible3 X Y) {d φ} (hφ : IsAdmissibleForm p φ) (hd : d ≠ 0) :
    pairing2 (X.F d) (Y.H φ) = if φ d = 0 then 0 else -pairing4 X Y := by
  split_ifs with h₀
  · obtain ⟨_, _, fr⟩ := exists_frame_of_mem_ker hφ hd h₀
    exact (h.frameGramIdentities fr).gramFHZero
  · obtain ⟨_, _, fr⟩ := exists_frame_of_eval_ne_zero hφ h₀
    exact (h.frameGramIdentities fr).gramFHNegPairing
theorem Compatible3.gram_F_F_of_linearIndependent (h : Compatible3 X Y) {u v} (huv : LinearIndependent (ZMod p) ![u, v]) :
    pairing2 (X.F u) (Y.F v) = 0 := by
  obtain ⟨_, _, fr, -⟩ := exists_normalized_frame_forms huv
  exact (h.frameGramIdentities fr.symm).gramFFZero
theorem Compatible3.gram_H_H_of_linearIndependent (h : Compatible3 X Y) {φ ψ} (hφ : IsAdmissibleForm p φ) (hψ : IsAdmissibleForm p ψ)
    (huv : LinearIndependent (ZMod p) ![φ, ψ]) : pairing2 (X.H φ) (Y.H ψ) = 0 := by
  obtain ⟨_, _, fr, -⟩ := exists_normalized_frame_vectors hφ hψ huv
  exact (h.frameGramIdentities fr.symm).gramHHZero
private theorem toFiltration_box2 (g : finitaryGL p) (x y : M.F) : a.toFiltration3 g (x ⊞₂ y) = a.toFiltration3 g x ⊞₂ a.toFiltration3 g y := isoTransfer_add _ _ x y
theorem box_F_eq_of_span_eq (X : EquivariantFiltrationPair a) {u v u' v'} (h : LinearIndependent (ZMod p) ![u, v])
    (hs : Submodule.span (ZMod p) {u, v} = Submodule.span (ZMod p) {u', v'}) :
    X.F u ⊞₂ X.F v = X.F u' ⊞₂ X.F v' := by
  refine pair_eq_of_span_eq (P := ⊤) (B := fun u v => X.F u ⊞₂ X.F v) (fun _ _ => box_comm _ _)
    (fun c u v hc => by rw [X.F_smul_invariant c u hc]) (fun u _ v _ huv => ?_) trivial trivial h hs
  obtain ⟨φ, ψ, fr, h₁, h₂⟩ := exists_normalized_frame_forms huv
  obtain ⟨g, rfl, rfl, -⟩ := fr.exists_finitaryGL_of_normalized h₁ h₂
  have ne : e p 0 + e p 1 ≠ 0 := fun e => by simpa using congrArg (coordForm2 p 0) e
  rw [← map_add, ← X.F_equivariant g _ ne, ← action_f, ← action_f, ← toFiltration_box2, ← toFiltration_box2, X.F_add_box_eq]
theorem box_H_eq_of_span_eq (X : EquivariantFiltrationPair a) {u v u' v'} (hu : IsAdmissibleForm p u) (hWitness : IsAdmissibleForm p v)
    (h : LinearIndependent (ZMod p) ![u, v])
    (hs : Submodule.span (ZMod p) {u, v} = Submodule.span (ZMod p) {u', v'}) :
    X.H u ⊞₂ X.H v = X.H u' ⊞₂ X.H v' := by
  refine pair_eq_of_span_eq (P := finitelySupportedDual p) (B := fun u v => X.H u ⊞₂ X.H v) (fun _ _ => box_comm _ _)
    (fun c u v hc => by rw [X.H_smul_invariant c u hc]) (fun φ hφ ψ hψ huv => ?_) hu.2 hWitness.2 h hs
  obtain ⟨u, v, fr, h₁, h₂⟩ := exists_normalized_frame_vectors ⟨huv.ne_zero 0, hφ⟩ ⟨huv.ne_zero 1, hψ⟩ huv
  obtain ⟨g, -, -, rfl, rfl⟩ := fr.exists_finitaryGL_of_normalized h₁ h₂
  have fin : IsAdmissibleForm p (coordForm2 p 0 + coordForm2 p 1) := ⟨fun e => by simpa using LinearMap.congr_fun e (PrimeCoordinates.e p 0),
    (finitelySupportedDual p).add_mem (admissible_coordForm 0).2 (admissible_coordForm 1).2⟩
  rw [← LinearMap.add_comp, ← X.G_equivariant g _ fin, ← action_h, ← action_h, ← toFiltration_box2, ← toFiltration_box2, X.G_add_box_eq]
private theorem frame_box_opposite_and_cancels (X : EquivariantFiltrationPair a) {u v φ ψ} (fr : Frame2 u v φ ψ) :
    Filtration2.IsOpposite (X.F u ⊞₂ X.F v) (X.H φ ⊞₂ X.H ψ) ∧ ∀ z, Filtration2.CancelsOnSteps (X.F u) (X.H φ) z → Filtration2.CancelsOnSteps (X.F v) (X.H ψ) z →
      Filtration2.CancelsOnSteps (X.F u ⊞₂ X.F v) (X.H φ ⊞₂ X.H ψ) z := by
  have o₁ := X.isOpposite_F_H fr.admissiblePhi fr.hPhiUNeZero
  have o₂ := X.isOpposite_F_H fr.admissiblePsi fr.hPsiVNeZero
  obtain ⟨k₁, k₂⟩ := (X.compatible_refl.cancelsOnSteps_frame fr.symm).2.2
  exact ⟨o₂.box o₁ k₁ k₂, fun z h₁ h₂ => o₂.cancels_on_steps_box o₁ k₁ k₂ h₂ h₁⟩
theorem opposite_V (X : EquivariantFiltrationPair a) : Filtration2.IsOpposite X.V X.V' := (X.frame_box_opposite_and_cancels (frame_coord zero_ne_one)).1
theorem gram_indicator_zero_of_cellSplit (X : EquivariantFiltrationPair a) {χ : CoordDual p} (hχ : χ = 0 ∨ IsAdmissibleForm p χ) {S : M.Sub Unit}
    (h : ∀ v ψ, χ v = 0 → IsAdmissibleForm p ψ → ψ v ≠ 0 → Filtration2.IsCellSplit (X.F v) (X.H ψ) S) {v ψ} (hWitness : χ v = 0)
    (hψ : IsAdmissibleForm p ψ) (h' : ψ v ≠ 0) : pairing2 (Filtration2.indicator2 S) (X.F v) = 0 ∧ pairing2 (Filtration2.indicator2 S) (X.H ψ) = 0 := by
  obtain ⟨N, hN⟩ := exists_tail_admissible_form hχ hψ h'
  have hShiftedPairings : ∀ i, pairing2 (Filtration2.indicator2 S) (X.f (i + N)) = pairing2 (Filtration2.indicator2 S) (X.F v) ∧
      pairing2 (Filtration2.indicator2 S) (X.h (i + N)) = -pairing2 (Filtration2.indicator2 S) (X.F v) := fun i => by
    obtain ⟨hn, ψ', fin, n₁, n₂⟩ := hN (i + N) (Nat.le_add_left N i)
    have k₁ : _ + _ = _ := h v ψ' hWitness fin n₁
    have k₂ : _ + _ = _ := h _ ψ' hn fin n₂
    have k₃ : _ + _ = _ := h _ _ hn (admissible_coordForm (i + N)) (by simp)
    constructor <;> linarith
  have le := inner_lower_bound_nonpos_of_growth (ξ := Filtration2.indicator2 S) (fun n => (X.partialBoxSum_norm_sq (addRightEmbedding N) n).1.le)
    fun i => ((inner_comm _ _).trans (hShiftedPairings i).1).ge
  have ge := inner_lower_bound_nonpos_of_growth (ξ := Filtration2.indicator2 S) (fun n => (X.partialBoxSum_norm_sq (addRightEmbedding N) n).2.le)
    fun i => ((inner_comm _ _).trans (hShiftedPairings i).2).ge
  have k : _ + _ = _ := h v ψ hWitness hψ h'
  constructor <;> linarith

theorem opposite_projective_midpoints (X : EquivariantFiltrationPair a) {s t} (h : s ≠ t) : Filtration2.IsOpposite (X.projectiveHalfBoxSum s) (X.projectiveHalfBoxSum t) := by
  have fr := frame_projective h
  obtain ⟨k₁, k₂⟩ := (X.compatible_refl.cancelsOnSteps_frame fr.symm).2.2
  have := (X.isOpposite_F_H fr.admissiblePsi fr.hPsiVNeZero).symm.box (X.isOpposite_F_H fr.admissiblePhi fr.hPhiUNeZero) k₁.symm k₂.symm
  rw [box_comm (X.H _)] at this
  exact this.smul _
private theorem Compatible3.gram_mixed_frame_boxes (h : Compatible3 X Y) {u v φ ψ} (fr : Frame2 u v φ ψ) :
    pairing2 (X.F u ⊞₂ X.H ψ) (Y.F u ⊞₂ Y.H ψ) = 2 * pairing4 X Y ∧ pairing2 (X.F u ⊞₂ X.H ψ) (Y.F v ⊞₂ Y.H φ) = -(2 * pairing4 X Y) := by
  have hXOppositeZero := X.isOpposite_F_H fr.admissiblePsi fr.hPsiVNeZero
  have hFrameLeft := Y.isOpposite_F_H fr.admissiblePhi fr.hPhiUNeZero
  have hFrameRight := Y.isOpposite_F_H fr.admissiblePsi fr.hPsiVNeZero
  have hSymmEq := (hXOppositeZero.pairingSumZero_of_cancelsOnSteps (X.compatible_refl.cancelsOnSteps_frame fr.symm).2.2.1).symm
  obtain ⟨hFrame1, hFrame2, hFrame3, hFrame4⟩ := h.symm.cancelsOnSteps_frame fr.symm
  have t := h.frameGramIdentities fr
  have t' := h.frameGramIdentities fr.symm
  constructor
  · rw [PairingSumZero.gram_add_add hXOppositeZero.symm hFrameRight.symm hSymmEq (hXOppositeZero.pairingSumZero_of_cancelsOnSteps hFrame3).symm (hXOppositeZero.pairingSumZero_of_cancelsOnSteps hFrame2).symm
      (hFrameRight.pairingSumZero_of_cancelsOnSteps (h.cancelsOnSteps_frame fr.symm).2.2.1).symm (hFrameRight.pairingSumZero_of_cancelsOnSteps (Y.compatible_refl.cancelsOnSteps_frame fr.symm).2.2.1).symm
      (hFrameRight.pairingSumZero_of_cancelsOnSteps (h.cancelsOnSteps_frame fr.symm).2.1).symm, t.gramFFPairing, t.gramHFZero, t'.gramFHZero, t'.HH]
    ring
  · rw [PairingSumZero.gram_add_add hXOppositeZero.symm hFrameLeft.symm hSymmEq (hXOppositeZero.pairingSumZero_of_cancelsOnSteps hFrame1).symm (hXOppositeZero.pairingSumZero_of_cancelsOnSteps hFrame4).symm
      (hFrameLeft.pairingSumZero_of_cancelsOnSteps (h.cancelsOnSteps_frame fr).1).symm (hFrameLeft.pairingSumZero_of_cancelsOnSteps (Y.compatible_refl.cancelsOnSteps_frame fr).2.2.1).symm
      (hFrameLeft.pairingSumZero_of_cancelsOnSteps (h.cancelsOnSteps_frame fr).2.2.2).symm, t'.gramFFZero, t'.HF, t.gramFHNegPairing, t.gramHHZero]
    ring
private theorem exists_box_decomposition (s : OnePoint (ZMod p)) : ∃ t, s ≠ t ∧ ∀ X : EquivariantFiltrationPair a,
    X.V = X.F (projectiveVector s) ⊞₂ X.F (projectiveVector t) ∧ X.V' = X.H (projectiveForm2 t) ⊞₂ X.H (projectiveForm2 s) := by
  have fr : Frame2 (e p 0) (e p 1) (coordForm2 p 0) (coordForm2 p 1) := frame_coord zero_ne_one
  have fin : ∀ (c : ZMod p) (X : EquivariantFiltrationPair a), X.V = X.F (projectiveVector c) ⊞₂ X.F (projectiveVector OnePoint.infty) ∧
      X.V' = X.H (projectiveForm2 OnePoint.infty) ⊞₂ X.H (projectiveForm2 c) := fun c X =>
    ⟨X.box_F_eq_of_span_eq fr.linearIndependent_pair (span_projectiveVector_infty c), X.box_H_eq_of_span_eq fr.admissiblePhi fr.admissiblePsi fr.indep' (span_projectiveForm_infty c)⟩
  induction s using OnePoint.rec with
  | infty => exact ⟨_, OnePoint.infty_ne_coe 0, fun X =>
      ⟨(fin 0 X).1.trans (box_comm _ _), (fin 0 X).2.trans (box_comm _ _)⟩⟩
  | coe c => exact ⟨_, OnePoint.coe_ne_infty c, fin c⟩
theorem Compatible3.gram_projective_midpoints (h : Compatible3 X Y) (s t) [Decidable (s = t)] :
    pairing2 (X.projectiveHalfBoxSum s) (Y.projectiveHalfBoxSum t) = if s = t then pairing4 X Y / 2 else -pairing4 X Y / 2 := by
  rw [projectiveHalfBoxSum, projectiveHalfBoxSum, inner_smul_smul]
  split_ifs with hst
  · obtain ⟨t', ht', -⟩ := exists_box_decomposition (a := a) s
    rw [← hst, (h.gram_mixed_frame_boxes (frame_projective ht')).1]
    push_cast
    ring
  · rw [(h.gram_mixed_frame_boxes (frame_projective hst)).2]
    push_cast
    ring
theorem Compatible3.cancels_projective_midpoints (h : Compatible3 X Y) {s t} (hst : s ≠ t) :
    Filtration2.CancelsOnSteps (Y.projectiveHalfBoxSum s) (Y.projectiveHalfBoxSum t) (X.projectiveHalfBoxSum s) ∧ Filtration2.CancelsOnSteps (Y.projectiveHalfBoxSum s) (Y.projectiveHalfBoxSum t) (X.projectiveHalfBoxSum t) := by
  classical
  simp only [(Y.opposite_projective_midpoints hst).compatible_iff_inner_add_eq_zero, h.gram_projective_midpoints, hst, hst.symm, ↓reduceIte]
  constructor <;> ring
theorem Compatible3.cancels_plane_projective_values (h : Compatible3 X Y) (s) : Filtration2.CancelsOnSteps Y.V Y.V' (X.projectiveHalfBoxSum s) ∧
    Filtration2.CancelsOnSteps Y.V Y.V' (X.F (projectiveVector s)) ∧ Filtration2.CancelsOnSteps Y.V Y.V' (X.H (projectiveForm2 s)) := by
  obtain ⟨t, hst, hV⟩ := exists_box_decomposition (a := a) s
  have fr := frame_projective hst
  have hYBoxCancelLeft := (Y.frame_box_opposite_and_cancels fr).2 _ (h.cancelsOnSteps_frame fr).1 (h.cancelsOnSteps_frame fr.symm).2.2.1
  have hYBoxCancelRight := (Y.frame_box_opposite_and_cancels fr).2 _ (h.cancelsOnSteps_frame fr).2.2.2 (h.cancelsOnSteps_frame fr.symm).2.1
  rw [← (hV Y).1, ← (hV Y).2] at hYBoxCancelLeft hYBoxCancelRight
  exact ⟨Y.opposite_V.compatible_smul (Y.opposite_V.compatible_box hYBoxCancelLeft hYBoxCancelRight) _, hYBoxCancelLeft, hYBoxCancelRight⟩
private theorem half_smul_box_self (x : M.F) : (1 / 2 : ℝ≥0) • (x ⊞₂ x) = x := by
  rw [smul_box, smul_box_smul_same, add_halves, one_smul]
theorem midpoint_box_half_plane (X : EquivariantFiltrationPair a) (s) : X.projectiveHalfBoxSum s ⊞₂ (1 / 2 : ℝ≥0) • X.V = X.F (projectiveVector s) ∧
    X.projectiveHalfBoxSum s ⊞₂ (1 / 2 : ℝ≥0) • X.V' = X.H (projectiveForm2 s) := by
  obtain ⟨t, hst, hV⟩ := exists_box_decomposition (a := a) s
  have fr := frame_projective hst
  have o₁ := X.isOpposite_F_H fr.admissiblePhi fr.hPhiUNeZero
  have o₂ := X.isOpposite_F_H fr.admissiblePsi fr.hPsiVNeZero
  have k₁ := o₁.pairingSumZero_of_cancelsOnSteps (X.compatible_refl.cancelsOnSteps_frame fr).2.2.2
  have k₂ := (o₂.pairingSumZero_of_cancelsOnSteps (X.compatible_refl.cancelsOnSteps_frame fr.symm).2.2.1).symm
  constructor
  · rw [projectiveHalfBoxSum, ← smul_box, (hV X).1, PairingSumZero.box_box_cancel_opposite o₂.symm k₂ k₂, half_smul_box_self]
  · rw [projectiveHalfBoxSum, ← smul_box, (hV X).2, box_comm (X.F _), box_comm (X.H (projectiveForm2 t)), PairingSumZero.box_box_cancel_opposite o₁ k₁ k₁,
      half_smul_box_self]
theorem Eqv.projectiveHalfBoxSum (h : Eqv X Y) (s) : X.projectiveHalfBoxSum s = Y.projectiveHalfBoxSum s := by
  rw [EquivariantFiltrationPair.projectiveHalfBoxSum, EquivariantFiltrationPair.projectiveHalfBoxSum, h.F (projectiveVector_ne_zero s), h.H (admissible_projectiveForm s)]
private theorem toFiltration_smul3 (g : finitaryGL p) (t : ℝ≥0) (x : M.F) : a.toFiltration3 g (t • x) = t • a.toFiltration3 g x := isoTransfer_smul _ _ t x
private theorem swap_action_midpoints (X : EquivariantFiltrationPair a) {m : ℕ} (hm : m ≠ 0) :
    a.toFiltration3 (swapCoords p 1 m) (X.projectiveHalfBoxSum (0 : ZMod p)) = (1 / 2 : ℝ≥0) • (X.h m ⊞₂ X.f 0) ∧
      a.toFiltration3 (swapCoords p 1 m) (X.projectiveHalfBoxSum OnePoint.infty) = (1 / 2 : ℝ≥0) • (X.f m ⊞₂ X.h 0) := by
  have zero : X.projectiveHalfBoxSum (0 : ZMod p) = (1 / 2 : ℝ≥0) • (X.h 1 ⊞₂ X.f 0) := by
    change _ • (X.F (e p 0 + (0 : ZMod p) • e p 1) ⊞₂ X.H ((0 : ZMod p) • coordForm2 p 0 - coordForm2 p 1)) = _
    rw [box_comm, zero_smul, zero_smul, add_zero, zero_sub, ← neg_one_smul (ZMod p),
      X.H_smul_invariant _ _ (neg_ne_zero.2 one_ne_zero)]
  have infty : X.projectiveHalfBoxSum OnePoint.infty = (1 / 2 : ℝ≥0) • (X.f 1 ⊞₂ X.h 0) := rfl
  simp only [zero, infty, toFiltration_smul3, toFiltration_box2, action_f, action_h, swapCoords, ofFinitaryPerm_e, dualAction_ofFinitaryPerm_coordForm, Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne zero_ne_one hm.symm, and_self]
theorem tendsto_swap_midpoint_averages (X : EquivariantFiltrationPair a) (n : ℕ) :
    Tendsto (runningMean fun l => a.toFiltration3 (swapCoords p 1 (l + n + 1)) (X.projectiveHalfBoxSum (0 : ZMod p))) atTop
      (𝓝 ((1 / 2 : ℝ≥0) • X.f 0)) ∧
    Tendsto (runningMean fun l => a.toFiltration3 (swapCoords p 1 (l + n + 1)) (X.projectiveHalfBoxSum OnePoint.infty)) atTop
      (𝓝 ((1 / 2 : ℝ≥0) • X.h 0)) := by
  have hShiftedFrameCancels := fun l => (X.compatible_refl.cancelsOnSteps_frame (frame_coord (l + n).succ_ne_zero.symm)).2.2
  have hRightEmbedding := X.partialBoxSum_norm_sq (addRightEmbedding (n + 1))
  simp only [fun l => (X.swap_action_midpoints (l + n).succ_ne_zero).1, fun l => (X.swap_action_midpoints (l + n).succ_ne_zero).2]
  exact ⟨tendsto_geodesicMean_smul_box_const X.isOpposite_base (fun l => X.isOpposite_base.pairingSumZero_of_cancelsOnSteps (hShiftedFrameCancels l).2) (fun k => (hRightEmbedding k).2) _,
    tendsto_geodesicMean_smul_box_const X.isOpposite_base.symm (fun l => (X.isOpposite_base.pairingSumZero_of_cancelsOnSteps (hShiftedFrameCancels l).1).symm) (fun k => (hRightEmbedding k).1) _⟩
end EquivariantFiltrationPair

end AuxiliaryTheory.PrimeCoordinates
