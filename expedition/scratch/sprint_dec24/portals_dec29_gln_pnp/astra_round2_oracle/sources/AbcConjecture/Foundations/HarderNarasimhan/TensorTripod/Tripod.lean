module

public import AbcConjecture.Foundations.HarderNarasimhan.TensorTripod.Lines
import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.LengthPreservingMaps

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.TensorTripod
open HCone HarderNarasimhan PP FiniteLengthSystem
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

omit [CharP K p] [IsAlgClosed K] in
theorem rat_coe (a : ZMod p) : rat (K := K) p (a : OnePoint (ZMod p)) = (algebraMap (ZMod p) K a : K) := rfl
omit [CharP K p] [IsAlgClosed K] in
theorem rat_zero : rat (K := K) p ((0 : ZMod p) : OnePoint (ZMod p)) = (0 : K) := by rw [rat_coe, map_zero]
omit [CharP K p] [IsAlgClosed K] in
theorem rat_one : rat (K := K) p ((1 : ZMod p) : OnePoint (ZMod p)) = (1 : K) := by rw [rat_coe, map_one]
omit [CharP K p] [IsAlgClosed K] in
theorem rat_infty : rat (K := K) p OnePoint.infty = OnePoint.infty := rfl

open Classical in
abbrev nodes (K : Type) [Field K] : Finset (OnePoint K) := {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), .infty}

omit [CharP K p] [IsAlgClosed K] in
theorem nodes_eq_map : nodes K = (nodes (ZMod p)).map (rat p) := by
  classical
  rw [nodes, nodes, Finset.map_insert, Finset.map_insert, Finset.map_singleton, rat_zero, rat_one, rat_infty]

theorem card_nodes (K : Type) [Field K] : (nodes K).card = 3 := by
  classical
  exact Finset.card_eq_three.2 ⟨_, _, _, by simp, by simp, by simp, rfl⟩

theorem tripod_smul {L : OnePoint K → FiberFiltration M} (hL : Tripod p L) (i : ℕ) :
    Tripod p fun s => ((p : ℝ≥0) ^ i)⁻¹ • L s where
  opp s s' h := opp_smul (hL.opp s s' h) _
  unstable₂ s := by
    have ne : (p : ℝ≥0) ^ i ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    have h := hInf_smul p (fun v => ((p : ℝ≥0) ^ i)⁻¹ • L v) (rat p s) (nodes (ZMod p)) i
    simp only [← mul_smul, mul_inv_cancel₀ ne, one_smul, (root_rat p i s).1, ← nodes_eq_map] at h
    rw [← hL.unstable₂ s, h, ← mul_smul, inv_mul_cancel₀ ne, one_smul]

omit [Algebra (ZMod p) K] in
theorem hInf_step_one {Λ : OnePoint K → M.Sub Unit} (h : Λ (0 : K) ⊔ Λ .infty = ⊤) (s : OnePoint K) :
    (hInf p (nodes K) (fun v => Fil.ind (Λ v)) s).step 1 = ⊤ := by
  classical
  let z : OnePoint K → FiberFiltration M := fun v => if v = (1 : K) then 0 else Fil.ind (Λ v)
  have drop : hInf p (nodes K) z s = z (0 : K) ⊞₂ z .infty := by
    rw [← hInf_pair p z s (by simp)]
    exact hInf_subset p z s (by simp [Finset.subset_iff]) (by simp [z])
  refine top_unique (le_trans ?_ (hInf_mono p (nodes K) z _ s (fun v _ a => ?_) 1))
  · rw [drop, ← h]
    refine sup_le ?_ ?_
    · simpa [z, Fil.ind_step_one, Fil.ind_step_of_nonpos] using Fil.inf_le_box_step (z (0 : K)) (z .infty) 1 0
    · simpa [z, Fil.ind_step_one, Fil.ind_step_of_nonpos] using Fil.inf_le_box_step (z (0 : K)) (z .infty) 0 1
  · by_cases hv : v = (1 : K)
    · simp only [z, hv, ite_true, Fil.zero_step, Fil.ind_step]
      split_ifs <;> simp
    · simp [z, hv]

variable (hM : M.mass = 1)
include hM

omit [Algebra (ZMod p) K] in
theorem hInf_ind_line (s : OnePoint K) :
    hInf p (nodes K) (fun v => Fil.ind (line M v)) s = (Fil.ind (line M s)).addConst 1 := by
  have sup : line M (0 : K) ⊔ line M .infty = ⊤ := RkLat.eq_top_of_val <| by
    have := length_modular₂ (line M (0 : K)) (line M .infty)
    rw [line_inf (by simp), length_bot₂, length_line hM, length_line hM] at this
    change (plane M).mass ≤ lg _
    rw [mass_plane hM]
    linarith
  refine (Fil.eq_of_step_le_of_mean (fun a => ?_) ?_).symm
  · rw [Fil.addConst_step, Fil.ind_step]
    split_ifs with h₁ h₂
    · exact (hInf_step_one p sup s).ge.trans (Fil.anti _ (by linarith))
    · refine (map_le_hInf_step p (nodes K) (line M) (fun _ _ => le_rfl) s).trans (Fil.anti _ ?_)
      rw [card_nodes]
      push_cast
      linarith
    · exact bot_le
  · have : AbcFoundations.mass ((plane M).Sub Unit) = 1 := mass_plane hM
    simp only [hInf_mean, Fil.mean_addConst, Fil.mean_ind, val_eq_length, length_line hM, this, Finset.sum_const, card_nodes]
    norm_num

omit hM in
def ell (M : FiniteLengthSystem.{0} K) (s : OnePoint K) : FiberFiltration (plane M) := half (line M s)

omit [IsAlgClosed K] in
theorem opp_ell {s s' : OnePoint K} (h : s ≠ s') : Fil.Opp (ell M s) (ell M s') :=
  opp_half (L := Lat (plane M)) (mass_plane hM) (length_line hM s) (length_line hM s') (line_inf h)

theorem tripod_ell : Tripod p (ell M) where
  opp s s' h := opp_ell hM ((rat p).injective.ne h)
  unstable₂ s := by
    refine (hInf_addConst p (nodes K) (fun v => Fil.ind (line M v)) (rat p s) fun _ => -(1 / 2)).trans ?_
    rw [hInf_ind_line p hM, Fil.addConst_addConst, Finset.sum_const, card_nodes, ell, half]
    norm_num

omit [IsAlgClosed K] in
theorem indep_ell : Indep (Set.range ((toPlane M).app Unit)) {U | ∃ s a, U = (ell M s).step a} := by
  refine indep_plane hM ?_
  rintro f _ ⟨s, a, rfl⟩
  rw [ell, half_step]
  split_ifs
  · exact fun _ _ => trivial
  · exact line_stable f s
  · exact (Word.bot (𝒰 := ∅) Unit).stable (by simp)

omit [IsAlgClosed K] in
theorem keeps_ell (s s' : OnePoint K) (x : FiberFiltration M) :
    Fil.Keeps (ell M s) (ell M s') (mapFiltration₂ (toPlane M) length_toPlane x) := fun a => by
  have meet : ∀ s, val (L := (plane M).Sub Unit) ((toPlane M).app Unit (x.step a) ⊓ line M s) =
      val (L := (plane M).Sub Unit) ((toPlane M).app Unit (x.step a)) / 2 := fun s => by
    have := length_inf_of_indep (indep_ell hM) ⟨x.step a, rfl⟩ (T := line M s) ⟨s, 0, by simp [ell, half_step]⟩
    rw [val_eq_length, val_eq_length, this, length_line hM]
    ring
  exact keepsSub_half (meet s) (meet s')
end AbcFoundations.JetTheory.TensorTripod
