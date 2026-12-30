module

public import AbcConjecture.Foundations.JetTheory.GradedStructure.IntegerGradings

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.LoweringGroup
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} (G : IntGrading M) {f g : M.toPP.defEnd}

theorem ext_blocks (h : ∀ a b, G.π a * f * G.π b = G.π a * g * G.π b) : f = g :=
  G.ext_left fun a => G.ext_right (h a)

theorem mul_eq_sum (s : Finset ℤ) (h : ∀ c ∉ s, f * G.π c * g = 0) : f * g = ∑ c ∈ s, f * G.π c * g := by
  refine sub_eq_zero.1 (eq_zero_of_rk_le G.tendsto_rk_one_sub ((eventually_ge_atTop s).mono fun t ht => ?_))
  rw [Finset.sum_subset ht fun c _ => h c, ← Finset.sum_mul, ← Finset.mul_sum, ← sub_mul, ← mul_one_sub]
  exact (FiniteLengthSystem.rk_mul_le _ _).1.trans (FiniteLengthSystem.rk_mul_le _ _).2

theorem mul_eq_single (c : ℤ) (h : ∀ d ≠ c, f * G.π d * g = 0) : f * g = f * G.π c * g := by
  rw [mul_eq_sum G {c} fun d hd => h d (Finset.notMem_singleton.1 hd), Finset.sum_singleton]

theorem mul_eq_zero_of_blocks (h : ∀ d, f * G.π d * g = 0) : f * g = 0 := mul_eq_sum G ∅ fun d _ => h d

theorem proj_mul_eq_zero_of_im_le {s : Set ℤ} (h : im f ≤ im (G.pr s)) {a : ℤ} (ha : a ∉ s) : G.π a * f = 0 := by
  rw [← (im_le_iff (G.proj_mul_self₂ s)).1 h, ← mul_assoc, IntGrading.pr, G.π_mul_fn, Set.indicator_of_notMem ha, zero_smul,
    zero_mul]

theorem π_mul_of_im_le_lt {c a : ℤ} (h : im f ≤ G.lt c) (ha : c ≤ a) : G.π a * f = 0 :=
  proj_mul_eq_zero_of_im_le G (h.trans (G.lt_eq c).le) (by simpa using ha)

theorem π_mul_of_im_le_ge {c a : ℤ} (h : im f ≤ G.ge c) (ha : a < c) : G.π a * f = 0 :=
  proj_mul_eq_zero_of_im_le G (h.trans (G.ge_eq c).le) (by simpa using ha)

theorem fn_mul_fn_block (φ ψ : ℤ → K) (f : M.toPP.defEnd) (a b : ℤ) :
    G.π a * (G.fn φ * f * G.fn ψ) * G.π b = (φ a * ψ b) • (G.π a * f * G.π b) := by
  calc G.π a * (G.fn φ * f * G.fn ψ) * G.π b = G.π a * G.fn φ * f * (G.fn ψ * G.π b) := by noncomm_ring
    _ = _ := by rw [G.π_mul_fn, G.fn_mul_π, smul_mul_assoc, smul_mul_smul_comm]

theorem stab_ge (φ : ℤ → K) (j : ℤ) : Stab (G.fn φ) (G.ge j) :=
  (G.mapEnd_ge _ j).trans_le (iSup₂_le fun l hl => by
    rw [G.fn_mul_π]
    exact (PP.Sub.mapEnd_smul_le _ _ _).trans (G.im_π_le_ge hl))

theorem rev_lt (i : ℤ) : G.rev.lt i = G.ge (-i) :=
  le_antisymm (iSup₂_le fun l hl => G.im_π_le_ge (by omega))
    (iSup₂_le fun l hl => le_iSup₂_of_le (-l - 1) (by omega) (by simp [IntGrading.rev]))

theorem rev_π (i : ℤ) : G.rev.π (-i - 1) = G.π i := by simp [IntGrading.rev]

theorem rev_fn (φ : ℤ → K) : G.rev.fn φ = G.fn fun i => φ (-i - 1) := G.ext_right fun i => by
  rw [G.fn_mul_π, ← rev_π, G.rev.fn_mul_π]

theorem length_ge_sub_length_ge_succ (i : ℤ) : FiniteLengthSystem.lg (G.ge i) - FiniteLengthSystem.lg (G.ge (i + 1)) = FiniteLengthSystem.lg (im (G.π i)) := by
  have := FiniteLengthSystem.rk_add_of_orth (G.idem i) (G.proj_mul_self₂ (Set.Ici (i + 1)))
    (proj_mul_eq_zero_of_im_le G le_rfl (by simp)) (by rw [G.proj_mul_piece, ite_eq_right (by simp)])
  rw [← eq_add_of_sub_eq (G.proj_Ici_sub_proj_Ici_succ i)] at this
  rw [G.ge_eq, G.ge_eq, length_im_eq_rank, length_im_eq_rank, length_im_eq_rank, this, add_sub_cancel_right]

theorem exists_grading {P : ℤ → M.Sub Unit} (anti : Antitone P) (c : ∀ i, IsCompl (P i) (G.lt i)) :
    ∃ G' : IntGrading M, (∀ i, G'.ge i = P i) ∧ ∀ i, G'.lt i = G.lt i := by
  have lgP : ∀ i, FiniteLengthSystem.lg (P i) = FiniteLengthSystem.lg (G.ge i) := fun i => by
    linarith [FiniteLengthSystem.length_add_of_isCompl (c i), FiniteLengthSystem.length_add_of_isCompl (G.isCompl i)]
  refine IntGrading.exists_of_flags anti G.monotone_lt c ?_ ?_ (by simpa only [lgP, length_ge_sub_length_ge_succ] using G.sq)
  · have lim := RkLat.tendsto_val_iSup (a := fun i => G.ge (-i)) fun i j h => G.antitone_ge (neg_le_neg h)
    rw [neg_surjective.iSup_comp G.ge, G.iSup_ge] at lim
    exact FiniteLengthSystem.eq_of_le_of_length_le₂ le_top
      (le_of_tendsto' lim fun i => (lgP (-i)).ge.trans (FiniteLengthSystem.length_mono₂ (le_iSup P (-i))))
  · have lim := RkLat.tendsto_val_iInf G.antitone_ge
    rw [G.iInf_ge, RkLat.val_bot] at lim
    exact RkLat.eq_bot_of_val (ge_of_tendsto' lim fun i => (FiniteLengthSystem.length_mono₂ (iInf_le P i)).trans (lgP i).le)

section Pair
variable {G} {G' : IntGrading M} (h : ∀ i, G'.lt i = G.lt i)
include h

theorem π_mul_π' {a b : ℤ} (hab : b < a) : G.π a * G'.π b = 0 :=
  π_mul_of_im_le_lt G ((G'.im_π_le_lt hab).trans (h a).le) le_rfl

theorem π_π'_π (i : ℤ) : G.π i * G'.π i * G.π i = G.π i := by
  rw [← mul_eq_single G' i fun d hd => ?_, G.idem]
  rcases lt_or_gt_of_ne hd with hd | hd
  · rw [π_mul_π' h hd, zero_mul]
  · rw [mul_assoc, π_mul_π' (fun i => (h i).symm) hd, mul_zero]

variable {u w : M.toPP.defEnd} (hu : ∀ i, u * G.π i = G'.π i * G.π i)
include hu

theorem transfer_mul (hw : ∀ i, w * G'.π i = G.π i * G'.π i) : w * u = 1 := G.ext_right fun i => by
  rw [mul_assoc, hu, ← mul_assoc, hw, π_π'_π h, one_mul]

theorem mapEnd_ge_transfer (i : ℤ) : (G.ge i).mapEnd u = G'.ge i := by
  rw [G.mapEnd_ge]
  refine iSup_congr fun l => iSup_congr fun _ => le_antisymm (hu l ▸ im_mul_le _ _) ?_
  rw [hu]
  exact (congrArg im (π_π'_π (fun i => (h i).symm) l)).ge.trans (im_mul_le _ _)

theorem transfer_up {a b : ℤ} (hab : b < a) : G.π a * u * G.π b = 0 := by
  rw [mul_assoc, hu, ← mul_assoc, π_mul_π' h hab, zero_mul]

theorem transfer_diag (a : ℤ) : G.π a * u * G.π a = G.π a := by rw [mul_assoc, hu, ← mul_assoc, π_π'_π h]

omit hu in
theorem transfer_inv_up (hw : ∀ i, w * G'.π i = G.π i * G'.π i) {a b : ℤ} (hab : b < a) :
    G.π a * w * G.π b = 0 := mul_eq_zero_of_blocks G' fun d => by
  rw [mul_assoc _ w, hw, ← mul_assoc]
  rcases eq_or_ne a d with rfl | hd
  · rw [mul_assoc, π_mul_π' (fun i => (h i).symm) hab, mul_zero]
  · rw [G.orth a d hd, zero_mul, zero_mul]
end Pair

end AbcFoundations.JetTheory.LoweringGroup
