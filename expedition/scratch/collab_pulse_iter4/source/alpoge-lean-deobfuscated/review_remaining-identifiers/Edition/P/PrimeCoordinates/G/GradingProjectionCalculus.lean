/- Reading edition
Develops block calculus for graded projections, covering extensionality, vanishing from
tail ranges, reversal of gradings, and comparison of two gradings yielding a unipotent
transition element with triangular blocks.
-/

module
public import P.PrimeCoordinates.I.IntegerGradingFiltrations

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.GradedSystem
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} (G : IntegerGrading M) {f g : M.toSubmoduleModel.endomorphismAlgebra}

theorem ext_blocks (h : ∀ a b, G.π a * f * G.π b = G.π a * g * G.π b) : f = g :=
  G.ext_proj_mul fun a => G.ext_mul_proj fun b => h a b

theorem mul_eq_zero_of_proj (h : ∀ d, f * G.π d * g = 0) : f * g = 0 := by
  refine eq_zero_of_rank_bound_tendsto_zero G.rank_one_sub_sum_proj_tendsto_zero (.of_forall fun s => ?_)
  rw [show f * g = f * (1 - ∑ i ∈ s, G.π i) * g by simp [mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul, h]]
  exact (FiniteRankModel.rank_mul_le_both _ _).1.trans (FiniteRankModel.rank_mul_le_both _ _).2

theorem mul_eq_sum_proj_mul (s : Finset ℤ) (h : ∀ c ∉ s, f * G.π c * g = 0) : f * g = ∑ c ∈ s, f * G.π c * g := by
  rw [← sub_eq_zero, show f * g - ∑ c ∈ s, f * G.π c * g = f * (1 - ∑ c ∈ s, G.π c) * g by
    simp [mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul]]
  refine mul_eq_zero_of_proj G fun d => ?_
  by_cases hd : d ∈ s
  · simp [mul_assoc f, sub_mul, G.sum_proj_mul_proj hd]
  · simpa [sub_mul, Finset.sum_mul, Finset.sum_eq_zero fun c hc => G.trace_zero_on_real_span c d fun e => hd (e ▸ hc), mul_assoc]
      using h d hd

theorem mul_eq_proj_mul_of_single (c : ℤ) (h : ∀ d ≠ c, f * G.π d * g = 0) : f * g = f * G.π c * g :=
  (mul_eq_sum_proj_mul G {c} fun d hd => h d (Finset.notMem_singleton.1 hd)).trans (Finset.sum_singleton _ _)

theorem proj_mul_eq_zero_of_range_le {s : Set ℤ} (h : endoRange f ≤ endoRange (G.prob s)) {a : ℤ} (ha : a ∉ s) : G.π a * f = 0 := by
  rw [← (endoRange_le_iff_mul_eq (G.setProj_idempotent s)).1 h, ← mul_assoc, IntegerGrading.prob, IntegerGrading.proj_mul_diagonal]
  simp [ha]

theorem proj_mul_eq_zero_of_lowerTail {c a : ℤ} (h : endoRange f ≤ G.lowerTail c) (ha : c ≤ a) : G.π a * f = 0 :=
  proj_mul_eq_zero_of_range_le G (h.trans (G.lowerTail_eq_range_setProj c).le) (by simpa using ha)

theorem proj_mul_eq_zero_of_upperTail {c a : ℤ} (h : endoRange f ≤ G.upperTail c) (ha : a < c) : G.π a * f = 0 :=
  proj_mul_eq_zero_of_range_le G (h.trans (G.upperTail_eq_range_setProj c).le) (by simpa using ha)

theorem block_diag_mul_diag (φ ψ : ℤ → K) (f : M.toSubmoduleModel.endomorphismAlgebra) (a b : ℤ) :
    G.π a * (G.subst_computed_inputs φ * f * G.subst_computed_inputs ψ) * G.π b = (φ a * ψ b) • (G.π a * f * G.π b) := by
  simp only [← mul_assoc, G.proj_mul_diagonal, smul_mul_assoc]
  rw [mul_assoc _ (G.subst_computed_inputs ψ), G.diagonal_mul_proj, mul_smul_comm, smul_smul]

theorem stab_diagonal_upperTail (φ : ℤ → K) (j : ℤ) : Stab (G.subst_computed_inputs φ) (G.upperTail j) := by
  refine G.stab_diagonal (fun i => ?_) φ
  show (G.upperTail j).mapEnd (G.π i) ≤ G.upperTail j
  rw [G.endoMap_upperTail]
  refine iSup₂_le fun l hl => ?_
  rw [G.proj_mul_proj]
  split_ifs
  exacts [G.range_proj_le_upperTail (by omega), (endoRange_eq_bot_iff.2 rfl).trans_le bot_le]

theorem reverse_lowerTail (i : ℤ) : G.reverseShift.lowerTail i = G.upperTail (-i) :=
  le_antisymm (iSup₂_le fun l hl => G.range_proj_le_upperTail (by omega))
    (iSup₂_le fun l hl => le_iSup₂_of_le (-l - 1) (by omega) (by simp [IntegerGrading.reverseShift]))
theorem reverse_proj (i : ℤ) : G.reverseShift.π (-i - 1) = G.π i :=
  show G.π (-(-i - 1) - 1) = G.π i from congrArg G.π (by omega)
theorem reverse_diagonal (φ : ℤ → K) : G.reverseShift.subst_computed_inputs φ = G.subst_computed_inputs fun i => φ (-i - 1) := G.reverseShift.ext_mul_proj fun i => by
  simp [IntegerGrading.diagonal_mul_proj, IntegerGrading.reverseShift]

theorem dim_upperTail_sub_succ (i : ℤ) : FiniteRankModel.size2 (G.upperTail i) - FiniteRankModel.size2 (G.upperTail (i + 1)) = FiniteRankModel.size2 (endoRange (G.π i)) := by
  rw [G.upperTail_eq_range_setProj, G.upperTail_eq_range_setProj, dim_endoRange, dim_endoRange, dim_endoRange, eq_add_of_sub_eq (G.setProj_Ici_sub_succ i),
    FiniteRankModel.rank_add_orthogonal_idempotents (G.idem i) (G.setProj_idempotent (Set.Ici (i + 1))) (by simp [IntegerGrading.prob, IntegerGrading.proj_mul_diagonal])
      (by simp [IntegerGrading.setProj_mul_proj])]
  ring

theorem exists_grading_with_upperTails {P : ℤ → M.Sub Unit} (anti : Antitone P) (c : ∀ i, IsCompl (P i) (G.lowerTail i)) :
    ∃ G' : IntegerGrading M, (∀ i, G'.upperTail i = P i) ∧ ∀ i, G'.lowerTail i = G.lowerTail i := by
  have hDimEq : ∀ i, FiniteRankModel.size2 (P i) = FiniteRankModel.size2 (G.upperTail i) := fun i => by
    linarith [FiniteRankModel.dim_add_eq_mass_of_isCompl (c i), FiniteRankModel.dim_add_eq_mass_of_isCompl (G.isCompl_step_of_no_atom i)]
  have small : ∀ H : IntegerGrading M, Tendsto (fun i => FiniteRankModel.size2 (H.upperTail i)) atTop (𝓝 0) := fun H => by
    simpa only [H.iInf_upperTail_eq_bot, FiniteRankModel.val_eq_dim, FiniteRankModel.dim_bot] using CompleteValuedLattice.tendsto_val_iInf H.upperTail_antitone
  refine IntegerGrading.exists_grading_of_compl_tails anti G.lowerTail_monotone c ?_ ?_ (by simpa only [hDimEq, dim_upperTail_sub_succ G] using G.sq)
  · refine top_le_iff.1 (FiniteRankModel.le_of_eventually_le_sup_dim_tendsto (small G.reverseShift) (.of_forall fun i => ?_))
    rw [IntegerGrading.reverse_upperTail, ← (c (-i)).sup_eq_top]
    exact sup_le_sup_right (le_iSup P (-i)) _
  · exact CompleteValuedLattice.eq_bot_of_val_nonpos (ge_of_tendsto (small G)
      (.of_forall fun i => (FiniteRankModel.dim_mono (iInf_le P i)).trans (hDimEq i).le))

section Pair
variable {G} {G' : IntegerGrading M} (h : ∀ i, G'.lowerTail i = G.lowerTail i)
include h

theorem proj_mul_proj_eq_zero_of_lt {a b : ℤ} (hab : b < a) : G.π a * G'.π b = 0 :=
  proj_mul_eq_zero_of_lowerTail G ((G'.range_proj_le_lowerTail hab).trans (h a).le) le_rfl

private theorem proj_mul_other_proj_eq_zero_of_lt {i c : ℤ} (hic : i < c) : G'.π c * G.π i = 0 :=
  proj_mul_eq_zero_of_lowerTail G' ((G.range_proj_le_lowerTail (lt_add_one i)).trans (h (i + 1)).ge) (by omega)

theorem proj_mul_proj_mul_proj_self (i : ℤ) : G.π i * G'.π i * G.π i = G.π i := by
  refine (mul_eq_proj_mul_of_single G' (f := G.π i) (g := G.π i) i fun d hd => ?_).symm.trans (G.idem i)
  rcases lt_or_gt_of_ne hd with hd | hd
  · simp [proj_mul_proj_eq_zero_of_lt h hd]
  · simp [mul_assoc, proj_mul_other_proj_eq_zero_of_lt h hd]

variable {u w : M.toSubmoduleModel.endomorphismAlgebra} (hu : ∀ i, u * G.π i = G'.π i * G.π i)
include hu

theorem mul_eq_one_of_proj (hw : ∀ i, w * G'.π i = G.π i * G'.π i) : w * u = 1 :=
  G.ext_mul_proj fun i => by rw [one_mul, mul_assoc, hu, ← mul_assoc, hw, proj_mul_proj_mul_proj_self h]

theorem upperTail_map_eq (i : ℤ) : (G.upperTail i).mapEnd u = G'.upperTail i := by
  obtain ⟨w, hw⟩ := G'.exists_combined G.π
  have hAtIndex := FiniteRankModel.dim_add_eq_mass_of_isCompl (G'.isCompl_step_of_no_atom i)
  rw [h i] at hAtIndex
  refine FiniteRankModel.eq_of_le_of_dim_le ?_ ?_
  · rw [G.endoMap_upperTail]
    exact iSup₂_le fun l hl => by rw [hu]; exact (endoRange_mul_le_left _ _).trans (G'.range_proj_le_upperTail hl)
  · calc FiniteRankModel.size2 (G'.upperTail i) = FiniteRankModel.size2 (((G.upperTail i).mapEnd u).mapEnd w) := by
          rw [← SubmoduleModel.Sub.mapEnd_mul, mul_eq_one_of_proj h hu hw, SubmoduleModel.Sub.mapEnd_one]
          linarith [FiniteRankModel.dim_add_eq_mass_of_isCompl (G.isCompl_step_of_no_atom i)]
      _ ≤ _ := FiniteRankModel.dim_endoMap_le _ _

theorem block_u_eq_zero_of_lt {a b : ℤ} (hab : b < a) : G.π a * u * G.π b = 0 := by
  rw [mul_assoc, hu, ← mul_assoc, proj_mul_proj_eq_zero_of_lt h hab, zero_mul]
theorem block_u_diag (a : ℤ) : G.π a * u * G.π a = G.π a := by
  rw [mul_assoc, hu, ← mul_assoc, proj_mul_proj_mul_proj_self h]

omit hu in
theorem block_w_eq_zero_of_lt (hw : ∀ i, w * G'.π i = G.π i * G'.π i) {a b : ℤ} (hab : b < a) :
    G.π a * w * G.π b = 0 := by
  refine mul_eq_zero_of_proj G' fun d => ?_
  rcases le_or_gt d b with hd | hd
  · simp [mul_assoc (G.π a), hw, ← mul_assoc, G.trace_zero_on_real_span a d (by omega)]
  · simp [mul_assoc, proj_mul_other_proj_eq_zero_of_lt h hd]
end Pair

end AuxiliaryTheory.PrimeCoordinates.GradedSystem
