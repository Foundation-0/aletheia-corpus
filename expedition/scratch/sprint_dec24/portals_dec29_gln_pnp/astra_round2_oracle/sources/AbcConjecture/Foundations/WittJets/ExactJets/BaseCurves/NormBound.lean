module
public import AbcConjecture.Foundations.WittJets.ExactJets.Gradings
public import AbcConjecture.Foundations.WittJets.ExactJets.BaseCurves.ThreeNodeCurves

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.WittJets.BaseCurves
open HCone JetTheory
variable {p m : ℕ} [Fact p.Prime] (g : FinitaryGLZModPow p m)

abbrev plane : Sm p m := .span _ {JetTheory.fr g 0, JetTheory.fr g 1}

theorem fg_plane : (plane g).FG := by
  rw [plane, span_pair_eq]
  exact fg_diag g _
theorem isCompl_plane : IsCompl (plane g) (far g 2) := by
  convert isCompl_diag_far g 2 using 1
  rw [plane, span_pair_eq]
  exact congrArg (diag g) (funext fun l => by fin_cases l <;> rfl)
theorem relLength_plane : rlen (plane g) ⊥ = 2 * m + 2 := by
  rw [plane, span_pair_eq, length_diag_eq_sum (Fin.forall_fin_two.2 ⟨le_rfl, le_rfl⟩), Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  ring
omit [Fact p.Prime] in
theorem line_le_plane (s : ZMod (p ^ (m + 1))) : (.span _ {JetTheory.fr g 0 + s • JetTheory.fr g 1} : Sm p m) ≤ plane g :=
  (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.mem_span_pair.2 ⟨1, s, by rw [one_smul]⟩)
omit [Fact p.Prime] in
theorem slopeSubmodule_le_plane (s) : slopeSubmodule g s ≤ plane g :=
  Submodule.span_le.2 (Set.pair_subset (Submodule.mem_span_pair.2 ⟨1, s, by rw [one_smul]⟩)
    (Submodule.mem_span_pair.2 ⟨0, p, by rw [zero_smul, zero_add]⟩))
theorem fg_slopeSubmodule (s) : (slopeSubmodule g s).FG := fg_of_le (fg_plane g) (slopeSubmodule_le_plane g s)
theorem relLength_slopeSubmodule (s) : rlen (slopeSubmodule g s) ⊥ = 2 * m + 1 := by
  obtain ⟨g', -, -, e⟩ := exists_slopeSubmodule_eq_diag g s
  rw [e, length_diag_eq_sum (Fin.forall_fin_two.2 ⟨le_rfl, Nat.le_succ m⟩), Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  ring
theorem isCompl_line (s : ZMod (p ^ (m + 1))) : IsCompl (.span _ {JetTheory.fr g 0 + s • JetTheory.fr g 1}) (hyp g 0) := by
  obtain ⟨g', e₀, e, -⟩ := exists_slopeSubmodule_eq_diag g s
  have same : hyp g' 0 = hyp g 0 := congrArg (Submodule.span _) (Set.image_congr fun l hl => e l hl)
  exact e₀ ▸ same ▸ isCompl_hyp g' 0
omit [Fact p.Prime] in
theorem far_le_hyp : far g 2 ≤ hyp g 0 :=
  Submodule.span_mono (Set.image_mono fun l (hl : 2 ≤ l) => show l ≠ 0 by omega)
theorem codisjoint_hyp_plane : Codisjoint (hyp g 0) (plane g) :=
  (isCompl_hyp g 0).symm.codisjoint.mono_right (Submodule.span_mono (by simp))
theorem hyp_inf_plane : hyp g 0 ⊓ plane g = .span _ {JetTheory.fr g 1} := by
  have le : (.span _ {JetTheory.fr g 1} : Sm p m) ≤ hyp g 0 := Submodule.span_mono (by rintro _ rfl; exact ⟨1, by simp, rfl⟩)
  rw [plane, Set.pair_comm, Submodule.span_insert, inf_comm, sup_inf_assoc_of_le _ le, (isCompl_hyp g 0).inf_eq_bot,
    sup_bot_eq]

variable {M : FiniteLengthSystem.{0} (Kb p)} {κ : ℝ} {ζ : Sm p m → M.F} (h : ExactModuleModularLaw m κ ζ)
include h

theorem nrm_plane_box (s) : nrm (ζ (plane g) ⊞₂ ζ (slopeSubmodule g s)) ^ 2 = (8 * m + 5) * κ := by
  rw [nrm_box_sq, h.nrm_sq_fg (fg_plane g), h.nrm_sq_fg (fg_slopeSubmodule g s), h.gram_fg_fg _ _ (fg_plane g) (fg_slopeSubmodule g s),
    inf_eq_right.2 (slopeSubmodule_le_plane g s), relLength_plane, relLength_slopeSubmodule]
  ring
theorem snd_eq_box : ζ (.span _ {JetTheory.fr g 1}) = ζ (hyp g 0) ⊞₂ ζ (plane g) := by
  rw [h.box_of_codisjoint (.inr (cof_hyp g 0)) (.inl (fg_plane g)) (codisjoint_hyp_plane g), hyp_inf_plane]
theorem opp_plane : Fil.Opp (ζ (plane g)) (ζ (far g 2)) :=
  h.opp (.inl (fg_plane g)) (.inr (cof_far g 2)) (isCompl_plane g)
theorem opp_line (s : ZMod (p ^ (m + 1))) : Fil.Opp (ζ (.span _ {JetTheory.fr g 0 + s • JetTheory.fr g 1})) (ζ (hyp g 0)) :=
  h.opp (.inl (Submodule.fg_span_singleton _)) (.inr (cof_hyp g 0)) (isCompl_line g s)
theorem keeps_plane {N : Sm p m} (le : N ≤ plane g) : Fil.Keeps (ζ (plane g)) (ζ (far g 2)) (ζ N) :=
  h.keeps_of_le (fg_plane g) (cof_far g 2) (isCompl_plane g) (.inl (fg_of_le (fg_plane g) le)) (.inl le)
theorem keeps_hyp : Fil.Keeps (ζ (plane g)) (ζ (far g 2)) (ζ (hyp g 0)) :=
  h.keeps_of_ge (fg_plane g) (cof_far g 2) (isCompl_plane g) (.inr (cof_hyp g 0)) (.inr (far_le_hyp g))

theorem nrm_curve_one :
    nrm (hC p (nodes3 p) (labelsAtZeroOneInfty (ζ (.span _ {JetTheory.fr g 0})) (ζ (slopeSubmodule g 1)) (ζ (.span _ {JetTheory.fr g 1})))) ^ 2 ≤
      (8 * m + 5) * κ := by
  have opp := opp_line g h 0
  have keeps := keeps_plane g h (line_le_plane g 0)
  rw [zero_smul, add_zero] at opp keeps
  rw [snd_eq_box g h, ← nrm_plane_box g h 1]
  exact pow_le_pow_left₀ (nrm_nonneg _)
    (nrm_labelsAtZeroOneInfty_one (opp_plane g h) keeps (keeps_plane g h (slopeSubmodule_le_plane g 1)) (keeps_hyp g h) opp) 2

theorem nrm_curve_zero :
    nrm (hC p (nodes3 p) (labelsAtZeroOneInfty (ζ (slopeSubmodule g 0)) (ζ (.span _ {JetTheory.fr g 0 + JetTheory.fr g 1})) (ζ (.span _ {JetTheory.fr g 1})))) ^ 2 ≤
      (8 * m + 5) * κ := by
  have opp := opp_line g h 1
  have keeps := keeps_plane g h (line_le_plane g 1)
  rw [one_smul] at opp keeps
  rw [snd_eq_box g h, ← nrm_plane_box g h 0]
  exact pow_le_pow_left₀ (nrm_nonneg _)
    (nrm_labelsAtZeroOneInfty_zero (opp_plane g h) (keeps_plane g h (slopeSubmodule_le_plane g 0)) keeps (keeps_hyp g h) opp) 2

end AbcFoundations.WittJets.BaseCurves
