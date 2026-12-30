module

public import AbcConjecture.Foundations.WittJets.ExactJets.Gradings
public import AbcConjecture.Foundations.WittJets.LevelOperators.CoordinateModules.Basic
import AbcConjecture.Foundations.WittJets.ExactJets.Submodules.BoxModules

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.WittJets.AutomorphicFormDictionary.JointLaw
open HCone AbcFoundations.JetTheory
variable {p m : ℕ} [Fact p.Prime]

abbrev thM (p m : ℕ) : Sm p m := ln (eA 0) m ⊔ ln (eA 1) 1

theorem fg_thM : (thM p m).FG := (fg_line _ _).sup (fg_line _ _)

omit [Fact p.Prime] in
theorem ln_le_span_singleton (a : AA p m) (i : ℕ) : ln a i ≤ .span _ {a} :=
  (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self a))

omit [Fact p.Prime] in
theorem ln_le_hyp_of_ne {a b : ℕ} (h : a ≠ b) (i : ℕ) : ln (eA a : AA p m) i ≤ hyp 1 b :=
  (ln_le_span_singleton _ i).trans ((Submodule.span_singleton_le_iff_mem _ _).2 (CoordinateModules.mem_hyp_one.2 (by simp [h])))

theorem disjoint_lines (i i' : ℕ) : Disjoint (ln (eA 0 : AA p m) i) (ln (eA 1) i') :=
  (isCompl_hyp (1 : FinitaryGLZModPow p m) 0).disjoint.mono (ln_le_span_singleton _ i) (ln_le_hyp_of_ne one_ne_zero i')

theorem sup_lines : ln (eA 0 : AA p m) (m + 1) ⊔ ln (eA 0 + (p ^ m : ZMod (p ^ (m + 1))) • eA 1) (m + 1) =
    thM p m ⊔ ln (eA 0) (m + 1) := by
  rw [thM, sup_right_comm, sup_eq_right.2 (line_mono₂ _ m.le_succ), line_top, line_top, ln, Nat.add_sub_cancel]
  have self := fun v : AA p m => Submodule.mem_span_singleton_self (R := ZMod (p ^ (m + 1))) v
  refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_) <;> rw [Submodule.span_singleton_le_iff_mem]
  · exact add_mem (Submodule.mem_sup_left (self _)) (Submodule.mem_sup_right (self _))
  · exact (add_mem_cancel_left (Submodule.mem_sup_left (self _))).1 (Submodule.mem_sup_right (self _))

theorem inf_lines : ln (eA 0 : AA p m) (m + 1) ⊓ ln (eA 0 + (p ^ m : ZMod (p ^ (m + 1))) • eA 1) (m + 1) =
    thM p m ⊓ ln (eA 0) (m + 1) := by
  rw [thM, sup_inf_assoc_of_le _ (line_mono₂ _ m.le_succ), (disjoint_lines (m + 1) 1).symm.eq_bot, sup_bot_eq]
  refine le_antisymm ?_ (le_inf (line_mono₂ _ m.le_succ) ?_)
  · rw [line_top, line_top]
    rintro _ ⟨hw, hw'⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw'
    have one : (p : ZMod (p ^ (m + 1))) ^ m * c = 0 := by
      have off := CoordinateModules.mem_hyp_one.1 (ln_le_hyp_of_ne zero_ne_one (m + 1) (line_top (eA 0 : AA p m) ▸ hw))
      rw [Finsupp.smul_apply, Finsupp.add_apply, Finsupp.smul_apply] at off
      simpa [mul_comm] using off
    obtain ⟨e, rfl⟩ := (ModBox.pow_dvd_pow_mul le_rfl m c).1 (ModBox.pow_top_dvd.2 one)
    rw [smul_add, smul_smul, mul_comm _ (_ ^ m), one, _root_.zero_smul, add_zero, mul_comm, mul_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · rw [line_top, ln, Nat.add_sub_cancel_left, pow_one, Submodule.span_singleton_le_iff_mem,
      Submodule.mem_span_singleton]
    refine ⟨p, ?_⟩
    rw [smul_add, smul_smul, ← pow_succ', ModBox.pow_eq_zero le_rfl, _root_.zero_smul, add_zero]

variable {M : FiniteLengthSystem.{0} (Kb p)} {κ : ℝ} {ζ : Sm p m → M.F} (h : ExactModuleModularLaw m κ ζ)
include h

theorem zeta_ln_add_eq_zeta_thM : ζ (ln (eA 0) m) ⊞₂ ζ (ln (eA 1) 1) = ζ (thM p m) :=
  h.box_of_disjoint (.inl (fg_line _ _)) (.inl (fg_line _ _)) (disjoint_lines _ _)

theorem zeta_modularity_thM : ζ (ln (eA 0) (m + 1)) ⊞₂ ζ (ln (eA 0 + (p ^ m : ZMod (p ^ (m + 1))) • eA 1) (m + 1)) =
    ζ (thM p m) ⊞₂ ζ (ln (eA 0) (m + 1)) := by
  rw [h.mod _ _ (.inl (fg_line _ _)) (.inl (fg_line _ _)), h.mod _ _ (.inl fg_thM) (.inl (fg_line _ _)), sup_lines,
    inf_lines]

theorem keeps_thM {l : ℕ} (hl : l = 0 ∨ l = 1) :
    Fil.Keeps (ζ (ln (eA l) (m + 1))) (ζ (hyp 1 l)) (ζ (thM p m)) := by
  rw [line_top]
  refine h.keeps (Submodule.fg_span_singleton _) (cof_hyp 1 l) (isCompl_hyp 1 l) (.inl fg_thM)
    (le_antisymm ?_ (sup_le inf_le_left inf_le_left))
  rcases hl with rfl | rfl
  · exact sup_le_sup (le_inf le_sup_left (ln_le_span_singleton _ _)) (le_inf le_sup_right (ln_le_hyp_of_ne one_ne_zero _))
  · rw [sup_comm (thM p m ⊓ _)]
    exact sup_le_sup (le_inf le_sup_left (ln_le_hyp_of_ne zero_ne_one _)) (le_inf le_sup_right (ln_le_span_singleton _ _))

end AbcFoundations.WittJets.AutomorphicFormDictionary.JointLaw
