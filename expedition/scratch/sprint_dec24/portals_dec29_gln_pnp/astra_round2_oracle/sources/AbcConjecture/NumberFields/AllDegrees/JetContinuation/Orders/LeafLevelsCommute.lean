import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Orders.LeafToriStatement
import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Rule.HyperplaneModule

open scoped NNReal
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued
open AbcFoundations AbcFoundations.Heights HCone AbcFoundations.WittJets AbcNumberFields.DegreeFree
open AbcFoundations.JetTheory (Kb AA FinitaryGLZModPow eA ResData Digits Core)

namespace LeafLevelsCommute
open JetTheory

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} [W.IsDense] {D : Digits W} (S : Sys D) {U : Set ℝ}
  {lam : ℝ≥0}

omit [NeZero p] in
theorem line_basic (ok : Ok p (gam U) lam) (m : ℕ) (ι : ℕ ↪ ℕ) (l : ℕ) :
    InInvariantPolarCone (S.zM (gam U) lam ι (sp (eA l : AA p m))) ∧
      LivesOn {nam p m ι l} (S.zM (gam U) lam ι (sp (eA l : AA p m))) := by
  have e : sp (eA l : AA p m) = WittJets.ln (eA l) (m + 1) := by simp [sp, WittJets.ln]
  have isNormalPoint₂ := S.isNormalPoint_exactJet ok.pf (le_refl (m + 1))
  rw [e, S.moduleZeta_eq_frameZeta_of_fg (fg_line _ _), S.frameZeta_lineModule ok.pf isUnimodularVector_eA le_rfl]
  exact ⟨isNormalPoint₂.inN _ unif_form_basis,
    (isNormalPoint₂.eqv.fix (unif_form_basis (ι := ι) (l := l))).livesOn (dependsOn_fm_eA_of_nam_mem (Finset.mem_singleton_self _))⟩

theorem hyp_basic (hU : IsOpen U) (hI : U ⊆ WindowInterval p) (ok : Ok p (gam U) lam) (m : ℕ) (ι : ℕ ↪ ℕ)
    (l : ℕ) : InInvariantPolarCone (S.zM (gam U) lam ι (hyp (1 : FinitaryGLZModPow p m) l)) ∧
      LivesOn {nam p m ι l} (S.zM (gam U) lam ι (hyp (1 : FinitaryGLZModPow p m) l)) :=
  ⟨(S.zM_inN_and_exists_livesOn ok (.inr (cof_hyp 1 l))).1, (hypZeta p W D S U lam m ι l hU hI ok).2⟩

omit [NeZero p] in
theorem keeps_of_disjoint {I I' : Finset Name} (hd : Disjoint I I') (N : Lvl W.M) (hu : LivesOn I N.up)
    (hd' : LivesOn I N.dn) {z : W.M.F} (hz : InInvariantPolarCone z) (on : LivesOn I' z) : Fil.Keeps N.up N.dn z := by
  rw [N.opp.keeps_iff, inner_eq_zero_of_inN_of_livesOn hd.symm hz on hu, inner_eq_zero_of_inN_of_livesOn hd.symm hz on hd', add_zero]

end LeafLevelsCommute

open JetTheory LeafLevelsCommute in
theorem leafLevelsCommute : LeafLevelsCommute := by
  intro p _ _ W _ D S U lam m hU hI ok o _ ι N N' hu hd hu' hd'
  have ne : Disjoint ({nam p m ι 1} : Finset Name) {nam p o ι 0} := by
    refine Finset.disjoint_singleton.2 fun e => ?_
    have := ι.injective (congrArg Prod.snd e)
    exact one_ne_zero this
  have bu := line_basic S ok m ι 1
  have bd := hyp_basic S hU hI ok m ι 1
  have bu' := line_basic S ok o ι 0
  have bd' := hyp_basic S hU hI ok o ι 0
  rw [← hu, ← hd] at *
  rw [← hu', ← hd'] at *
  refine ⟨fun b => ?_, fun i j => ?_⟩
  · cases b
    exacts [N'.opp, N.opp]
  · cases i <;> cases j <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact ⟨N'.opp.keeps_left, N'.opp.keeps_right⟩
    · exact ⟨keeps_of_disjoint ne.symm N' bu'.2 bd'.2 bu.1 bu.2, keeps_of_disjoint ne.symm N' bu'.2 bd'.2 bd.1 bd.2⟩
    · exact ⟨keeps_of_disjoint ne N bu.2 bd.2 bu'.1 bu'.2, keeps_of_disjoint ne N bu.2 bd.2 bd'.1 bd'.2⟩
    · exact ⟨N.opp.keeps_left, N.opp.keeps_right⟩

end AbcNumberFields.DegreeFree.Continued
