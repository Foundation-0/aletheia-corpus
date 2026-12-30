import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Line.RenamingStatement

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued.Line
open AbcFoundations AbcFoundations.Heights HCone AbcFoundations.WittJets AbcNumberFields.DegreeFree
open AbcFoundations.JetTheory (Kb AA FinitaryGLZModPow eA ResData Digits Core)

namespace ZetaOnName
variable {p : ℕ} [Fact p.Prime] {W : ResData p} [W.IsDense] {D : Digits W} (S : Sys D) {U : Set ℝ}
  {lam : ℝ≥0}

theorem zeta_line_basisVector (ok : Ok p (gam U) lam) {m : ℕ} (ι : ℕ ↪ ℕ) (i : ℕ) {k : ℕ} (hk : k ≤ m + 1) :
    S.zM (gam U) lam ι (ln (eA i : AA p m) k) = S.G (gam U) (m + 1) k (fm ι (eA i : AA p m)) := by
  rw [S.moduleZeta_eq_frameZeta_of_fg (fg_line _ k), S.frameZeta_lineModule ok.pf isUnimodularVector_eA hk]

theorem livesOn_modelZeta_line (ok : Ok p (gam U) lam) {m : ℕ} (ι : ℕ ↪ ℕ) (i : ℕ) {k : ℕ} (hk : k ≤ m + 1) :
    JetTheory.LivesOn {nam p m ι i} (S.zM (gam U) lam ι (ln (eA i : AA p m) k)) := by
  rw [zeta_line_basisVector S ok ι i hk]
  exact ((S.isNormalPoint_exactJet ok.pf hk).eqv.fix unif_form_basis).livesOn (dependsOn_fm_eA_of_nam_mem (Finset.mem_singleton_self _))

end ZetaOnName

theorem zetaOnName : ZetaOnName := by
  intro p _ _ W _ D S U lam m _ _ ok ι i k hk
  refine ⟨ZetaOnName.livesOn_modelZeta_line S ok ι i hk, ?_⟩
  rw [sp, ← line_top]
  exact ZetaOnName.livesOn_modelZeta_line S ok ι i le_rfl

end AbcNumberFields.DegreeFree.Continued.Line
