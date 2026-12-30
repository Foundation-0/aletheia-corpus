import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Line.RenamingStatement

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued.Line
open AbcFoundations AbcFoundations.Heights HCone AbcFoundations.WittJets AbcNumberFields.DegreeFree
open AbcFoundations.JetTheory (Kb AA FinitaryGLZModPow eA ResData Digits Core)

private theorem smul_modelZeta_line_eq_windowPoint {p : ℕ} [Fact p.Prime] {W : ResData p} [W.IsDense] {D : Digits W} (S : Sys D)
    {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (ok : Ok p (gam U) lam) (ι : ℕ ↪ ℕ) (h : GG) {a : AA p m} (ha : IsUnimodularVector a)
    {j : ℕ} (hj : j ≤ m + 1) :
    h • S.zM (gam U) lam ι (ln a j) = S.G (gam U) (m + 1) j (variableMap₂ h (fm ι a)) := by
  rw [S.moduleZeta_eq_frameZeta_of_fg (fg_line a j), S.frameZeta_lineModule ok.pf ha hj, (S.isNormalPoint_exactJet ok.pf hj).eqv h _ (unif_form_of_unimodular ha)]

theorem modelLineMove : ModelLineMove := by
  intro p _ _ W _ D S U lam m _ _ ok ι h a a' j ha ha' hj hv
  rw [smul_modelZeta_line_eq_windowPoint S ok ι h ha hj, hv]
  exact ((one_smul _ _).symm.trans (smul_modelZeta_line_eq_windowPoint S ok ι 1 ha' hj)).symm

end AbcNumberFields.DegreeFree.Continued.Line
