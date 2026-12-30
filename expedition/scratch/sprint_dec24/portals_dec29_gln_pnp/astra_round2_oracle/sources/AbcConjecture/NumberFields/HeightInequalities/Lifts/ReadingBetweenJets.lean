import AbcConjecture.NumberFields.Effective.PolynomialLifts.StatementPrimeReadings

open scoped NNReal
noncomputable section
namespace AbcNumberFields.E.LiftsP
open AbcFoundations AbcFoundations.JetTheory AbcFoundations.JetTheory.LocalCut HCone

namespace Sandwich

theorem dist_sq_le {K : Type} [Field K] {W : LeveledPartitionPartyModel K} {u v : W.M.F} {d : ℝ}
    (h : nrm v ^ 2 - d * nrm v ≤ ip v u) : dist u v ^ 2 ≤ nrm u ^ 2 - nrm v ^ 2 + 2 * d * nrm v := by
  rw [ip, dist_comm] at h
  linarith

end Sandwich

open Sandwich in
theorem sandwich : Sandwich := by
  intro p _ _ W _ j l d η η' ν D L L' y h h' hw hw' hy hlo hup hν E hE
  set a := nrm (L.G j E)
  set b := nrm (L'.G j E)
  have ha : a ^ 2 = j * wd η := (L.good j).nrm_sq h hE
  have hb : b ^ 2 = j * wd η' := (L'.good j).nrm_sq h' hE
  have ha0 : 0 ≤ a := dist_nonneg
  have hb0 : 0 ≤ b := dist_nonneg
  have ha1 : a ≤ 1 := by nlinarith
  have hb1 : b ≤ 1 := by nlinarith
  have hl : (0 : ℝ) ≤ l := l.2
  have hn := norm_le_of_leUpToDist hy (CutLift.isNormalPoint_smul (L.good j).isNormalPoint₂ l) hup hE
  rw [nrm_smul] at hn
  have hp0 : nrm (pr0 (y E)) ≤ ν := hν E hE
  have hn0 : 0 ≤ nrm (y E) := dist_nonneg
  have hp1 : 0 ≤ nrm (pr0 (y E)) := dist_nonneg
  have hip := norm_sq_sub_le_inner (CutLift.isNormalPoint_smul (L'.good j).isNormalPoint₂ l) (((L'.good j).le_F h').smul l) hE.1
    (f := id) hE (hy.fix hE) (leUpToDist_iff_leShift.1 hlo E hE)
  have hd : dist (y E) (l • L'.G j E) ^ 2 ≤ nrm (y E) ^ 2 - (l * b) ^ 2 + 2 * d * (l * b) := by
    simpa only [Function.id_comp, nrm_smul] using dist_sq_le hip
  obtain ⟨E', hE', ind⟩ := exists_indep (ZMod (p ^ j)) hE.1
  have hd0 : 0 ≤ d := dist_nonneg.trans (hlo E' E (unif_pair_iff.2 ⟨hE', hE, ind⟩))
  have hsq : nrm (y E) ^ 2 ≤ (l * a + ν + d) ^ 2 := pow_le_pow_left₀ hn0 (by linarith) 2
  have k1 : 0 ≤ l * (d + ν) * (1 - a) := mul_nonneg (mul_nonneg hl (by linarith)) (by linarith)
  have k2 : 0 ≤ l * d * (1 - b) := mul_nonneg (mul_nonneg hl hd0) (by linarith)
  have k3 : 0 ≤ l * ν := mul_nonneg hl (by linarith)
  rw [mul_sub, ← ha, ← hb]
  nlinarith

end AbcNumberFields.E.LiftsP
