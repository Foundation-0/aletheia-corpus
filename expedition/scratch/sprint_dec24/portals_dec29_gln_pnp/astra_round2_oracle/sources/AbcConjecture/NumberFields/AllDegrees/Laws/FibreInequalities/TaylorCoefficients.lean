import AbcConjecture.NumberFields.AllDegrees.Laws.FibreInequalities.CongruentLevelStatement

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws.CurveB
open AbcFoundations AbcFoundations.HarderNarasimhan HCone AbcFoundations.PP.Sub AbcNumberFields.DegreeFree

theorem taylorStep : TaylorStep := by
  intro A k E s j hk hs
  set g : Matrix (Fin 2) (Fin 2) A.F := !![1, -s; 0, 1] with hg
  have det : g.det ≠ 0 := by simp [hg, Matrix.det_fin_two]
  have pt : zeroPt g = (s, 1) := by simp [hg, zeroPt]
  have idx : E.idx ((E.RR : ℝ) - j) = j + 1 := by
    rw [Data.idx, show ((E.RR : ℝ) - j : ℝ) = ((E.RR - j : ℤ) : ℝ) by push_cast; rfl, Int.ceil_intCast]
    omega
  have jet := FrobeniusContact.jet_le E.toData hk det (pt ▸ hs) ((E.RR : ℝ) - j) (j + 1)
  rw [pt, E.hnCurve_fiber_of_off hs, show E.hn.step ((E.RR : ℝ) - j) = E.labelWordSubbundle (j + 1) from congrArg E.labelWordSubbundle idx] at jet
  have one : trunc A.F (j + 1) (j + 1) = 1 := by
    ext a b
    simp [trunc, Matrix.one_apply, Fin.ext_iff]
  have low : (E.Gam (j + 1)).comap (formMat g (j + 1)) ≤ (E.labelWordSubbundle (j + 1)).jet g (j + 1) :=
    le_iSup_of_le (j + 1) (by rw [one, PP.Sub.map_one]; exact comap_mono _ (E.Gam_le_hFam le_rfl))
  have unit := (formMat_det det (j + 1)).isUnit
  have back : E.Gam (j + 1) = ((E.Gam (j + 1)).comap (formMat g (j + 1))).map (formMat g (j + 1)) := by
    rw [map_eq_comap (Matrix.mul_nonsing_inv _ unit) (Matrix.nonsing_inv_mul _ unit), comap_comap,
      Matrix.mul_nonsing_inv _ unit, comap_one]
  refine back.le.trans (map_mono _ ((low.trans jet).trans (directSumSub_mono fun i => Fil.anti _ ?_)))
  have : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

end AbcNumberFields.DegreeFree.Laws.CurveB
