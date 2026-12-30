import AbcConjecture.NumberFields.Effective.LinearLifts.Statement

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.LiftsS
open AbcFoundations AbcFoundations.JetTheory HCone

namespace HalvedLabels

theorem sum_share (k : ℕ) : ∑ v : Fin (k + 2), (share v : ℝ) = 2 + k / 2 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [share, Fin.val_succ]
  ring

end HalvedLabels

theorem halvedLabels : HalvedLabels := by
  intro K A d C n j s _ _ _ 𝒮 ε₁ ε₂ D₁ D₂ U hA hs hj hD₁ hD₂
  have ok := hs.ok
  obtain ⟨C', rfl, hbox⟩ := AbcNumberFields.LiftsT.op_box (C₀ := 10) hA le_rfl 1 (AbcNumberFields.LiftsT.lv (by intro _ _; omega))
  have hbox := AbcNumberFields.LiftsT.eventually_adm.1 hbox s ok
  have hw := AbcNumberFields.LiftsT.eventually_adm.1 AbcNumberFields.LiftsT.eventually_window_atScale s ok
  have h8 := AbcNumberFields.LiftsT.eventually_adm.1 (AbcNumberFields.LiftsT.ev_lam 8 1 (AbcNumberFields.LiftsT.T_num (by norm_num))
    (AbcNumberFields.LiftsT.lv (by intro _ _; omega))) s ok
  obtain ⟨ht, htl, hlJ⟩ := AbcNumberFields.LiftsT.eventually_adm.1 AbcNumberFields.LiftsT.ev_pos s ok
  rw [pow_one] at h8
  have hlo : 0 ≤ lo (AbcNumberFields.LiftsT.eta s) s.lam := by linarith [hw.lo_ge]
  have e : (loNNReal (AbcNumberFields.LiftsT.eta s) s.lam : ℝ) = lo (AbcNumberFields.LiftsT.eta s) s.lam := Real.coe_toNNReal _ hlo
  have hJ : 1 ≤ s.J := by linarith
  obtain ⟨w, hw₀, -, hred⟩ := hbox U.y₁ U.y₂ _ _ _ _ U.rat₁ U.rat₂ (by linarith) (by linarith)
    (by nlinarith) (by nlinarith)
  set c := loNNReal (AbcNumberFields.LiftsT.eta s) s.lam
  have hz := hw₀.smul hA c
  set R := ⌈(c : ℝ) * (AbcNumberFields.LiftsT.tt s + 1 + (AbcNumberFields.LiftsT.tt s + 1) + 1) + 2⌉₊
  have round : ∀ v : Fin (halves (AbcNumberFields.LiftsT.tt s) + 2), ∃ u, A.Fin' u ∧ OnMesh u 1 R ∧
      d.D u ≤ share v * (c * (D₁ + D₂ + s.lam ^ (3 * 1 + 2))) ∧ dist u (share v • c • w) ≤ 2 ∧ |u.mean| ≤ 2 := by
    intro v
    have hv : (share v : ℝ) ≤ 1 := by unfold share; split_ifs <;> norm_num
    obtain ⟨u, fin, mesh, hD, near, mean⟩ := (hz.smul hA (share v)).round hA one_pos
      (R' := R) (by
        refine le_trans ?_ (Nat.le_ceil _)
        have : 0 ≤ (c : ℝ) * (AbcNumberFields.LiftsT.tt s + 1 + (AbcNumberFields.LiftsT.tt s + 1) + 1) := by positivity
        nlinarith [(share v).2])
    exact ⟨u, fin, mesh, hD, by simpa using near, by simpa using mean⟩
  choose u fin mesh hD near mean using round
  have hmean : ∀ v, (share v • U.g v • c • w).mean = 0 := fun v => by
    rw [Fil.mean_smul, (g_mean _ _).2, hz.mean, mul_zero]
  have hnear : ∀ v, dist (U.g v • u v) (share v • U.g v • c • w) ≤ 2 := fun v => by
    rw [← smul_comm (U.g v) (share v), _root_.dist_smul]
    exact near v
  refine ⟨fun v => U.g v • c • w, fun v => U.g v • u v, R, nrm (c • w), ?_, fun v => ⟨(fin v).mv _,
    mesh_iff_intLab.1 ((g_step_range (U.g v)).2 (mesh v)), by rw [(g_mean _ _).2]; exact mean v, by rw [nrm, nrm, ← _root_.dist_smul (U.g v) (c • w) 0, g_zero], hnear v,
    (dist_centered_le (mass_arith A) _ (hmean v)).1.trans (hnear v)⟩, ?_, ?_⟩
  · have hc : (c : ℝ) ≤ s.lam := e ▸ hw.lo_le
    refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    nlinarith
  · calc ∑ v, d.D (U.g v • u v) = ∑ v, d.D (u v) := Finset.sum_congr rfl fun v _ => d.D_mv _ (fin v)
      _ ≤ ∑ v, (share v : ℝ) * (c * (D₁ + D₂ + s.lam ^ (3 * 1 + 2))) := Finset.sum_le_sum fun v _ => hD v
      _ = _ := by
        rw [← Finset.sum_mul, HalvedLabels.sum_share, e, total]
        push_cast
        ring
  · have hti : lo (AbcNumberFields.LiftsT.eta s) s.lam * s.ti 1 ≤ 1 := by
      rw [Sc.ti, pow_one, ← div_eq_mul_inv, div_le_one (by linarith)]
      exact hw.lo_le
    refine ((U.lift₁.and U.lift₂).and hred).mono le_rfl fun p ⟨⟨h₁, h₂⟩, h₃⟩ v => ?_
    rw [reduction_smul]
    refine Double.dist_move (𝒮 p) hj ⟨zero_le_one, le_rfl⟩ U.locX U.locY (fun E E' hE hE' => ?_) _ (U.hat p v).1
      (U.hat p v).2
    rw [Double.lab, Site.inc_smul, Site.inc_box, Arith.reduceFil_smul, HCone.dist_smul, e]
    have h₄ := (dist_triangle _ _ _).trans (add_le_add h₃ (dist_box _ _ ((𝒮 p).inc ((𝒮 p).T.TowerInterpolant j 1 E))
      ((𝒮 p).inc ((𝒮 p).T.G j E'))))
    nlinarith [mul_le_mul_of_nonneg_left h₄ hlo, h₁ E hE, h₂ E' hE']

end AbcNumberFields.E.LiftsS
