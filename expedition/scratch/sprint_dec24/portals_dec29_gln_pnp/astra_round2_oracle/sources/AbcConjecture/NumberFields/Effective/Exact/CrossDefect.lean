import AbcConjecture.NumberFields.Effective.Exact.StatementStages
import AbcConjecture.Foundations.HarderNarasimhan.DirectSum
import AbcConjecture.Foundations.Places.FiltrationHeights.Mesh

open scoped NNReal
noncomputable section
namespace AbcNumberFields.E.Exact
open AbcFoundations AbcFoundations.Arith HCone

theorem ctr_box_ctr {L : Type*} [RkLat L] (u v : Fil L) : u.ctr ⊞₂ v.ctr = (u ⊞₂ v).ctr := by
  rw [Fil.ctr, Fil.ctr, Fil.ctr, Fil.addConst_box, HCone.box_comm, Fil.addConst_box, HCone.box_comm,
    Fil.addConst_addConst, Fil.mean_box, neg_add_rev]

theorem mul_le_of_sq_eq {W B I T N : ℝ} (hN : 0 < N) (h : B ^ 2 = (N * W) ^ 2 + T ^ 2 + 2 * (N * I)) :
    W * B ≤ N * W ^ 2 + I + T ^ 2 / (2 * N) := by
  have key : N * (W * B) ≤ N * (N * W ^ 2 + I + T ^ 2 / (2 * N)) := by
    have e : N * (T ^ 2 / (2 * N)) = T ^ 2 / 2 := by field_simp
    rw [mul_add, mul_add, e]
    nlinarith [sq_nonneg (N * W - B)]
  exact le_of_mul_le_mul_left key hN

theorem crossDefect_smul_le_col : G2 := by
  intro A d q w Θ R N m fw fΘ hw hΘ hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hvol : (A.pl q).vol ((A.pl q).nu (m • w)) = 0 := ((A.pl q).nu_ray_laws (m • w) (m • w)).2.1
  have mw : Mesh ((N : ℝ≥0) • w) 1 ((N * R : ℕ) : ℝ) := mesh_iff_intLab.2 (by simpa using hw.smul N)
  have mΘ : Mesh Θ 1 ((N * R : ℕ) : ℝ) :=
    (mesh_iff_intLab.2 hΘ).mono_range (by exact_mod_cast Nat.le_mul_of_pos_left R hN)
  have hcol := d.col_at one_pos (fw.smul _) fΘ mw mΘ q _ hvol
  have h1 := ((A.pl q).busemann_nu_bounds ((N : ℝ≥0) • w) (m • w)).1
  rw [Fil.centering_smul, Fil.centering_smul, coneInner_smul_smul, coneInner_self] at h1
  have h2 := (abs_le.1 ((A.pl q).abs_b_le ((N : ℝ≥0) • w ⊞₂ Θ) ((A.pl q).nu (m • w)))).2
  rw [(A.pl q).dist_nu_o, Fil.centering_smul, nrm_smul] at h2
  have h3 := (A.pl q).b_smul m 0 Θ ((A.pl q).nu (m • w))
  rw [Fil.addConst_zero] at h3
  have hsq := nrm_box_sq ((N : ℝ≥0) • w.ctr) Θ.ctr
  rw [← Fil.centering_smul, ctr_box_ctr, Fil.centering_smul, nrm_smul, coneInner_smul_left] at hsq
  simp only [NNReal.coe_natCast] at h1 hsq
  have amgm := mul_le_of_sq_eq (W := nrm w.ctr) (B := nrm ((N : ℝ≥0) • w ⊞₂ Θ).ctr) (I := ip w.ctr Θ.ctr)
    (T := nrm Θ.ctr) hN' hsq
  unfold cd
  rw [h3, Fil.centering_smul, Fil.centering_smul, coneInner_smul_smul]
  have hm : (0 : ℝ) ≤ m := m.2
  have hb : (A.pl q).b Θ ((A.pl q).nu (m • w)) ≤ A.col q ((N : ℝ≥0) • w) Θ
      + m * nrm w.ctr * nrm ((N : ℝ≥0) • w ⊞₂ Θ).ctr - N * m * nrm w.ctr ^ 2 := by
    nlinarith
  have hm2 := mul_le_mul_of_nonneg_left amgm (mul_nonneg hm hm)
  have := mul_le_mul_of_nonneg_left hb hm
  have e : (m : ℝ) * (m * nrm Θ.ctr ^ 2 / (2 * N)) = m * m * (nrm Θ.ctr ^ 2 / (2 * N)) := by ring
  rw [mul_add, e]
  linarith

end AbcNumberFields.E.Exact
