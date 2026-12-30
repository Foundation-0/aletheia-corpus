import AbcConjecture.NumberFields.AllDegrees.Laws.Collision.Statement
import AbcConjecture.NumberFields.Effective.Exact.CrossDefect

open scoped NNReal
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer AbcNumberFields.E.Exact

theorem twistCrossDefect_of (collision : TwistB.CollisionAt) : TwistCrossDefect := by
  intro A q w Θ R N m fw fΘ hw hΘ hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hvol : (A.pl q).vol ((A.pl q).nu (m • w)) = 0 := ((A.pl q).nu_ray_laws (m • w) (m • w)).2.1
  have mw : Mesh ((N : ℝ≥0) • w) 1 ((N * R : ℕ) : ℝ) := mesh_iff_intLab.2 (by simpa using hw.smul N)
  have mΘ : Mesh Θ 1 ((N * R : ℕ) : ℝ) :=
    (mesh_iff_intLab.2 hΘ).mono_range (by exact_mod_cast Nat.le_mul_of_pos_left R hN)
  have hcol := collision A one_pos (fw.smul _) fΘ mw mΘ q _ hvol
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
  unfold ArithOver.crossDefect
  rw [h3, Fil.centering_smul, Fil.centering_smul, coneInner_smul_smul]
  have hm : (0 : ℝ) ≤ m := m.2
  have hb : (A.pl q).b Θ ((A.pl q).nu (m • w)) ≤ A.B.col q ((N : ℝ≥0) • w) Θ
      + m * nrm w.ctr * nrm ((N : ℝ≥0) • w ⊞₂ Θ).ctr - N * m * nrm w.ctr ^ 2 := by
    nlinarith
  have hm2 := mul_le_mul_of_nonneg_left amgm (mul_nonneg hm hm)
  have := mul_le_mul_of_nonneg_left hb hm
  have e : (m : ℝ) * (m * nrm Θ.ctr ^ 2 / (2 * N)) = m * m * (nrm Θ.ctr ^ 2 / (2 * N)) := by ring
  rw [mul_add, e]
  linarith

end AbcNumberFields.DegreeFree.Laws
