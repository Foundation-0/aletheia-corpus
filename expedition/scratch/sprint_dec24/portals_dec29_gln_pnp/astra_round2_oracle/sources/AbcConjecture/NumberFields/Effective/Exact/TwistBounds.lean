import AbcConjecture.NumberFields.Effective.Exact.StatementCurveLemma
import AbcConjecture.Foundations.Places.Place.RayIntegralFormula

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Exact
open AbcFoundations AbcFoundations.Arith HCone

theorem b_ind_eq_bAt {A : Arith} (q : Nat.Primes) (T : A.M.Sub Unit) {n : A.X q} (hn : (A.pl q).vol n = 0) :
    (A.pl q).b (Fil.ind T) n = A.bAt q T n := by
  have e : (fun a => A.bAt q ((Fil.ind T).step a) n) = (Set.Ioc 0 1).indicator fun _ => A.bAt q T n := by
    funext a
    rcases le_or_gt a 0 with h₀ | h₀
    · rw [Fil.ind_step_of_nonpos T h₀, bAt_top q hn, Set.indicator_of_notMem fun h => h.1.not_ge h₀]
    rcases le_or_gt a 1 with h₁ | h₁
    · rw [Fil.ind_step_of_mem T h₀ h₁, Set.indicator_of_mem (Set.mem_Ioc.2 ⟨h₀, h₁⟩)]
    · rw [Fil.ind_step_of_one_lt T h₁, bAt_bot q n, Set.indicator_of_notMem fun h => h.2.not_gt h₁]
  have fin : (Set.range (Fil.ind T).step).Finite := by
    refine (Set.toFinite ({⊤, T, ⊥} : Set (A.M.Sub Unit))).subset ?_
    rintro _ ⟨a, rfl⟩
    rcases le_or_gt a 0 with h₀ | h₀
    · simp [Fil.ind_step_of_nonpos T h₀]
    rcases le_or_gt a 1 with h₁ | h₁
    · simp [Fil.ind_step_of_mem T h₀ h₁]
    · simp [Fil.ind_step_of_one_lt T h₁]
  rw [b_eq_integral_bAt q fin hn, e, integral_indicator_const _ measurableSet_Ioc]
  simp

theorem b_zero {A : Arith} (q : Nat.Primes) (n : A.X q) : (A.pl q).b 0 n = 0 := by
  have h := (A.pl q).b_smul 0 0 (0 : A.M.F) n
  rwa [Fil.addConst_zero, HCone.zero_smul', NNReal.coe_zero, zero_mul] at h

theorem twist_lipschitz : T2 := by
  intro A d q n n' hn hn'
  have hlog : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  refine ⟨fun T => ?_, fun y => ?_, fun S T => ?_, fun y hy => ?_, fun y w => ?_⟩
  · have h := Closed.PureBar.abs_bSub_sub_le_dist (T := (A.pl q).T) (A.bar_pure q T).1 n n'
    simp only [Phi, bAt]
    rw [show d.deg T + Real.log q * (A.pl q).T.bSub (A.bar q T) n.pt.1 -
        (d.deg T + Real.log q * (A.pl q).T.bSub (A.bar q T) n'.pt.1) =
        Real.log q * ((A.pl q).T.bSub (A.bar q T) n.pt.1 - (A.pl q).T.bSub (A.bar q T) n'.pt.1) by ring,
      abs_mul, abs_of_nonneg hlog]
    exact mul_le_mul_of_nonneg_left h hlog
  · have h := ((A.pl q).nu_ray_laws y 0).2.2.2.2 n n' hn hn'
    rw [b_zero, b_zero, sub_zero, sub_zero, Fil.centering_zero] at h
    simp only [TwistedHeight₂]
    rw [show d.D y - Real.log q * (A.pl q).b y n - (d.D y - Real.log q * (A.pl q).b y n') =
        -(Real.log q * ((A.pl q).b y n - (A.pl q).b y n')) by ring, abs_neg, abs_mul, abs_of_nonneg hlog]
    exact mul_le_mul_of_nonneg_left h hlog
  · have h := ((A.pl q).nu_ray_laws (Fil.ind S) (Fil.ind T)).2.2.2.2 n Chain.o hn (A.pl q).vol_o
    rw [(A.pl q).b_o, (A.pl q).b_o, sub_zero, sub_zero, b_ind_eq_bAt q S hn, b_ind_eq_bAt q T hn] at h
    have hc : dist (Fil.ind S).ctr (Fil.ind T).ctr ≤ √(ValLat.d1 S T) := by
      refine (Fil.dist_centered_le₂ (A.pl q).mass_one _ _).trans_eq ?_
      rw [← Fil.dist_ind_sq, Real.sqrt_sq dist_nonneg]
    exact h.trans (mul_le_mul_of_nonneg_right hc dist_nonneg)
  · have h₁ := d.D_nonneg hy
    have h₂ := (le_abs_self _).trans ((A.pl q).abs_b_le y n)
    have h₃ := mul_le_mul_of_nonneg_left h₂ hlog
    simp only [TwistedHeight₂]
    nlinarith
  · have h := mul_le_mul_of_nonneg_left ((A.pl q).busemann_nu_bounds y w).1 hlog
    simp only [TwistedHeight₂]
    linarith

theorem twist_box : T3 := by
  intro A d q n hn
  have hlog : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  refine ⟨fun T c => ?_, fun C y z R hC hR fy fz hy hz => ?_⟩
  · have hD := d.D_smul c 0 (Fil.ind T)
    have hb := (A.pl q).b_smul c 0 (Fil.ind T) n
    rw [Fil.addConst_zero] at hD hb
    simp only [TwistedHeight₂, Phi, hD, hb, d.D_ind, b_ind_eq_bAt q T hn]
    ring
  · have hy' : Mesh y 1 R := mesh_iff_intLab.2 hy
    have hz' : Mesh z 1 R := mesh_iff_intLab.2 hz
    have box := hC y z 1 R one_pos (by exact_mod_cast hR) fy fz hy' hz'
    rw [div_one] at box
    have col := mul_le_mul_of_nonneg_left (d.col_at one_pos fy fz hy' hz' q n hn) hlog
    have part := (d.summable_col one_pos fy fz hy' hz').sum_le_tsum {q} fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) (col_nonneg ℓ y z)
    rw [Finset.sum_singleton] at part
    simp only [Degree.colInf] at box
    simp only [mul_add, mul_sub] at col
    simp only [TwistedHeight₂]
    linarith

end AbcNumberFields.E.Exact
