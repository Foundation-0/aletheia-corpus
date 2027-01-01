module
public import Physics.Scalar.Spectrum
@[expose] public section
set_option maxHeartbeats 1200000
noncomputable section
namespace Limits.Spherical
def f (H M r : ℝ) := 1 - 2*M/r - H^2*r^2
/-- In units ρ = |H| r, the positive horizons are the positive roots of this cubic. -/
theorem horizon_cubic {H ρ : ℝ} (M : ℝ) (h : H ≠ 0) (p : 0 < ρ) :
    -ρ * f H M (ρ / |H|) = ρ^3 - ρ + 2*(|H| * M) := by
  have ha := abs_pos.mpr h
  unfold f
  field_simp
  rw [sq_abs]
  ring

set_option maxHeartbeats 1200000 in
/-- The two subcritical horizons straddle s. At the critical mass s/3 the
remaining linear factor is positive at s, so the root is exactly double. -/
theorem horizons {H M : ℝ} (mass_pos : 0 < |H| * M) :
    let μ := |H| * M
    let s := 1 / Real.sqrt 3
    (27*μ^2 < 1 → ∃ a b : ℝ, 0 < a ∧ a < s ∧ s < b ∧ b < 1 ∧
      ∀ ρ : ℝ, 0 < ρ → (f H M (ρ / |H|) = 0 ↔ ρ = a ∨ ρ = b)) ∧
    (27*μ^2 = 1 → μ = s/3 ∧ ∀ ρ : ℝ, 0 < ρ →
      -ρ * f H M (ρ / |H|) = (ρ-s)^2 * (ρ+2*s) ∧
      (f H M (ρ / |H|) = 0 ↔ ρ = s)) ∧
    (1 < 27*μ^2 → ∀ ρ : ℝ, 0 < ρ → f H M (ρ / |H|) < 0) := by
  intro μ s
  have hn : H ≠ 0 := by rintro rfl; simp at mass_pos
  have hp : 0 < μ := mass_pos
  have sp : 0 < s := by unfold s; positivity
  have sq : 3*s^2 = 1 := by
    unfold s
    rw [div_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  have lt : s < 1 := by nlinarith
  let P (ρ : ℝ) := ρ^3 - ρ + 2*μ
  have cont : Continuous P := by unfold P; fun_prop
  have split (ρ : ℝ) : P ρ = (ρ-s)^2 * (ρ+2*s) + 2*(μ-s/3) := by
    unfold P
    linear_combination (ρ-2*s/3)*sq
  have root (ρ : ℝ) (p : 0 < ρ) : f H M (ρ / |H|) = 0 ↔ P ρ = 0 := by
    change _ ↔ ρ^3 - ρ + 2*(|H| * M) = 0
    rw [← horizon_cubic M hn p,mul_eq_zero,or_iff_right (neg_ne_zero.mpr p.ne')]
  refine ⟨?_,?_,?_⟩
  · intro h
    have mid : P s < 0 := by rw [split]; nlinarith
    have left : 0 < P 0 := by unfold P; linarith
    have right : 0 < P 1 := by unfold P; linarith
    obtain ⟨a,⟨ha,as'⟩,ea⟩ :=
      intermediate_value_Icc' sp.le cont.continuousOn ⟨mid.le,left.le⟩
    obtain ⟨b,⟨sb,hb⟩,eb⟩ :=
      intermediate_value_Icc lt.le cont.continuousOn ⟨mid.le,right.le⟩
    have a0 := ha.lt_of_ne (by rintro rfl; exact left.ne ea.symm)
    have a1 := as'.lt_of_ne (by rintro rfl; exact mid.ne ea)
    have b0 := sb.lt_of_ne (by rintro rfl; exact mid.ne eb)
    have b1 := hb.lt_of_ne (by rintro rfl; exact right.ne eb.symm)
    refine ⟨a,b,a0,a1,b0,b1,fun ρ p => ?_⟩
    rw [root ρ p]
    have e : a^2 + a*b + b^2 - 1 = 0 := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr (a1.trans b0).ne)
      unfold P at ea eb
      linear_combination ea - eb
    have factor : P ρ = (ρ-a)*(ρ-b)*(ρ+a+b) := by
      unfold P at ea ⊢
      linear_combination ea + (ρ-a)*e
    rw [factor,mul_eq_zero,or_iff_left (by linarith : ρ+a+b ≠ 0),mul_eq_zero,
      sub_eq_zero,sub_eq_zero]
  · intro h
    have e : μ = s/3 := by nlinarith
    refine ⟨e,fun ρ p => ?_⟩
    have fact : P ρ = (ρ-s)^2 * (ρ+2*s) := by rw [split,e]; ring
    refine ⟨(horizon_cubic M hn p).trans fact,?_⟩
    rw [root ρ p,fact,mul_eq_zero,or_iff_left (by positivity : ρ+2*s ≠ 0),
      sq_eq_zero_iff,sub_eq_zero]
  · intro h ρ p
    have gap : 0 < μ-s/3 := by nlinarith
    have pos : 0 < P ρ := by rw [split]; positivity
    have eq : -ρ * f H M (ρ / |H|) = P ρ := horizon_cubic M hn p
    by_contra! he
    exact pos.not_ge (eq ▸ mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr p.le) he)

#print axioms horizon_cubic
#print axioms horizons
