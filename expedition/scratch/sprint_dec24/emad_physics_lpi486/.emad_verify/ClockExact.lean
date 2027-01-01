module
public import Physics.Scalar.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
@[expose] public section
namespace Physics.Settling
noncomputable section
set_option maxHeartbeats 2400000
def angle (H τ : ℝ) : ℝ := Real.arctan (Real.sinh (H*τ))

theorem clock (H τ : ℝ) : Real.cos (angle H τ) = (Real.cosh (H*τ))⁻¹ ∧
    Real.sin (angle H τ) = Real.sinh (H*τ) * (Real.cosh (H*τ))⁻¹ := by
  have r : Real.sqrt (1+Real.sinh (H*τ)^2) = Real.cosh (H*τ) := by
    rw [show 1+Real.sinh (H*τ)^2 = Real.cosh (H*τ)^2 by rw [Real.cosh_sq]; ring,
      Real.sqrt_sq (Real.cosh_pos _).le]
  constructor
  · rw [angle,Real.cos_arctan,r,one_div]
  · rw [angle,Real.sin_arctan,r,div_eq_mul_inv]
theorem proper (H : ℝ) (η : ℝ → ℝ) :
    (η 0 = 0 ∧ ∀ τ, HasDerivAt η (H*Real.cos (η τ)) τ) ↔ η = angle H := by
  have zero : angle H 0 = 0 := by simp [angle]
  have d (τ : ℝ) : HasDerivAt (angle H) (H*Real.cos (angle H τ)) τ := by
    have h := (((hasDerivAt_id' τ).const_mul H).sinh).arctan
    convert! h using 1
    rw [(clock H τ).1,show 1+Real.sinh (H*τ)^2 = Real.cosh (H*τ)^2 by rw [Real.cosh_sq]; ring]
    have p := (Real.cosh_pos (H*τ)).ne'
    field_simp
  constructor
  · rintro ⟨start,h⟩
    let B : ℝ → ℝ := fun t => Real.cosh (H*t) - Real.sin (η t)*Real.sinh (H*t)
    have pos (t : ℝ) : 0 < B t := by
      have p := Real.cosh_pos (H*t)
      have q := Real.cosh_sq (H*t)
      have l := Real.sin_sq_add_cos_sq (η t)
      nlinarith [sq_nonneg (Real.sin (η t)*Real.cosh (H*t)-Real.sinh (H*t)),
        sq_nonneg (Real.cos (η t)*Real.sinh (H*t)),sq_nonneg (B t),Real.abs_sin_le_one (η t),
        sq_nonneg (Real.sin (η t)-Real.sinh (H*t)/Real.cosh (H*t))]
    have dB (t : ℝ) : HasDerivAt B (-(H*Real.sin (η t))*B t) t := by
      have c := ((hasDerivAt_id' t).const_mul H).cosh
      have s := ((hasDerivAt_id' t).const_mul H).sinh
      convert! c.sub ((h t).sin.mul s) using 1
      simp only [B]
      linear_combination (H*Real.sinh (H*t))*Real.sin_sq_add_cos_sq (η t)
    have ratio (t : ℝ) : HasDerivAt (fun t => Real.cos (η t) / B t) 0 t := by
      convert! (h t).cos.div (dB t) (pos t).ne' using 1
      field_simp
      ring
    have key (t : ℝ) : Real.cos (η t) = B t := by
      have e := is_const_of_deriv_eq_zero (fun x => (ratio x).differentiableAt)
        (fun x => (ratio x).deriv) t 0
      simp only [B,start,mul_zero,Real.cosh_zero,Real.sinh_zero,Real.cos_zero,sub_zero,div_one] at e
      exact (div_eq_one_iff_eq (pos t).ne').mp e
    have same (t : ℝ) : Real.cos (η t) = Real.cos (angle H t) := by
      have p := (Real.cosh_pos (H*t)).ne'
      have k := key t
      simp only [B] at k
      have z : Real.sin (η t)*Real.cosh (H*t)-Real.sinh (H*t) = 0 := by
        refine pow_eq_zero_iff two_ne_zero |>.mp ?_
        linear_combination Real.sin_sq_add_cos_sq (η t) -
          (Real.cos (η t)+Real.cosh (H*t)-Real.sin (η t)*Real.sinh (H*t))*k +
          (Real.sin (η t)^2-1)*Real.cosh_sq (H*t)
      rw [(clock H t).1,k]
      field_simp
      linear_combination Real.cosh_sq (H*t) - Real.sinh (H*t)*z
    funext t
    have flat (x : ℝ) : HasDerivAt (fun x => η x - angle H x) 0 x := by
      convert! (h x).sub (d x) using 1
      rw [same,sub_self]
    have e := is_const_of_deriv_eq_zero (fun x => (flat x).differentiableAt)
      (fun x => (flat x).deriv) t 0
    simp only [start,zero,sub_self] at e
    exact sub_eq_zero.mp e
  · rintro rfl
    exact ⟨zero,d⟩
end
end Physics.Settling
namespace Physics.ClockProjection
noncomputable section
set_option maxHeartbeats 2400000

def X (H t : ℝ) := Real.cos (Settling.angle H t)
def Y (H t : ℝ) := Real.sin (Settling.angle H t)

theorem quadratures (H t : ℝ) :
    HasDerivAt (X H) (-H * X H t * Y H t) t ∧
    HasDerivAt (Y H) (H * X H t ^ 2) t ∧ X H t ^ 2 + Y H t ^ 2 = 1 := by
  have d := ((Settling.proper H _).mpr rfl).2 t
  refine ⟨?_,?_,Real.cos_sq_add_sin_sq _⟩
  · convert d.cos using 1
    · rfl
    unfold X Y
    ring
  · convert d.sin using 1
    · rfl
    unfold X
    ring
def second (H a b x y : ℝ) := H^2 * (a*x - 2*x^2*(a*x+b*y))
private theorem interpolation (e₀ e₁ e₂ e₃ o₀ o₁ o₂ : ℝ)
    (z : ∀ x y : ℝ, 0 < x → x^2+y^2=1 →
      e₀+e₁*x+e₂*x^2+e₃*x^3+(o₀+o₁*x+o₂*x^2)*y = 0) :
    e₁ = 0 ∧ e₂ = 0 ∧ e₃ = 0 ∧ o₂ = 0 := by
  have a := z 1 0 one_pos (by norm_num)
  have b := z (3/5) (4/5) (by norm_num) (by norm_num)
  have c := z (3/5) (-4/5) (by norm_num) (by norm_num)
  have d := z (4/5) (3/5) (by norm_num) (by norm_num)
  have e := z (4/5) (-3/5) (by norm_num) (by norm_num)
  have f := z (5/13) (12/13) (by norm_num) (by norm_num)
  have g := z (5/13) (-12/13) (by norm_num) (by norm_num)
  constructor <;> [skip; refine ⟨?_,?_,?_⟩] <;> linarith

private theorem realize {H x y : ℝ} (n : H ≠ 0) (pos : 0 < x) (q : x^2+y^2=1) :
    ∃ t, X H t = x ∧ Y H t = y := by
  have w : 0 < 1+y := by nlinarith [sq_pos_of_pos pos]
  let t := Real.log ((1+y)/x)/H
  have r : Real.exp (H*t) = (1+y)/x := by
    rw [show H*t = Real.log ((1+y)/x) by unfold t; field_simp,Real.exp_log (by positivity)]
  have k : Real.cosh (H*t) = x⁻¹ := by
    rw [Real.cosh_eq,Real.exp_neg,r]
    field_simp
    linear_combination q
  have l : Real.sinh (H*t) = y/x := by
    rw [Real.sinh_eq,Real.exp_neg,r]
    field_simp
    linear_combination -q
  refine ⟨t,?_,?_⟩
  · rw [X,(Settling.clock H t).1,k,inv_inv]
  · rw [Y,(Settling.clock H t).2,l,k,inv_inv,div_mul_cancel₀ _ pos.ne']

def Residual (H L B c a b x y : ℝ) :=
  let z := c+a*x+b*y
  second H a b x y - L*z + B*z^3

/-- One of the interpolation points, with its time made explicit. -/
theorem rational_quadrature {H : ℝ} (n : H ≠ 0) :
    X H (Real.log 2 / H) = 4/5 ∧ Y H (Real.log 2 / H) = 3/5 := by
  rw [X,Y,(Settling.clock H _).1,(Settling.clock H _).2,
    show H * (Real.log 2 / H) = Real.log 2 by field_simp,Real.cosh_eq,Real.sinh_eq,Real.exp_neg,Real.exp_log (by norm_num)]
  norm_num

/-- Complete the classification for either sign of the cubic term. -/
theorem signed_clock {H L B c a b : ℝ} (n : H ≠ 0) (motion : a ≠ 0 ∨ b ≠ 0) :
    (∀ t, Residual H L B c a b (X H t) (Y H t) = 0) ↔
      (c = 0 ∧ b = 0 ∧ H^2 = L ∧ B*a^2 = 2*L) ∨
      (c = 0 ∧ a = 0 ∧ L = -2*H^2 ∧ B*b^2 = L) := by
  constructor
  · intro all
    have g := interpolation (c*(B*c^2+3*B*b^2-L)) ((H^2-L+3*B*c^2+3*B*b^2)*a)
      (3*B*c*(a^2-b^2)) (a*(B*a^2-3*B*b^2-2*H^2))
      (b*(B*b^2+3*B*c^2-L)) (6*B*c*a*b) (b*(3*B*a^2-B*b^2-2*H^2)) (by
        intro x y hx q
        obtain ⟨t,rfl,rfl⟩ := realize n hx q
        have e := all t
        simp only [Residual,second] at e
        linear_combination e - (B*b^2*(3*c+3*a*X H t+b*Y H t))*q)
    obtain ⟨e,f,u,v⟩ := g
    by_cases bn : b = 0
    · left
      subst b
      have na := motion.resolve_right (by simp)
      have nb : B ≠ 0 := by
        intro h
        have v := (mul_eq_zero.mp u).resolve_left na
        rw [h] at v
        nlinarith [sq_pos_of_ne_zero n]
      have cz : c = 0 := by
        rw [zero_pow (by decide : 2 ≠ 0),sub_zero,mul_eq_zero] at f
        exact (mul_eq_zero.mp (f.resolve_right (by positivity))).resolve_left (by positivity)
      subst c
      have m := (mul_eq_zero.mp e).resolve_right na
      have r := (mul_eq_zero.mp u).resolve_left na
      norm_num at m r
      exact ⟨rfl,rfl,by linarith,by linarith⟩
    right
    have p := (mul_eq_zero.mp v).resolve_left bn
    have nb : B ≠ 0 := by
      intro h
      rw [h] at p
      nlinarith [sq_pos_of_ne_zero n]
    have cross : a * (2*B*b*(a^2+b^2)) = 0 := by linear_combination a*v-b*u
    have s : 0 < a^2+b^2 := by positivity
    have az := (mul_eq_zero.mp cross).resolve_right (by positivity)
    subst a
    have cz : c = 0 := by
      have d : (0:ℝ)^2-b^2 ≠ 0 := by nlinarith [sq_pos_of_ne_zero bn]
      exact (mul_eq_zero.mp ((mul_eq_zero.mp f).resolve_right d)).resolve_left
        (mul_ne_zero (by norm_num) nb)
    subst c
    obtain ⟨tx,ty⟩ := rational_quadrature n
    have j := all (Real.log 2 / H)
    rw [tx,ty] at j
    simp only [Residual,second] at j
    have q : b * (B*b^2-L) = 0 := by linear_combination (5/3)*j - (16/25)*b*p
    have eq := (mul_eq_zero.mp q).resolve_left bn
    exact ⟨rfl,rfl,by linarith,sub_eq_zero.mp eq⟩
  · rintro (⟨rfl,rfl,rfl,k⟩|⟨rfl,rfl,rfl,k⟩) t
    · unfold Residual second
      dsimp only
      linear_combination (a*X H t^3)*k
    · have circle := (quadratures H t).2.2
      unfold Residual second
      dsimp only
      linear_combination (b*Y H t^3)*k - (2*H^2*b*Y H t)*circle

/-- A moving sine solution forces a negative cubic coefficient. -/
theorem sine_negative {H L B b : ℝ} (n : H ≠ 0) (h : L = -2*H^2) (k : B*b^2 = L) :
    B < 0 := by
  by_contra! hn
  nlinarith [mul_nonneg hn (sq_nonneg b),sq_pos_of_ne_zero n]

theorem classify {H L B c a b : ℝ} (n : H ≠ 0) (pos : 0 < B) (motion : a ≠ 0 ∨ b ≠ 0) :
    (∀ t, Residual H L B c a b (X H t) (Y H t) = 0) ↔
    c = 0 ∧ b = 0 ∧ H^2 = L ∧ B*a^2 = 2*L := by
  rw [signed_clock n motion]
  exact or_iff_left fun ⟨_,_,h,k⟩ => pos.not_ge (sine_negative n h k).le
#print axioms rational_quadrature
#print axioms signed_clock
#print axioms sine_negative
#print axioms classify
