import Erdos1183.EdgePhase

/-! A short nonzero chord forces coincidence of all auxiliary centres. -/
namespace Erdos1183.Row.Edge
open Finset
open scoped Classical
noncomputable section

variable {P : ℕ} {M D X Y F B C Q q : ℤ} {e f v : Edge M}

theorem residual_cast (hn : Nonresonant P F M B)
    (a : e.Fits D X Y) (b : f.Fits D X Y) (c : v.Fits D X Y)
    (he : e.pass P F B) (hf : f.pass P F B) (hv : |v.theta P F| ≤ B)
    (hq : (Q : ZMod P) = ((F*v.g^2 : ℤ) : ZMod P)) :
    (e.residual f v P F : ZMod P) = (e.factor f : ZMod P)*Q := by
  have hg := congrArg (fun t : ℤ => (t : ZMod P)) (parallel hn a b he.1 hf.1)
  have hv' := congrArg (fun t : ℤ => (t : ZMod P)^2) (parallel hn a c he.1 hv)
  simp only [Int.cast_mul,mul_pow] at hg hv'
  have hj : (e.h : ZMod P)*f.normD P F - (f.h : ZMod P)*e.normD P F =
      (F : ZMod P) * f.h * e.g * (f.w-e.w) := by
    rw [normD_cast,normD_cast]
    calc
      _ = (F : ZMod P)*((e.h : ZMod P)*f.g)*f.w - (F : ZMod P)*f.h*e.g*e.w := by ring
      _ = _ := by rw [hg]; ring
  rw [residual, factor, error, hq]
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_sub]
  rw [hj,theta_cast]
  calc
    _ = ((F : ZMod P)*f.h*(f.c-e.c))*((v.h : ZMod P)^2*(e.g : ZMod P)^2) := by ring
    _ = _ := by rw [← hv']; ring


structure Separated (P : ℕ) (q M B C : ℤ) : Prop where
  modulus : 6*M^4*B + 2*M^4*C < (P : ℤ)
  scale : 12*q*M^4*B < (P : ℤ)
  pos : 0 < q

theorem common_center (hn : Nonresonant P F M B)
    (a : e.Fits D X Y) (b : f.Fits D X Y) (c : v.Fits D X Y)
    (he : e.pass P F B) (hf : f.pass P F B) (hv : |v.theta P F| ≤ B)
    (hq : (Q : ZMod P) = ((F*v.g^2 : ℤ) : ZMod P))
    (hs : Separated P q M B C) (hl : (P : ℤ) ≤ 2*q*Q) (hu : Q ≤ C) :
    e.c = f.c := by
  have hm := e.mpos
  have hb := (abs_nonneg _).trans he.1
  have hq' : 6*M^4*B < Q := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*q by have := hs.pos; omega)
    linarith only [hs.scale,hl]
  have hp : 0 < Q := lt_of_le_of_lt (by positivity) hq'
  have hr := residual_bound a b he hf v
  have heq : e.residual f v P F = e.factor f*Q := by
    apply sub_eq_zero.mp
    apply cast_zero_small (P := P)
    · rw [Int.cast_sub,Int.cast_mul,residual_cast hn a b c he hf hv hq,sub_self]
    · refine (abs_sub _ _).trans_lt ((add_le_add hr ?_).trans_lt hs.modulus)
      rw [abs_mul,abs_of_pos hp]
      exact mul_le_mul (factor_bound e f) hu hp.le (by positivity)
  rw [heq,abs_mul,abs_of_pos hp] at hr
  have hz : |e.factor f| < 1 := by
    apply lt_of_mul_lt_mul_right _ hp.le
    rw [one_mul]
    exact hr.trans_lt hq'
  have he0 : e.factor f = 0 := by rw [abs_lt] at hz; omega
  rw [factor,mul_eq_zero,mul_eq_zero] at he0
  have hh := (he0.resolve_right (pow_ne_zero 2 e.hpos.ne')).resolve_left f.hpos.ne'
  exact (sub_eq_zero.mp hh).symm

end
end Erdos1183.Row.Edge
