import Erdos1183.Edge

/-! Phase comparisons for individual edges, with exact modular identities. -/
namespace Erdos1183.Row.Edge
open Finset
open scoped Classical
noncomputable section

variable {P : ℕ} {M D X Y F B : ℤ} {e f v : Edge M}

def theta (P : ℕ) (F : ℤ) (e : Edge M) := delta P (F*e.u) (F*e.v)
def normD (P : ℕ) (F : ℤ) (e : Edge M) := delta P (F*e.u^2) (F*e.v^2)

theorem theta_cast (P : ℕ) (F : ℤ) (e : Edge M) :
    (e.theta P F : ZMod P) = (F : ZMod P) * (e.g : ZMod P) := by
  rw [theta,delta_cast,g]
  push_cast
  ring

theorem normD_cast (P : ℕ) (F : ℤ) (e : Edge M) :
    (e.normD P F : ZMod P) = (F : ZMod P) * e.g * e.w := by
  rw [normD,delta_cast,g,w]
  push_cast
  ring

def pass (e : Edge M) (P : ℕ) (F B : ℤ) := |e.theta P F| ≤ B ∧ |e.normD P F| ≤ B

theorem wedge (e f : Edge M) {a b : ℤ} (ha : |a| ≤ B) (hb : |b| ≤ B) :
    |e.h*b-f.h*a| ≤ 2*M*B := by
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos e.hpos,abs_of_pos f.hpos]
  linarith only [mul_le_mul e.hle hb (abs_nonneg _) e.mpos.le,
    mul_le_mul f.hle ha (abs_nonneg _) f.mpos.le]

theorem parallel (hn : Nonresonant P F M B)
    (a : e.Fits D X Y) (b : f.Fits D X Y)
    (he : |e.theta P F| ≤ B) (hf : |f.theta P F| ≤ B) :
    e.h*f.g = f.h*e.g := by
  apply sub_eq_zero.mp
  refine hn _ _ (a.slope b) (e.wedge f he hf) ?_
  push_cast
  rw [theta_cast,theta_cast]
  ring

def error (e f : Edge M) := e.h*(f.w-e.w) - (f.c-e.c)*e.g
def factor (e f : Edge M) := f.h * (f.c-e.c) * e.h^2

def residual (e f v : Edge M) (P : ℕ) (F : ℤ) :=
  v.h^2 * (e.h * (e.h*f.normD P F - f.h*e.normD P F) - f.h * e.error f * e.theta P F)

theorem residual_bound (a : e.Fits D X Y) (b : f.Fits D X Y)
    (he : e.pass P F B) (hf : f.pass P F B) (v : Edge M) :
    |e.residual f v P F| ≤ 6*M^4*B := by
  have hm := e.mpos
  have hu : 0 ≤ B := (abs_nonneg _).trans he.1
  have h1 := e.wedge f he.2 hf.2
  have h2 := a.mixed b
  unfold residual error
  rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
  have hr := abs_sub (e.h*(e.h*f.normD P F-f.h*e.normD P F))
    (f.h*(e.h*(f.w-e.w)-(f.c-e.c)*e.g)*e.theta P F)
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos e.hpos,abs_of_pos f.hpos] at hr
  calc
    _ ≤ M^2 * (M*(2*M*B) + M*(4*M)*B) := by
      apply mul_le_mul (pow_le_pow_left₀ v.hpos.le v.hle 2) _ (abs_nonneg _) (sq_nonneg _)
      refine hr.trans (add_le_add (mul_le_mul e.hle h1 (abs_nonneg _) hm.le) ?_)
      exact mul_le_mul (mul_le_mul f.hle h2 (abs_nonneg _) hm.le)
        he.1 (abs_nonneg _) (by positivity)
    _ = _ := by ring

theorem factor_bound (e f : Edge M) : |e.factor f| ≤ 2*M^4 := by
  unfold factor
  have := e.mpos
  rw [abs_mul,abs_mul,abs_of_pos f.hpos,abs_of_nonneg (sq_nonneg e.h)]
  exact (mul_le_mul (mul_le_mul f.hle (e.cspan f) (abs_nonneg _) e.mpos.le)
    (pow_le_pow_left₀ e.hpos.le e.hle 2) (sq_nonneg _) (by positivity)).trans_eq (by ring)

end
end Erdos1183.Row.Edge
