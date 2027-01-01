import Erdos1183.CleanStage
import Erdos1183.CleanGate

/-!
Remote and witness restrictions are finite deterministic row tests
on a single alphabet of mask entries. The nominal hit probability is
exp(-4d), and the threshold is real so rounding causes no loss.
-/
namespace Erdos1183.Near.Remote
open Finset Law
open scoped Classical
noncomputable section

variable {K : Type*} {d δ ε : ℝ}

def nominal (d : ℝ) := Real.exp (-(4*d))

theorem valid (hd : 0 ≤ d) : nominal d ∈ Set.Icc (0:ℝ) 1 :=
  ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (by linarith only [hd])⟩

structure Restriction (K : Type*) where
  length : ℕ
  key : Fin length → K
  cap : ℝ

namespace Restriction
variable (r : Restriction K)

def keeps (x : K → Bool) := ((draw r.key x).card:ℝ) ≤ r.cap

def test : Test K := ⟨r.length,r.key,fun g => r.cap < (g.card:ℝ)⟩

theorem keep_iff (x : K → Bool) : r.keeps x ↔ x ∉ r.test.bad := not_lt.symm

variable [DecidableEq K]

structure Fit (r : Restriction K) (d δ : ℝ) : Prop where
  positive : 0 < r.length
  small : δ * r.length ≤ 1/2
  double : Double r.key
  large : 2 ≤ d
  cap_nn : 0 ≤ r.cap
  short : (r.length:ℝ) ≤ Real.exp d * (1+r.cap)

theorem tail (h : r.Fit d δ) :
    Real.exp (Real.exp ((3*d/2)*2)*(r.length*nominal d) - (3*d/2)*r.cap) ≤
      Real.exp (1-d*r.cap) := by
  have he := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h.short (show 0 ≤ nominal d from (Real.exp_pos _).le))
      (Real.exp_pos ((3*d/2)*2)).le
  have hh : Real.exp ((3*d/2)*2) * (Real.exp d*(1+r.cap)*nominal d) = 1+r.cap := by
    rw [mul_right_comm (Real.exp d),← mul_assoc,nominal,← Real.exp_add,← Real.exp_add,
      show (3*d/2)*2+(d+ -(4*d)) = 0 by ring,Real.exp_zero,one_mul]
  rw [hh] at he
  exact Real.exp_le_exp.mpr (by linarith only [he,mul_le_mul_of_nonneg_right h.large h.cap_nn])

variable [Fintype K]

theorem price (hd : 0 ≤ d) (h : r.Fit d δ) :
    r.test.demand (valid hd) ≤ Real.exp (1 - d*r.cap) := by
  refine (draw_upper (valid hd) (I := univ) h.double (show (0:ℝ) ≤ 3*d/2 by positivity) (u := r.cap) ?_).trans ?_
  · intro x hx
    rw [univ_inter]
    exact le_of_lt hx
  rw [card_univ,Fintype.card_fin]
  exact r.tail h

end Restriction

variable [Fintype K] [DecidableEq K] {μ : Law (K → Bool)}

def Controls (μ : Law (K → Bool)) (hd : 0 ≤ d) (δ : ℝ) :=
  ∀ (q : Finset K) (f : (K → Bool) → ℝ), Reads q f → (∀ x, 0 ≤ f x) →
    μ.E f ≤ Real.exp (δ*q.card) * (toss K (valid hd)).E f

theorem Controls.one {hd : 0 ≤ d} (h : Controls μ hd δ) (k : K) (b : Bool) :
    μ.P (ask k b) ≤ Real.exp δ * (if b then nominal d else 1 - nominal d) := by
  have hh := h _ _ (ask_read k b) (ind_nn _)
  rw [← toss_ask (valid hd) k b]
  simpa [Law.P] using hh

theorem Controls.relative {hd : 0 ≤ d} (h : Controls μ hd δ)
    (he : 0 ≤ ε) (hn : 0 ≤ δ) (hu : δ ≤ 1/2)
    (hs : 2*δ ≤ ε*nominal d) (k : K) : Relative μ (ask k true) (nominal d) ε :=
  by
    apply relative_query (μ := μ) (F := fun x => x k) (δ := δ) (p := nominal d)
      (e := ε) (valid hd) he hn hu hs
    · exact h.one k true
    exact h.one k false

end
end Erdos1183.Near.Remote
