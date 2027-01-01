import Erdos1183.QuadPairBins

/-! Interpolation with a prescribed anchor and two further fine readings.
Clear the determinant as an integer, with all division branches retained. -/
namespace Erdos1183.Row
open Finset
open scoped Classical
noncomputable section

variable {α β γ : Type*} {s r : Finset α} {k l : ℕ} {F : α → β} {G : α → γ}

variable {ι : Type*} {M : ℕ}


namespace Chart
variable {U V : α → ℤ} {r : Chart ι M} {P : ℕ} {W J : ℤ}


def det (r : Chart ι M) (i j : ι) := r.t i*r.t j*(r.t j-r.t i)

def threeCost (M : ℕ) := divCost (2*M^3) (12*M^4)

theorem det_nonzero {i j : ι} (hi : r.t i ≠ 0) (hj : r.t j ≠ 0) (ht : r.t i ≠ r.t j) :
    r.det i j ≠ 0 := mul_ne_zero (mul_ne_zero hi hj) (sub_ne_zero.mpr ht.symm)

theorem det_bound (r : Chart ι M) (i j : ι) : |r.det i j| ≤ (↑(2*M^3:ℕ) : ℤ) := by
  rw [det,abs_mul,abs_mul]
  apply le_trans (mul_le_mul (mul_le_mul (r.tb i) (r.tb j) (abs_nonneg _) (by positivity))
    (r.tdiff j i) (abs_nonneg _) (by positivity))
  push_cast; exact le_of_eq (by ring)

def quadEval (r : Chart ι M) (J : ℤ) (U V : α → ℤ) (i : ι) (x : α) :=
  r.t i*slMixed J U V x + r.t i^2*slQuad J V x

theorem eval_close (hw : 0 < W) {i : ι}
    (hu : Fixed s (fun x => modBin P W (J*U x)))
    (huu : Fixed s (fun x => modBin P W (J*U x^2)))
    (hv : Fixed s (fun x => modBin P W (J*V x)))
    (he : Fixed s (fun x => r.quad P W J U V x i))
    (x : α) (hx : x ∈ s) (y : α) (hy : y ∈ s) :
    ShortMod P ((↑(6*M^2:ℕ):ℤ)*W) (r.quadEval J U V i x - r.quadEval J U V i y) := by
  have hc : |2 * r.c i| ≤ (↑(2*M^2:ℕ) : ℤ) := r.matrixQuad_le 3 i
  have ht : |2 * r.t i*r.c i| ≤ (↑(2*M^2:ℕ) : ℤ) := r.matrixQuad_le 4 i
  have h1 := (ShortMod.of_bin hw (he x hx y hy)).sub (ShortMod.of_bin hw (huu x hx y hy))
  have h2 := (h1.sub ((ShortMod.of_bin hw (hu x hx y hy)).mul hc)).sub
    ((ShortMod.of_bin hw (hv x hx y hy)).mul ht)
  have hh : r.quadEval J U V i x - r.quadEval J U V i y =
      J*r.atSite U V x i^2 - J*r.atSite U V y i^2 -
      (J*U x^2 - J*U y^2) - 2*r.c i*(J*U x-J*U y) -
      2*r.t i*r.c i*(J*V x-J*V y) := by
    unfold atSite quadEval slQuad slMixed
    ring
  rw [hh]
  apply h2.mono
  push_cast
  have hp := r.pos
  have hm : (1:ℤ) ≤ (M:ℤ)^2 := by exact_mod_cast (show 1 ≤ M^2 by
    exact Nat.one_le_iff_ne_zero.mpr (by positivity))
  linarith only [mul_le_mul_of_nonneg_right hm hw.le]

theorem three_coefficients (hw : 0 < W) (hl : W ≤ P) {i j : ι}
    (hi : r.t i ≠ 0) (hj : r.t j ≠ 0) (ht : r.t i ≠ r.t j)
    (hu : Fixed s (fun x => modBin P W (J*U x)))
    (huu : Fixed s (fun x => modBin P W (J*U x^2)))
    (hv : Fixed s (fun x => modBin P W (J*V x)))
    (hei : Fixed s (fun x => r.quad P W J U V x i))
    (hej : Fixed s (fun x => r.quad P W J U V x j)) :
    Few s (fun x => modBin P W (slQuad J V x)) (threeCost M) ∧
    Few s (fun x => modBin P W (slMixed J U V x)) (threeCost M) := by
  have he := eval_close hw hu huu hv hei
  have hf := eval_close hw hu huu hv hej
  have hc (a : ι) : |r.t a| ≤ (M:ℤ)^2 :=
    (r.tb a).trans (by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) M)
  have hs (a : ι) : |r.t a^2| ≤ (M:ℤ)^2 := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (r.tb a) _
  constructor
  · apply few_divide hw hl (det_nonzero hi hj ht) (r.det_bound i j)
    intro x hx y hy
    have h := ((hf x hx y hy).mul (hc i)).sub ((he x hx y hy).mul (hc j))
    have eq : r.det i j*(slQuad J V x-slQuad J V y) =
        r.t i*(r.quadEval J U V j x-r.quadEval J U V j y) -
        r.t j*(r.quadEval J U V i x-r.quadEval J U V i y) := by
      unfold det quadEval; ring
    rw [eq]
    exact h.mono (by push_cast; exact le_of_eq (by ring))
  · apply few_divide hw hl (det_nonzero hi hj ht) (r.det_bound i j)
    intro x hx y hy
    have h := ((he x hx y hy).mul (hs j)).sub ((hf x hx y hy).mul (hs i))
    have eq : r.det i j*(slMixed J U V x-slMixed J U V y) =
        r.t j^2*(r.quadEval J U V i x-r.quadEval J U V i y) -
        r.t i^2*(r.quadEval J U V j x-r.quadEval J U V j y) := by
      unfold det quadEval; ring
    rw [eq]
    exact h.mono (by push_cast; exact le_of_eq (by ring))

end Chart

end
end Erdos1183.Row
