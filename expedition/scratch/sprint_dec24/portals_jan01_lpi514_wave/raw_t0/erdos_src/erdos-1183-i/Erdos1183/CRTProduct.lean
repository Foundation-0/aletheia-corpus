import Erdos1183.RecoverDot
import Erdos1183.SquareLift
import Mathlib.Data.Matrix.Mul

/-! An integer numerator for the bilinear form with denominators pᵢ. -/
namespace Erdos1183.Metric
open Finset
open scoped Classical
noncomputable section
open Erdos1183.Row

open Erdos1183.Slot
variable {m : ℕ} {p : Fin m → ℕ} {b : Choice p} {v w : Fin m → ℤ}
    {q H W : ℤ}


def weighted (p : Fin m → ℕ) (z : Fin m → ℤ) : ℤ :=
  ∑ i, (cofactor p i : ℤ)*z i

def inner (p : Fin m → ℕ) (v w : Fin m → ℤ) : ℤ := weighted p (fun i => v i*w i)

theorem inner_mod (hp : ∀ i, (p i).Prime) {g h : ℤ}
    (hv : Represents b v g) (hw : Represents b w h) :
    (inner p v w : ZMod (radix p)) = ((phaseNum b*g*h : ℤ) : ZMod (radix p)) := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub,inner,weighted,phaseNum,sum_mul,sum_mul,
    ← sum_sub_distrib]
  apply dvd_sum
  intro i _
  have : Fact (p i).Prime := ⟨hp i⟩
  have he : (p i : ℤ) ∣ ((mult b i).val : ℤ)^2*g*h - v i*w i := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val,hv i,hw i]
    unfold coord
    ring
  rw [mul_assoc (cofactor p i : ℤ),mul_assoc (cofactor p i : ℤ),← mul_sub]
  conv_lhs => rw [← cofactor_mul p i,Nat.cast_mul]
  exact mul_dvd_mul_left _ he

theorem weighted_bound (hq : 0 < q) (hl : ∀ i, q ≤ (p i : ℤ))
    {z : Fin m → ℤ} (hz : ∀ i, |z i| ≤ W) :
    q*|weighted p z| ≤ m*(radix p : ℤ)*W := by
  unfold weighted
  apply le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hq.le)
  rw [mul_sum]
  calc
    _ ≤ ∑ _i : Fin m, (radix p : ℤ)*W := by
      apply sum_le_sum
      intro i _
      rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg _),← mul_assoc,
        ← cofactor_mul p i,Nat.cast_mul,mul_comm q]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hl i) (by positivity)) (hz i)
        (abs_nonneg _) (by positivity)
    _ = _ := by simp [mul_assoc]

theorem inner_error (q : ℤ) (p : Fin m → ℕ) (v w : Fin m → ℤ) :
    q*inner p v w - (radix p:ℤ)*(v ⬝ᵥ w) =
      weighted p (fun i => (q-p i)*(v i*w i)) := by
  unfold inner weighted dotProduct
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [← cofactor_mul p i,Nat.cast_mul]
  ring

theorem inner_approx (hp : ∀ i, (p i).Prime)
    (hq : 0 < q) (hl : ∀ i, q ≤ (p i : ℤ)) (hu : ∀ i, (p i:ℤ) ≤ q+H)
    (h1 : 8*m*W^2 < q) (h2 : 4*m*H*W^2 < q)
    (hv : ∀ i, |v i| ≤ W) (hw : ∀ i, |w i| ≤ W) :
    Approx (radix p) q (inner p v w) (v ⬝ᵥ w) := by
  have hr : (0 : ℤ) < radix p := by exact_mod_cast radix_pos hp
  have ha (i : Fin m) : |v i*w i| ≤ W^2 := by
    rw [abs_mul,sq]
    exact mul_le_mul (hv i) (hw i) (abs_nonneg _) ((abs_nonneg _).trans (hv i))
  have hb (i : Fin m) : |(q-p i)*(v i*w i)| ≤ H*W^2 := by
    have hh : |q-p i| ≤ H := by
      have := hu i; have := hl i; rw [abs_le]; omega
    rw [abs_mul]
    exact mul_le_mul hh (ha i) (abs_nonneg _) ((abs_nonneg _).trans hh)
  constructor
  · apply lt_of_mul_lt_mul_left _ hq.le
    unfold inner
    linarith only [mul_lt_mul_of_pos_right h1 hr,weighted_bound hq hl ha]
  · rw [inner_error]
    apply lt_of_mul_lt_mul_left _ hq.le
    linarith only [mul_lt_mul_of_pos_right h2 hr,weighted_bound hq hl hb]

end
end Erdos1183.Metric
