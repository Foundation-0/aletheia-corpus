import Erdos1183.CleanYActive

/-!
Per-class incidence prices and per-key conditioning expenses both fit
the first-conditioned hit tail.
-/
namespace Erdos1183.Near.Remote
open Finset Growth Growth.Time
open scoped Classical
noncomputable section

variable {A J n i : ℕ} {b : ℝ}

def allowance (i : ℕ) (b : ℝ) := (loadFactor i:ℝ) * (budget i + i*b)

structure Bill (A J n i : ℕ) (b : ℝ) : Prop where
  active : Active A J n
  lo : A ≤ i
  hi : i ≤ 2*A
  floor : (budget i:ℝ) ≤ 1048576*i*b

theorem factor_pos (i : ℕ) : 1 ≤ (loadFactor i:ℝ) := by
  exact_mod_cast (show 1 ≤ loadFactor i by unfold loadFactor; exact Nat.pow_pos (by omega))

namespace Bill
variable (a : Bill A J n i b)
include a

theorem high : 1024 ≤ i := a.active.large.trans a.lo

theorem room : 5*(centre A:ℝ)*i^8 ≤ budget i := by
  exact_mod_cast a.active.room i a.lo a.hi

theorem pos : 0 ≤ b := by
  have hi := a.high
  exact nonneg_of_mul_nonneg_right ((Nat.cast_nonneg _).trans a.floor) (by positivity)

theorem pace : (i:ℝ)+12 ≤ remoteRate J := by
  have hi : 1024 ≤ (i:ℝ) := by exact_mod_cast a.high
  have hf := factor_pos i
  have hn : 1 ≤ ((n:ℝ)+1)*(n+2) := by
    have ht := Nat.cast_nonneg (α := ℝ) n
    nlinarith only [ht,sq_nonneg (n:ℝ)]
  have he := mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg (α := ℝ) i)
  have hp := a.active.power i a.lo a.hi
  have hu := mul_le_mul_of_nonneg_left hf
    (show 0 ≤ 16777216*64*((n:ℝ)+1)*(n+2)*i by positivity)
  linarith only [he,hp,hu,hi]

theorem reserve : 128*((n:ℝ)+1)*(n+2)*(centre A:ℝ) ≤ b := by
  have hi : 1024 ≤ (i:ℝ) := by exact_mod_cast a.high
  have ht : 0 < (i:ℝ) := by linarith only [hi]
  have hn : ((n:ℝ)+2) ≤ (i:ℝ)^2 := by
    exact_mod_cast a.active.clock.trans (Nat.pow_le_pow_left a.lo 2)
  have h₀ : ((n:ℝ)+1)*(n+2) ≤ (i:ℝ)^4 := by
    rw [show (4:ℕ) = 2+2 from rfl,pow_add]
    exact mul_le_mul (by linarith only [hn]) hn (by positivity) (by positivity)
  have h₁ : 128*1048576 ≤ 5*(i:ℝ)^3 := by
    have hv := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1024) hi 3
    linarith only [hv]
  have he := mul_le_mul_of_nonneg_right h₁ (by positivity : (0:ℝ) ≤ centre A*i^5)
  have hq := mul_le_mul_of_nonneg_right h₀ (by positivity : (0:ℝ) ≤ centre A*i)
  apply le_of_mul_le_mul_left _ ht
  linarith only [a.room,a.floor,he,hq]

theorem expenses : 2*exponent A J ≤ remoteRate J * quota b n := by
  rw [quota,← mul_div_assoc,le_div_iff₀ (by positivity),exponent]
  linarith only [mul_le_mul_of_nonneg_left a.reserve (rate_nn J)]

theorem low : 5 ≤ (budget i:ℝ) := by
  have hi := a.high
  have h := a.active.room _ a.lo a.hi
  have he : 1 ≤ centre A*i^8 := Nat.mul_pos (by have := a.active.mature; omega) (by positivity)
  exact_mod_cast (show 5 ≤ budget i by rw [mul_assoc] at h; omega)

theorem incidence : 2*(allowance i b+5) ≤ remoteRate J * quota b n := by
  have he := mul_le_mul_of_nonneg_left a.floor (Nat.cast_nonneg (α := ℝ) (loadFactor i))
  have hd := mul_le_mul_of_nonneg_right (factor_pos i) (Nat.cast_nonneg (α := ℝ) (budget i))
  have hp : 16777216*i*loadFactor i*b ≤ remoteRate J*quota b n := by
    rw [quota,← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right (a.active.power _ a.lo a.hi) a.pos]
  unfold allowance
  linarith only [he,hd,a.low,hp]

theorem pay : allowance i b + exponent A J + 5 ≤ remoteRate J * quota b n := by
  linarith only [a.expenses,a.incidence]

end Bill
end
end Erdos1183.Near.Remote
