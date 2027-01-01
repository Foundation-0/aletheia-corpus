import Erdos1183.CleanYAccuracy
import Erdos1183.CleanRegister

/-!
A bundle of older Y records under a fixed exterior. Each coordinate
is one slab in one group and one epoch. A site's menu specifies a
single required entry from each of its relevant slabs.
-/
namespace Erdos1183.Near.Remote
open Finset Law Growth
open scoped Classical
noncomputable section

variable {Z γ : Type*} {W : Z → Type*} [∀ z, Fintype (W z)] [∀ z, DecidableEq (W z)]

structure Bundle (Z : Type*) (W : Z → Type*) [∀ z, Fintype (W z)]
    [∀ z, DecidableEq (W z)] where
  epoch : Z → ℕ
  band : Z → ℕ
  law : ∀ z, Law (W z → Bool)
  cost : ∀ z, Controls (law z) (rate_nn (epoch z)) (charge (band z) (epoch z))
  small : ∀ z, charge (band z) (epoch z) ≤ tolerance (epoch z)

theorem Active.tolerated {A J n : ℕ} (a : Active A J n) :
    charge A J ≤ tolerance J := by
  have h := (a.small_error.trans
    (mul_le_of_le_one_right (tolerance_nn _) (valid (rate_nn _)).2))
  linarith only [h,tolerance_nn J]

namespace Bundle
variable {b : Bundle Z W}

structure Menu (b : Bundle Z W) (γ : Type*) where
  origin : γ → ℕ
  stop : ℕ
  startOf : ℕ → ℕ
  A : ℕ → ℝ
  nn : ∀ i, 0 ≤ A i
  grown : ∀ j, 2 ≤ origin j
  need : γ → ℕ → Finset Z
  bit : ∀ j t z, z ∈ need j t → W z
  timed : ∀ j t z, z ∈ need j t → b.epoch z = startOf t
  width : ∀ j t, (need j t).card ≤ lg (startOf t)+1

namespace Menu
variable (a : b.Menu γ)

def hit (j : γ) (t : ℕ) : Set (∀ z, W z → Bool) :=
  {x | ∀ z, ∀ h : z ∈ a.need j t, x z (a.bit j t z h) = true}

def cover (j : γ) (t : ℕ) :=
  nominal (remoteRate (a.startOf t)) ^ (a.need j t).card

def residual (j : γ) (t : ℕ) := Schedule.Zrate (a.startOf t) / a.cover j t

theorem cover_pos (j : γ) (t : ℕ) : 0 < a.cover j t := pow_pos (Real.exp_pos _) _

theorem refund (j : γ) (t : ℕ) :
    a.residual j t * a.cover j t = Schedule.Zrate (a.startOf t) :=
  div_mul_cancel₀ _ (a.cover_pos j t).ne'

def register : Schedule.Register γ (∀ z, W z → Bool) where
  origin := a.origin
  stop := a.stop
  startOf := a.startOf
  A := a.A
  hit := a.hit
  mass j t := 2*a.cover j t
  residual := a.residual
  nn := a.nn
  basic j t := ⟨div_nonneg (Schedule.Zrate_pos _).le (a.cover_pos _ _).le,
    mul_nonneg (by norm_num) (a.cover_pos _ _).le⟩
  restored j t := by
    rw [mul_left_comm,a.refund]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast a.grown j) (Schedule.Zrate_pos _).le

def Apart (I : Finset γ) :=
  ∀ j ∈ I, ∀ k ∈ I, ∀ t ∈ a.register.fees.times j, ∀ u ∈ a.register.fees.times k,
    ∀ z, ∀ hj : z ∈ a.need j t, ∀ hk : z ∈ a.need k u,
      a.bit j t z hj = a.bit k u z hk → j = k

end Menu
end Bundle
end
end Erdos1183.Near.Remote
