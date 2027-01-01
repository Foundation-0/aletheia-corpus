import Erdos1183.PlaneCompare
import Erdos1183.WorldToll

/-! A summable opening fee uniform in the earlier cutoff.
Retain the actual time decay of every remote charge. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
open Near Law
variable {L : Finset ℕ} {A B D U V x y : ℕ}
variable {α : Type} [Fintype α] {R : α → Record} {μ ν : Law α} {c d : ℝ}
open Near.Remote

def slabFee (B J : ℕ) := Real.exp (-(remoteRate J * (Levy.depth B:ℝ)))

def openFee (B J : ℕ) :=
  Levy.charge J * ((J:ℝ)+3) + slabFee B J * ((J:ℝ)+1)

theorem slabFee_pos (B J : ℕ) : 0 < slabFee B J := Real.exp_pos _

theorem openFee_pos (B J : ℕ) : 0 < openFee B J := by
  unfold openFee
  exact add_pos (mul_pos (Real.exp_pos _) (by positivity))
    (mul_pos (slabFee_pos _ _) (by positivity))

theorem slabFee_le (h : B ≤ horizon i) : Remote.charge i J ≤ slabFee B J := by
  have hs : Levy.depth B ≤ centre i := Nat.pow_le_pow_right (by decide)
    (Nat.div_le_div_right (Nat.mul_le_mul_left _ (rank_mono h)))
  exact Real.exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hs) (rate_nn _)))

theorem openFee_paid (hs : Levy.charge J ≤ 1/2) (hn : 1 ≤ n) (hk : k ≤ n*(J+1)) :
    Real.exp (Levy.charge J*k)/(1-Levy.charge J) *
      (Real.exp (slabFee B J*k)*Real.exp (c*n)) ≤ Real.exp ((c + openFee B J)*n) := by
  let a := Levy.charge J
  have ha : 0 ≤ a := (Real.exp_pos _).le
  have hp : 0 < 1-a := by unfold a; linarith only [hs]
  have h₁ : Real.exp (a*k)/(1-a) ≤ Real.exp (a*k)*Real.exp (2*a) := by
    rw [div_le_iff₀ hp,mul_assoc]
    exact le_mul_of_one_le_right (Real.exp_pos _).le (renew_cost ha hs)
  have h₂ : (k:ℝ) ≤ n*((J:ℝ)+1) := by exact_mod_cast hk
  have h₃ : (1:ℝ) ≤ n := by exact_mod_cast hn
  refine (mul_le_mul_of_nonneg_right h₁ (by positivity)).trans ?_
  rw [← Real.exp_add,← Real.exp_add,← Real.exp_add,Real.exp_le_exp,openFee]
  change a*k + 2*a + (slabFee B J*k + c*n) ≤ (c + (a*((J:ℝ)+3)+slabFee B J*(J+1)))*n
  linarith only [mul_le_mul_of_nonneg_left h₂ ha,
    mul_le_mul_of_nonneg_left h₂ (slabFee_pos B J).le,
    mul_le_mul_of_nonneg_left h₃ ha]

end World
end
end Erdos1183
