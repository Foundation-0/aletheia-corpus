import Erdos1183.WorldPaySign
import Erdos1183.WorldOpeningFee
import Erdos1183.CleanWitnessRange

/-! A single dyadic reserve for the entire future of a cutoff,
with an inverse-square charge at each later index. -/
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
namespace Fees
open Remote Levy

def limit (B : ℕ) := depth B / 2
def fund (B : ℕ) : ℝ := 1 / 2^limit B
def weight (j : ℕ) := 8*(lg j + 3)

theorem fund_pos (B : ℕ) : 0 < fund B := by unfold fund; positivity

theorem depth_mono : Monotone depth := fun _ _ he =>
  Nat.pow_le_pow_right (by decide) (Nat.div_le_div_right (Nat.mul_le_mul_left _ (rank_mono he)))

theorem weighted : ∀ᶠ j in atTop, 2*weight j ≤ depth j := by
  filter_upwards [Levy.enough 64 1] with j hj
  rw [pow_one] at hj
  have : lg j ≤ j := Nat.log_le_self _ _
  unfold weight
  omega

theorem exp_price {q : ℝ} (hq : ((weight j+limit B:ℕ):ℝ) ≤ q) :
    Real.exp (-q) * (2:ℝ)^weight j ≤ fund B := by
  rw [fund,le_div_iff₀ (by positivity),mul_assoc,← pow_add,Real.exp_neg,← div_eq_inv_mul,
    div_le_iff₀ (Real.exp_pos _),one_mul]
  exact (two _).trans (Real.exp_le_exp.mpr hq)

theorem prepay (hB : 16 ≤ depth B) (hj : B ≤ j) (hd : 2*weight j ≤ depth j)
    (ht : 4*depth j ≤ stretch j) (hr : (lg j:ℝ)+8 ≤ remoteRate j) :
    signFee j*2^weight j ≤ fund B ∧ Levy.charge j*2^weight j ≤ fund B ∧
      slabFee B j*2^weight j ≤ fund B := by
  have ha : weight j + limit B ≤ depth j := by
    have := depth_mono hj
    unfold limit
    omega
  refine ⟨?_,exp_price (Nat.cast_le.mpr ha),exp_price ?_⟩
  · rw [signFee,fund,le_div_iff₀ (by positivity),mul_assoc,← pow_add,one_div,
      ← div_eq_inv_mul,div_le_iff₀ (by positivity),one_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hb : (16:ℝ) ≤ depth B := by exact_mod_cast hB
  have hl : (limit B:ℝ) ≤ depth B := Nat.cast_le.mpr (Nat.div_le_self _ _)
  have hh := mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α := ℝ) (depth B))
  have hm := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) (lg j))
  rw [weight]
  push_cast
  linarith only [hl,hb,hh,hm,Nat.cast_nonneg (α := ℝ) (lg j)]

theorem eventual : ∀ᶠ B in atTop, ∀ j ≥ B,
    signFee j*2^weight j ≤ fund B ∧ Levy.charge j*2^weight j ≤ fund B ∧
      slabFee B j*2^weight j ≤ fund B := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp (weighted.and (Remote.weight.and per_group))
  filter_upwards [eventually_ge_atTop m,enough 16 0] with B hb h
  simp only [pow_zero,mul_one] at h
  intro j hj
  obtain ⟨h₁,h₂,h₃⟩ := hm j (hb.trans hj)
  exact prepay h hj h₁ (h₂ _ (horizon_ge _)) h₃

end Fees
end World
end
end Erdos1183
