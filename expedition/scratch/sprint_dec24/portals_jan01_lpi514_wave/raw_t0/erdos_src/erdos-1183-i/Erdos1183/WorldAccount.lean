import Erdos1183.WorldSummable

/-! Three monotone accounts for assigned signs, ordinary trials and
supermasks. Each increment is paid at its own first index. -/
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

def used (B i : ℕ) := fund B - fund B/((i:ℝ)+1)

def balance (B D U V : ℕ) := used B D + used B U + used B V

theorem used_nn (B i : ℕ) : 0 ≤ used B i :=
  sub_nonneg.mpr (div_le_self (fund_pos _).le (by simp))

theorem used_max (B i : ℕ) : used B i ≤ fund B :=
  sub_le_self _ (div_nonneg (fund_pos _).le (by positivity))

theorem used_mono (B : ℕ) : Monotone (used B) := by
  intro i j h
  exact sub_le_sub_left (div_le_div_of_nonneg_left (fund_pos _).le (by positivity)
    (add_le_add_left (Nat.cast_le.mpr h) 1)) _

theorem increase (hc : c * (((i:ℝ)+1)*(i+2)) ≤ fund B) :
    used B i + c ≤ used B (i+1) := by
  rw [used,used,Nat.cast_add,Nat.cast_one,add_assoc (i:ℝ),one_add_one_eq_two]
  have he : c ≤ fund B/((i:ℝ)+1) - fund B/(i+2) := by
    have hm := (le_div_iff₀ (by positivity : (0:ℝ) < ((i:ℝ)+1)*(i+2))).mpr hc
    refine hm.trans_eq ?_
    field_simp
    ring
  linarith only [he]

theorem total_nn (B D U V : ℕ) : 0 ≤ balance B D U V :=
  add_nonneg (add_nonneg (used_nn ..) (used_nn ..)) (used_nn ..)

theorem total_le (B D U V : ℕ) : balance B D U V ≤ 3*fund B := by
  unfold balance
  linarith only [used_max B D,used_max B U,used_max B V]

def factor (j : ℕ) : ℝ := 1 + ((j:ℝ)+3) + (j+1) + 3*(2*j+1)^2

theorem factor_paid (j : ℕ) :
    factor j * (((j:ℝ)+1)*(j+2)) ≤ (2:ℝ)^weight j := by
  have hp : (2*((j:ℝ)+2))^8 ≤ (2:ℝ)^weight j := by
    rw [weight,mul_comm 8,pow_mul]
    exact pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast (show 2*(j+2) ≤ 2^(lg j+3) by
        rw [show lg j+3 = lg j+1+2 by omega,pow_add]
        have := lg_hi j
        omega)) _
  refine le_trans ?_ hp
  unfold factor
  rw [← sub_nonneg]
  ring_nf
  positivity

structure Paid (B : ℕ) : Prop where
  sign : ∀ i ≥ B, used B i + signFee i ≤ used B (i+1)
  trial : ∀ i ≥ B, used B i + (toll i + 2*Levy.charge i) ≤ used B (nextEpoch i)
  mask : ∀ i ≥ B, used B i + openFee B i ≤ used B (nextEpoch i)

theorem paid : ∀ᶠ B in atTop, Paid B := by
  filter_upwards [eventual,eventually_gt_atTop 0] with B h hb
  have hi (i : ℕ) (hi : B ≤ i) :
      (signFee i + toll i + openFee B i) * (((i:ℝ)+1)*(i+2)) ≤ fund B := by
    let f := fund B / 2^weight i
    obtain ⟨h₁,h₂,h₃⟩ := h i hi
    have hp : (0:ℝ) < 2^weight i := by positivity
    have hf : 0 < f := div_pos (fund_pos B) hp
    refine le_trans (b := (f * factor i) * (((i:ℝ)+1)*(i+2))) ?_ ?_
    · apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [toll,openFee,factor]
      push_cast
      have ha := (le_div_iff₀ hp).mpr h₁
      have hd := (le_div_iff₀ hp).mpr h₂
      have he := (le_div_iff₀ hp).mpr h₃
      change signFee i ≤ f at ha
      change Levy.charge i ≤ f at hd
      change slabFee B i ≤ f at he
      linarith only [ha,mul_le_mul_of_nonneg_right hd (by positivity : (0:ℝ) ≤ 3*(2*i+1)^2),
        mul_le_mul_of_nonneg_right hd (by positivity : (0:ℝ) ≤ i+3),
        mul_le_mul_of_nonneg_right he (by positivity : (0:ℝ) ≤ i+1)]
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (factor_paid i) hf.le).trans_eq (div_mul_cancel₀ _ hp.ne')
  have step (i : ℕ) (hj : B ≤ i) := increase (hi i hj)
  have hn (i : ℕ) : 0 ≤ toll i := mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (by norm_num) (Real.exp_pos _).le)
  constructor
  · intro i hj
    linarith only [step i hj,hn i,openFee_pos B i]
  · intro i hj
    have ha : 2*Levy.charge i ≤ openFee B i := by
      unfold openFee
      have hn := mul_nonneg (slabFee_pos B i).le (by positivity : (0:ℝ) ≤ i+1)
      have hq : 0 ≤ Levy.charge i := (Real.exp_pos _).le
      linarith only [hn,hq,mul_nonneg hq (Nat.cast_nonneg (α := ℝ) i)]
    exact le_trans (by linarith only [step i hj,signFee_pos (i := i),ha])
      (used_mono B (next_growth (hb.trans_le hj)))
  intro i hj
  exact le_trans (by linarith only [step i hj,signFee_pos (i := i),hn i])
    (used_mono B (next_growth (hb.trans_le hj)))

end Fees
end World
end
end Erdos1183
