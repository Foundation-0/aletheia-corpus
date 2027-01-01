import Erdos1183.CleanGroupCount

/-!
Exact nominal probabilities of the nested masks at a height i. The
supermask rate uses an integer bit count. The W-only gate immediately
below it is admissible even after paying every future denominator.
-/
namespace Erdos1183.Near.Schedule
open Finset
noncomputable section

variable {i J h : ℕ} {R : ℝ}

def Zrate (J : ℕ) : ℝ := 1 / 2^(4*J/5)

def finalRate (R : ℝ) (i : ℕ) : ℝ := R * i^8 / 2^i

def inflate (i h : ℕ) : ℝ :=
  ∏ k ∈ Ico h (group i), (divisor i (group i) (k+1):ℝ)

def density (R : ℝ) (i h : ℕ) : ℝ := finalRate R i * inflate i h

def firstRate (J : ℕ) (R : ℝ) (i : ℕ) : ℝ := density R i 0 / Zrate J

theorem Zrate_pos (J : ℕ) : 0 < Zrate J := by unfold Zrate; positivity

theorem Zrate_le (J : ℕ) : Zrate J ≤ 1 := by
  unfold Zrate
  exact (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))

theorem final_pos (hi : 0 < i) (hR : 0 < R) : 0 < finalRate R i := by
  unfold finalRate
  positivity

theorem inflate_ge (hi : 16 ≤ i) (h : ℕ) : 1 ≤ inflate i h := by
  apply one_le_prod₀
  intro k _
  exact_mod_cast (le_trans (by decide : 1 ≤ 2) (divisor_ge hi (group i) (k+1)))

theorem final_le (hi : 16 ≤ i) (hR : 0 ≤ R) (h : ℕ) :
    finalRate R i ≤ density R i h :=
  le_mul_of_one_le_right (by unfold finalRate; positivity) (inflate_ge hi h)

@[simp] theorem density_final (R : ℝ) (i : ℕ) :
    density R i (group i) = finalRate R i := by simp [density,inflate]

theorem density_step (hh : h < group i) :
    density R i h = density R i (h+1) * divisor i (group i) (h+1) := by
  have he : Ico h (group i) = insert h (Ico (h+1) (group i)) := by
    ext k
    simp only [mem_Ico,mem_insert]
    omega
  have hn : h ∉ Ico (h+1) (group i) := by simp
  unfold density inflate
  rw [he,prod_insert hn]
  ring

theorem density_transition (hi : 16 ≤ i) (hh : h < group i) :
    density R i h * rate i (group i) (h+1) = density R i (h+1) := by
  have hd : 0 < (divisor i (group i) (h+1):ℝ) :=
    Nat.cast_pos.mpr ((by decide : 0 < 2).trans_le (divisor_ge hi _ _))
  rw [density_step hh,rate]
  field_simp

theorem base_transition (J : ℕ) (R : ℝ) (i : ℕ) :
    Zrate J * firstRate J R i = density R i 0 :=
  mul_div_cancel₀ _ (Zrate_pos J).ne'

theorem inflate_le (hi : 16 ≤ i) (h : ℕ) :
    inflate i h ≤ (2:ℝ)^(4*digits i*(group i-h)) := by
  have he : (i:ℝ) ≤ (2:ℝ)^digits i := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) i).le
  have hb (k : ℕ) : (divisor i (group i) (k+1):ℝ) ≤ ((2:ℝ)^digits i)^4 := by
    refine le_trans ?_ (pow_le_pow_left₀ (Nat.cast_nonneg i) he 4)
    exact_mod_cast divisor_le hi _ _
  refine (prod_le_prod₀ (s := Ico h (group i)) (fun k _ => Nat.cast_nonneg _)
    (fun k _ => hb k)).trans_eq ?_
  rw [prod_const,Nat.card_Ico,← pow_mul,← pow_mul,← mul_assoc,mul_comm (digits i) 4]

theorem density_le (hi : 16 ≤ i) (hR : R ≤ 2^(i/4096)) (h : ℕ) :
    density R i h ≤ 2^(i/4096 + 8*digits i + 4*digits i*(group i-h)) / (2:ℝ)^i := by
  have he : (i:ℝ) ≤ (2:ℝ)^digits i := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) i).le
  unfold density finalRate
  rw [div_mul_eq_mul_div,pow_add,pow_add,mul_comm 8,pow_mul (2:ℝ) (digits i)]
  exact div_le_div_of_nonneg_right
    (mul_le_mul (mul_le_mul hR (pow_le_pow_left₀ (Nat.cast_nonneg _) he 8)
      (by positivity) (by positivity))
      (inflate_le hi h) (zero_le_one.trans (inflate_ge hi h)) (by positivity))
    (by positivity)

theorem first_small (hi : Large i) (hj : J ≤ i) (hR : R ≤ 2^(i/4096)) :
    firstRate J R i ≤ 1 / (2:ℝ)^(J/10) := by
  let b := i/4096 + 8*digits i + 4*digits i*group i
  have hb : 100*b ≤ i := hi.width_cost
  have he : b + 4*J/5 + J/10 ≤ i := by omega
  have hu : density R i 0 ≤ 2^b / (2:ℝ)^i := density_le hi.sixteen hR _
  refine (div_le_div_of_nonneg_right hu (Zrate_pos J).le).trans ?_
  rw [Zrate]
  have h₀ := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) he
  rw [pow_add,pow_add] at h₀
  field_simp
  exact h₀

theorem first_valid (hi : Large i) (hj : J ≤ i) (hR : R ≤ 2^(i/4096)) (hr : 0 ≤ R) :
    firstRate J R i ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · exact div_nonneg ((by unfold finalRate; positivity : 0 ≤ finalRate R i).trans
      (final_le hi.sixteen hr _)) (Zrate_pos _).le
  · exact (first_small hi hj hR).trans
      ((div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num)))

end
end Erdos1183.Near.Schedule
