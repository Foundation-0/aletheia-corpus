import Conjectures.Green12Spectral.Final
import Conjectures.Green12Spectral.Scalar

/-!
# The spectral ladder theorem for a general weighted host
-/

open Finset
open scoped BigOperators

namespace Green12Spectral

set_option linter.unusedSectionVars false

namespace Host

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  (H : Host X Y)

theorem Mc_eq (s : ℝ) : H.Mc s = Mf H.C s := by
  by_cases h : H.C ≤ 2 <;> simp [Mc, Mf, h]

theorem xx_nonneg : 0 ≤ H.xx :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))

/-- **Spectral ladder theorem.** If `‖G‖ ≤ s` and `C s ≤ 7/10` then, for even `n`, the
labelled ladder count of length `n + 5` is at least
`(1 + x)^(n) ((1 + x)^5 - (11/8)^5 x)` where `x = ∑ sᵢ⁴`. -/
theorem spectral_ladder {s : ℝ} (hs : 0 ≤ s) (hB : OpB H.gh s) (hCs : H.C * s ≤ 7 / 10)
    (n : ℕ) (hn : Even n) :
    (1 + H.xx) ^ n * ((1 + H.xx) ^ 5 - (11 / 8) ^ 5 * H.xx) ≤ H.ladder (n + 4) := by
  have hC := H.C_ge_one
  obtain ⟨α, β, hα, hβ, hαβ, hA, hb⟩ := scalar_data H.C s hC hs hCs
  have hs1 : s < 1 := by nlinarith
  refine H.spectral_core hs hs1 hB α β hα hβ hαβ ?_ ?_ n hn
  · intro σ h0 h1
    have := mul_le_mul_of_nonneg_left (hA σ h0 h1) (by positivity : (0 : ℝ) ≤ σ ^ 4)
    calc σ ^ 5 * (1 - σ) ^ 5 = σ ^ 4 * (σ * (1 - σ) ^ 5) := by ring
      _ ≤ σ ^ 4 * α ^ 5 := this
      _ = _ := by ring
  · rw [H.Mc_eq]; exact hb

theorem one_le_bound (n : ℕ) :
    1 ≤ (1 + H.xx) ^ n * ((1 + H.xx) ^ 5 - (11 / 8) ^ 5 * H.xx) := by
  have hx := H.xx_nonneg
  have hb := one_add_mul_le_pow (a := H.xx) (by linarith) 5
  push_cast at hb
  have h5 : (11 / 8 : ℝ) ^ 5 ≤ 5 := by norm_num
  have := mul_le_mul_of_nonneg_right h5 hx
  have h1 : 1 ≤ (1 + H.xx) ^ n := one_le_pow₀ (by linarith)
  have h2 : 1 ≤ (1 + H.xx) ^ 5 - (11 / 8) ^ 5 * H.xx := by linarith
  calc (1 : ℝ) = 1 * 1 := by ring
    _ ≤ _ := mul_le_mul h1 h2 zero_le_one (by linarith)

theorem one_lt_bound (n : ℕ) (hx : 0 < H.xx) :
    1 < (1 + H.xx) ^ n * ((1 + H.xx) ^ 5 - (11 / 8) ^ 5 * H.xx) := by
  have hb := one_add_mul_le_pow (a := H.xx) (by linarith) 5
  push_cast at hb
  have h5 : (11 / 8 : ℝ) ^ 5 < 5 := by norm_num
  have := mul_lt_mul_of_pos_right h5 hx
  have h1 : 1 ≤ (1 + H.xx) ^ n := one_le_pow₀ (by linarith)
  have h2 : 1 < (1 + H.xx) ^ 5 - (11 / 8) ^ 5 * H.xx := by linarith
  calc (1 : ℝ) = 1 * 1 := by ring
    _ < _ := mul_lt_mul' h1 h2 zero_le_one (by linarith)

theorem xx_eq_zero_iff : H.xx = 0 ↔ ∀ a b, H.W a b = 1 := by
  constructor
  · intro h a b
    unfold xx at h
    have h1 : ∀ y, 0 ≤ ∑ y', (∑ x, H.gh x y * H.gh x y') ^ 2 :=
      fun y => Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => h1 y)).mp h b (Finset.mem_univ b)
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun y' _ => sq_nonneg
      (∑ x, H.gh x b * H.gh x y'))).mp h2 b (Finset.mem_univ b)
    have h4 : ∑ x, H.gh x b * H.gh x b = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h3
    have h5 := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => mul_self_nonneg (H.gh x b))).mp h4 a
      (Finset.mem_univ a)
    have h6 : H.gh a b = 0 := mul_self_eq_zero.mp h5
    unfold gh at h6
    have := mul_ne_zero (H.he a).ne' (H.hf b).ne'
    have := (mul_eq_zero.mp h6).resolve_left this
    linarith
  · intro h
    unfold xx
    refine Finset.sum_eq_zero (fun y _ => Finset.sum_eq_zero (fun y' _ => ?_))
    have : ∀ x, H.gh x y = 0 := fun x => by unfold gh; rw [h x y]; ring
    simp [this]

end Host

end Green12Spectral
