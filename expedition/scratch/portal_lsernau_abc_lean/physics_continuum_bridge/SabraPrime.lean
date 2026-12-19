import OrderPrefix

/- For the algebraic Sabra continuation with unit fluxes, k₀ = 1, λ = 2.
   The identification with the correlator is derived in the report. -/
open Filter Erdos977
namespace Sabra

theorem slopeTwo : AbcAt 2 := by
  refine ⟨Real.exp ((2 : ℝ) ^ (2^70 : ℕ)), ?_⟩
  intro x y z hx hy hxy hadd
  rw [Real.rpow_two]
  exact Abc.Sharp70.abc_explicit hx hy hxy hadd

def shell (n : ℕ) := neighbor 2 n (decide (n % 2 = 1))
def numerator (n : ℕ) := shell n / 3

theorem cancel (n : ℕ) : 3 * numerator n = shell n := by
  unfold numerator
  apply Nat.mul_div_cancel'
  induction n with
  | zero => simp [shell, neighbor]
  | succ n ih =>
    have hp : 1 ≤ 2^n := Nat.one_le_pow n 2 (by decide)
    have par : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases par with h | h
    · have h' : (n+1) % 2 = 1 := by omega
      simp [shell, neighbor, h, h', pow_succ] at ih ⊢
      omega
    · have h' : (n+1) % 2 = 0 := by omega
      simp [shell, neighbor, h, h', pow_succ] at ih ⊢
      omega

theorem prime_bound {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (2 - η) < (numerator n).maxPrimeFac := by
  have bound (b : Bool) := maxPrimeFac_of_abc_two slopeTwo (a := 2) le_rfl b hη
  have big (b : Bool) := maxPrimeFac_of_abc_two slopeTwo (a := 2) le_rfl b
    (η := 1) (by norm_num)
  filter_upwards [bound true, bound false, big true, big false, eventually_gt_atTop 3]
    with n ht hf bt bf hn
  have h : (n : ℝ) ^ (2 - η) < (shell n).maxPrimeFac := by
    unfold shell
    cases decide (n % 2 = 1)
    · exact hf
    · exact ht
  have b : (n : ℝ) ^ (2 - (1 : ℝ)) < (shell n).maxPrimeFac := by
    unfold shell
    cases decide (n % 2 = 1)
    · exact bf
    · exact bt
  norm_num at b
  have hh : n < (shell n).maxPrimeFac := by exact_mod_cast b
  rw [← cancel n] at hh h
  have nz : numerator n ≠ 0 := by
    intro hz
    simp [hz] at hh
  rw [Nat.maxPrimeFac_mul (by decide) nz] at hh h
  have small : Nat.maxPrimeFac 3 ≤ 3 := Nat.maxPrimeFac_le
  rw [max_eq_right (by omega : Nat.maxPrimeFac 3 ≤ (numerator n).maxPrimeFac)] at h
  exact h

#print axioms cancel
#print axioms prime_bound
end Sabra
