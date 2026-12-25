import Conjectures.GrekosTypicalOrder.ManyPairs

/-!
# Numerics for `ManyPairs`: group size of order `log s`

With `G s = 2 (Δ+1)² 2^{2Δ+2} · 3 (⌊log₂ s⌋ + 1)` the failure factor of a group is at most `s⁻³`,
so for targets `s ≥ 3` the union bound `∑ r s ρ^{...} < 1` holds automatically
(`∑_{s ≥ 3} s⁻² ≤ 1/2`).  Hence a candidate set of size `|U s|` keeps at least
`|U s| / G s` surviving pairs.
-/

namespace GrekosTypicalOrder

open Finset Classical

theorem sum_inv_sq_Ico (L : ℕ) (hL : 2 ≤ L) :
    ∀ Y, L ≤ Y → ∑ s ∈ Ico L Y, (1 : ℝ) / (s : ℝ) ^ 2 ≤ 1 / ((L : ℝ) - 1) - 1 / ((Y : ℝ) - 1) := by
  intro Y hY
  induction Y, hY using Nat.le_induction with
  | base => simp
  | succ Y hY ih =>
    rw [Finset.sum_Ico_succ_top hY]
    have hY2 : (2 : ℝ) ≤ Y := by exact_mod_cast hL.trans hY
    have h1 : (0 : ℝ) < (Y : ℝ) - 1 := by linarith
    have h2 : (1 : ℝ) / (Y : ℝ) ^ 2 ≤ 1 / ((Y : ℝ) - 1) - 1 / (((Y + 1 : ℕ) : ℝ) - 1) := by
      push_cast
      rw [show (Y : ℝ) + 1 - 1 = Y by ring, div_sub_div _ _ h1.ne' (by linarith : (Y:ℝ) ≠ 0),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

theorem rho_pow_le_half (Δ : ℕ) :
    (1 - (1 / 2 : ℝ) ^ (2 * Δ + 2)) ^ (2 ^ (2 * Δ + 2)) ≤ 1 / 2 := by
  set N : ℕ := 2 ^ (2 * Δ + 2) with hN
  have hNpos : (0 : ℝ) < N := by positivity
  have hx : (1 / 2 : ℝ) ^ (2 * Δ + 2) = 1 / (N : ℝ) := by
    rw [hN]; push_cast; rw [one_div, one_div, inv_pow]
  rw [hx]
  have h0 : (0 : ℝ) ≤ 1 - 1 / (N : ℝ) := by
    have : (1 : ℝ) ≤ N := by
      rw [hN]; exact_mod_cast Nat.one_le_two_pow
    rw [sub_nonneg, div_le_one hNpos]; exact this
  have h1 : 1 - 1 / (N : ℝ) ≤ Real.exp (-(1 / (N : ℝ))) := by
    have := Real.add_one_le_exp (-(1 / (N : ℝ))); linarith
  calc (1 - 1 / (N : ℝ)) ^ N ≤ (Real.exp (-(1 / (N : ℝ)))) ^ N := pow_le_pow_left₀ h0 h1 N
    _ = Real.exp (-1) := by
      rw [← Real.exp_nat_mul]; congr 1; field_simp
    _ ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_eq_one_div]
      apply one_div_le_one_div_of_le (by norm_num)
      have := Real.add_one_le_exp (1 : ℝ)
      linarith

/-- The group size. -/
def Gf (Δ s : ℕ) : ℕ := 2 * (Δ + 1) ^ 2 * 2 ^ (2 * Δ + 2) * (3 * (Nat.log 2 s + 1))

theorem rho_group_le (Δ s : ℕ) (hs : 1 ≤ s) :
    (1 - (1 / 2 : ℝ) ^ (2 * Δ + 2)) ^ (Gf Δ s / (2 * (Δ + 1) ^ 2)) ≤ 1 / (s : ℝ) ^ 3 := by
  have hdiv : Gf Δ s / (2 * (Δ + 1) ^ 2) = 2 ^ (2 * Δ + 2) * (3 * (Nat.log 2 s + 1)) := by
    unfold Gf
    rw [mul_assoc, Nat.mul_div_cancel_left _ (by positivity)]
  rw [hdiv, pow_mul]
  calc _ ≤ ((1 : ℝ) / 2) ^ (3 * (Nat.log 2 s + 1)) :=
        pow_le_pow_left₀ (by
          have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (2 * Δ + 2) := by positivity
          have h2 : (1 / 2 : ℝ) ^ (2 * Δ + 2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          apply pow_nonneg; linarith) (rho_pow_le_half Δ) _
    _ = 1 / ((2 : ℝ) ^ (Nat.log 2 s + 1)) ^ 3 := by
        rw [← pow_mul, mul_comm, one_div, one_div, inv_pow]
    _ ≤ 1 / (s : ℝ) ^ 3 := by
        have h : s < 2 ^ (Nat.log 2 s + 1) := Nat.lt_pow_succ_log_self (by norm_num) s
        have h' : (s : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 s + 1) := by exact_mod_cast h.le
        apply one_div_le_one_div_of_le (by positivity)
        exact pow_le_pow_left₀ (by positivity) h' 3

/-- **Many surviving pairs with logarithmic groups.**  Every target `s ≥ 3` keeps at least
`|U s| / Gf Δ s` pairs. -/
theorem exists_independent_many_log (T : Finset ℕ) (Nb : ℕ → Finset ℕ) (Δ : ℕ)
    (hΔ : ∀ v ∈ T, ((Nb v).filter (fun x => x ∈ T)).card ≤ Δ)
    (hirr : ∀ v ∈ T, v ∉ Nb v)
    (hsymm : ∀ u ∈ T, ∀ v ∈ T, v ∈ Nb u → u ∈ Nb v)
    (Sums : Finset ℕ) (U : ℕ → Finset ℕ) (hL : ∀ s ∈ Sums, 3 ≤ s)
    (hU : ∀ s ∈ Sums, ∀ u ∈ U s, u ∈ T ∧ s - u ∈ T ∧ u < s - u ∧ s - u ∉ Nb u) :
    ∃ I : Finset ℕ, I ⊆ T ∧ (∀ u ∈ I, ∀ v ∈ I, v ∉ Nb u) ∧
      ∀ s ∈ Sums, (U s).card / Gf Δ s ≤ ((U s).filter (fun u => u ∈ I ∧ s - u ∈ I)).card := by
  have hGpos : ∀ s, 0 < Gf Δ s := fun s => by unfold Gf; positivity
  have hUs : ∀ s ∈ Sums, (U s).card ≤ s := by
    intro s hs
    calc (U s).card ≤ (range s).card := card_le_card (fun u hu => by
        have := (hU s hs u hu).2.2.1; rw [mem_range]; omega)
      _ = s := card_range s
  apply exists_independent_many T Nb Δ hΔ hirr hsymm Sums U (fun s => (U s).card / Gf Δ s)
    (Gf Δ) hU (fun s _ => Nat.div_mul_le_self _ _)
  -- numerics
  set Y := Sums.sup id + 3 with hY
  have hsub : Sums ⊆ Ico 3 Y := by
    intro s hs
    rw [mem_Ico]
    refine ⟨hL s hs, ?_⟩
    have : s ≤ Sums.sup id := le_sup (f := id) hs
    omega
  have hterm : ∀ s ∈ Sums, ((U s).card / Gf Δ s : ℕ) *
      (1 - (1 / 2 : ℝ) ^ (2 * Δ + 2)) ^ (Gf Δ s / (2 * (Δ + 1) ^ 2)) ≤ 1 / (s : ℝ) ^ 2 := by
    intro s hs
    have h3 := hL s hs
    have hr : (((U s).card / Gf Δ s : ℕ) : ℝ) ≤ s := by
      have : (U s).card / Gf Δ s ≤ s :=
        (Nat.div_le_self _ _).trans (hUs s hs)
      exact_mod_cast this
    have hrho := rho_group_le Δ s (by omega)
    have hs0 : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
    calc _ ≤ (s : ℝ) * (1 / (s : ℝ) ^ 3) := by
          apply mul_le_mul hr hrho (pow_nonneg (by
            have h2 : (1 / 2 : ℝ) ^ (2 * Δ + 2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
            linarith) _) hs0.le
      _ = 1 / (s : ℝ) ^ 2 := by field_simp
  calc _ ≤ ∑ s ∈ Sums, 1 / (s : ℝ) ^ 2 := sum_le_sum hterm
    _ ≤ ∑ s ∈ Ico 3 Y, 1 / (s : ℝ) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ < 1 := by
      have hY3 : 3 ≤ Y := by omega
      have := sum_inv_sq_Ico 3 (by norm_num) Y hY3
      have hY1 : (0 : ℝ) < (Y : ℝ) - 1 := by
        have : (3 : ℝ) ≤ Y := by exact_mod_cast hY3
        linarith
      have : 1 / ((Y : ℝ) - 1) > 0 := one_div_pos.2 hY1
      push_cast at *
      linarith

end GrekosTypicalOrder
