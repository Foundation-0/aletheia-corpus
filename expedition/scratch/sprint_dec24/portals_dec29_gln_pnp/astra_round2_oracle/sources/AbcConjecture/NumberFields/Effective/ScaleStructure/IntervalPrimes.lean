import AbcConjecture.NumberFields.Effective.ScaleStructure.Statement
import AbcConjecture.Foundations.JetTheory.Lifts.PrimeCounting.PrimesInInterval

open scoped BigOperators
noncomputable section

namespace AbcNumberFields.E.ScaleData
open AbcFoundations AbcFoundations.Heights AbcFoundations.Heights.LiftSum

theorem bounds_of_mem_windowPrimes {J : ℝ} (hJ : 0 ≤ J) {P : Nat.Primes} (hP : P ∈ windowPrimes J) :
    ⌈J ^ 10⌉₊ ≤ (P : ℕ) ∧ J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 := by
  have hP' : (P : ℕ) ∈ (Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime := Finset.mem_subtype.1 hP
  rw [Finset.mem_filter, Finset.mem_Icc] at hP'
  obtain ⟨⟨h1, h2⟩, -⟩ := hP'
  exact ⟨h1, Nat.ceil_le.1 h1, (Nat.le_floor_iff (by positivity)).1 h2⟩

theorem card_windowPrimes (J : ℝ) : (windowPrimes J).card = primes J := by
  unfold windowPrimes
  convert Finset.card_subtype Nat.Prime ((Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime) using 1
  all_goals first
    | rfl
    | (simp only [primes, Finset.filter_filter, and_self])
    | (simp [primes, Finset.filter_filter])
    | (congr 1; ext; simp)

end AbcNumberFields.E.ScaleData

namespace AbcNumberFields.E.ScaleData.IntervalPrimes
open AbcNumberFields.E AbcFoundations AbcFoundations.Heights AbcFoundations.Heights.LiftSum

theorem winCard : WindowPrimeCount := by
  intro J hJ
  have h1 : (1 : ℝ) ≤ J := le_trans (by norm_num) hJ
  have hx : (1 : ℝ) ≤ J ^ 10 := one_le_pow₀ h1
  set m := ⌊J ^ 10⌋₊ with hm
  have hlt : J ^ 10 < m + 1 := Nat.lt_floor_add_one _
  have hle : (m : ℝ) ≤ J ^ 10 := Nat.floor_le (le_trans zero_le_one hx)
  have hsub : AbcFoundations.JetTheory.Scale.bertrandPrimes m ⊆
      (Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime := by
    refine Finset.filter_subset_filter _ fun q hq => ?_
    obtain ⟨hq1, hq2⟩ := Finset.mem_Ioc.1 hq
    refine Finset.mem_Icc.2 ⟨Nat.ceil_le.2 (hlt.le.trans (by exact_mod_cast hq1)), Nat.le_floor ?_⟩
    have : (q : ℝ) ≤ 2 * m := by exact_mod_cast hq2
    linarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.le_floor (by exact_mod_cast hx)
  have hten : J ^ 10 ≤ 2 * (m : ℝ) := by linarith
  exact (AbcFoundations.JetTheory.Scale.pow_nine_le_card hJ hten).trans (Nat.cast_le.2 (Finset.card_le_card hsub))

theorem levWinOf : GoodWindowPrimesReduction := by
  intro hW J hJ B hB
  have h1 : (1 : ℝ) ≤ J := le_trans (by norm_num) hJ
  have hJ0 : (0 : ℝ) < J := lt_of_lt_of_le one_pos h1
  have hJ10 : (0 : ℝ) < J ^ 10 := pow_pos hJ0 10
  refine ⟨?_, ?_⟩
  · have hn : (windowPrimes J).card ≤ ((windowPrimes J) \ B).card + B.card := Finset.card_le_card_sdiff_add_card
    have hr : ((windowPrimes J).card : ℝ) ≤ (((windowPrimes J) \ B).card : ℝ) + B.card := by exact_mod_cast hn
    rw [card_windowPrimes] at hr
    have h9 := hW J hJ
    have h4 : (3 : ℝ) ≤ J ^ 4 := le_trans (by linarith) (le_self_pow₀ h1 (by norm_num))
    have h5 : 3 * J ^ 5 ≤ J ^ 9 := by
      calc 3 * J ^ 5 ≤ J ^ 4 * J ^ 5 := mul_le_mul_of_nonneg_right h4 (pow_pos hJ0 5).le
        _ = J ^ 9 := by ring
    linarith
  · intro P hP
    obtain ⟨ha, hA, hB2⟩ := bounds_of_mem_windowPrimes hJ0.le hP
    refine ⟨hA, hB2, ha, ?_⟩
    have hP0 : 0 < ((P : ℕ) : ℝ) := lt_of_lt_of_le hJ10 hA
    have hl2 : Real.log 2 ≤ Real.log J := Real.log_le_log (by norm_num) (by linarith)
    calc Real.log ((P : ℕ) : ℝ) ≤ Real.log (2 * J ^ 10) := Real.log_le_log hP0 hB2
      _ = Real.log 2 + 10 * Real.log J := by
        rw [Real.log_mul (by norm_num) hJ10.ne', Real.log_pow]; push_cast; ring
      _ ≤ 11 * Real.log J := by linarith

end AbcNumberFields.E.ScaleData.IntervalPrimes
