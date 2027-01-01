import Ising.PaperII.Moments.Measures.LayerCake
import Ising.PaperII.Moments.Measures.Gamma
import Ising.PaperII.Moments.Measures.Log

/-!
# Stage ExAB: the moment bound `M_n ≤ min(1, √(π/n))` and the uniform remainder `√(π/N)`

Consequences of the tail estimate `ν([1-s,1]) ≤ 2√s`, `0 < s ≤ 1` (`ons:measure-tail`), for a
probability measure `ν` carried by `[0,1]` (tex 661-675 of `cubic_ising_onsager.tex`):

* `exAB_moment_bound`: `0 ≤ M_n ≤ min(1, √(π/n))` for `n ≥ 1` (`ons:moment-bound`);
* `exAB_summable_moment_div`: `∑ M_n/n < ∞`;
* `exAB_log_expansion_of_tail`: no atom at `1`, and `-∫ log(1 - t x) dν = ∑ M_n x^n/n` for all
  `0 ≤ x ≤ 1`, in particular `ons:log-expansion` at `x = 1`;
* `exAB_moment_tail_le`, `exAB_log_series_remainder`: the remainder after `N` terms of
  `(1/2) ∑ M_n x^n/n` lies between `0` and `(1/2) √π ∑_{n>N} n^{-3/2} ≤ √(π/N)`.
-/

set_option autoImplicit false

open MeasureTheory Filter Topology

namespace Ising3D

/-- **The moment bound (`ons:moment-bound`, tex 623-625 and 661-668).** Let `ν` be a
probability measure carried by `[0,1]` with `ν([1-s,1]) ≤ 2√s` for `0 < s ≤ 1`. Then
`0 ≤ M_n ≤ min(1, √(π/n))` for every `n ≥ 1`. -/
theorem exAB_moment_bound (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Set.Icc 0 1)ᶜ = 0)
    (htail : ∀ s : ℝ, 0 < s → s ≤ 1 → ν.real (Set.Icc (1 - s) 1) ≤ 2 * Real.sqrt s)
    (n : ℕ) (hn : 1 ≤ n) :
    0 ≤ exAB_moment ν n ∧ exAB_moment ν n ≤ min 1 (Real.sqrt (Real.pi / n)) :=
  ⟨exAB_moment_nonneg ν hν n, le_min (exAB_moment_le_one ν hν n)
    ((exAB_moment_le_beta ν hν htail n hn).trans (exAB_beta_le n hn))⟩

/-- Under the tail estimate, `M_k/k ≤ √π k^{-3/2}` for `k ≥ 1`. -/
theorem exAB_moment_div_le (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Set.Icc 0 1)ᶜ = 0)
    (htail : ∀ s : ℝ, 0 < s → s ≤ 1 → ν.real (Set.Icc (1 - s) 1) ≤ 2 * Real.sqrt s)
    (k : ℕ) (hk : 1 ≤ k) :
    exAB_moment ν k / k ≤ Real.sqrt Real.pi * (k : ℝ) ^ (-(3 / 2 : ℝ)) := by
  rw [← exAB_sqrt_pi_div k hk]
  exact div_le_div_of_nonneg_right
    ((exAB_moment_bound ν hν htail k hk).2.trans (min_le_right _ _)) (Nat.cast_nonneg k)

/-- **Finiteness in `ons:log-expansion` (tex 672-674).** Under the tail estimate,
`∑_{n ≥ 1} M_n/n` converges. -/
theorem exAB_summable_moment_div (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Set.Icc 0 1)ᶜ = 0)
    (htail : ∀ s : ℝ, 0 < s → s ≤ 1 → ν.real (Set.Icc (1 - s) 1) ≤ 2 * Real.sqrt s) :
    Summable fun n : ℕ ↦ exAB_moment ν (n + 1) / (n + 1) := by
  refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_)
    ((exAB_summable_tail 0).mul_left (Real.sqrt Real.pi))
  · exact div_nonneg (exAB_moment_nonneg ν hν _) (by positivity)
  · have h := exAB_moment_div_le ν hν htail (n + 1) (Nat.succ_pos n)
    rw [Nat.add_zero, Nat.cast_add_one]
    rwa [Nat.cast_add_one] at h

/-- **The logarithm expansion under the tail estimate (tex 661, 671-674).** Let `ν` be a
probability measure carried by `[0,1]` with `ν([1-s,1]) ≤ 2√s` for `0 < s ≤ 1`. Then `ν` has no
atom at `1`, and for every `0 ≤ x ≤ 1` the function `t ↦ log(1 - t x)` is integrable with
`-∫ log(1 - t x) dν = ∑_{n ≥ 1} M_n x^n / n`. -/
theorem exAB_log_expansion_of_tail (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Set.Icc 0 1)ᶜ = 0)
    (htail : ∀ s : ℝ, 0 < s → s ≤ 1 → ν.real (Set.Icc (1 - s) 1) ≤ 2 * Real.sqrt s) :
    ν {1} = 0 ∧ ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      Integrable (fun t : ℝ ↦ Real.log (1 - t * x)) ν ∧
        HasSum (fun n : ℕ ↦ exAB_moment ν (n + 1) * x ^ (n + 1) / (n + 1))
          (-∫ t, Real.log (1 - t * x) ∂ν) := by
  have hsum := exAB_summable_moment_div ν hν htail
  exact ⟨exAB_null_one ν hν hsum, fun x hx0 hx1 ↦ exAB_log_expansion_general ν hν x hx0 hx1
    (exAB_summable_moment_pow_div_of_le ν hν x hx0 hx1 hsum)⟩

/-- **The uniform remainder (tex 675, generic form of `ons:tail` and `field:tail`).** Under the
tail estimate, for `N ≥ 1` and `0 ≤ x ≤ 1` the tail `(1/2) ∑_{n > N} M_n x^n / n` converges and
`0 ≤ (1/2) ∑_{n > N} M_n x^n/n ≤ (1/2) √π ∑_{n > N} n^{-3/2} ≤ √(π/N)`. -/
theorem exAB_moment_tail_le (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Set.Icc 0 1)ᶜ = 0)
    (htail : ∀ s : ℝ, 0 < s → s ≤ 1 → ν.real (Set.Icc (1 - s) 1) ≤ 2 * Real.sqrt s)
    (N : ℕ) (hN : 1 ≤ N) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Summable (fun n : ℕ ↦
        exAB_moment ν (n + N + 1) * x ^ (n + N + 1) / ((n + N + 1 : ℕ) : ℝ)) ∧
      0 ≤ 1 / 2 * ∑' n : ℕ,
        exAB_moment ν (n + N + 1) * x ^ (n + N + 1) / ((n + N + 1 : ℕ) : ℝ) ∧
      1 / 2 * ∑' n : ℕ,
          exAB_moment ν (n + N + 1) * x ^ (n + N + 1) / ((n + N + 1 : ℕ) : ℝ) ≤
        1 / 2 * Real.sqrt Real.pi * ∑' n : ℕ, ((n + N + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ∧
      1 / 2 * Real.sqrt Real.pi * ∑' n : ℕ, ((n + N + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤
        Real.sqrt (Real.pi / N) := by
  have hnn : ∀ n : ℕ, 0 ≤
      exAB_moment ν (n + N + 1) * x ^ (n + N + 1) / ((n + N + 1 : ℕ) : ℝ) := fun n ↦
    div_nonneg (mul_nonneg (exAB_moment_nonneg ν hν _) (pow_nonneg hx0 _)) (Nat.cast_nonneg _)
  have hle : ∀ n : ℕ,
      exAB_moment ν (n + N + 1) * x ^ (n + N + 1) / ((n + N + 1 : ℕ) : ℝ) ≤
        Real.sqrt Real.pi * ((n + N + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := fun n ↦
    (div_le_div_of_nonneg_right (mul_le_of_le_one_right (exAB_moment_nonneg ν hν _)
      (pow_le_one₀ hx0 hx1)) (Nat.cast_nonneg _)).trans
      (exAB_moment_div_le ν hν htail (n + N + 1) (Nat.succ_pos _))
  have hsumR : Summable fun n : ℕ ↦
      Real.sqrt Real.pi * ((n + N + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) :=
    (exAB_summable_tail N).mul_left _
  have hsumL := Summable.of_nonneg_of_le hnn hle hsumR
  refine ⟨hsumL, mul_nonneg (by norm_num) (tsum_nonneg hnn), ?_, exAB_tail_sum_le N hN⟩
  have h := Summable.tsum_le_tsum hle hsumL hsumR
  rw [tsum_mul_left] at h
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

/-- **Series with remainder (tex 675, generic form of `ons:tail` and of the series part of
`field:tail`).** Under the tail estimate, for `0 ≤ x ≤ 1` and `N ≥ 1`, the truncation of
`-(1/2) ∫ log(1 - t x) dν = (1/2) ∑_{n ≥ 1} M_n x^n/n` after `N` terms has an error between `0`
and `√(π/N)`. -/
theorem exAB_log_series_remainder (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Set.Icc 0 1)ᶜ = 0)
    (htail : ∀ s : ℝ, 0 < s → s ≤ 1 → ν.real (Set.Icc (1 - s) 1) ≤ 2 * Real.sqrt s)
    (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (N : ℕ) (hN : 1 ≤ N) :
    0 ≤ 1 / 2 * (-∫ t, Real.log (1 - t * x) ∂ν -
        ∑ n ∈ Finset.range N, exAB_moment ν (n + 1) * x ^ (n + 1) / (n + 1)) ∧
      1 / 2 * (-∫ t, Real.log (1 - t * x) ∂ν -
        ∑ n ∈ Finset.range N, exAB_moment ν (n + 1) * x ^ (n + 1) / (n + 1)) ≤
        Real.sqrt (Real.pi / N) := by
  have hH := ((exAB_log_expansion_of_tail ν hν htail).2 x hx0 hx1).2
  have hsplit := hH.summable.sum_add_tsum_nat_add N
  rw [hH.tsum_eq] at hsplit
  have hrw : ∑' n : ℕ, exAB_moment ν (n + N + 1) * x ^ (n + N + 1) / (((n + N : ℕ) : ℝ) + 1) =
      ∑' n : ℕ, exAB_moment ν (n + N + 1) * x ^ (n + N + 1) / ((n + N + 1 : ℕ) : ℝ) :=
    tsum_congr fun n ↦ by rw [Nat.cast_add_one]
  rw [hrw] at hsplit
  obtain ⟨-, h0, h1, h2⟩ := exAB_moment_tail_le ν hν htail N hN x hx0 hx1
  rw [← hsplit, add_sub_cancel_left]
  exact ⟨h0, h1.trans h2⟩

end Ising3D
