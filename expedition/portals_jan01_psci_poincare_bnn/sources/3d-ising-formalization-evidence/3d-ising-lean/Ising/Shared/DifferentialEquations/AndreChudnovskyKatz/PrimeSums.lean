import Ising.Shared.DifferentialEquations.AndreChudnovskyKatz.FieldDefs

/-!
# André–Chudnovsky–Katz over `ℚ`: sums over sets of primes

Elementary bookkeeping for the thin sets of primes of the proof (indicator functions on
`Nat.Primes`):

* `ack_summable_indicator_union_dvd` — adding the prime divisors of a nonzero integer keeps
  `Σ 1 / p` finite;
* `ack_summable_one_div_of_log` — `Σ_S log p / p < ∞` implies `Σ_S 1 / p < ∞`;
* `ack_not_summable_of_cofinite` — a set containing all primes not dividing a nonzero integer
  has `Σ 1 / p = ∞`.
-/

open Polynomial

namespace Ising3D

/-- Adding the prime divisors of a nonzero integer to a set of primes keeps `Σ 1 / p` finite. -/
theorem ack_summable_indicator_union_dvd (B : Set ℕ) (Δ : ℤ) (hΔ : Δ ≠ 0)
    (hB : Summable (fun p : Nat.Primes ↦ B.indicator (fun q : ℕ ↦ (1 : ℝ) / q) (p : ℕ))) :
    Summable (fun p : Nat.Primes ↦
      (B ∪ {q : ℕ | (q : ℤ) ∣ Δ}).indicator (fun q : ℕ ↦ (1 : ℝ) / q) (p : ℕ)) := by
  classical
  have hfin : {p : Nat.Primes | ((p : ℕ) : ℤ) ∣ Δ}.Finite := by
    have hinj : Function.Injective (fun p : Nat.Primes ↦ (p : ℕ)) := Nat.Primes.coe_nat_injective
    refine Set.Finite.of_finite_image (f := fun p : Nat.Primes ↦ (p : ℕ)) ?_ hinj.injOn
    refine (Finset.finite_toSet (Nat.divisors Δ.natAbs)).subset ?_
    rintro _ ⟨p, hp, rfl⟩
    simp only [Finset.mem_coe, Nat.mem_divisors]
    exact ⟨Int.natCast_dvd.mp hp, Int.natAbs_ne_zero.mpr hΔ⟩
  have hD : Summable (fun p : Nat.Primes ↦
      ({q : ℕ | (q : ℤ) ∣ Δ} : Set ℕ).indicator (fun q : ℕ ↦ (1 : ℝ) / q) (p : ℕ)) := by
    refine summable_of_ne_finset_zero (s := hfin.toFinset) fun p hp ↦ ?_
    have hmem : (p : ℕ) ∉ ({q : ℕ | (q : ℤ) ∣ Δ} : Set ℕ) := fun hmem ↦
      hp (hfin.mem_toFinset.mpr hmem)
    exact Set.indicator_of_notMem hmem _
  refine Summable.of_nonneg_of_le (fun p ↦ ?_) (fun p ↦ ?_) (hB.add hD)
  · exact Set.indicator_nonneg (fun q _ ↦ by positivity) _
  · by_cases h1 : (p : ℕ) ∈ B
    · have h0 : (0 : ℝ) ≤ ({q : ℕ | (q : ℤ) ∣ Δ} : Set ℕ).indicator
          (fun q : ℕ ↦ (1 : ℝ) / q) (p : ℕ) := Set.indicator_nonneg (fun q _ ↦ by positivity) _
      rw [Set.indicator_of_mem (Set.mem_union_left _ h1), Set.indicator_of_mem h1]
      linarith
    · by_cases h2 : (p : ℕ) ∈ ({q : ℕ | (q : ℤ) ∣ Δ} : Set ℕ)
      · rw [Set.indicator_of_mem (Set.mem_union_right _ h2), Set.indicator_of_mem h2,
          Set.indicator_of_notMem h1]
        linarith
      · rw [Set.indicator_of_notMem (fun hu ↦ ((Set.mem_union _ _ _).mp hu).elim h1 h2),
          Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
        linarith

/-- `Σ_{p ∈ S} log p / p < ∞` implies `Σ_{p ∈ S} 1 / p < ∞` (as `log p ≥ log 2 > 0`). -/
theorem ack_summable_one_div_of_log (S : Set ℕ)
    (h : Summable (fun p : Nat.Primes ↦ S.indicator (fun q : ℕ ↦ Real.log q / q) (p : ℕ))) :
    Summable (fun p : Nat.Primes ↦ S.indicator (fun q : ℕ ↦ (1 : ℝ) / q) (p : ℕ)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine Summable.of_nonneg_of_le (fun p ↦ ?_) (fun p ↦ ?_) (h.mul_left (1 / Real.log 2))
  · exact Set.indicator_nonneg (fun q _ ↦ by positivity) _
  · by_cases hp : (p : ℕ) ∈ S
    · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp]
      have hp2 : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.prop.two_le
      have hp0 : (0 : ℝ) < (p : ℕ) := by linarith
      have hlog : Real.log 2 ≤ Real.log (p : ℕ) := Real.log_le_log two_pos hp2
      rw [one_div_mul_eq_div, div_div, div_le_div_iff₀ hp0 (mul_pos hp0 hlog2)]
      nlinarith
    · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp, mul_zero]

/-- A set of natural numbers containing every prime that does not divide a fixed nonzero integer
has `Σ 1 / p = ∞`. -/
theorem ack_not_summable_of_cofinite (S : Set ℕ) (B : ℤ) (hB : B ≠ 0)
    (hS : ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ B → p ∈ S) :
    ¬ Summable (fun p : Nat.Primes ↦ S.indicator (fun q : ℕ ↦ (1 : ℝ) / q) (p : ℕ)) := by
  intro h
  refine Nat.Primes.not_summable_one_div ((ack_summable_indicator_union_dvd S B hB h).congr
    fun p ↦ ?_)
  have hmem : (p : ℕ) ∈ S ∪ {q : ℕ | (q : ℤ) ∣ B} := by
    by_cases hd : ((p : ℕ) : ℤ) ∣ B
    · exact Set.mem_union_right _ hd
    · exact Set.mem_union_left _ (hS p p.prop hd)
  rw [Set.indicator_of_mem hmem]

end Ising3D
