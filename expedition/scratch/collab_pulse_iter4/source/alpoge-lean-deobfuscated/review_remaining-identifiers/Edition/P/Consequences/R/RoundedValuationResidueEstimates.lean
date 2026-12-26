/- Reading edition
Defines valuation residue classes and rounded levels, then derives relative valuation
bounds and a quotient approximation from sufficiently precise congruences.
-/

module
public import P.Consequences.S.SumProductProofArchitecture
public import P.Consequences.V.ValuationSubgroupsAndResidues

@[expose] public section

noncomputable section
namespace ArithmeticResults.SumProduct2.RoundedValuationResidues
open Finset NumberField IsDedekindDomain ValuationSubgroups
open scoped Classical

variable {K : Type} [Field K] [NumberField K] (q : HeightOneSpectrum (𝓞 K))

def valuationResidueClass (q : HeightOneSpectrum (𝓞 K)) (k : ℤ) (x : K) : Set K := {y | y - x ∈ ValuationSubgroups.valuationSubgroup q k}

def ceilThird (Δ : ℕ) : ℤ := ((Δ : ℤ) + 2) / 3

def lift (Δ : ℕ) : ℤ := Δ - ceilThird Δ + 1

def roundedValuationLevel (q : HeightOneSpectrum (𝓞 K)) (m : K → ℤ) (Δ : ℕ) (c : K) : ℤ :=
  m c + ceilThird Δ * ((valuationOrder2 q c - m c) / ceilThird Δ)

theorem third_ceiling_pos {Δ : ℕ} (hΔ : 1 ≤ Δ) : 0 < ceilThird Δ := by
  unfold ceilThird; omega

theorem rounded_level_le_valuation (m : K → ℤ) {Δ : ℕ} (hΔ : 1 ≤ Δ) (c : K) : roundedValuationLevel q m Δ c ≤ valuationOrder2 q c := by
  have h := third_ceiling_pos hΔ
  unfold roundedValuationLevel
  have := Int.mul_ediv_add_emod (valuationOrder2 q c - m c) (ceilThird Δ)
  have := Int.emod_nonneg (valuationOrder2 q c - m c) h.ne'
  linarith

theorem valuation_lt_rounded_level_add_width (m : K → ℤ) {Δ : ℕ} (hΔ : 1 ≤ Δ) (c : K) : valuationOrder2 q c < roundedValuationLevel q m Δ c + ceilThird Δ := by
  have h := third_ceiling_pos hΔ
  unfold roundedValuationLevel
  have := Int.mul_ediv_add_emod (valuationOrder2 q c - m c) (ceilThird Δ)
  have := Int.emod_lt_of_pos (valuationOrder2 q c - m c) h
  linarith

theorem eq_or_relative_valuation_large (m : K → ℤ) {Δ : ℕ} (hΔ : 1 ≤ Δ) {c₀ c₁ : K} (h₀ : c₀ ≠ 0)
    (h : c₁ - c₀ ∈ valuationSubgroup q (lift Δ + roundedValuationLevel q m Δ c₀)) :
    c₀ = c₁ ∨ (Δ : ℤ) ≤ 3 * valuationOrder2 q (c₁ / c₀ - 1) := by
  by_cases he : c₁ = c₀
  · exact Or.inl he.symm
  right
  rcases h with h | h
  · exact absurd (sub_eq_zero.1 h) he
  have := valuation_order_div_sub_one_ge q h₀ he h
  have := valuation_lt_rounded_level_add_width q m hΔ c₀
  unfold lift ceilThird at *
  omega

theorem quotient_approx_sub_mem {t t₀ u₀ c : K} {n g e : ℤ} (ht : t ≠ 0) (hn : valuationOrder2 q t = n) (hg : 1 ≤ g)
    (hc : c ≠ 0) (he : e ≤ valuationOrder2 q c) (ht₀ : t₀ - t ∈ valuationSubgroup q (n + g))
    (hUPos : u₀ - t * c ∈ valuationSubgroup q (n + g + e)) : c - u₀ / t₀ ∈ valuationSubgroup q (g + e) := by
  have ht0NeZero : t₀ ≠ 0 := by
    intro h0
    rw [h0, zero_sub] at ht₀
    rcases ht₀ with h | h
    · exact ht (neg_eq_zero.1 h)
    · rw [valuation_neg] at h; omega
  have hValT0 : valuationOrder2 q t₀ = n := by
    by_cases hd : t₀ - t = 0
    · rw [sub_eq_zero.1 hd, hn]
    rcases ht₀ with h | h
    · exact absurd h hd
    have h1 : t₀ = (t₀ - t) + t := by ring
    have hle := min_valuation_order_le_add q hd ht (by rw [← h1]; exact ht0NeZero)
    rw [← h1] at hle
    have h2 : t = t₀ + -(t₀ - t) := by ring
    have hMinVal := min_valuation_order_le_add q ht0NeZero (neg_ne_zero.2 hd) (by rw [← h2]; exact ht)
    rw [← h2, valuation_neg] at hMinVal
    omega
  have hnum : c * t₀ - u₀ ∈ valuationSubgroup q (n + g + e) := by
    have h1 : c * t₀ - u₀ = (t₀ - t) * c - (u₀ - t * c) := by ring
    rw [h1]
    refine (valuationSubgroup q (n + g + e)).sub_mem ?_ hUPos
    exact valuation_subgroup_antitone q (by omega) (mul_mem_valuation_subgroup q ht₀ hc)
  have h2 : c - u₀ / t₀ = (c * t₀ - u₀) * t₀⁻¹ := by field_simp
  rw [h2]
  have := mul_mem_valuation_subgroup q hnum (inv_ne_zero ht0NeZero)
  rw [valuation_inv2, hValT0] at this
  exact valuation_subgroup_antitone q (by omega) this

end ArithmeticResults.SumProduct2.RoundedValuationResidues
