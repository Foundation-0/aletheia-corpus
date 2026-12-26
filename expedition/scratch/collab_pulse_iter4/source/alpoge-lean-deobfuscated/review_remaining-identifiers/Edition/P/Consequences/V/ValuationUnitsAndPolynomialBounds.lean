/- Reading edition
Applies the frame bound to X 1 − 1. Outside Q, order zero makes s and each tⱼ
units. On Q the local pair score becomes the positive part of the order of tⱼ − 1.
-/

module
public import P.Consequences.S.SumProductProofArchitecture

@[expose] public section

namespace ArithmeticResults.SumProduct2
open Finset NumberField IsDedekindDomain MvPolynomial ArithmeticCore.V.Vojta

private lemma valuation_eq_one_of_order_zero2 {K : Type} [Field K] [NumberField K] (p : HeightOneSpectrum (𝓞 K))
    {x : K} (hx : x ≠ 0) (h : valuationOrder2 p x = 0) : p.valuation K x = 1 := by
  have h0 : p.valuation K x ≠ 0 := by simpa using hx
  have hl : WithZero.log (p.valuation K x) = 0 := by
    unfold valuationOrder2 at h; omega
  rw [← WithZero.exp_log h0, hl, WithZero.exp_zero]

theorem unit_bound_from_frame_holds : UnitBoundFromFrame := by
  intro hB G hF g k hg K _ _ hK s t hs ht hex Q hQ
  have hf : Bounded2 g (X 1 - 1 : MvPolynomial (Fin 2) ℤ) := by
    have h1 := (hB (Fin 2) (Fin 2) 1 g 0 0).2.2.1 1
    have h2 := (hB (Fin 2) (Fin 2) 1 g 0 0).2.2.2.1 (-1) (by norm_num)
    have h3 := (hB (Fin 2) (Fin 2) 1 g (X 1) (C (-1))).2.2.2.2.2.1 h1 h2
    have h4 := (hB (Fin 2) (Fin 2) 2 g (X 1 + C (-1)) 0).1 (by omega) h3
    simpa [sub_eq_add_neg] using h4
  rcases hF g k (X 1 - 1) hg hf K hK s 1 t (by simp) (by simp) hs one_ne_zero
    (fun j => ⟨(ht j).1, (ht j).2, by simpa using (ht j).2⟩) with h | h
  · exact absurd h hex
  have hQ' : ∀ p ∉ Q, p.valuation K s = 1 ∧ ∀ j, p.valuation K (t j) = 1 := fun p hp =>
    ⟨valuation_eq_one_of_order_zero2 p hs (hQ p hp).1,
      fun j => valuation_eq_one_of_order_zero2 p (ht j).1 ((hQ p hp).2 j)⟩
  have hE := h Q hQ'
  have hc : ∀ (p : HeightOneSpectrum (𝓞 K)) j,
      ArithmeticResults.TorusEigenfunctions.localPairScore (p.valuation K) (t j) (1 * t j) = max 0 (valuationOrder2 p (t j - 1)) := by
    intro p j
    simp [ArithmeticResults.TorusEigenfunctions.localPairScore, max_self]
    rfl
  simp only [hc] at hE
  have hH : ArithmeticResults.TorusEigenfunctions.pairHeightBudget s 1 t =
      Height.logHeight₁ s + ∑ j, (Height.logHeight₁ (t j) + 2 * Height.logHeight₁ (t j - 1)) := by
    simp only [ArithmeticResults.TorusEigenfunctions.pairHeightBudget, Height.logHeight₁_one, one_mul, add_zero]
    congr 1; refine sum_congr rfl fun j _ => by ring
  rw [hH] at hE
  have hWeightedPrimeSumLe : ∀ p ∈ Q, ∑ j, (max 0 (valuationOrder2 p (t j - 1)) : ℝ) * logNorm2 p ≤
      ((∑ j, max 0 (valuationOrder2 p (t j - 1)) - if p.valuation K s ≠ 1 ∨ ∃ j, p.valuation K (t j) ≠ 1 ∨
        max 0 (valuationOrder2 p (t j - 1)) ≠ 0 then 1 else 0 : ℤ) : ℝ) * ArithmeticResults.TorusEigenfunctions.logNorm2 p + logNorm2 p := by
    intro p _
    have hn : (0 : ℝ) ≤ logNorm2 p := Real.log_natCast_nonneg _
    have hi : ((if p.valuation K s ≠ 1 ∨ ∃ j, p.valuation K (t j) ≠ 1 ∨
        max 0 (valuationOrder2 p (t j - 1)) ≠ 0 then 1 else 0 : ℤ) : ℝ) ≤ 1 := by split_ifs <;> norm_num
    have : ArithmeticResults.TorusEigenfunctions.logNorm2 p = logNorm2 p := rfl
    rw [this, ← sum_mul]; push_cast at hi ⊢; nlinarith
  calc ∑ p ∈ Q, ∑ j, (max 0 (valuationOrder2 p (t j - 1)) : ℝ) * logNorm2 p
      ≤ ∑ p ∈ Q, (((∑ j, max 0 (valuationOrder2 p (t j - 1)) - if p.valuation K s ≠ 1 ∨ ∃ j, p.valuation K (t j) ≠ 1 ∨
        max 0 (valuationOrder2 p (t j - 1)) ≠ 0 then 1 else 0 : ℤ) : ℝ) * ArithmeticResults.TorusEigenfunctions.logNorm2 p + logNorm2 p) :=
        sum_le_sum hWeightedPrimeSumLe
    _ ≤ _ := by rw [sum_add_distrib]; linarith

end ArithmeticResults.SumProduct2
