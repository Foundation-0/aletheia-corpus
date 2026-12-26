/- Reading edition
Combines a common denominator estimate and an auxiliary bound with finite dimensionality
over a transcendence basis to derive the stated rank estimate.
-/

module
public import P.Arithmetic.C.ClearedProductValuationExponent
public import P.Arithmetic.F.FiniteExtensionOverTranscendenceBasis
public import P.Arithmetic.T.TracePolynomialDimensionBound

@[expose] public section

namespace ArithmeticCore.Complete2

open BoundedFunctionsDimReduction in
theorem rank_bound_of_denominator_and_aux : BoundedFunctionsDimReduction := by
  intro hden hTracePoly k K ι _ _ _ _ _ n τ b hτ hfg
  have : FiniteDimensional (IntermediateField.adjoin k (Set.range τ)) K :=
    finite_dimensional_over_basis_adjoin hτ hfg
  set d := Module.finrank (IntermediateField.adjoin k (Set.range τ)) K
  let β := Module.finBasis (IntermediateField.adjoin k (Set.range τ)) K
  let b' : ι ⊕ Fin d ⊕ Unit → K := Sum.elim b (Sum.elim (fun a => (β a : K)) fun _ => 1)
  obtain ⟨q, c, hqNe, hqSpec⟩ := hden k K (ι ⊕ Fin d ⊕ Unit) n τ b' hτ
  have hq : IsValuativelyBounded k τ c (MvPolynomial.aeval τ q) := by
    simpa [b'] using hqSpec (Sum.inr (Sum.inr ()))
  have hqb : ∀ i, IsValuativelyBounded k τ c (MvPolynomial.aeval τ q * b i) := fun i => by
    simpa [b'] using hqSpec (Sum.inl i)
  have hBeta : ∀ a, IsValuativelyBounded k τ c (MvPolynomial.aeval τ q * β a) := fun a => by
    simpa [b'] using hqSpec (Sum.inr (Sum.inl a))
  have hs0 : MvPolynomial.aeval τ q ≠ 0 := fun h => hqNe (hτ.1.eq_zero_of_aeval_eq_zero q h)
  refine ⟨d * (c + 1) ^ n, fun e N f hf hfb => ?_⟩
  have hPow : ∀ j a, IsValuativelyBounded k τ (c * (e + 1))
      (MvPolynomial.aeval τ q ^ (e + 1) * f j * β a) := fun j a =>
    valuation_bound_cleared_product hq hqb (hBeta a) (hfb j)
  choose Q hQMem23 hTraceQ using fun j a => hTracePoly k K n (c * (e + 1)) τ _ hτ.1 (hPow j a)
  have hN := card_le_of_bounded_trace_polynomials β (pow_ne_zero (e + 1) hs0) hf Q hQMem23 hTraceQ
  calc N ≤ d * (c * (e + 1) + 1) ^ n := hN
    _ ≤ d * ((c + 1) * (e + 1)) ^ n := by
        gcongr
        nlinarith
    _ = d * (c + 1) ^ n * (e + 1) ^ n := by rw [mul_pow, mul_assoc]

end ArithmeticCore.Complete2
