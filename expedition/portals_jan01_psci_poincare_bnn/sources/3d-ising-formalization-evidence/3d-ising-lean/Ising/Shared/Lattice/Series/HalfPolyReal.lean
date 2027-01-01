import Ising.Shared.Lattice.Series.HTIdentity
import Ising.Shared.Lattice.Series.HtLogBridge
import Ising.Shared.Foundations.BondsDensity
import Ising.Shared.Lattice.Series.HalfSeriesMul

/-!
# The partition function of a box in terms of the even-subgraph polynomial in `tanh² K`
-/

namespace Ising3D

/-- The high-temperature identity with the even-subgraph polynomial in the variables
`tanh² K_d`. -/
theorem partitionFn_eq_halfPoly (L : Fin 3 → ℕ) (K : Fin 3 → ℝ) :
    partitionFn (box L) K 0 = 2 ^ (box L).card * (∏ b ∈ bonds (box L), Real.cosh (K b.2)) *
      MvPolynomial.aeval (fun d ↦ Real.tanh (K d) ^ 2) (halfPoly (bonds (box L))) := by
  rw [partitionFn_eq_htPolynomial, htPolynomial_eq_expand, MvPolynomial.aeval_expand]
  rfl

/-- At nonnegative arguments the even-subgraph polynomial is at least `1`. -/
theorem one_le_aeval_halfPoly (G : Finset Bond) (t : Fin 3 → ℝ) (ht : ∀ d, 0 ≤ t d) :
    1 ≤ MvPolynomial.aeval t (halfPoly G) := by
  rw [halfPoly, map_sum]
  have h := Finset.single_le_sum (f := fun E : Finset Bond ↦
      MvPolynomial.aeval t (MvPolynomial.monomial (halfMonomial E) (1 : ℤ)))
    (fun E _ ↦ ?_) (empty_mem_evenSubsets G)
  · simpa [halfMonomial_empty] using h
  · rw [MvPolynomial.aeval_monomial, map_one, one_mul]
    exact Finset.prod_nonneg fun d _ ↦ pow_nonneg (ht d) _

/-- The product of `cosh K` over the bonds of a box, direction by direction. -/
theorem prod_cosh_bonds_box (L : Fin 3 → ℕ) (K : Fin 3 → ℝ) :
    ∏ b ∈ bonds (box L), Real.cosh (K b.2) =
      ∏ d, Real.cosh (K d) ^ (∏ i, (L i - if i = d then 1 else 0)) := by
  rw [bonds, Finset.prod_filter, Finset.prod_product_right]
  refine Finset.prod_congr rfl fun d _ ↦ ?_
  rw [← Finset.prod_filter]
  dsimp only
  rw [Finset.prod_const, filter_box_add_unitVec, card_box_eq_prod]

end Ising3D
