import Ising.Shared.Lattice.Series.HTIdentity
import Ising.Shared.Lattice.Currents.SourceDefs
import Ising.Shared.Lattice.Series.HtLogBridge
import Ising.Shared.Pressure.Convergence.IsoPolyBridge

/-!
# The isotropic high-temperature identity in terms of `isoPoly`
-/

namespace Ising3D

/-- For equal couplings, `Z_B = 2^N (cosh K)^{|bonds|} · isoPoly(tanh² K)`. -/
theorem partitionFn_iso_eq (L : Fin 3 → ℕ) (K : ℝ) :
    partitionFn (box L) (fun _ ↦ K) 0 =
      2 ^ (box L).card * Real.cosh K ^ (bonds (box L)).card *
        Polynomial.eval₂ (Int.castRingHom ℝ) (Real.tanh K ^ 2) (isoPoly (bonds (box L))) := by
  rw [partitionFn_eq_htPolynomial L (fun _ ↦ K), Finset.prod_const]
  congr 1
  rw [htPolynomial, map_sum, isoPoly, Polynomial.eval₂_finsetSum,
    evenSubgraphs_eq_evenSubsets]
  refine Finset.sum_congr rfl fun E hE ↦ ?_
  rw [map_prod, Polynomial.eval₂_X_pow, ← pow_mul,
    Nat.mul_div_cancel' (even_iff_two_dvd.mp (isoPoly_even_card (mem_evenSubsets.mp hE).2))]
  simp only [MvPolynomial.aeval_X, Finset.prod_const]

end Ising3D
