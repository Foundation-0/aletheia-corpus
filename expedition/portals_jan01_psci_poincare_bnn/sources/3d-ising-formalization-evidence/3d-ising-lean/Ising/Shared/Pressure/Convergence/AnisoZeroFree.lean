import Ising.Shared.Lattice.Clusters.DobrushinZeroFree
import Ising.Shared.Lattice.Clusters.PolymerSumBound
import Ising.Shared.Lattice.Graphs.EvenDirCount
import Ising.Shared.Lattice.Series.HalfSeriesMul

/-!
# The even-subgraph polynomial has no zeros on the anisotropic polydisc
-/

namespace Ising3D

/-- The even-subgraph polynomial in the variables `q_d = v_d²` is the gas partition function. -/
theorem aeval_halfPoly_eq_gasZ (v : Fin 3 → ℂ) (Λ : Finset Site) :
    MvPolynomial.aeval (fun d ↦ v d ^ 2) (halfPoly (bonds Λ)) = gasZ v Λ := by
  rw [halfPoly, gasZ, map_sum]
  refine Finset.sum_congr rfl fun E hE ↦ ?_
  have hE' : IsEvenSet E := (mem_evenSubsets.mp hE).2
  rw [MvPolynomial.aeval_monomial, map_one, one_mul,
    Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _, bondWeight,
    ← Finset.prod_fiberwise E (fun b ↦ b.2)]
  refine Finset.prod_congr rfl fun d _ ↦ ?_
  rw [Finset.prod_congr rfl fun b hb ↦ congrArg v (Finset.mem_filter.mp hb).2,
    Finset.prod_const, halfMonomial, Finsupp.equivFunOnFinite_symm_apply_apply, ← pow_mul,
    Nat.two_mul_div_two_of_even (even_dirCount E hE' d), dirCount]

/-- **Zero-free polydisc.** For `|z_{σ 0}| ≤ 0.4489`, `|z_{σ 1}| ≤ 0.00063504` and
`|z_{σ 2}| ≤ 0.00018225` the even-subgraph polynomial of every region does not vanish. -/
theorem aeval_halfPoly_ne_zero (σ : Equiv.Perm (Fin 3)) (z : Fin 3 → ℂ)
    (h₀ : ‖z (σ 0)‖ ≤ 4489 / 10000) (h₁ : ‖z (σ 1)‖ ≤ 3969 / 6250000)
    (h₂ : ‖z (σ 2)‖ ≤ 729 / 4000000) (Λ : Finset Site) :
    MvPolynomial.aeval z (halfPoly (bonds Λ)) ≠ 0 := by
  set v : Fin 3 → ℂ := fun d ↦ z d ^ (2⁻¹ : ℂ)
  have hsq : ∀ d, v d ^ 2 = z d := fun d ↦ Complex.cpow_ofNat_inv_pow (z d) 2
  have hle : ∀ (d : Fin 3) (r : ℝ), 0 ≤ r → ‖z d‖ ≤ r ^ 2 → ‖v d‖ ≤ r := fun d r hr h ↦
    pow_le_pow_iff_left₀ (norm_nonneg _) hr two_ne_zero |>.mp (by rwa [← norm_pow, hsq])
  have hz : z = fun d ↦ v d ^ 2 := funext fun d ↦ (hsq d).symm
  rw [hz, aeval_halfPoly_eq_gasZ]
  exact gasZ_ne_zero_of_polymer_bound v (1 / 10) (by norm_num)
    (polymer_bound σ v (hle _ _ (by norm_num) (by norm_num; exact h₀))
      (hle _ _ (by norm_num) (by norm_num; exact h₁))
      (hle _ _ (by norm_num) (by norm_num; exact h₂))) Λ

end Ising3D
