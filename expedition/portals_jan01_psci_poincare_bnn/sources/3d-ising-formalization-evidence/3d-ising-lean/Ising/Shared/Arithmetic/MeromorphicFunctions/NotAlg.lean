import Ising.Shared.Arithmetic.MeromorphicFunctions.DifferentialAlgebra
import Ising.Shared.Arithmetic.MeromorphicFunctions.Series
import Ising.Shared.Theta.CharacteristicTwo.Final

/-!
# Stage M2 of Theorem 1.4: the germs are not algebraic over `ℂ(z)`

All four statements come from the non-D-finiteness of `G = E(z²)` (Theorem 1.2,
`modTwo_ising_not_isDFinite_closed`):

* `G` algebraic would make `G` D-finite (`artMer_isDFinite_of_isAlgebraic`);
* `H` algebraic would make `G` D-finite, since `G' = H G` (`artMer_isDFinite_of_derivative_eq_mul`);
* `F` algebraic would make `H = F'` algebraic (`artMer_isAlgebraic_derivative`);
* `P - log 2` algebraic would make `(P - log 2)' = 3z/(1 - z²) + H` algebraic, hence `H`.

This replaces the article's appeal to Theorem 1.3 for `H` by the repair of the referee report
(Theorem 1.4 then depends only on Theorem 1.2 and Proposition 9.3).
-/

noncomputable section

open PowerSeries Filter Topology
open scoped Polynomial

namespace Ising3D

/-- `(P - log 2)' = 3z · Σ_{n even} zⁿ + H`, i.e. `(P - log 2)' = 3z/(1 - z²) + H`. -/
theorem artMer_derivative_P :
    PowerSeries.derivative (artMerP - C (Real.log 2 : ℂ)) = 3 * X * artMerGeomEven + artMerH := by
  have hP : artMerP - C (Real.log 2 : ℂ) =
      mk (fun n ↦ if n ≠ 0 ∧ Even n then (3 / n : ℂ) else 0) + artMerF := by
    rw [artMerP]
    ring
  have hmk : PowerSeries.derivative (mk (fun n ↦ if n ≠ 0 ∧ Even n then (3 / n : ℂ) else 0)) =
      3 * X * artMerGeomEven := by
    ext n
    rw [coeff_derivative, coeff_mk, mul_assoc, show (3 : ℂ⟦X⟧) = C (3 : ℂ) from
      (map_ofNat C 3).symm, coeff_C_mul]
    rcases n with _ | m
    · simp
    · have hpar : Even (m + 1 + 1) ↔ Even m := by simp [Nat.even_add_one]
      have hm : ((m + 1 : ℕ) : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m + 1)
      rw [coeff_succ_X_mul, artMerGeomEven, coeff_mk]
      simp only [ne_eq, show ¬ (m + 1 + 1 = 0) by omega, not_false_eq_true, true_and, hpar]
      split_ifs
      · push_cast at hm ⊢
        field_simp
      · simp
  rw [hP, map_add, hmk]
  rfl

/-- The series `3z/(1 - z²) = 3z · Σ_{n even} zⁿ` is algebraic over `ℂ[z]`. -/
theorem artMer_isAlgebraic_three_X_geomEven :
    IsAlgebraic ℂ[X] (3 * X * artMerGeomEven : ℂ⟦X⟧) := by
  have hW0 : (1 - X ^ 2 : ℂ⟦X⟧) ≠ 0 := by
    intro h
    have := congrArg constantCoeff h
    simp at this
  have hW : IsAlgebraic ℂ[X] (1 - X ^ 2 : ℂ⟦X⟧) := by
    have h := isAlgebraic_algebraMap (R := ℂ[X]) (A := ℂ⟦X⟧) (1 - Polynomial.X ^ 2)
    rwa [artMer_algebraMap_eq_coe, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow,
      Polynomial.coe_X] at h
  have he : IsAlgebraic ℂ[X] artMerGeomEven :=
    IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero hW0) hW
      (by rw [artMer_one_sub_sq_mul_geomEven]; exact isAlgebraic_one)
  have h3X : IsAlgebraic ℂ[X] (3 * X : ℂ⟦X⟧) := by
    have h := isAlgebraic_algebraMap (R := ℂ[X]) (A := ℂ⟦X⟧) (3 * Polynomial.X)
    rwa [map_mul, map_ofNat, artMer_algebraMap_eq_coe, Polynomial.coe_X] at h
  exact h3X.mul he

/-- **Stage M2 (non-algebraicity over `ℂ(z)`).** `G` and `H` from the non-D-finiteness of `G`
(Theorem 1.2), since an algebraic `G` or an algebraic `H = G'/G` would make `G` D-finite; `F` and
`P - log 2` because their derivatives `H` and `3z/(1 - z²) + H` would be algebraic. -/
theorem artMer_not_algebraic :
    ¬ IsAlgebraic ℂ[X] artMerF ∧ ¬ IsAlgebraic ℂ[X] artMerH ∧
      ¬ IsAlgebraic ℂ[X] artMerG ∧ ¬ IsAlgebraic ℂ[X] (artMerP - C (Real.log 2 : ℂ)) := by
  obtain ⟨E, -, hE, -, hGnd, -⟩ := modTwo_ising_not_isDFinite_closed
  have hG : ¬ IsDFinite artMerG := by rwa [artMer_G_eq E hE]
  have hGalg : ¬ IsAlgebraic ℂ[X] artMerG := fun h ↦
    hG (artMer_isDFinite_of_isAlgebraic _ h)
  have hHalg : ¬ IsAlgebraic ℂ[X] artMerH := fun h ↦
    hG (artMer_isDFinite_of_derivative_eq_mul _ _ h artMer_derivative_G)
  have hFalg : ¬ IsAlgebraic ℂ[X] artMerF := fun h ↦
    hHalg (artMer_isAlgebraic_derivative _ h)
  refine ⟨hFalg, hHalg, hGalg, fun h ↦ hHalg ?_⟩
  have h1 := (artMer_isAlgebraic_derivative _ h).sub artMer_isAlgebraic_three_X_geomEven
  rwa [artMer_derivative_P, add_sub_cancel_left] at h1

end Ising3D
