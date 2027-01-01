import Ising.Shared.Lattice.Currents.SourceDefs
import Ising.Shared.Lattice.Graphs.EvenDirCount
import Ising.Shared.Arithmetic.Integrality.EulerIntegral

/-!
# The isotropic polynomial `isoPoly G`: evaluation, degree, and the renamed logarithm
-/

open scoped Polynomial

namespace Ising3D

/-- The direction counts of a bond set add up to its number of bonds. -/
theorem isoPoly_sum_dirCount (E : Finset Bond) : ∑ d, dirCount E d = E.card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun b : Bond ↦ b.2) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  rfl

/-- For an even bond set, the half direction counts add up to half the number of bonds. -/
theorem isoPoly_sum_dirCount_div_two {E : Finset Bond} (hE : IsEvenSet E) :
    ∑ d, dirCount E d / 2 = E.card / 2 := by
  rw [← isoPoly_sum_dirCount, Fin.sum_univ_three, Fin.sum_univ_three]
  obtain ⟨a, ha⟩ := even_dirCount E hE 0
  obtain ⟨b, hb⟩ := even_dirCount E hE 1
  obtain ⟨c, hc⟩ := even_dirCount E hE 2
  omega

/-- An even bond set has an even number of bonds. -/
theorem isoPoly_even_card {E : Finset Bond} (hE : IsEvenSet E) : Even E.card := by
  rw [← isoPoly_sum_dirCount]
  exact Finset.even_sum _ fun d _ ↦ even_dirCount E hE d

/-- A bond set has no odd-degree sites exactly when it is even. -/
theorem isoPoly_oddSites_eq_empty_iff (E : Finset Bond) : oddSites E = ∅ ↔ IsEvenSet E := by
  rw [oddSites, Finset.filter_eq_empty_iff]
  constructor
  · intro h x
    by_cases hx : x ∈ sitesOf E
    · exact Nat.not_odd_iff_even.mp (h hx)
    · by_contra hne
      exact hx (mem_sitesOf_of_bondDegree_ne_zero fun h0 ↦ hne (h0 ▸ Even.zero))
  · exact fun h x _ ↦ Nat.not_odd_iff_even.mpr (h x)

/-- The constant coefficient of `isoPoly G` is `1` (only `E = ∅` contributes). -/
theorem coeff_zero_isoPoly (G : Finset Bond) : (isoPoly G).coeff 0 = 1 := by
  rw [isoPoly, Polynomial.finsetSum_coeff, Finset.sum_eq_single ∅]
  · simp
  · intro E hE hne
    rw [Polynomial.coeff_X_pow, ite_eq_right]
    intro h
    obtain ⟨k, hk⟩ := isoPoly_even_card (mem_evenSubsets.mp hE).2
    exact hne (Finset.card_eq_zero.mp (by omega))
  · exact fun h ↦ absurd (empty_mem_evenSubsets G) h

/-- The degree of `isoPoly G` is at most the number of bonds. -/
theorem natDegree_isoPoly_le (G : Finset Bond) : (isoPoly G).natDegree ≤ G.card := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun E hE ↦ ?_
  rw [Polynomial.natDegree_X_pow]
  exact (Nat.div_le_self _ _).trans (Finset.card_le_card (mem_evenSubsets.mp hE).1)

/-- `isoPoly G` at `t = v²` is the even-subgraph sum `W_G^∅(v)`. -/
theorem eval₂_isoPoly_sq (G : Finset Bond) (v : ℂ) :
    Polynomial.eval₂ (Int.castRingHom ℂ) (v ^ 2) (isoPoly G) = sourceSum G ∅ v := by
  have hfilter : G.powerset.filter (fun E ↦ oddSites E = ∅) = evenSubsets G := by
    ext E
    rw [Finset.mem_filter, mem_evenSubsets, Finset.mem_powerset, isoPoly_oddSites_eq_empty_iff]
  rw [isoPoly, Polynomial.eval₂_finsetSum, sourceSum, hfilter]
  refine Finset.sum_congr rfl fun E hE ↦ ?_
  rw [Polynomial.eval₂_X_pow, ← pow_mul,
    Nat.mul_div_cancel' (even_iff_two_dvd.mp (isoPoly_even_card (mem_evenSubsets.mp hE).2))]

/-- Setting the three variables equal turns `halfSeries G` into `isoPoly G`. -/
theorem isoPoly_rename_halfSeries (G : Finset Bond) :
    (MvPowerSeries.rename (fun _ : Fin 3 ↦ ()) (halfSeries G) : PowerSeries ℚ) =
      (((isoPoly G).map (Int.castRingHom ℚ) : ℚ[X]) : PowerSeries ℚ) := by
  have h1 : halfSeries G =
      ∑ E ∈ evenSubsets G, MvPowerSeries.monomial (halfMonomial E) (1 : ℚ) := by
    rw [halfSeries, halfPoly, map_sum, ← MvPolynomial.coeToMvPowerSeries.ringHom_apply,
      map_sum]
    simp [MvPolynomial.coe_monomial]
  have h2 : (((isoPoly G).map (Int.castRingHom ℚ) : ℚ[X]) : PowerSeries ℚ) =
      ∑ E ∈ evenSubsets G, PowerSeries.X ^ (E.card / 2) := by
    rw [isoPoly, Polynomial.map_sum, ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
    simp
  rw [h1, h2, map_sum]
  refine Finset.sum_congr rfl fun E hE ↦ ?_
  have hm : Finsupp.mapDomain (fun _ : Fin 3 ↦ ()) (halfMonomial E) =
      Finsupp.single () (E.card / 2) := by
    ext
    change _ = Finsupp.single () (E.card / 2) ()
    rw [Finsupp.single_eq_same, ← isoPoly_sum_dirCount_div_two (mem_evenSubsets.mp hE).2]
    have hu : ∀ x : Unit →₀ ℕ, x.degree = x () := fun x ↦ by simp [Finsupp.degree_eq_sum]
    rw [← hu, Finsupp.degree_mapDomain, Finsupp.degree_eq_sum]
    simp [halfMonomial]
  rw [MvPowerSeries.rename_monomial, PowerSeries.X_pow_eq, hm]
  rfl

/-- Setting the three variables equal turns `logSeries G` into the formal logarithm of
`isoPoly G`. -/
theorem rename_logSeries (G : Finset Bond) :
    (MvPowerSeries.rename (fun _ : Fin 3 ↦ ()) (logSeries G) : PowerSeries ℚ) =
      (PowerSeries.log ℚ).subst
        ((((isoPoly G).map (Int.castRingHom ℚ) : ℚ[X]) : PowerSeries ℚ) - 1) := by
  rw [logSeries, rename_subst_powerSeries _ (PowerSeries.HasSubst.of_constantCoeff_zero
    (by rw [map_sub, constantCoeff_halfSeries, map_one, sub_self])), map_sub, map_one,
    isoPoly_rename_halfSeries]

end Ising3D
