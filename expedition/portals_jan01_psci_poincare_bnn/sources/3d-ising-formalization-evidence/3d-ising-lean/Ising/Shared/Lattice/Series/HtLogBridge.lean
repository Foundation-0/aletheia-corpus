import Ising.Shared.Lattice.Clusters.ClusterDefs
import Ising.Shared.Lattice.Graphs.EvenDirCount

/-!
# `log Z^{HT}` in the variables `x, y, z` versus `q = x², u = y², v = z²`
-/

namespace Ising3D

/-- For a set of bonds of `Λ`, having even degree at every site of `Λ` is the same as being an
even bond set: a site outside `Λ` meets no bond of `Λ`. -/
theorem forall_even_bondDegree_iff {Λ : Finset Site} {E : Finset Bond} (hE : E ⊆ bonds Λ) :
    (∀ x ∈ Λ, Even (bondDegree E x)) ↔ IsEvenSet E := by
  refine ⟨fun h x ↦ ?_, fun h x _ ↦ h x⟩
  by_cases hx : x ∈ Λ
  · exact h x hx
  · have h0 : bondDegree E x = 0 := by
      rw [bondDegree, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro b hb
      have hb' := hE hb
      simp only [bonds, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hb'
      rintro (h1 | h1)
      · exact hx (h1 ▸ hb'.1)
      · exact hx (h1 ▸ hb'.2)
    exact ⟨0, h0⟩

/-- The even subgraphs of `Λ` are exactly the even subsets of its bonds. -/
theorem evenSubgraphs_eq_evenSubsets (Λ : Finset Site) :
    evenSubgraphs Λ = evenSubsets (bonds Λ) := by
  ext E
  simp only [evenSubgraphs, evenSubsets, Finset.mem_filter, Finset.mem_powerset]
  exact and_congr_right forall_even_bondDegree_iff

/-- Over an even bond set `E`, the product of the direction variables is the monomial
`2 • halfMonomial E`. -/
theorem prod_X_eq_monomial {R : Type*} [CommSemiring R] (E : Finset Bond) (hE : IsEvenSet E) :
    ∏ b ∈ E, (MvPolynomial.X b.2 : MvPolynomial (Fin 3) R) =
      MvPolynomial.monomial (2 • halfMonomial E) 1 := by
  have h : ∑ b ∈ E, Finsupp.single b.2 1 = 2 • halfMonomial E := by
    ext d
    rw [Finsupp.finsetSum_apply, Finsupp.smul_apply, halfMonomial,
      Finsupp.equivFunOnFinite_symm_apply_apply, smul_eq_mul,
      Nat.two_mul_div_two_of_even (even_dirCount E hE d), dirCount, Finset.card_filter]
    exact Finset.sum_congr rfl fun b _ ↦ by simp [Finsupp.single_apply]
  rw [← h, MvPolynomial.monomial_sum_one]
  rfl

/-- The high-temperature polynomial of `Λ` is the `2`-expansion of the half-degree generating
polynomial of the bonds of `Λ`. -/
theorem htPolynomial_eq_expand (Λ : Finset Site) :
    htPolynomial Λ = MvPolynomial.expand 2 (halfPoly (bonds Λ)) := by
  rw [htPolynomial, halfPoly, map_sum, evenSubgraphs_eq_evenSubsets]
  refine Finset.sum_congr rfl fun E hE ↦ ?_
  rw [MvPolynomial.expand_monomial]
  simp only [evenSubsets, Finset.mem_filter] at hE
  exact prod_X_eq_monomial E hE.2

/-- The constant coefficient of the high-temperature polynomial is `1`: only the empty even
subgraph contributes. -/
theorem constantCoeff_htPolynomial (Λ : Finset Site) :
    MvPolynomial.constantCoeff (htPolynomial Λ) = 1 := by
  rw [htPolynomial, map_sum, Finset.sum_eq_single ∅]
  · simp
  · intro E _ hE
    obtain ⟨b, hb⟩ := Finset.ne_empty_iff_nonempty.mp hE
    rw [map_prod]
    exact Finset.prod_eq_zero hb (MvPolynomial.constantCoeff_X ℤ b.2)
  · intro h
    exact absurd (Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _,
      fun x _ ↦ ⟨0, by simp [bondDegree]⟩⟩) h

/-- The coefficient of `x^{2a} y^{2b} z^{2c}` in `log Z_Λ^{HT}` is the coefficient of
`q^a u^b v^c` in the logarithm of the half-degree generating series of the bonds of `Λ`. -/
theorem coeff_two_smul_htLog (Λ : Finset Site) (m : Fin 3 →₀ ℕ) :
    MvPowerSeries.coeff (2 • m) (htLog Λ) = MvPowerSeries.coeff m (logSeries (bonds Λ)) := by
  set Y : MvPowerSeries (Fin 3) ℚ := halfSeries (bonds Λ) - 1 with hY
  have hY₂ : ((MvPolynomial.map (Int.castRingHom ℚ) (htPolynomial Λ) :
      MvPolynomial (Fin 3) ℚ) : MvPowerSeries (Fin 3) ℚ) - 1 =
        MvPowerSeries.expand 2 two_ne_zero Y := by
    rw [hY, map_sub, map_one, halfSeries, MvPowerSeries.expand_eq_expand,
      ← MvPolynomial.map_expand, ← htPolynomial_eq_expand]
  have hc : MvPowerSeries.constantCoeff Y = 0 := by
    rw [← MvPowerSeries.constantCoeff_expand 2 two_ne_zero, ← hY₂, map_sub, map_one,
      ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe,
      ← MvPolynomial.constantCoeff_eq, MvPolynomial.constantCoeff_map,
      constantCoeff_htPolynomial, map_one, sub_self]
  have hs : PowerSeries.HasSubst Y := PowerSeries.HasSubst.of_constantCoeff_zero hc
  have key : MvPowerSeries.expand 2 two_ne_zero ((PowerSeries.log ℚ).subst Y) =
      (PowerSeries.log ℚ).subst (MvPowerSeries.expand 2 two_ne_zero Y) :=
    MvPowerSeries.expand_subst 2 two_ne_zero (PowerSeries.hasSubst_iff.mp hs)
  rw [htLog, hY₂, ← key, MvPowerSeries.coeff_expand_smul, logSeries]

end Ising3D
