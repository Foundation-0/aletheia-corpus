import Ising.Shared.Lattice.Series.TorusHtGraph
import Ising.Shared.Lattice.Graphs.LatticeGibbsBridge
import Ising.Shared.Arithmetic.Integrality.EulerIntegral
import Ising.Shared.Lattice.Coefficients.IsoMixedDifference
import Ising.Shared.Lattice.Clusters.ClusterDegree

/-!
# The even-subgraph series of a lattice region in one variable

For a finite region `Λ ⊂ ℤ³` the graph `latticeEdges Λ` has the even-subgraph series
`D_Λ(z) = Σ_E z^{|E|}`, the sum over the even bond sets `E ⊆ bonds Λ`
(`torusHtGraphSeries_latticeEdges`). Since an even bond set has an even number of bonds in each
direction, `D_Λ(z)` is the diagonal `q = u = v = z²` of the half-exponent series `halfSeries`,
and likewise for the logarithms (`torusHtGraphLog_latticeEdges`):
`log D_Λ(z) = (logSeries (bonds Λ))(z², z², z²)`.

Consequently the eight-box mixed difference of the coefficients of `log D_B(z)` is the
coefficient of the isotropic series `p(z²)` (`torusHt_mixedDifference_latticeEdges`).
-/

open PowerSeries

namespace Ising3D

/-- A lattice bond set is even iff its image in the graph of unordered pairs is even. -/
theorem torusHtIsEven_image_bond (E : Finset Bond) :
    torusHtIsEven (E.image fun b : Bond ↦ s(b.1, b.1 + unitVec b.2)) ↔ IsEvenSet E := by
  have hdeg : ∀ x : Site, ((E.image fun b : Bond ↦ s(b.1, b.1 + unitVec b.2)).filter
      (fun e ↦ x ∈ e)).card = bondDegree E x := by
    intro x
    rw [Finset.filter_image, Finset.card_image_of_injective _ bond_sym2_injective, bondDegree]
    congr 1
    refine Finset.filter_congr fun b _ ↦ ?_
    rw [Sym2.mem_iff]
    exact or_congr eq_comm eq_comm
  constructor
  · intro h x
    rw [← hdeg]
    exact h x
  · intro h x
    rw [hdeg]
    exact h x

/-- The even-subgraph series of the lattice graph of `Λ` is `Σ_E z^{|E|}` over the even bond
sets `E ⊆ bonds Λ`. -/
theorem torusHtGraphSeries_latticeEdges (Λ : Finset Site) :
    torusHtGraphSeries (latticeEdges Λ) =
      ∑ E ∈ evenSubsets (bonds Λ), (X : ℚ⟦X⟧) ^ E.card := by
  classical
  unfold torusHtGraphSeries latticeEdges evenSubsets
  rw [Finset.powerset_image, Finset.filter_image,
    Finset.sum_image (Finset.image_injective bond_sym2_injective).injOn]
  refine Finset.sum_congr (Finset.filter_congr fun E _ ↦ torusHtIsEven_image_bond E)
    fun E _ ↦ ?_
  rw [Finset.card_image_of_injective _ bond_sym2_injective]

/-- Identifying the three variables turns the exponent `m` into the exponent `|m|` of the single
variable. -/
theorem torusHt_mapDomain_unit (m : Fin 3 →₀ ℕ) :
    m.mapDomain (fun _ : Fin 3 ↦ ()) = Finsupp.single () m.degree := by
  have h := Finsupp.unique_single (m.mapDomain (fun _ : Fin 3 ↦ ()))
  have hd := Finsupp.degree_mapDomain (fun _ : Fin 3 ↦ ()) m
  rw [h, Finsupp.degree_single] at hd
  rw [h, hd]

/-- The diagonal `q = u = v = z²` of the half-exponent series of a bond set `G` is
`Σ_E z^{|E|}` over the even `E ⊆ G`. -/
theorem torusHt_expand_rename_halfSeries (G : Finset Bond) :
    MvPowerSeries.expand 2 two_ne_zero
        (MvPowerSeries.rename (fun _ : Fin 3 ↦ ()) (halfSeries G)) =
      ∑ E ∈ evenSubsets G, (X : ℚ⟦X⟧) ^ E.card := by
  have h1 : halfSeries G =
      ∑ E ∈ evenSubsets G, MvPowerSeries.monomial (halfMonomial E) (1 : ℚ) := by
    rw [halfSeries, halfPoly, map_sum, ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sum]
    refine Finset.sum_congr rfl fun E _ ↦ ?_
    rw [MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.map_monomial,
      MvPolynomial.coe_monomial, map_one]
  rw [h1, map_sum, map_sum]
  refine Finset.sum_congr rfl fun E hE ↦ ?_
  rw [MvPowerSeries.rename_monomial, torusHt_mapDomain_unit, MvPowerSeries.expand_monomial,
    PowerSeries.X_pow_eq, card_eq_two_mul_degree_halfMonomial E (mem_evenSubsets.1 hE).2,
    Finsupp.smul_single, smul_eq_mul]
  rfl

/-- The logarithm of the even-subgraph series of the lattice graph of `Λ` is the diagonal
`q = u = v = z²` of `logSeries (bonds Λ)`. -/
theorem torusHtGraphLog_latticeEdges (Λ : Finset Site) :
    torusHtGraphLog (latticeEdges Λ) =
      MvPowerSeries.expand 2 two_ne_zero
        (MvPowerSeries.rename (fun _ : Fin 3 ↦ ()) (logSeries (bonds Λ))) := by
  have hc : MvPowerSeries.constantCoeff (halfSeries (bonds Λ) - 1) = 0 := by
    simp [constantCoeff_halfSeries]
  have hs : PowerSeries.HasSubst (halfSeries (bonds Λ) - 1) :=
    HasSubst.of_constantCoeff_zero hc
  have hs' : PowerSeries.HasSubst
      (MvPowerSeries.rename (fun _ : Fin 3 ↦ ()) (halfSeries (bonds Λ) - 1)) :=
    HasSubst.of_constantCoeff_zero (by rw [MvPowerSeries.constantCoeff_rename, hc])
  have h1 : torusHtGraphSeries (latticeEdges Λ) - 1 =
      MvPowerSeries.expand 2 two_ne_zero
        (MvPowerSeries.rename (fun _ : Fin 3 ↦ ()) (halfSeries (bonds Λ) - 1)) := by
    rw [torusHtGraphSeries_latticeEdges, ← torusHt_expand_rename_halfSeries, map_sub, map_sub,
      map_one, map_one]
  rw [torusHtGraphLog, h1, logSeries, rename_subst_powerSeries _ hs]
  exact (PowerSeries.expand_subst 2 two_ne_zero hs' (log ℚ)).symm

/-- The coefficients of `log D_Λ(z)`: the coefficient of `z^{2n}` is the `n`-th coefficient of
the diagonal of `logSeries (bonds Λ)`, and the odd coefficients vanish. -/
theorem torusHt_coeff_graphLog_latticeEdges (Λ : Finset Site) (j : ℕ) :
    coeff j (torusHtGraphLog (latticeEdges Λ)) =
      if 2 ∣ j then coeff (j / 2)
        (MvPowerSeries.rename (fun _ : Fin 3 ↦ ()) (logSeries (bonds Λ)) : PowerSeries ℚ)
      else 0 := by
  rw [torusHtGraphLog_latticeEdges]
  exact PowerSeries.coeff_expand 2 two_ne_zero _

/-- **The bulk series as a mixed difference in one variable.** For `j < L` the eight-box mixed
difference of the coefficients of `z^j` in `log D_B(z)`, over the boxes `B` with sides
`L - ε_d`, is the coefficient of `z^j` in `p(z²)`. -/
theorem torusHt_mixedDifference_latticeEdges (L j : ℕ) (hj : j < L) :
    ∑ ε : Fin 3 → Fin 2, (-1 : ℚ) ^ (∑ d, (ε d : ℕ)) *
        coeff j (torusHtGraphLog (latticeEdges (box fun d ↦ L - (ε d : ℕ)))) =
      coeff j (PowerSeries.expand 2 two_ne_zero isotropicSeries) := by
  simp only [torusHt_coeff_graphLog_latticeEdges]
  rw [PowerSeries.coeff_expand]
  split_ifs with h
  · rw [coeff_isotropicSeries_eq_mixedDifference (j / 2) (fun _ ↦ L) (fun _ ↦ by omega)]
  · simp

end Ising3D
