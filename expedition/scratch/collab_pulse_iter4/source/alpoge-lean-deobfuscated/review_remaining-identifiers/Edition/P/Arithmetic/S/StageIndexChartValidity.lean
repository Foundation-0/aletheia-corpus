/- Reading edition
Shows that a stage-index relation between two ring homomorphisms at a sufficiently high
iterate transfers validity of chart branch data from one specialization to the other under
polynomial size bounds.
-/

module
public import P.Arithmetic.C.CoreRepresentationTransfer
public import P.Arithmetic.S.StageIndexTransferOfRelations
public import P.Arithmetic.C.ChartBranchSizeBounds
public import P.Arithmetic.C.ChartBranchDataFunctoriality
import all P.Arithmetic.C.ChartBranchDataFunctoriality

@[expose] public section

noncomputable section

open ArithmeticCore.V.Vojta Polynomial
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B] {ν : RingSize2 R} {π : R →+* A} {ρ : R →+* B}
  {G : ℕ → ℕ} (hG : Good G) {i b : ℕ} {s : WeightedBasisSetup}
include hG

private theorem BoundedKernelInclusion.transfer_mul_eq_one (h : BoundedKernelInclusion ν (G^[i + 2] b) π ρ) {u v : R} (hu : ν.size u ≤ G^[i] b)
    (hWitness : ν.size v ≤ G^[i] b) (H : ρ u * ρ v = 1) : π u * π v = 1 := by
  have hk := h.eq hG (i := i + 1) (ν.val_prod_le_add hG hu hWitness) (ν.one_le_bound3 hG) (by rw [map_mul, map_one]; exact H)
  rwa [map_mul, map_one] at hk

theorem BoundedKernelInclusion.valid_map_of_stageIndex (h : BoundedKernelInclusion ν (G^[i + 60] b) π ρ) (hs : s.PolynomialSizeBound (G^[i] b)) {t : ChartBranchData s R}
    (ht : t.PolynomialSizeBound ν (G^[i] b)) (H : (t.filtrationRingMap ρ).Valid2) : (t.filtrationRingMap π).Valid2 := by
  have hp := hs.model.plane_degree_le_iterate hG
  have hp2 : s.σ.chartDegree2 ^ 2 ≤ G^[i + 4] b := by
    rw [pow_two]
    exact hG.val_prod_le_add hp hp
  refine ⟨h.transfer_core hG hs.model ht.core H.core,
    (h.dropUnit hG (i := i + 40) (by omega)).transfer_pair_relation hG hs.model hs.branch ht.core ht.branch H.branch, fun k => ?_,
    (h.dropUnit hG (by omega)).transfer_mul_eq_one hG ht.U ht.invU H.mulInvU, (h.dropUnit hG (by omega)).transfer_mul_eq_one hG ht.q ht.scale33 H.mulInvQ,
    fun η => (h.dropUnit hG (i := i + 3) (by omega)).coeffProduct_eq_one_map hG (ht.numerator4 η) (ht.denom η) (H.nonzero η),
    fun η => ?_⟩
  · have hd : k.1 * s.σ.chartDegree2 ^ 2 ≤ G^[i + 6] b :=
      hG.val_prod_le_add (hG.up (index_le_iterate2 hG hs.model.genus2 k) (by omega)) (hG.up hp2 (by omega))
    exact (h.dropUnit hG (i := i + 6 + 30) (by omega)).transfer_independence_from_ratio hG (hs.model.mono (hG.iterate_growth_le_tower (by omega) le_rfl))
      (fun l => hG.up (ht.core l) (by omega)) hd (fun a q => hG.up (ht.left k a q) (by omega)) (H.independent k)
  · have hm := RectangleRepresentation.equation_monic t.core (s.lineChart η)
    have hP : ν.bivariatePolySize.size (t.equation2 (s.lineChart η)) ≤ G^[i + 19] b := hG.up (ht.size_equation_le hG hs _) (by omega)
    have hE : ν.bivariatePolySize.size (t.numer3 η * (derivative (t.equation2 (s.lineChart η)) ^ s.σ.chartDegree2 *
        C (derivative (t.linePolynomial2 η))) - C (C (t.lineScale η)) * t.auxiliaryNumerator2 η * C ((t.denom η).comp (t.coordPoly3 η))) ≤
        G^[i + 19] b := by
      have hD := ν.doubleCoverPoly.size_derivative_le_iterate hG (ht.size_equation_le hG hs (s.lineChart η))
      have hL := ν.doubleCoverPoly.polySize_C_le_iterate hG (ν.size_derivative_le_iterate hG (ht.size_restrictToLine_le hG hs η))
      have hK := ν.doubleCoverPoly.polySize_C_le_iterate hG (ν.bounded_comp hG (hG.up (ht.denom η) (by omega)) (ht.size_coordinateSubstitution_le hG hs η))
      have hR := ν.doubleCoverPoly.polySize_C_le_iterate hG (ν.polySize_C_le_iterate hG (ht.size_offset_le hG η))
      refine ν.bivariatePolySize.scheme_sub_le_sum_pair hG (hG.up (ν.bivariatePolySize.val_prod_le_add hG (hG.up (ht.numer3 η) (by omega))
        (ν.bivariatePolySize.val_prod_le_add hG (ν.bivariatePolySize.twice_pow_le hG hD (hG.up hp (by omega))) (hG.up hL (by omega)))) (by omega))
        (ν.bivariatePolySize.val_prod_le_add hG (ν.bivariatePolySize.val_prod_le_add hG (hG.up hR (by omega)) (ht.size_auxiliaryNumerator_le hG hs η)) (hG.up hK (by omega)))
    have hc := H.numer3 η
    rw [← ChartBranchData.map_deflated_fiber_relation, ChartBranchData.equation_map] at hc
    have hd := (h.dropUnit hG (i := i + 19 + 10) (by omega)).bivariate_dvd_map_of_monic hG hm hP hE hc
    rwa [ChartBranchData.map_deflated_fiber_relation, ← ChartBranchData.equation_map] at hd

end ArithmeticCore.FrobeniusProjectiveFiltration
