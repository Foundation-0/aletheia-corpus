/- Reading edition
Shows that reduction of numerators modulo the specialized equation commutes with ring
maps. It transfers independence and branch conditions between maps agreeing on vanishing
of small elements.
-/

module
public import P.Arithmetic.I.IteratedSizeBoundsForChartOperations
public import P.Arithmetic.S.StageIndexTransfersPolynomialFacts
public import P.Arithmetic.C.ChartAndBranchPolynomialNaturality

@[expose] public section

noncomputable section

open ArithmeticCore.V.Vojta Polynomial
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B] {ν : RingSize2 R} {π : R →+* A} {ρ : R →+* B}
  {G : ℕ → ℕ} (hG : Good G) {i b : ℕ} {σ : RectangleRepresentation}

private theorem numerator_modByMonic_map {S : Type} [CommRing S] (f : R →+* S) (x : σ.ChartParameterIndex → R) (t : σ.coefficientSpace) :
    RectangleRepresentation.baseNumerator (fun l => f (x l)) t %ₘ RectangleRepresentation.baseEquation (fun l => f (x l)) =
      (RectangleRepresentation.baseNumerator x t %ₘ RectangleRepresentation.baseEquation x).map (mapRingHom f) := by
  simp only [RectangleRepresentation.baseNumerator, RectangleRepresentation.baseEquation]
  rw [RectangleRepresentation.coordinateNumerator_map, RectangleRepresentation.equation_map2, map_modByMonic _ (RectangleRepresentation.equation_monic x _)]

include hG

theorem BoundedKernelInclusion.transfer_independence_from_ratio (h : BoundedKernelInclusion ν (G^[i + 30] b) π ρ) (hσ : σ.PolynomialSizeBound (G^[i] b)) {x : σ.ChartParameterIndex → R}
    (hx : ∀ l, ν.size (x l) ≤ G^[i] b) {α : Type} [DecidableEq α] {d : ℕ} (hd : d ≤ G^[i] b) {e : α → σ.coefficientSpace}
    {L : α → BivariateCoeffIndex d → R} (hL : ∀ a q, ν.size (L a q) ≤ G^[i] b)
    (H : RectangleRepresentation.IsNumeratorRemainderDual (fun l => ρ (x l)) e fun a q => ρ (L a q)) :
    RectangleRepresentation.IsNumeratorRemainderDual (fun l => π (x l)) e fun a q => π (L a q) := by
  have hSizeBound : ∀ a, ν.bivariatePolySize.size (RectangleRepresentation.baseNumerator x (e a) %ₘ RectangleRepresentation.baseEquation x) ≤ G^[i + 18] b := fun a =>
    ν.doubleCoverPoly.mod_by_monic_size_le hG (hσ.size_coordinateNumerator_le hG hx _ _) (hσ.size_equation_le hG hx _)
  have H' := (h.dropUnit hG (i := i + 18 + 6) (by omega)).coefficient_pairing hG (hG.up hd (by omega))
    (fun a q => hG.up (hL a q) (by omega)) hSizeBound (by simpa only [RectangleRepresentation.IsNumeratorRemainderDual, numerator_modByMonic_map] using H)
  simpa only [RectangleRepresentation.IsNumeratorRemainderDual, numerator_modByMonic_map] using H'

theorem BoundedKernelInclusion.transfer_pair_relation (h : BoundedKernelInclusion ν (G^[i + 40] b) π ρ) (hσ : σ.PolynomialSizeBound (G^[i] b)) {β : BranchSetup σ}
    (hβ : β.PolynomialSizeBound (G^[i] b)) {x : σ.ChartParameterIndex → R} (hx : ∀ l, ν.size (x l) ≤ G^[i] b) {y : β.BranchParameterIndex → R}
    (hy : ∀ l, ν.size (y l) ≤ G^[i] b) (H : BranchSetup.BranchParameterConditions (fun l => ρ (y l)) fun l => ρ (x l)) :
    BranchSetup.BranchParameterConditions (fun l => π (y l)) fun l => π (x l) := by
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := H
  have hm := RectangleRepresentation.equation_monic x σ.baseChart
  have hP : ν.bivariatePolySize.size (RectangleRepresentation.baseEquation x) ≤ G^[i + 10] b := hσ.size_equation_le hG hx _
  have hN : ∀ t, ν.bivariatePolySize.size (RectangleRepresentation.baseNumerator x t) ≤ G^[i + 10] b := hσ.size_coordinateNumerator_le hG hx _
  have hp := hβ.size_branchPolynomial_le hG hy
  have hF : ∀ k, ν.bivariatePolySize.size (C (BranchSetup.branchPolynomial y - C (BranchSetup.branchValue y k))) ≤ G^[i + 6] b :=
    fun k => ν.doubleCoverPoly.polySize_C_le_iterate hG (ν.doubleCoverPoly.scheme_sub_le_sum_pair hG hp (ν.polySize_C_le_iterate hG (hG.up (hy _) (by omega))))
  have hr : (Finset.univ : Finset (Fin β.r)).card ≤ G^[i + 6] b := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact hG.up hβ.values (by omega)
  have hde : β.d ≤ G^[i + 3] b := hG.up hβ.degree (by omega)
  have hpd : σ.chartDegree2 * β.d ≤ G^[i + 4] b := hG.val_prod_le_add (hσ.plane_degree_le_iterate hG) hde
  refine ⟨⟨?_, fun k e => ?_, fun k => ?_⟩, fun k l hKL => ?_⟩
  · have hE : ν.bivariatePolySize.size ((∏ k, C (BranchSetup.branchPolynomial y - C (BranchSetup.branchValue y k))) *
        RectangleRepresentation.baseNumerator x (σ.s σ.baseChart 0) ^ β.m - RectangleRepresentation.baseNumerator x β.eta *
        (C (derivative (BranchSetup.branchPolynomial y)) * derivative (RectangleRepresentation.baseEquation x) ^ σ.chartDegree2)) ≤
        G^[i + 18] b := by
      refine ν.bivariatePolySize.scheme_sub_le_sum_pair hG (hG.up (ν.bivariatePolySize.val_prod_le_add hG (hG.up (ν.bivariatePolySize.size_prod_le_iterate hG hr fun k _ => hF k) (by omega))
        (ν.bivariatePolySize.twice_pow_le hG (hN _) (hG.up hβ.eta (by omega)))) (by omega)) (ν.bivariatePolySize.val_prod_le_add hG
        (hG.up (hN _) (by omega)) (ν.bivariatePolySize.val_prod_le_add hG (hG.up (ν.doubleCoverPoly.polySize_C_le_iterate hG (ν.size_derivative_le_iterate hG hp)) (by omega))
        (ν.bivariatePolySize.twice_pow_le hG (ν.doubleCoverPoly.size_derivative_le_iterate hG hP) (hG.up (hσ.plane_degree_le_iterate hG) (by omega)))))
    have hd := (h.dropUnit hG (i := i + 18 + 10) (by omega)).bivariate_dvd_map_of_monic hG hm (hG.up hP (by omega)) hE
      (by simpa only [RectangleRepresentation.baseEquation, RectangleRepresentation.baseNumerator, RectangleRepresentation.equation_map2, RectangleRepresentation.coordinateNumerator_map,
        BranchSetup.branchPolynomial_map, BranchSetup.branchValue, Polynomial.map_sub, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_prod, Polynomial.map_sum, Polynomial.map_add, Polynomial.map_C,
        coe_mapRingHom, derivative_map] using h1)
    simpa only [RectangleRepresentation.baseEquation, RectangleRepresentation.baseNumerator, RectangleRepresentation.equation_map2, RectangleRepresentation.coordinateNumerator_map,
        BranchSetup.branchPolynomial_map, BranchSetup.branchValue, Polynomial.map_sub, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_prod, Polynomial.map_sum, Polynomial.map_add, Polynomial.map_C,
        coe_mapRingHom, derivative_map] using hd
  · have he : e.val + 1 ≤ G^[i + 4] b := by have := e.isLt; omega
    have hE : ν.bivariatePolySize.size (C (BranchSetup.branchPolynomial y - C (BranchSetup.branchValue y k)) *
        RectangleRepresentation.baseNumerator x (β.bot k e) - RectangleRepresentation.baseNumerator x (β.top k e) * RectangleRepresentation.baseNumerator x β.eta ^ (e.val + 1)) ≤
        G^[i + 13] b := by
      refine ν.bivariatePolySize.scheme_sub_le_sum_pair hG (hG.up (ν.bivariatePolySize.val_prod_le_add hG (hG.up (hF k) (by omega)) (hN _)) (by omega))
        (ν.bivariatePolySize.val_prod_le_add hG (hG.up (hN _) (by omega)) (ν.bivariatePolySize.twice_pow_le hG (hN _) (hG.up he (by omega))))
    have hd := (h.dropUnit hG (i := i + 13 + 10) (by omega)).bivariate_dvd_map_of_monic hG hm (hG.up hP (by omega)) hE
      (by simpa only [RectangleRepresentation.baseEquation, RectangleRepresentation.baseNumerator, RectangleRepresentation.equation_map2, RectangleRepresentation.coordinateNumerator_map,
        BranchSetup.branchPolynomial_map, BranchSetup.branchValue,    Polynomial.map_sub, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_prod, Polynomial.map_sum, Polynomial.map_add, Polynomial.map_C,
        coe_mapRingHom, derivative_map] using h2 k e)
    simpa only [RectangleRepresentation.baseEquation, RectangleRepresentation.baseNumerator, RectangleRepresentation.equation_map2, RectangleRepresentation.coordinateNumerator_map,
        BranchSetup.branchPolynomial_map, BranchSetup.branchValue,    Polynomial.map_sub, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_prod, Polynomial.map_sum, Polynomial.map_add, Polynomial.map_C,
        coe_mapRingHom, derivative_map] using hd
  · have hc : (Finset.univ : Finset (Fin (σ.chartDegree2 * β.d))).card ≤ G^[i + 12] b := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact hG.up hpd (by omega)
    have hE : ν.bivariatePolySize.size (RectangleRepresentation.baseNumerator x (σ.s σ.baseChart 0) ^ β.M -
        (C (BranchSetup.branchPolynomial y - C (BranchSetup.branchValue y k)) * RectangleRepresentation.baseNumerator x (β.mid2 k) +
          ∑ e, RectangleRepresentation.baseNumerator x (β.inner2 k e) * (RectangleRepresentation.baseNumerator x (β.top k e) * RectangleRepresentation.baseNumerator x (β.bot k e)))) ≤
        G^[i + 15] b := by
      refine ν.bivariatePolySize.scheme_sub_le_sum_pair hG (hG.up (ν.bivariatePolySize.twice_pow_le hG (hN _) (hG.up hβ.hCoeffDvd2 (by omega))) (by omega))
        (ν.bivariatePolySize.val_add_le hG (hG.up (ν.bivariatePolySize.val_prod_le_add hG (hG.up (hF k) (by omega)) (hN _)) (by omega))
        (ν.bivariatePolySize.val_sum_le_log_card hG hc fun e _ => ν.bivariatePolySize.val_prod_le_add hG (hG.up (hN _) (by omega))
          (ν.bivariatePolySize.val_prod_le_add hG (hN _) (hN _))))
    have hd := (h.dropUnit hG (i := i + 15 + 10) (by omega)).bivariate_dvd_map_of_monic hG hm (hG.up hP (by omega)) hE
      (by simpa only [RectangleRepresentation.baseEquation, RectangleRepresentation.baseNumerator, RectangleRepresentation.equation_map2, RectangleRepresentation.coordinateNumerator_map,
        BranchSetup.branchPolynomial_map, BranchSetup.branchValue, Polynomial.map_sub, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_prod, Polynomial.map_sum, Polynomial.map_add, Polynomial.map_C,
        coe_mapRingHom, derivative_map] using h3 k)
    simpa only [RectangleRepresentation.baseEquation, RectangleRepresentation.baseNumerator, RectangleRepresentation.equation_map2, RectangleRepresentation.coordinateNumerator_map,
        BranchSetup.branchPolynomial_map, BranchSetup.branchValue, Polynomial.map_sub, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_prod, Polynomial.map_sum, Polynomial.map_add, Polynomial.map_C,
        coe_mapRingHom, derivative_map] using hd
  · have hz : ν.size ((y (.value k) - y (.value l)) * y (.inverse k l)) ≤ G^[i + 2] b :=
      ν.val_prod_le_add hG (ν.scheme_sub_le_sum_pair hG (hy _) (hy _)) (hG.up (hy _) (by omega))
    have hk := (h.dropUnit hG (i := i + 2 + 1) (by omega)).eq hG hz (ν.one_le_bound3 hG)
      (by rw [map_mul, map_sub, map_one]; exact h4 k l hKL)
    rw [map_mul, map_sub, map_one] at hk
    exact hk

end ArithmeticCore.FrobeniusProjectiveFiltration
