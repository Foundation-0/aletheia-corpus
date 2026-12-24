/- Reading edition
Shows trace table data commute with ring homomorphisms and that compatibility and validity
of chart tables transfer from one specialization to another when bounded-size kernel
elements agree.
-/

module
public import P.Arithmetic.C.ChartBranchSizeBounds
public import P.Arithmetic.S.StageIndexTransfersPolynomialFacts
public import P.Arithmetic.S.ScaledTablesAndLineClassDescent
import all P.Arithmetic.E.EquationTraceTableBaseChange

@[expose] public section

noncomputable section

open ArithmeticCore.V.Vojta Polynomial
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

private theorem trace_table_map_comm {R S κ : Type} [CommRing R] [CommRing S] [Fintype κ] {N n m : ℕ}
    {L : PlaneCoordinateData κ R} (hm : 0 < m) (hGMonic2 : L.G.Monic) (hLPull : MonicOfDegree m L.π) (t : EquationTraceTable κ N R)
    (f : R →+* S) (γ : κ → Fin N) :
    (t.τ γ * L.D ^ (∑ c, L.wt c * γ c)).map f =
      (t.filtrationRingMap f).τ γ * (L.filtrationRingMap f).D ^ (∑ c, (L.filtrationRingMap f).wt c * γ c) ∧
    ((iteratedPolynomialTrace n m L.G L.π (∏ c, L.num c ^ (γ c : ℕ))).comp (C L.ρ * X + C L.b)).map f =
      (iteratedPolynomialTrace n m (L.filtrationRingMap f).G (L.filtrationRingMap f).π (∏ c, (L.filtrationRingMap f).num c ^ (γ c : ℕ))).comp
        (C (L.filtrationRingMap f).ρ * X + C (L.filtrationRingMap f).b) := by
  refine ⟨by simp only [Polynomial.map_mul, Polynomial.map_pow, EquationTraceTable.filtrationRingMap, PlaneCoordinateData.filtrationRingMap], ?_⟩
  have hP : (∏ c, (L.filtrationRingMap f).num c ^ (γ c : ℕ)) = (∏ c, L.num c ^ (γ c : ℕ)).map (mapRingHom f) := by
    simp only [Polynomial.map_prod, Polynomial.map_pow, PlaneCoordinateData.filtrationRingMap]
  rw [hP, show (L.filtrationRingMap f).G = L.G.map (mapRingHom f) from rfl, show (L.filtrationRingMap f).π = L.π.map f from rfl,
    iterated_polynomial_trace_map f hm hGMonic2 hLPull, Polynomial.map_comp]
  simp [PlaneCoordinateData.filtrationRingMap]


variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B] {ν : RingSize2 R} {π : R →+* A} {ρ : R →+* B}
  {G : ℕ → ℕ} (hG : Good G) {i b : ℕ}
include hG

theorem BoundedKernelInclusion.table_compatibility_transfer (h : BoundedKernelInclusion ν (G^[i + 50] b) π ρ) {κ : Type} [Fintype κ] {N n m : ℕ}
    (hκ : Nat.card κ ≤ G^[i] b) (hN : N ≤ G^[i] b) (hn : n ≤ G^[i] b) (hm : m ≤ G^[i] b) (hm₀ : 0 < m)
    {L : PlaneCoordinateData κ R} (hL : L.PolynomialSizeBound ν (G^[i] b)) (hGMonic2 : L.G.Monic) (hLPull : MonicOfDegree m L.π)
    {t : EquationTraceTable κ N R} (ht : t.PolynomialSizeBound ν (G^[i] b)) (H : (t.filtrationRingMap ρ).TableCompatibility (L.filtrationRingMap ρ) n m) :
    (t.filtrationRingMap π).TableCompatibility (L.filtrationRingMap π) n m := by
  have hnm : n * m ≤ G^[i + 1] b := hG.val_prod_le_add hn hm
  have hcp : ν.doubleCoverPoly.size L.coordPoly3 ≤ G^[i + 2] b := hL.size_coordinateSubstitution_le hG
  have hcard : (Finset.univ : Finset κ).card ≤ G^[i] b := hG.card_univ_le_iterate hκ
  refine ⟨fun c => ?_, fun c => ?_, fun γ => ?_⟩
  · exact ((h.dropUnit hG (i := i + 3) (by omega)).doubleCoverPoly hG (i := i + 2)).monicOfDegree_map hG (ht.eqn c) (H.monic c)
  · have hE : ν.bivariatePolySize.size (∑ j ∈ Finset.range (n * m + 1), C (((t.χ c).coeff j).comp L.coordPoly3) *
        L.num c ^ j * C (L.D.comp L.coordPoly3) ^ (L.wt c * (n * m - j))) ≤ G^[i + 10] b := by
      refine ν.bivariatePolySize.val_sum_le_log_card hG (i := i + 9) (hG.card_range_le_iterate (hG.up (hG.add_one_le_iterate_succ hnm) (by omega))) fun j hj => ?_
      have hj : j ≤ G^[i + 1] b := (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)).trans hnm
      have h1 : ν.bivariatePolySize.size (C (((t.χ c).coeff j).comp L.coordPoly3)) ≤ G^[i + 6] b :=
        ν.doubleCoverPoly.polySize_C_le_iterate hG (ν.bounded_comp hG (hG.up (ν.doubleCoverPoly.size_coeff_le_iterate hG (ht.eqn c) j) (by omega)) hcp)
      have h2 : ν.bivariatePolySize.size (L.num c ^ j) ≤ G^[i + 2] b := ν.bivariatePolySize.twice_pow_le hG (hG.up (hL.num c) (by omega)) hj
      have h3 : ν.bivariatePolySize.size (C (L.D.comp L.coordPoly3)) ≤ G^[i + 6] b :=
        ν.doubleCoverPoly.polySize_C_le_iterate hG (ν.bounded_comp hG (hG.up hL.denom (by omega)) hcp)
      have hw : L.wt c * (n * m - j) ≤ G^[i + 6] b :=
        hG.up (hG.val_prod_le_add (hG.up (hL.weight c) (by omega)) (hG.scheme_sub_le_sum_pair hnm)) (by omega)
      have h4 := ν.bivariatePolySize.twice_pow_le hG h3 hw
      have h5 := ν.bivariatePolySize.val_prod_le_add hG (i := i + 7) (hG.up h1 (by omega)) (hG.up h2 (by omega))
      exact ν.bivariatePolySize.val_prod_le_add hG (i := i + 8) (hG.up h5 (by omega)) (hG.up h4 (by omega))
    have hd := H.eqn c
    rw [← map_cleared_equation_sum] at hd
    rw [← map_cleared_equation_sum]
    exact (h.dropUnit hG (i := i + 20) (by omega)).bivariate_dvd_map_of_monic hG (i := i + 10) hGMonic2 (hG.up hL.equation2 (by omega)) hE hd
  · obtain ⟨h1, h2⟩ := trace_table_map_comm (n := n) hm₀ hGMonic2 hLPull t ρ γ
    obtain ⟨h3, h4⟩ := trace_table_map_comm (n := n) hm₀ hGMonic2 hLPull t π γ
    rw [← h3, ← h4]
    refine (h.dropUnit hG (i := i + 34) (by omega)).map_eq_of_bounded_poly_map_eq hG (i := i + 32) ?_ ?_ (by rw [h1, h2]; exact H.trace γ)
    · have he : ∑ c, L.wt c * (γ c : ℕ) ≤ G^[i + 2] b :=
        hG.val_sum_le_log_card (i := i + 1) (hG.up hcard (by omega)) fun c _ =>
          hG.val_prod_le_add (hL.weight c) ((γ c).2.le.trans hN)
      have hD := ν.doubleCoverPoly.twice_pow_le hG (hG.up hL.denom (by omega)) he
      exact hG.up (ν.doubleCoverPoly.val_prod_le_add hG (hG.up (ht.trace γ) (by omega)) hD) (by omega)
    · have hP : ν.bivariatePolySize.size (∏ c, L.num c ^ (γ c : ℕ)) ≤ G^[i + 2] b :=
        ν.bivariatePolySize.size_prod_le_iterate hG (i := i + 1) (hG.up hcard (by omega)) fun c _ =>
          ν.bivariatePolySize.twice_pow_le hG (hL.num c) ((γ c).2.le.trans hN)
      have hT := ν.bivariate_division_value_size_le hG (i := i + 2) (hG.up hn (by omega)) (hG.up hm (by omega))
        (hG.up hL.equation2 (by omega)) (hG.up hL.poly (by omega)) hP
      have hSizeLe : ν.doubleCoverPoly.size (C L.ρ * X + C L.b) ≤ G^[i + 28] b :=
        hG.up (ν.doubleCoverPoly.val_add_le hG (ν.doubleCoverPoly.val_prod_le_add hG (ν.polySize_C_le_iterate hG (hG.up hL.radius (by omega))) (ν.polySize_X_le_iterate hG (i := i)))
          (ν.polySize_C_le_iterate hG (hG.up hL.centre (by omega)))) (by omega)
      exact ν.bounded_comp hG hT hSizeLe

theorem BoundedKernelInclusion.valid_tables_transfer (h : BoundedKernelInclusion ν (G^[i + 80] b) π ρ) {s : WeightedBasisSetup} (hs : s.PolynomialSizeBound (G^[i] b)) {φ : Type}
    {c : LineSelection s φ} {u : ChartBranchData s R} (hu : u.PolynomialSizeBound ν (G^[i] b)) {t : ScaledChartTables s φ R}
    (ht : t.PolynomialSizeBound ν (G^[i] b)) (H : (t.filtrationRingMap ρ).Valid2 c (u.filtrationRingMap ρ)) :
    (t.filtrationRingMap π).Valid2 c (u.filtrationRingMap π) := by
  intro f η hη
  have hH := H f η hη
  have hScaleSize : ∀ c, ν.size (t.scale f c) ≤ G^[i] b := ht.scale f
  change ((t.table f η).filtrationRingMap ρ).TableCompatibility ((u.filtrationRingMap ρ).eventual_base_mem (fun c => ρ (t.scale f c)) η) _ _ at hH
  change ((t.table f η).filtrationRingMap π).TableCompatibility ((u.filtrationRingMap π).eventual_base_mem (fun c => π (t.scale f c)) η) _ _
  rw [ChartBranchData.line_data_map] at hH ⊢
  exact (h.dropUnit hG (i := i + 80) le_rfl).table_compatibility_transfer hG (i := i + 30)
    (hG.up (card_extended_basis_index_le_iterate hG hs.model.genus2) (by omega)) (hG.up (hs.traceExponentCount_le_iterate hG) (by omega))
    (hG.up (hs.model.plane_degree_le_iterate hG) (by omega)) (hG.up (hs.lineDegree_le_iterate hG η) (by omega)) (s.line_degree_pos η)
    ((hu.eventual_base_mem hG hs hScaleSize η).mono (hG.iterate_growth_le_tower (by omega) le_rfl)) (u.equation_monic_of_degree _).monic3
    (u.restrict_to_line_monic_of_degree η) ((ht.table f η).mono (hG.iterate_growth_le_tower (by omega) le_rfl)) hH

end ArithmeticCore.FrobeniusProjectiveFiltration
