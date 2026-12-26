/- Reading edition
Transfers an encoded row-schedule constant bounded by a base level to another schedule at
Ackermann level two, using special linear containment and a unit Jacobian minor
hypothesis.
-/

import P.SpecialPoints.G.GrowthBoundExistentials
import P.PureShimura.V.ValuativeIntegralityTransport

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.ModelValuationsAndHeights.H.SpanProof
open Matrix W
theorem row_schedule_bound_of_unit_jacobian {bound21 : ℕ} (hContainsSL : PureShimuraBounds2.ScaleAtLeast65536 bound21) (jac : existsUnitJacobianMinor) {n : ℕ} (cellsFromWires : ∃ c ≤ bound21, PureShimuraBounds2.Schedule.rowSchedule (fun h : SpanProductsTransfer => h n) c) :
    ∃ c ≤ PureShimuraBounds2.A 2 bound21, PureShimuraBounds2.Schedule.rowSchedule (fun h : crossIntegralityBound => h n) c := by
  obtain ⟨c, s₀, H⟩ := cellsFromWires
  replace H := fun D => H D
  refine ⟨3 * c + 1, PureShimuraBounds2.Setup6.ad hContainsSL (PureShimuraBounds2.Setup6.segmentProfile hContainsSL (PureShimuraBounds2.Setup6.constantLift hContainsSL (by decide)) s₀) (PureShimuraBounds2.Setup6.constantLift hContainsSL (by decide)), fun D D' r r' M M' w w' z z' Δ β β' lam hLam B N ν l m m' k k' b hb hNeTwo e e' a a' => ?_⟩
  by_cases l' : D'.n ≤ n
  swap
  · refine ⟨1, one_ne_zero, ⟨isIntegral_one, fun σ => ?_⟩, fun α h => (l' (h.2.1.trans_le l)).elim⟩
    rw [map_one, norm_one, ← Nat.cast_mul]
    exact Real.one_le_exp (by have := Real.log_natCast_nonneg (N * ν); positivity)
  have hDetPos : ∀ D : Datum2, 0 < (killingMatrix2 D.L ℤ).det.natAbs := fun D =>
    Int.natAbs_pos.2 (Int.cast_ne_zero.1 ((Int.cast_det _).trans_ne (L.killing_det_ne_zero (R := ℚ) D.mem)))
  have hStep : ∀ {D : Datum2} {r M w} {z : _ → Fin r → ℂ} {β lam}, logBalancedWordCount D M w z β lam ((Δ + 2) ^ (3 * c + 1)) B →
      logBalancedWordCount D M w z β lam ((Δ + 2) ^ c) B := fun ⟨a, b, S, s, t⟩ =>
    ⟨a, b, S, ⟨s.1, fun k q => s.2 k (q.trans (Nat.pow_le_pow_right (by omega) (by omega)))⟩, t⟩
  have L1 := mul_pos (pow_pos hb 2) (hDetPos D')
  have le := sum_pow_log_le_pow c b hb hNeTwo (hDetPos D) (hDetPos D') (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le k))
    (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le k'))
  obtain ⟨d, d0, hd, h⟩ := H D D' r r' M M' w w' z z' Δ β β' lam hLam B _ ν l l' m m' b L1 hNeTwo e e' (hStep a) (hStep a')
  obtain ⟨d', hdPrimeNe, hd', h'⟩ := H D' D r' r M' M w' w z' z Δ β' β hLam lam B _ ν l' l m' m b (mul_pos (pow_pos L1 2) (hDetPos D)) hNeTwo e' e
    (hStep a') (hStep a)
  refine ⟨d * d', mul_ne_zero d0 hdPrimeNe, isBoundedAlgebraic_mul2 hd hd' le, fun α i hAlpha c1 c2 => ?_⟩
  obtain ⟨α', i', hAlphaPrime, hRelSecond, hRelThird⟩ := exists_inverse_bounded_denominators i hAlpha L1
  obtain ⟨J, t⟩ := exists_shift_invariant_of_basis_change jac i hAlpha hb a.1 a'.1
  obtain ⟨J', t'⟩ := exists_shift_invariant_of_basis_change jac i' hAlphaPrime L1 a'.1 a.1
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (hLam ^ w / lam ^ w') e'.pos.2.2.2.1
  have hAux := ratio_field_galois_bound_comap c2 t'.on.1 t'.on.2
  simp only [reindex_rat_left_inverse hRelSecond] at hAux
  obtain ⟨φ, f, g⟩ := t.holomorphic.2.1
  exact ⟨fun y => ρ * J y ^ w, ⟨fun x => ρ * φ x ^ w, (f.pow w).const_mul ρ, fun y u => congrArg (ρ * · ^ w) (g y u)⟩,
    spanProducts_combine (J' := fun y => J' (reindexRat α y)) (h _ J t c1) (fun j => span_products_comap_mono (h' _ J' t' hAux j) le_rfl t.on.1 fun y _ => by rw [reindex_rat_left_inverse hRelThird])
      hd hd' le a.2.1 a'.2.1 hρ (jacobian_mul_inverse_eq_one t t' (reindex_rat_left_inverse hRelThird) e' a'.1)⟩
end PureShimura2.ModelValuationsAndHeights.H.SpanProof
