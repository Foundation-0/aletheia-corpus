/- Reading edition
Bounds traces of products of Lie structure matrices and determinants of bounded integer
matrices, then constructs rational projectors onto subspaces with bounded common
denominators.
-/

import P.SpecialPoints.B.BoundedAlgebraicArithmeticAndLargePrimes
import P.SpecialPoints.E.EffectiveLinearSyzygyDegreeBounds
import P.SpecialPoints.I.IntegerProjectionOntoRowSpan

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimuraBounds2.M
open PureShimura2 Matrix
variable {F : ℕ → ℕ} (g : MonotoneWithAckermannLowerBound F) {R n : ℕ}
include g
theorem abs_trace_mul_le {D : Datum2} (s : isBoundedDatum D R) (i j) : |(D.L.c i * D.L.c j).trace| ≤ F R := by
  have b : 65536 ≤ R := s.1
  have n : ((Finset.univ : Finset (Fin D.n)).card : ℤ) ≤ R := Int.ofNat_le.2 ((Finset.card_fin _).trans_le s.2.1.1)
  have t : ∀ (f : Fin D.n → ℤ) (x : ℤ), 0 ≤ x → (∀ a, |f a| ≤ x) → |∑ a, f a| ≤ R * x := fun f x o h => (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_card_nsmul _ _ x fun a _ => h a).trans ((nsmul_eq_mul _ x).trans_le (mul_le_mul_of_nonneg_right n o)))
  refine (t _ (R * (R * R)) (by positivity) fun a => t _ _ (by positivity) fun c => (abs_mul _ _).trans_le
    (mul_le_mul (s.2.1.2 _ _ _) (s.2.1.2 _ _ _) (abs_nonneg _) (Nat.cast_nonneg _))).trans (.trans (le_of_eq ?_) (Int.ofNat_le.2 (g.pow R (a := R) (c := 4))))
  push_cast; ring
theorem natAbs_det_le_of_entry_bound (b : ScaleAtLeast65536 R) (c : n ≤ R) {E : SquareMatrix n ℤ} (h : ∀ i j, |E i j| ≤ R) : E.det.natAbs ≤ F (F R) := by
  have := g.selectCoordinateBlock b
  have e := det_le (abv := .abs) h
  rw [Fintype.card_fin, AbsoluteValue.abs_apply, ← Int.natCast_natAbs, nsmul_eq_mul, ← Nat.cast_pow, ← Nat.cast_mul] at e
  exact (Int.ofNat_le.1 e).trans (g.mul (F R) (g.branchSelector R) (g.pow R))
theorem exists_bounded_denominator_projector (b : ScaleAtLeast65536 R) (c : n ≤ R) {U : RationalSubspace n} (h : LinearGroup.SpannedByBounded U R) : ∃ (P : SquareMatrix n ℚ) (d : ℕ) (P' : SquareMatrix n ℤ), (∀ x, P *ᵥ x ∈ U) ∧ (∀ x ∈ U, P *ᵥ x = x) ∧
    0 < d ∧ d ≤ F (F R) ∧ P'.map Int.cast = (d : ℚ) • P := by
  let E : Matrix {a : Vec2 n ℤ // matrixCentralizer a ∈ U ∧ ∀ i, |a i| ≤ R} (Fin n) ℤ := of fun a => a.1
  obtain ⟨r, l, f, k, z, e⟩ := LinearSystem.exists_minor_detecting_kernel (LinearSystem.rank_le_card_cols ((Fintype.card_fin n).trans_le c) E)
  obtain ⟨P, p, q⟩ := consequence_of_common_and_shared E f k e
  have d1 := natAbs_det_le_of_entry_bound g b l (E := E.submatrix f k) fun i j => (f i).2.2 _
  have d0 := Int.natAbs_pos.2 z
  generalize (E.submatrix f k).det.natAbs = d at q d0 d1
  have d2 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 d0.ne'
  refine ⟨(d : ℚ)⁻¹ • P.map Int.cast, d, P, fun x => ?_, fun x m => (Submodule.span_le (p := LinearMap.eqLocus
    (mulVecLin ((d : ℚ)⁻¹ • P.map (Int.cast : ℤ → ℚ))) .id)).2 ?_ (h m), d0, d1, (smul_inv_smul₀ d2 _).symm⟩
  · obtain ⟨c, p⟩ := p x
    rw [smul_mulVec, p]
    exact U.smul_mem _ (sum_mem fun j _ => U.smul_mem _ (f j).2.1)
  rintro _ ⟨m, a, rfl, t⟩
  exact (smul_mulVec _ _ _).trans ((inv_smul_eq_iff₀ d2).2 (q ⟨a, m, t⟩))

end PureShimuraBounds2.M
