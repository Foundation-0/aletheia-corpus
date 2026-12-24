/- Reading edition
Shows that linear relations among boundedly many rationally expressed functions on a plane
model are exactly the kernel of a square matrix whose entries have controlled iterated
size.
-/

module
public import P.Arithmetic.B.BoundedRationalExpressionClosure
public import P.Arithmetic.P.PolynomialDivisionSizeBounds
public import P.Arithmetic.P.PlaneModelsAndSeparatingParameters
import all P.Arithmetic.H.HeightControlledRationalLinearAlgebra

@[expose] public section

noncomputable section

namespace ArithmeticCore.FrobeniusProjectiveFiltration
open ArithmeticCore.V.Vojta NumberField Polynomial
open scoped Polynomial.Bivariate
open Matrix

variable {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [Algebra F K] {J : ℝ} {x y : K}
  {G : ℕ → ℕ} (hG : Good G) {i b : ℕ} {E : F[X][Y]}
  (hE : IsPlaneModel x y E) (hSizeLe29 : (scaledHeightSize F J).bivariatePolySize.size E ≤ G^[i] b)
include hG hE hSizeLe29

theorem IsPlaneModel.exists_small_matrix_for_relations {ι : Type*} [Fintype ι] {u : ι → K} (hι : Nat.card ι ≤ G^[i] b)
    (hu : ∀ a, HasBoundedRationalExpression2 F J x y (G^[i] b) (u a)) :
    ∃ (N : ℕ) (M : Matrix (Fin N × Fin N) ι F), (∀ k l, (scaledHeightSize F J).size (M k l) ≤ G^[i + 14] b) ∧
      ∀ c : ι → F, ∑ a, c a • u a = 0 ↔ M *ᵥ c = 0 := by
  classical
  obtain ⟨P, Q, hP, -, hPQSpec, hPQ⟩ := HasBoundedRationalExpression2.exists_common_denominator15 hG hι hu
  let R : ι → F[X][Y] := fun a => P a %ₘ E
  have hRs : ∀ a, (scaledHeightSize F J).bivariatePolySize.size (R a) ≤ G^[i + 10] b := fun a =>
    (scaledHeightSize F J).doubleCoverPoly.mod_by_monic_size_le hG (hP a) (hG.up hSizeLe29 (by omega))
  obtain ⟨B, hB⟩ := exists_uniform_coeff_index_bound R
  refine ⟨B, Matrix.of fun p a => ((R a).coeff p.1).coeff p.2, fun p a => ?_, fun c => ?_⟩
  · exact hG.up ((scaledHeightSize F J).size_coeff_le_iterate hG ((scaledHeightSize F J).doubleCoverPoly.size_coeff_le_iterate hG (hRs a) p.1) p.2) (by omega)
  have hURel : ∀ a, u a * aevalAeval x y Q = aevalAeval x y (R a) := fun a => by
    rw [hPQ a]
    conv_lhs => rw [← modByMonic_add_div (P a) E]
    rw [map_add, map_mul, hE.aeval_eq_zero, zero_mul, add_zero]
  set S := ∑ a, c a • R a with hS4
  have hS : (∑ a, c a • u a) * aevalAeval x y Q = aevalAeval x y S := by
    simp only [S, Finset.sum_mul, smul_mul_assoc, hURel, map_sum, map_smul]
  have hDegLt : S.degree < E.natDegree := by
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun a _ => ?_)
    refine (degree_smul_le _ _).trans_lt ?_
    rw [← degree_eq_natDegree hE.monic.ne_zero]
    exact degree_modByMonic_lt _ hE.monic
  have h1 : ∑ a, c a • u a = 0 ↔ S = 0 := by
    constructor
    · intro h0
      exact hE.eq_zero_of_degree_lt_of_eval_zero hDegLt (by rw [← hS, h0, zero_mul])
    · intro h0
      have h2 : (∑ a, c a • u a) * aevalAeval x y Q = 0 := by rw [hS, h0, map_zero]
      exact (mul_eq_zero.1 h2).resolve_right hPQSpec
  have hc : ∀ j k, (S.coeff j).coeff k = ∑ a, ((R a).coeff j).coeff k * c a := fun j k => by
    simp [S, finsetSum_coeff, mul_comm]
  rw [h1]
  constructor
  · intro h0
    funext p
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    rw [← hc, h0]
    simp
  · intro h0
    ext j k
    rw [hc]
    simp only [coeff_zero]
    by_cases hjk : j < B ∧ k < B
    · simpa [Matrix.mulVec, dotProduct] using congrFun h0 (⟨j, hjk.1⟩, ⟨k, hjk.2⟩)
    · refine Finset.sum_eq_zero fun a _ => ?_
      rw [show ((R a).coeff j).coeff k = 0 from by_contra fun hCoeffNe => hjk (hB _ _ _ hCoeffNe)]
      simp

end ArithmeticCore.FrobeniusProjectiveFiltration
