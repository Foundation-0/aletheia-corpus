/- Reading edition
Shows surjective maps from bases of matching dimension are bijective, factors split
integer polynomials into linear factors, and places bounded height elements in bounded
rational coordinate sets.
-/

import Mathlib.Algebra.Polynomial.OfFn
import P.ExplicitBounds.N.NumberFieldBasisCoordinateBounds
import P.ExplicitBounds.H.HeightsDiscriminantsAndPrimitiveElements
import P.Periods.S.SubstitutionActionsAndBoundedRoots

open ArithBounds.IsArithmeticSubgroup ArithBounds.EffectiveBounds ArithBounds.NumberFieldHeights3
namespace Reduction24.PeriodEncodingEnumeration

open Finset Polynomial IntermediateField Filter

theorem bijective_of_surjective_of_finrank_eq {R L : Type} [CommRing R] [Algebra ℚ R] [Field L] [NumberField L] {m : ℕ}
    (b : Module.Basis (Fin m) ℚ R) {ψ : R →ₐ[ℚ] L} (h : Function.Surjective ψ)
      (e : m = Module.finrank ℚ L) :
    Function.Bijective ψ :=
  have := Module.Finite.of_basis b
  ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := ψ.toLinearMap)
    (by rwa [Module.finrank_eq_card_basis b, Fintype.card_fin])).2 h, h⟩

theorem eval_eq_prod_of_splits {L : Type} [Field L] [Algebra ℚ L] {d : ℕ} {P : Fin (d + 1) →
    ℤ} (P₀ : P (Fin.last d) ≠ 0)
    (h : ((ofFn (d + 1) fun i => (P i : ℚ)).map (algebraMap ℚ L)).Splits) :
    ∃ r : Fin d → L, ∀ x : L, ∑ i, P i * x ^ i.1 = P (Fin.last d) * ∏ i, (x - r i) := by
  have top : (ofFn (d + 1) fun i => (P i : ℚ)).coeff d = P (Fin.last d) :=
    ofFn_coeff_eq_val_of_lt _ d.lt_succ_self
  have deg : (ofFn (d + 1) fun i => (P i : ℚ)).natDegree = d := natDegree_eq_of_le_of_coeff_ne_zero
    (Nat.lt_succ_iff.1 (ofFn_natDegree_lt le_add_self _)) (top ▸ Int.cast_ne_zero.2 P₀)
  obtain ⟨l, hl⟩ := Quot.exists_rep ((ofFn (d + 1) fun i => (P i : ℚ)).map (algebraMap ℚ L)).roots
  obtain rfl : l.length = d := by
    rw [← deg, ← natDegree_map (algebraMap ℚ L), h.natDegree_eq_card_roots, ← hl]; rfl
  refine ⟨l.get, fun x => ?_⟩
  have := h.eval_eq_prod_roots x
  rw [← hl, leadingCoeff_map, leadingCoeff, deg, top, ofFn_eq_sum_monomial] at this
  simpa [Polynomial.map_sum, eval_finsetSum, ← List.prod_ofFn, List.ofFn_getElem_eq_map] using this

variable {n : ℕ} {K : AlgebraicIntermediateField2} [NumberField K] {β : Module.Basis (Fin n) ℚ K} {T : Fin n →
    Matrix (Fin n) (Fin n) ℤ}
  (table : ∀ i j, β i * β j = ∑ k, T i k j • β k)
include table

theorem coords_mem_bounded_of_height {H : ℕ} {v : Fin n → ℚ} (h : IsHeightBounded2 H (∑ i, v i • β i : K)) :
    v ∈ PeriodAndCoordinateBounds.boundedRationalCoordinates T ((H + 1) ^ (3 * n)) := by
  obtain ⟨P, P₀, -, size, zero⟩ := h
  obtain ⟨d, d₀, le, int, conj⟩ := exists_denominator_of_small_root (z := ∑ i, v i • β i) P₀ size
    ((algebraMap K AlgebraicClosureRat).injective (((aeval_algebraMap_apply AlgebraicClosureRat _ P).symm.trans zero).trans
      (map_zero _).symm))
  refine PeriodAndCoordinateBounds.mem_coordinate_bounds_of_mul_height table ((mul_height_le_of_integral_mul d₀ (by exact_mod_cast H.succ_pos) (by
    exact_mod_cast le.trans H.le_succ)
    int conj).trans_eq ?_)
  rw [Module.finrank_eq_card_basis β, Fintype.card_fin, Nat.cast_pow]

end Reduction24.PeriodEncodingEnumeration
