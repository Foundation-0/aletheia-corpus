/- Reading edition
Provides bookkeeping lemmas showing bounded complexity is preserved under sums and
products, under rational matrix actions, relating iterated bounds to the growth function,
and nonvanishing under height domination.
-/

import P.SpecialPoints.R.RationalIntertwinerTransport
import P.SpecialPoints.M.MonotonicityOfTorsionValueBounds
import P.SpecialPoints.A.AckermannIterationArithmetic
import P.SpecialPoints.C.CoreQuantitativeTheoremAssembly

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.ThetaCoordinateBounds.IntegralityBounds
open PureShimura2 Matrix Complex PureShimura2.L PureShimura2.SubdataAndModularForms.A PureShimura2.ModularFunctionBounds.logDisc Function
open W (isIrreducibleDatum AdmissibleExtension domainComplexDimension reindexRat)
open SubdataAndModularForms (queryKey coefficientSpace GradingRep ModelDimensionFormula)
open EntrywiseAnalyticAt (domainActionMatrix ProjectiveThetaImageInvariance)
open EntrywiseAnalyticAt.P (base_point_mem_domain arithmeticAction_mem_of_terms)
open Setup6 (standardProductBasis constantLift scale2 segmentProfile toPoint2)
variable {F : ℕ → ℕ} {R B a k : ℕ} {D D' : Datum2} {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {y : Vec2 D.n ℝ}

theorem factorial_mul_mem_int {σ τ : Type} {α : Matrix σ τ ℚ} (h : ReducedFourVertexData R α) (i j) : (R.factorial : ℚ) * α i j ∈ (⊥ : Subring ℚ) := by
  obtain ⟨k, e⟩ := Nat.dvd_factorial (α i j).den_pos
    ((K.everyAtom.algebraic_height_properties R (α i j) (K.EqualityExpansion.height_bound_map (Rat.castHom ℂ) (h i j))).2.2.2.2.2.2 _ rfl).1
  exact Subring.mem_bot.2 ⟨k * (α i j).num, by rw [e, Int.cast_mul, ← Rat.den_mul_eq_num]; push_cast; ring⟩
theorem weight_sum {K ι : Type} [Field K] [Fintype ι] {f : ι → K} (b : ScaleAtLeast65536 R) (c : Fintype.card ι ≤ R) (h : ∀ i, flagWeightsSatisfy R (f i)) :
    flagWeightsSatisfy (A 1 R) (∑ i, f i) := weight_mono4 (AlgebraicHeight.bounded_sum4 c fun i _ => h i) (AlgebraicHeight.iterate_le_A_one_of_large b)
theorem bounded_flag_weight_prod {K ι : Type} [Field K] [Fintype ι] {f : ι → K} (b : ScaleAtLeast65536 R) (c : Fintype.card ι ≤ R) (h : ∀ i, flagWeightsSatisfy R (f i)) :
    flagWeightsSatisfy (A 1 R) (∏ i, f i) := weight_mono4 (AlgebraicHeight.bounded_prod3 c fun i _ => h i) (AlgebraicHeight.iterate_le_A_one_of_large b)
theorem bounded_coords_map (b : ScaleAtLeast65536 R) (n : D.n ≤ R) (h : ReducedFourVertexData R α) (s : hasBoundedCoords ℝ R y) : hasBoundedCoords ℝ (A 2 R) (realMatrix α *ᵥ y) := fun j =>
  weight_sum (R := A 1 R) (Setup6.hundred_le_lam b) (standardProductBasis ((Fintype.card_fin _).trans_le n)) fun i => weight_mono4 (AlgebraicHeight.bounded_mul6
    (K.EqualityExpansion.height_bound_map (Rat.castHom ℝ) (h j.1 i)) (s (i, ())) (le_trans (by norm_num) b)) (AlgebraicHeight.iterate_le_A_one_of_large b)
theorem le_iter_ninety_nine_of_le_iter (g : MonotoneWithAckermannLowerBound F) {j : ℕ} (h : a ≤ A j (F (F (F B)))) (l : j ≤ 9 := by omega) : a ≤ hxPolar F B :=
  (h.trans (ack_iterate_mono_index2 l _)).trans ((g.le _).trans (ground_iterate_mono_index g (j := 4) (k := 99) (by omega) B))
theorem toF (g : MonotoneWithAckermannLowerBound F) {j : ℕ} (h : a ≤ A j B) (l : j ≤ 9 := by omega) : a ≤ F B := (h.trans (ack_iterate_mono_index2 l _)).trans (g.le _)
theorem ne_zero_of_height_dominated (hOrderAux : EntrywiseAnalyticAt.HasPermutationExpansion) {κ : Type} [Fintype κ] {u : Vec2 D.n ℝ → κ → ℂ} (h : Db D k u) (hy : y ∈ D.X) : u y ≠ 0 := fun z => by
  obtain ⟨g, O, o, -, t⟩ := hOrderAux D 3 three_pos dvd_rfl y hy
  obtain ⟨E, e1, e2, -⟩ := t 1 (EntrywiseAnalyticAt.P.relMatrix D).one_mem
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (e1.and ((e2.tendsto_at (mem_of_mem_nhdsWithin hy o)).eventually_ne one_ne_zero))
  obtain ⟨p, q⟩ := hN (k * (N + 1)) (N.le_succ.trans (Nat.le_mul_of_pos_left _ h.1))
  obtain ⟨C, c⟩ := h.2 _ _ p.1
  exact left_ne_zero_of_mul q (by simpa [z] using c y hy)

end PureShimuraBounds2.ThetaCoordinateBounds.IntegralityBounds
