/- Reading edition
Defines the subalgebra of complex functions with polynomial growth in a parameter, proves
closure properties for real bounds and matrix families, and bounds positive definite
matrix entries by diagonal entries.
-/

import P.Shimura.C.ComplexStructureBlockMatrices

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MixedShimura3.EmbeddingCompatibility
open Matrix Complex PureShimura2
open Siegel2 (SymplecticIndex MatrixFamily CoordinateFamily IsInfinitesimallySymplectic siegelProof hcLe2 coefficientNorm2 periodGraphQuotient periodGraphInclusion)
open Siegel2.AnalyticUniformization (upperTriangularCoords sym)
open MixedShimura2 (toSubmodule2 scaledBoxBudget LieBlockAlgebraStatement MixedCoordinateStatement ComplexStructureEquivariance local_rules tau2 lowerUnit hSignSq siegelBlockMatrices IsPowerProductForm ReducedFourVertexData e3)
variable {ι a b c d : Type} {z : ι → ℝ} {R : Subalgebra ℂ (ι → ℂ)} {g r : ℕ}
theorem up {C X : ℝ} {N N' : ℕ} (h : N ≤ N') : C * (1 + |X|) ^ N ≤ |C| * (1 + |X|) ^ N' :=
  mul_le_mul (le_abs_self C) (pow_le_pow_right₀ (by simp) h) (by positivity) (abs_nonneg C)
def polynomialGrowthSubalgebra (z : ι → ℝ) : Subalgebra ℂ (ι → ℂ) where
  carrier := {f | ∃ (C : ℝ) (N : ℕ), ∀ t, ‖f t‖ ≤ C * (1 + |z t|) ^ N}
  mul_mem' := fun ⟨C, N, h⟩ ⟨C', N', h'⟩ => ⟨C * C', N + N', fun t => (norm_mul_le _ _).trans
    ((mul_le_mul (h t) (h' t) (norm_nonneg _) ((norm_nonneg _).trans (h t))).trans_eq (by ring))⟩
  add_mem' := fun ⟨C, N, h⟩ ⟨C', N', h'⟩ => ⟨|C| + |C'|, N + N', fun t => (norm_add_le _ _).trans
    ((add_le_add ((h t).trans (up (N.le_add_right N'))) ((h' t).trans (up (N'.le_add_left N)))).trans_eq (by ring))⟩
  algebraMap_mem' c := ⟨‖c‖, 0, fun t => by simp⟩
def HasPolynomialGrowth (z X : ι → ℝ) : Prop := (fun t => (X t : ℂ)) ∈ polynomialGrowthSubalgebra z
theorem scaleChain [Fintype a] {f : a → ι → ℂ} (h : ∀ k, f k ∈ R) : (fun t => ∑ k, f k t) ∈ R := Finset.sum_fn _ f ▸ sum_mem fun k _ => h k
variable {X Y : ι → ℝ} {f : ι → ℂ}
theorem HasPolynomialGrowth.le (h : HasPolynomialGrowth z X) (e : ∀ t, ‖f t‖ ≤ X t) : f ∈ polynomialGrowthSubalgebra z :=
  h.imp fun _ h => h.imp fun _ h t => (e t).trans ((le_abs_self _).trans ((norm_real _).ge.trans (h t)))
theorem hProd5 (h : f ∈ polynomialGrowthSubalgebra z) : HasPolynomialGrowth z fun t => ‖f t‖ := h.imp fun _ h => h.imp fun _ h t => by simpa using h t
theorem HasPolynomialGrowth.add (h : HasPolynomialGrowth z X) (h' : HasPolynomialGrowth z Y) : HasPolynomialGrowth z fun t => X t + Y t := by simp only [HasPolynomialGrowth, ofReal_add]; exact add_mem h h'
theorem has_polynomial_growth_const (x : ℝ) : HasPolynomialGrowth z fun _ => x := (polynomialGrowthSubalgebra z).algebraMap_mem _
theorem HasPolynomialGrowth.sum2 [Fintype a] {X : a → ι → ℝ} (h : ∀ k, HasPolynomialGrowth z (X k)) : HasPolynomialGrowth z fun t => ∑ k, X k t := by simpa only [HasPolynomialGrowth, ofReal_sum] using scaleChain h
theorem HasPolynomialGrowth.scale2 (h : HasPolynomialGrowth z X) (C : ℝ) (N : ℕ) : HasPolynomialGrowth z fun t => C * X t ^ N := by
  simp only [HasPolynomialGrowth, ofReal_mul, ofReal_pow]; exact mul_mem (has_polynomial_growth_const C) (pow_mem h N)
theorem has_polynomial_growth_pi_norm [Fintype a] {p : ι → a → ℂ} (h : ∀ k, (fun t => p t k) ∈ polynomialGrowthSubalgebra z) : HasPolynomialGrowth z fun t => ‖p t‖ := (HasPolynomialGrowth.sum2 fun k => hProd5 (h k)).le fun t => by
  rw [norm_real, norm_norm]
  exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => Finset.single_le_sum (fun k _ => norm_nonneg (p t k)) (Finset.mem_univ k)
def weights5 (R : Subalgebra ℂ (ι → ℂ)) (F : ι → Matrix a b ℂ) : Prop := ∀ i j, (fun t => F t i j) ∈ R
variable {F F' : ι → Matrix a b ℂ}
theorem weights5.mul [Fintype b] {F' : ι → Matrix b c ℂ} (h : weights5 R F) (h' : weights5 R F') : weights5 R fun t => F t * F' t :=
  fun i j => scaleChain fun k => mul_mem (h i k) (h' k j)
theorem weights5.re_and_im_entries (h : weights5 (polynomialGrowthSubalgebra z) F) (i j) : HasPolynomialGrowth z (fun t => (F t).map re i j) ∧ HasPolynomialGrowth z fun t => (F t).map im i j :=
  ⟨(hProd5 (h i j)).le fun _ => (norm_real _).trans_le (abs_re_le_norm _), (hProd5 (h i j)).le fun _ => (norm_real _).trans_le (abs_im_le_norm _)⟩
theorem entry_le_sum_sum [Fintype a] [Fintype b] {f : a → b → ℝ} (h : ∀ i j, 0 ≤ f i j) (i j) : f i j ≤ ∑ i, ∑ j, f i j :=
  (Finset.single_le_sum (fun j _ => h i j) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => h i j) (Finset.mem_univ i))
theorem abs_entry_le_diag_add {Y : SquareMatrix g ℝ} (h : Y.PosDef) (i j) : |Y i j| ≤ Y i i + Y j j := by
  have a := h.posSemidef.dotProduct_mulVec_nonneg (Pi.single i 1 + Pi.single j 1)
  have b := h.posSemidef.dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single j 1)
  have s : Y j i = Y i j := congrFun (congrFun h.1 i) j
  simp [mulVec_add, mulVec_sub, s] at a b
  exact abs_le.2 ⟨by linarith [h.diag_pos (i := i), h.diag_pos (i := j)], by linarith [h.diag_pos (i := i), h.diag_pos (i := j)]⟩
theorem dot_self_le_mul_quadratic_form2 {Y : SquareMatrix g ℝ} (h : Y.PosDef) {B : ℝ} (p : 0 < B) (b : ∑ i, ∑ j, |Y⁻¹ i j| ≤ B) (m : Vec2 g ℝ) : m ⬝ᵥ m ≤ B * (m ⬝ᵥ Y *ᵥ m) := by
  have a := h.posSemidef.dotProduct_mulVec_nonneg (B • m - Y⁻¹ *ᵥ m)
  have e : Y *ᵥ Y⁻¹ *ᵥ m = m := by rw [mulVec_mulVec, mul_nonsing_inv _ h.det_pos.ne'.isUnit, one_mulVec]
  have s : (Y⁻¹ *ᵥ m) ⬝ᵥ Y *ᵥ m = m ⬝ᵥ m := by rw [dotProduct_mulVec, ← mulVec_transpose, show Yᵀ = Y from h.1, e]
  have q : ∀ i, m i * m i ≤ m ⬝ᵥ m := fun i => Finset.single_le_sum (fun k _ => mul_self_nonneg (m k)) (Finset.mem_univ i)
  have k : (Y⁻¹ *ᵥ m) ⬝ᵥ m ≤ (∑ i, ∑ j, |Y⁻¹ i j|) * (m ⬝ᵥ m) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.sum_mul, mulVec, dotProduct, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => (le_abs_self _).trans ?_
    rw [mul_assoc, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by nlinarith [q i, q j, mul_self_nonneg (m i + m j)],
      by nlinarith [q i, q j, mul_self_nonneg (m i - m j)]⟩) (abs_nonneg _)
  simp only [star_trivial, mulVec_sub, mulVec_smul, e, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, s, smul_eq_mul] at a
  have n : 0 ≤ m ⬝ᵥ m := Finset.sum_nonneg fun k _ => mul_self_nonneg (m k)
  exact le_of_mul_le_mul_left (by nlinarith [mul_le_mul_of_nonneg_right b n]) p
theorem sym_of_is_symm {G : ℕ} {τ : CoordinateFamily G} (h : τ.IsSymm) : sym (upperTriangularCoords τ) = τ := by
  ext i j
  simp only [sym, upperTriangularCoords, of_apply]
  split_ifs
  exacts [rfl, h.apply i j]
theorem isMatrix_growth_of_entries {τ : ι → CoordinateFamily g} (m : ∀ t, τ t ∈ siegelProof g) (h : ∀ i j, HasPolynomialGrowth z fun t => hcLe2 (τ t) i j) : weights5 (polynomialGrowthSubalgebra z) τ := by
  have y : weights5 (polynomialGrowthSubalgebra z) fun t => local_rules ((τ t).map im) := fun i j =>
    ((hProd5 (h (.inl i) (.inr i))).add (hProd5 (h (.inl j) (.inr j)))).le fun t => by
      have k : ∀ i, (τ t).map im i i ≤ ‖(hcLe2 (τ t) (.inl i) (.inr i) : ℂ)‖ := fun i => by
        have := ((m t).2.inv.posSemidef.mul_mul_conjTranspose_same ((τ t).map re)).diag_nonneg (i := i)
        rw [show ((τ t).map re)ᴴ = (τ t).map re from (m t).1.map re] at this
        exact (le_add_of_nonneg_right this).trans ((neg_neg _).ge.trans ((neg_le_abs _).trans (norm_real _).ge))
      exact (norm_real _).trans_le ((abs_entry_le_diag_add (m t).2 i j).trans (add_le_add (k i) (k j)))
  have x := weights5.mul (F := fun t => local_rules ((τ t).map re * ((τ t).map im)⁻¹)) (fun i j => h (.inl i) (.inl j)) y
  intro i j
  convert add_mem (x i j) ((polynomialGrowthSubalgebra z).smul_mem (y i j) I) using 2 with t
  change _ = (local_rules _ * local_rules _ : CoordinateFamily g) i j + _
  rw [← of_real_matrix_mul2, nonsing_inv_mul_cancel_right _ _ (m t).2.det_pos.ne'.isUnit]
  simp [local_rules, mul_comm I]
theorem tagCoordMap (M : LieBlockAlgebraStatement) (hCubeMul : MixedCoordinateStatement) (hwLe : ComplexStructureEquivariance) {T : ι → CoordinateFamily (g + r)} (m : ∀ t, T t ∈ siegelBlockMatrices g r) (h : weights5 (polynomialGrowthSubalgebra z) fun t => MixedShimura2.inducedMap (T t))
    {S : ReducedFourVertexData r ℝ} (s : ∀ t, (hSignSq (T t)).map im = S) {F} (hF : MixedShimura2.AnalyticUniformization.HasPolynomialGrowth5 F) : (fun t => F (upperTriangularCoords (T t))) ∈ polynomialGrowthSubalgebra z := by
  have k := h.re_and_im_entries
  simp only [fun t => (graph_re_im_decomposition M hwLe (m t)).1, fun t => (graph_re_im_decomposition M hwLe (m t)).2] at k
  have c : ∀ i j, HasPolynomialGrowth z fun t => hcLe2 (tau2 (T t)) i j := fun i j => by simpa only [block_apply_inl_inl] using (k (e3 g r (.inl i)) (e3 g r (.inl j))).1
  have v : weights5 (polynomialGrowthSubalgebra z) fun t => local_rules (lowerUnit (T t)) := fun i j => show HasPolynomialGrowth z fun t => lowerUnit (T t) i j by
    simpa only [block_apply_inl_inr_inr] using (k (e3 g r (.inl i)) (e3 g r (.inr (.inr j)))).2
  have τ := isMatrix_growth_of_entries (fun t => (m t).2) c
  have σ : weights5 (polynomialGrowthSubalgebra z) fun t => hSignSq (T t) := fun i j => by
    convert add_mem ((polynomialGrowthSubalgebra z).smul_mem (k (e3 g r (.inr (.inl i))) (e3 g r (.inr (.inr j)))).2 2⁻¹) ((polynomialGrowthSubalgebra z).algebraMap_mem (S i j * I))
      using 2 with t
    simp [toSubmodule2, MixedShimura2.matrixBlock, ← s t]
  have w := weights5.mul (F := fun t => periodGraphQuotient (tau2 (T t))) (by
    rintro i (j | j)
    exacts [(polynomialGrowthSubalgebra z).algebraMap_mem _, neg_mem (τ i j)]) v
  have u := weights5.mul (F := fun t => (local_rules (lowerUnit (T t)).toRows₂)ᵀ) (fun i j => v (.inr j) i) w
  have u' := weights5.mul (F := fun t => (periodGraphQuotient (tau2 (T t)) * local_rules (lowerUnit (T t)))ᵀ) (F' := fun t => local_rules (lowerUnit (T t)).toRows₂) (fun i j => w j i)
    fun i j => v (.inr i) j
  have a : weights5 (polynomialGrowthSubalgebra z) T := fun i j => by
    rw [funext fun t => congrFun (congrFun ((hCubeMul g r).1 _ (m t)).1.symm i) j]
    obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i <;> obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective j <;>
      simp only [MixedShimura2.point2, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
    exacts [τ i j, w i j, w j i, sub_mem (σ i j) ((polynomialGrowthSubalgebra z).smul_mem (add_mem (u i j) (u' i j)) _)]
  obtain ⟨-, C, N, hF⟩ := hF
  refine ((((has_polynomial_growth_const (1 + ∑ i, ∑ j, Real.exp |S i j|)).add (.sum2 fun i => .sum2 fun j => hProd5 (a i j))).add
    (.sum2 fun i => .sum2 fun j => hProd5 (c (.inr i) (.inl j)))).scale2 C N).le fun t => ?_
  have p1 : 0 ≤ ∑ i, ∑ j, Real.exp |S i j| := by positivity
  have p2 : 0 ≤ ∑ i, ∑ j, ‖T t i j‖ := by positivity
  have hSumNonneg : 0 ≤ ∑ i, ∑ j, ‖(hcLe2 (tau2 (T t)) (.inr i) (.inl j) : ℂ)‖ := by positivity
  have q := entry_le_sum_sum fun i j => norm_nonneg (T t i j)
  refine hF _ ((sym_of_is_symm (m t).1).symm ▸ m t :) _ (by linarith) ?_
  rw [MixedShimura2.AnalyticUniformization.HeightBoundedAt, Siegel2.AnalyticUniformization.SizeAtMost2, sym_of_is_symm (m t).1, sym_of_is_symm (τ := tau2 (T t)) (m t).2.1]
  refine ⟨⟨fun p => (q _ _).trans (by linarith), dot_self_le_mul_quadratic_form2 (m t).2.2 (by linarith) ?_⟩, fun p => (q _ _).trans (by linarith), fun i j => ?_⟩
  · simp only [norm_real]
    exact le_add_of_nonneg_left (by linarith)
  · rw [show (hSignSq (T t) i j).im = S i j from congrFun (congrFun (s t) i) j]
    linarith [entry_le_sum_sum (fun i j => (Real.exp_pos |S i j|).le) i j]
end MixedShimura3.EmbeddingCompatibility
