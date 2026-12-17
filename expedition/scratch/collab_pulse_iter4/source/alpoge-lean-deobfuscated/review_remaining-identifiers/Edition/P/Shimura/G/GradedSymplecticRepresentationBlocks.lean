/- Reading edition
Decomposes a rational Lie representation into symplectic, vector and symmetric blocks and
computes their behavior under graded projections and Lie brackets.
-/

import P.Shimura.C.CongruenceMatrixDivisibility
import P.Shimura.M.MixedShimuraInputPackages

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace MixedShimura3.ProjectiveVarieties2
open Matrix Complex PureShimura2 PureShimura2.L MixedShimura3.S
open Siegel2 (SymplecticIndex IsInfinitesimallySymplectic MatrixFamily hcLe2 intToRat)
open MixedShimura2 (toSubmodule2 scaledBoxBudget matrixBlock jacobiBlockMatrix e3 IsPowerProductForm ReducedFourVertexData)
variable {n g r : ℕ} {D : ActionCompatibilityData n} {μ₀ : Vec2 n ℂ} {B : MixedDatum g} {𝔲 : MixedShimura2.Sub r}

def submatrixLinearMap {a b c d : Type} (f : c → a) (f' : d → b) : Matrix a b ℚ →ₗ[ℚ] Matrix c d ℚ :=
  ⟨⟨fun A => A.submatrix f f', fun _ _ => rfl⟩, fun _ _ => rfl⟩
def ex (R : Type) [Field R] {a b : Type} (f : Vec2 n ℚ →ₗ[ℚ] Matrix a b ℚ) : Vec2 n R →ₗ[R] Matrix a b R :=
  Fintype.linearCombination R fun i => hqMem3 R (f (Pi.single i 1))
theorem map_scalar_extension {R : Type} [Field R] [CharZero R] {a b : Type} (f : Vec2 n ℚ →ₗ[ℚ] Matrix a b ℚ) (φ : R →ₗ[ℚ] ℚ) (x : Vec2 n R) :
    (ex R f x).map φ = f (φ ∘ x) := by
  rw [pi_eq_sum_univ' (φ ∘ x), map_sum, ex, Fintype.linearCombination_apply]
  refine (map_sum (φ.mapMatrix (m := a) (n := b)) _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [map_smul f]
  exact map_dual_smul_ratCast φ _ _
section
variable {R : Type} [Field R] (a : MatrixFamily g R) (v : IsPowerProductForm g r R) (v' : Matrix (Fin r) (SymplecticIndex g) R) (S c d : ReducedFourVertexData r R)
theorem submatrix_vector_block : (matrixBlock a v v' S c d).submatrix (e3 g r ∘ .inl) (e3 g r ∘ .inr ∘ .inr) = v := by ext; simp [matrixBlock]
theorem submatrix_symmetric_block : (matrixBlock a v v' S c d).submatrix (e3 g r ∘ .inr ∘ .inl) (e3 g r ∘ .inr ∘ .inr) = S := by ext; simp [matrixBlock]
theorem block_matrix_last_diagonal (t : R) (j : Fin r) : toSubmodule2 t a v S (e3 g r (.inr (.inr j))) (e3 g r (.inr (.inr j))) = t := by simp [toSubmodule2, matrixBlock]
theorem pairing_zero_left_right_and_self : scaledBoxBudget 0 v = 0 ∧ scaledBoxBudget v 0 = 0 ∧ scaledBoxBudget v v = 0 := by simp [scaledBoxBudget]
end
theorem block_transform_sub_one_supported {q : ℚ} {γ : MatrixFamily g ℚ} {b : IsPowerProductForm g r ℚ} {c : ReducedFourVertexData r ℚ} (h : Support2 q (γ - 1)) (h' : Support2 q b) (k : Support2 q (bᵀ * J (Fin g) ℚ * γ))
    (k' : Support2 q (c - (2 : ℚ)⁻¹ • (bᵀ * J (Fin g) ℚ * b))) : Support2 q (jacobiBlockMatrix γ b c - 1) := fun i j => by
  obtain ⟨i, rfl⟩ := (e3 g r).surjective i
  obtain ⟨j, rfl⟩ := (e3 g r).surjective j
  rcases i with i | i | i <;> rcases j with j | j | j <;>
    simp only [jacobiBlockMatrix, matrixBlock, Matrix.sub_apply, reindex_apply, submatrix_apply, Equiv.symm_apply_apply, one_apply, EmbeddingLike.apply_eq_iff_eq]
  exacts [by simpa [one_apply] using h i j, by simp, by simpa using h' i j, by simpa using k i j, by simp [one_apply],
    by simpa using k' i j, by simp, by simp, by simp [one_apply]]
theorem symplectic_form_supported_one : Support2 1 (J (Fin g) ℚ) := .matrixBlock supportedOn_zero one_supported_on_one.neg2 one_supported_on_one supportedOn_zero
theorem cast_symplectic_form {R : Type} [Field R] [CharZero R] : hqMem3 R (J (Fin g) ℚ) = J (Fin g) R := by
  ext (i | i) (j | j) <;> simp [hqMem3, J, one_apply, apply_ite]
theorem symplectic_form_mul_transpose {R : Type} [CommRing R] {A : MatrixFamily g R} (h : IsInfinitesimallySymplectic A) : J (Fin g) R * Aᵀ = -(A * J (Fin g) R) := by
  have j := J_squared (Fin g) R
  unfold IsInfinitesimallySymplectic at h
  linear_combination (norm := noncomm_ring) -(J (Fin g) R * h * J (Fin g) R) + J (Fin g) R * Aᵀ * j + j * A * J (Fin g) R

variable (e : CoordinateRankEmbedding D μ₀ r B 𝔲)
def symplecticBlock : Vec2 n ℚ →ₗ[ℚ] MatrixFamily g ℚ := submatrixLinearMap (Sum.map (Fin.castAdd r) (Fin.castAdd r)) (Sum.map (Fin.castAdd r) (Fin.castAdd r)) ∘ₗ e.ρ
def translationBlock : Vec2 n ℚ →ₗ[ℚ] IsPowerProductForm g r ℚ := submatrixLinearMap (e3 g r ∘ .inl) (e3 g r ∘ .inr ∘ .inr) ∘ₗ e.ρ
def hOrderAux : Vec2 n ℚ →ₗ[ℚ] ReducedFourVertexData r ℚ := submatrixLinearMap (e3 g r ∘ .inr ∘ .inl) (e3 g r ∘ .inr ∘ .inr) ∘ₗ e.ρ
def valClosure (j : Fin r) : Matrix (SymplecticIndex g) (Fin n) ℚ :=
  LinearMap.toMatrix' (⟨⟨fun A i => A i j, fun _ _ => rfl⟩, fun _ _ => rfl⟩ ∘ₗ translationBlock e)
def IsColumnSplitting (F : Fin r → Matrix (Fin n) (SymplecticIndex g) ℚ) : Prop := ∑ j, valClosure e j * F j = 1 ∧ (∀ j v, F j *ᵥ v ∈ G D ℚ 1) ∧
  ∀ i j, F i * valClosure e j = if i = j then hMulBound6 D ℚ else 0
theorem mul_vec_eq_translation_block_column (j : Fin r) (x : Vec2 n ℚ) : valClosure e j *ᵥ x = fun i => translationBlock e x i j := by rw [← toLin'_apply, valClosure, toLin'_toMatrix']; rfl
theorem mul_translation_block_eq_iff {A : MatrixFamily g ℚ} {x y : Vec2 n ℚ} : A * translationBlock e x = translationBlock e y ↔ ∀ j, A *ᵥ valClosure e j *ᵥ x = valClosure e j *ᵥ y := by
  simp only [mul_vec_eq_translation_block_column]
  exact ⟨fun h j => funext fun i => congrFun (congrFun h i) j, fun h => Matrix.ext fun i j => congrFun (h j) i⟩
theorem inj {x y : Vec2 n ℚ} (h : e.ρ x = e.ρ y) (h' : e.α *ᵥ x = e.α *ᵥ y) : x = y :=
  sub_eq_zero.1 (e.inj.2.1 _ (by rw [map_sub, h, sub_self]) (by rw [mulVec_sub, h', sub_self]))
theorem filteredWindow : ∃ s : Matrix (Fin n) (Fin B.D.n) ℚ, e.α * s = 1 := by
  obtain ⟨s, h⟩ := (toLin' e.α).exists_rightInverse_of_surjective
    (Submodule.eq_top_of_finrank_eq (e.inj.1.trans (Module.finrank_fin_fun ℚ).symm))
  exact ⟨LinearMap.toMatrix' s, toLin'.injective (by rw [toLin'_mul, toLin'_toMatrix', h, toLin'_one])⟩
theorem alpha_mul_ad_comm (x y : Vec2 n ℚ) : e.α *ᵥ ad D.L ℚ x *ᵥ y = ad B.D.L ℚ (e.α *ᵥ x) *ᵥ e.α *ᵥ y := by
  rw [mulVec_mulVec, (e.monoElt x).2.1, mulVec_mulVec]
variable {x y : Vec2 n ℚ} {k : ℕ}
theorem alpha_eq_zero_of_positive_grade (h : x ∈ G D ℚ (k + 1)) : e.α *ᵥ x = 0 := by
  obtain ⟨s, hs⟩ := filteredWindow e
  have z : ∀ j, ∀ y ∈ G D ℚ j, (e.α *ᵥ y) ⬝ᵥ killingMatrix2 B.D.L ℚ *ᵥ e.α *ᵥ x = 0 := fun j y m => by
    have := killing_ad_mulVec_left (L := B.D.L) (e.α *ᵥ D.w) (e.α *ᵥ y) (e.α *ᵥ x)
    rw [← alpha_mul_ad_comm, ← alpha_mul_ad_comm, show ad D.L ℚ D.w *ᵥ y = _ from m, show ad D.L ℚ D.w *ᵥ x = _ from h, mulVec_smul, mulVec_smul, mulVec_smul,
      smul_dotProduct, dotProduct_smul, eq_neg_iff_add_eq_zero, ← add_smul] at this
    exact (smul_eq_zero.1 this).resolve_left (by positivity)
  refine eq_zero_of_mulVec_eq_zero (killing_det_ne_zero B.D.mem) (funext fun i => ?_)
  have := exists_scaled_trace_projection (D := D) (s *ᵥ Pi.single i 1)
  rw [← one_mul ((_ *ᵥ _) i), ← single_dotProduct, ← one_mulVec (Pi.single i 1), ← hs, ← mulVec_mulVec, ← this, mulVec_add, mulVec_add,
    add_dotProduct, add_dotProduct, z _ _ (proj_zero_mul_vec_mem_grade_zero _), z _ _ (proj_one_mul_vec_mem_grade_one _), z _ _ (rho_inv_mul_rho _)]
  simp
theorem alpha_grade_zero_projection (x : Vec2 n ℚ) : e.α *ᵥ jNumeratorPoly2 D ℚ *ᵥ x = e.α *ᵥ x := by
  conv_rhs => rw [← exists_scaled_trace_projection (D := D) x, mulVec_add, mulVec_add, alpha_eq_zero_of_positive_grade e (k := 0) (proj_one_mul_vec_mem_grade_one x), alpha_eq_zero_of_positive_grade e (k := 1) (rho_inv_mul_rho x), add_zero, add_zero]
theorem alpha_eq_zero_iff_projected_ad_zero : e.α *ᵥ x = 0 ↔ jNumeratorPoly2 D ℚ * ad D.L ℚ x = 0 := by
  obtain ⟨s, hs⟩ := filteredWindow e
  refine ⟨fun h => matrix_ext_of_mul_vec fun v => ?_, fun h => eq_zero_of_ad_eq_zero B.D.mem (matrix_ext_of_mul_vec fun v => ?_)⟩
  · rw [projZero_mul_ad, ← mulVec_mulVec, e.inj.2.2.2 _ (proj_zero_mul_vec_mem_grade_zero x) ((alpha_grade_zero_projection e x).trans h) _ (proj_zero_mul_vec_mem_grade_zero v), zero_mulVec]
  · rw [← one_mulVec v, ← hs, ← mulVec_mulVec, ← alpha_mul_ad_comm, ← alpha_grade_zero_projection, mulVec_mulVec _ (jNumeratorPoly2 D ℚ), h, zero_mulVec, mulVec_zero, zero_mulVec]
theorem annihilates_weight_vector : e.α *ᵥ D.w = 0 := (alpha_eq_zero_iff_projected_ad_zero e).2 (matrix_ext_of_mul_vec fun v => by
  rw [projZero_mul_ad, ← mulVec_mulVec, show jNumeratorPoly2 D ℚ *ᵥ D.w = D.w from (proj_of_mem_grade_zero w0).1, show ad D.L ℚ D.w *ᵥ _ = _ from proj_zero_mul_vec_mem_grade_zero v]; simp)
variable (a : OptimalSubvarietyInputs)
include a
theorem blocks_eq_of_rho_eq {t A v S} (h : e.ρ x = toSubmodule2 t A v S) : symplecticBlock e x = A ∧ translationBlock e x = v ∧ hOrderAux e x = S :=
  ⟨(congrArg MixedShimura2.castBlock h).trans ((a.l.hML2 g r).1 ℚ t t t A A v v S S).2.2.1, (congrArg (submatrixLinearMap _ _) h).trans (submatrix_vector_block ..),
    (congrArg (submatrixLinearMap _ _) h).trans (submatrix_symmetric_block ..)⟩
theorem rho_block_decomposition (x : Vec2 n ℚ) : (∃ t, e.ρ x = toSubmodule2 t (symplecticBlock e x) (translationBlock e x) (hOrderAux e x)) ∧ IsInfinitesimallySymplectic (symplecticBlock e x) ∧ (hOrderAux e x).IsSymm := by
  obtain ⟨s, c, h⟩ := (e.monoElt x).1
  obtain ⟨A, v, S, i, j, h⟩ := ((a.l.hML2 g r).2.1 ℚ _ (-c)).1 ⟨s, by simpa using h⟩
  obtain ⟨rfl, rfl, rfl⟩ := blocks_eq_of_rho_eq e a h
  exact ⟨⟨_, h⟩, i, j⟩
theorem smul_lie_block (c t : ℚ) (A : MatrixFamily g ℚ) (v : IsPowerProductForm g r ℚ) (S) : c • toSubmodule2 t A v S = toSubmodule2 (c * t) (c • A) (c • v) (c • S) := by
  have := ((a.l.hML2 g r).1 ℚ t t (c - 1) A A v v S S).1
  simpa [sub_smul, sub_mul] using this
theorem rho_weight_vector : e.ρ D.w = toSubmodule2 (-1) 0 0 0 := by rw [e.inj.2.2.1, MixedShimura2.lowerRightBlock2, ← neg_one_smul ℚ, smul_lie_block a]; simp
theorem rho_bracket_blocks {t t'} (h : e.ρ x = toSubmodule2 t (symplecticBlock e x) (translationBlock e x) (hOrderAux e x)) (h' : e.ρ y = toSubmodule2 t' (symplecticBlock e y) (translationBlock e y) (hOrderAux e y)) :
    e.ρ (ad D.L ℚ x *ᵥ y) = toSubmodule2 0 (symplecticBlock e x * symplecticBlock e y - symplecticBlock e y * symplecticBlock e x) (symplecticBlock e x * translationBlock e y - symplecticBlock e y * translationBlock e x + t' • translationBlock e x - t • translationBlock e y)
      (scaledBoxBudget (translationBlock e x) (translationBlock e y) + (2 * t') • hOrderAux e x - (2 * t) • hOrderAux e y) := by
  rw [(e.monoElt x).2.2, h, h']
  exact ((a.l.hML2 g r).1 ℚ _ _ 0 _ _ _ _ _ _).2.2.2.2 (rho_block_decomposition e a x).2.1 (rho_block_decomposition e a y).2.1
theorem growthRate (h : x ∈ G D ℚ k) : e.ρ ((k : ℚ) • x) = toSubmodule2 0 0 (translationBlock e x) ((2 : ℚ) • hOrderAux e x) := by
  obtain ⟨p1, p2, hPairSpec⟩ := blocks_eq_of_rho_eq e a (rho_weight_vector e a)
  obtain ⟨t, ht⟩ := (rho_block_decomposition e a x).1
  rw [← show ad D.L ℚ D.w *ᵥ x = _ from h, rho_bracket_blocks e a (t := -1) (by rw [p1, p2, hPairSpec, rho_weight_vector e a]) ht, p1, p2, hPairSpec]
  simp [scaledBoxBudget]
theorem higher_blocks_eq_zero_of_mem_grade_zero (h : x ∈ G D ℚ 0) : translationBlock e x = 0 ∧ hOrderAux e x = 0 := by
  obtain ⟨-, p, q⟩ := blocks_eq_of_rho_eq e a (growthRate e a h)
  exact ⟨by simpa using p.symm, by simpa using q.symm⟩
theorem complex_rho_grade_one_blocks (h : x ∈ G D ℚ 1) : e.ρ x = toSubmodule2 0 0 (translationBlock e x) 0 := by
  have := growthRate e a h
  rw [Nat.cast_one, one_smul] at this
  rw [this, show hOrderAux e x = 0 by linear_combination (norm := module) -(blocks_eq_of_rho_eq e a this).2.2, smul_zero]
theorem complex_rho_grade_two_blocks (h : x ∈ G D ℚ 2) : e.ρ x = toSubmodule2 0 0 0 (hOrderAux e x) := by
  have := growthRate e a h
  have p := (blocks_eq_of_rho_eq e a this).2.1
  rw [map_smul, Nat.cast_ofNat] at p this
  rw [show translationBlock e x = 0 by linear_combination (norm := module) p] at this
  simpa [smul_lie_block a, smul_smul] using congrArg ((2 : ℚ)⁻¹ • ·) this
theorem blocks_of_graded_projections (x : Vec2 n ℚ) : symplecticBlock e (jNumeratorPoly2 D ℚ *ᵥ x) = symplecticBlock e x ∧ translationBlock e (hMulBound6 D ℚ *ᵥ x) = translationBlock e x ∧ hOrderAux e (BinaryPolynomial2 D ℚ *ᵥ x) = hOrderAux e x := by
  have h0 := higher_blocks_eq_zero_of_mem_grade_zero e a (proj_zero_mul_vec_mem_grade_zero x)
  have h1 := blocks_eq_of_rho_eq e a (complex_rho_grade_one_blocks e a (proj_one_mul_vec_mem_grade_one x))
  have h2 := blocks_eq_of_rho_eq e a (complex_rho_grade_two_blocks e a (rho_inv_mul_rho x))
  refine ⟨?_, ?_, ?_⟩ <;> conv_rhs => rw [← exists_scaled_trace_projection (D := D) x, map_add, map_add]
  exacts [by rw [h1.1, h2.1]; simp, by rw [h0.1, h2.2.1]; simp, by rw [h0.2, h1.2.2]; simp]
theorem column_mul_grade_one_projection (j : Fin r) : valClosure e j * hMulBound6 D ℚ = valClosure e j := matrix_ext_of_mul_vec fun v => by rw [← mulVec_mulVec, mul_vec_eq_translation_block_column, mul_vec_eq_translation_block_column, (blocks_of_graded_projections e a v).2.1]
theorem mk (t : ℚ) (x y z : Vec2 n ℚ) : ∃ u, e.ρ u = toSubmodule2 t (symplecticBlock e x) (translationBlock e y) (hOrderAux e z) ∧ e.α *ᵥ u = e.α *ᵥ x := by
  obtain ⟨c, h⟩ := (rho_block_decomposition e a (jNumeratorPoly2 D ℚ *ᵥ x)).1
  refine ⟨jNumeratorPoly2 D ℚ *ᵥ x + (c - t) • D.w + (1 : ℚ) • hMulBound6 D ℚ *ᵥ y + (1 : ℚ) • BinaryPolynomial2 D ℚ *ᵥ z, ?_, ?_⟩
  · simp only [map_add, map_smul]
    rw [h, rho_weight_vector e a, complex_rho_grade_one_blocks e a (proj_one_mul_vec_mem_grade_one y), complex_rho_grade_two_blocks e a (rho_inv_mul_rho z), (higher_blocks_eq_zero_of_mem_grade_zero e a (proj_zero_mul_vec_mem_grade_zero x)).1, (higher_blocks_eq_zero_of_mem_grade_zero e a (proj_zero_mul_vec_mem_grade_zero x)).2, (blocks_of_graded_projections e a x).1, (blocks_of_graded_projections e a y).2.1, (blocks_of_graded_projections e a z).2.2]
    simp only [((a.l.hML2 g r).1 ℚ _ _ _ _ _ _ _ _ _).1]
    simp
  · simp only [mulVec_add, mulVec_smul, alpha_grade_zero_projection, annihilates_weight_vector, alpha_eq_zero_of_positive_grade e (k := 0) (proj_one_mul_vec_mem_grade_one y), alpha_eq_zero_of_positive_grade e (k := 1) (rho_inv_mul_rho z), smul_zero, add_zero]
theorem exists_column_splitting : ∃ F, IsColumnSplitting e F := by
  have c : ∀ v : Fin r → Vec2 n ℚ, (fun i => ∑ j, e.ρ (v j) (e3 g r (.inl i)) (e3 g r (.inr (.inr j)))) = ∑ j, valClosure e j *ᵥ v j :=
    fun v => funext fun i => by simp only [Finset.sum_apply, mul_vec_eq_translation_block_column]; rfl
  choose v m h using fun k : SymplecticIndex g => e.col.surjOn (Set.mem_univ (Pi.single k 1))
  have h1 : ∑ j, valClosure e j * (of fun l k => v k j l) = 1 := Matrix.ext fun i k => by
    have := congrFun ((c _).symm.trans (h k)) i
    rw [Finset.sum_apply] at this
    rw [Matrix.sum_apply, one_apply, ← Pi.single_apply k (1 : ℚ) i, ← this]; rfl
  have h2 : ∀ j u, (of fun l k => v k j l) *ᵥ u ∈ G D ℚ 1 := fun j u => by
    rw [mulVec_eq_sum]
    exact sum_mem fun k _ => by rw [op_smul_eq_smul]; exact (G D ℚ 1).smul_mem _ (m k j)
  refine ⟨_, h1, h2, fun i j => matrix_ext_of_mul_vec fun x => ?_⟩
  refine (congrFun (e.col.injOn (x₁ := fun i => ((of fun l k => v k i l) * valClosure e j) *ᵥ x) (x₂ := fun i => (if i = j then hMulBound6 D ℚ else 0) *ᵥ x)
    (fun i => by simp only [← mulVec_mulVec]; exact h2 i _) (fun i => ?_) ((c _).trans (.trans ?_ (c _).symm))) i)
  · by_cases h : i = j <;> simp only [h, if_true, if_false, zero_mulVec]
    exacts [proj_one_mul_vec_mem_grade_one x, (G D ℚ 1).zero_mem]
  · simp only [mulVec_mulVec, ← sum_mulVec, ← Matrix.mul_assoc, ← Matrix.sum_mul, h1, Matrix.one_mul]
    rw [Finset.sum_eq_single j (fun i _ h => by simp [h]) (by simp), if_pos rfl, column_mul_grade_one_projection e a]
variable (h₀ : μ₀ ∈ periodPoints2 D)
include h₀
omit a in
theorem weight_zero_or_degree_one : IsWeightNormalized D := let ⟨_, _, _, p, _⟩ := h₀; normalizedDeviationSum p
theorem rho_eq_block_matrix (x : Vec2 n ℚ) : e.ρ x = toSubmodule2 (-slotDegree D ℚ x) (symplecticBlock e x) (translationBlock e x) (hOrderAux e x) := by
  obtain ⟨t, h⟩ := (rho_block_decomposition e a x).1
  refine h.trans (((a.l.hML2 g r).1 ℚ _ _ 0 _ _ _ _ _ _).2.1.2 ⟨?_, rfl, rfl, rfl⟩)
  by_cases z : BinaryPolynomial2 D ℚ = 0
  · obtain ⟨J, -, -, p, -⟩ := id h₀
    obtain ⟨χ, p1⟩ := p.2.2.1
    have hRationalVanishes : hMulBound6 D ℚ = 0 := cast_injective5 (R := ℝ) (ratCast_projOne.trans (matrix_ext_of_mul_vec fun v => by
      by_contra c
      have := (p1 _ (proj_one_mul_vec_mem_grade_one v)).2 (by simpa [hqMem3] using c)
      rw [← (projections_of_mem_grade_two (ad_mem_grade_add (proj_one_mul_vec_mem_grade_one v) (ad_mem_grade_add p.1 (proj_one_mul_vec_mem_grade_one v)))).2.2, ← ratCast_projTwo, z] at this
      simp [hqMem3] at this))
    have w : D.w = 0 := (normalizedDeviationSum p).resolve_right (by
      rw [weight_eq_killing_quotient, killing_eq_trace_ad_mul D.w, show ad D.L ℚ D.w = 0 from matrix_ext_of_mul_vec fun v => by
        have := proj_zero_mul_vec_mem_grade_zero (D := D) v
        rw [show jNumeratorPoly2 D ℚ *ᵥ v = v by simpa [z, hRationalVanishes] using exists_scaled_trace_projection (D := D) v] at this
        simpa using (show ad D.L ℚ D.w *ᵥ v = _ from this)]
      simp)
    have := rho_weight_vector e a
    rw [w, map_zero, ← zero_smul ℚ (toSubmodule2 0 0 0 0), smul_lie_block a] at this
    exact .inl ((((a.l.hML2 g r).1 ℚ _ _ 0 _ _ _ _ _ _).2.1.1 this).1.resolve_right (by simp))
  · obtain ⟨v, c⟩ := not_forall.1 (mt matrix_ext_of_mul_vec z)
    have m := rho_inv_mul_rho (D := D) v
    have p := blocks_eq_of_rho_eq e a (complex_rho_grade_two_blocks e a m)
    have := (blocks_eq_of_rho_eq e a (rho_bracket_blocks e a h (t' := 0) (by rw [p.1, p.2.1, complex_rho_grade_two_blocks e a m, p.2.2]))).2.2
    rw [ad_mulVec_of_grade_two (weight_zero_or_degree_one h₀) x m, map_smul, p.2.1, (pairing_zero_left_right_and_self _).2.1, mul_zero, zero_smul, add_zero, zero_sub, eq_neg_iff_add_eq_zero, ← add_smul] at this
    refine .inr (by linear_combination 2⁻¹ * (smul_eq_zero.1 this).resolve_right fun s => c (e.inj.2.1 _ ?_ (alpha_eq_zero_of_positive_grade e m) ▸ by simp))
    rw [complex_rho_grade_two_blocks e a m, s, ← zero_smul ℚ (toSubmodule2 0 0 0 0), smul_lie_block a]; simp
theorem bracket_block_components (x y : Vec2 n ℚ) : symplecticBlock e (ad D.L ℚ x *ᵥ y) = symplecticBlock e x * symplecticBlock e y - symplecticBlock e y * symplecticBlock e x ∧
    translationBlock e (ad D.L ℚ x *ᵥ y) = symplecticBlock e x * translationBlock e y - symplecticBlock e y * translationBlock e x + -slotDegree D ℚ y • translationBlock e x - -slotDegree D ℚ x • translationBlock e y ∧
    hOrderAux e (ad D.L ℚ x *ᵥ y) = scaledBoxBudget (translationBlock e x) (translationBlock e y) + (2 * -slotDegree D ℚ y) • hOrderAux e x - (2 * -slotDegree D ℚ x) • hOrderAux e y :=
  blocks_eq_of_rho_eq e a (rho_bracket_blocks e a (rho_eq_block_matrix e a h₀ x) (rho_eq_block_matrix e a h₀ y))
omit a h₀ in
theorem slotDegree_projZero (h : jNumeratorPoly2 D ℚ *ᵥ y = 0) : slotDegree D ℚ y = 0 := by
  rw [← exists_scaled_trace_projection (D := D) y, h, zero_add, slotDegree, add_dotProduct, ← slotDegree, ← slotDegree, slotDegree_of_positive_grade (k := 0) (proj_one_mul_vec_mem_grade_one y), slotDegree_of_positive_grade (k := 1) (rho_inv_mul_rho y), add_zero]
theorem transformedAction (x : Vec2 n ℚ) (h : jNumeratorPoly2 D ℚ *ᵥ y = 0) : symplecticBlock e x * translationBlock e y = translationBlock e (ad D.L ℚ x *ᵥ y - slotDegree D ℚ x • y) := by
  rw [map_sub, map_smul, (bracket_block_components e a h₀ x y).2.1, slotDegree_projZero h, ← (blocks_of_graded_projections e a y).1, h]; simp
theorem pairing_eq_central_block_of_bracket (h' : jNumeratorPoly2 D ℚ *ᵥ x = 0) (h : jNumeratorPoly2 D ℚ *ᵥ y = 0) : scaledBoxBudget (translationBlock e x) (translationBlock e y) = hOrderAux e (ad D.L ℚ x *ᵥ y) := by
  rw [(bracket_block_components e a h₀ x y).2.2, slotDegree_projZero h, slotDegree_projZero h']; simp
end MixedShimura3.ProjectiveVarieties2
