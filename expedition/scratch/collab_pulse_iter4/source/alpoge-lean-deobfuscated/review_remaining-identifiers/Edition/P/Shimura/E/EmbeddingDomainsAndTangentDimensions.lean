/- Reading edition
Identifies admissible loci with images of restricted period domains and computes their
dimension using the negative one eigenspace of the adjoint action.
-/

import P.Shimura.T.ThreeStepGradingProjectors
import P.Shimura.L.LieBlockProjectionsAndLocusDimensions
import P.MixedShimura.C.ComplexStructuresOnMixedPeriods
import P.MixedShimura.R.RationalSpansAndFunctionals
import P.PureShimura.C.CayleyChartComplexProjectors

set_option autoImplicit false
noncomputable section
namespace MixedShimura3.EmbeddingDomains
open Matrix Complex PureShimura2 PureShimura2.L MixedShimura3.S MixedShimura3.L MixedDatum Module
open Siegel2 (CoordinateFamily MatrixFamily periodGraphQuotient periodGraphInclusion)
open MixedShimura2 (toSubmodule2 castBlock toC IsParabolicInfinitesimal)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem survives {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [FiniteDimensional K V] (f : V →ₗ[K] W)
    (E : Submodule K V) : finrank K (E.map f) + finrank K ↥(E ⊓ LinearMap.ker f) = finrank K E := by
  rw [← (f.domRestrict E).finrank_range_add_finrank_ker, LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype]
theorem finrank_map_eq_of_ker_trivial_on {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [FiniteDimensional K V] (f : V →ₗ[K] W)
    (E : Submodule K V) (h : ∀ x ∈ E, f x = 0 → x = 0) : finrank K (E.map f) = finrank K E := by
  rw [← survives f E, show E ⊓ _ = ⊥ from eq_bot_iff.2 fun x k => h x k.1 k.2, finrank_bot, add_zero]
variable {n g r G : ℕ}
def hcLe2 (f : Vec2 n ℚ →ₗ[ℚ] MatrixFamily G ℚ) : Vec2 n ℂ →ₗ[ℂ] MatrixFamily G ℂ := Fintype.linearCombination ℂ fun i => toC (f (Pi.single i 1))
theorem map_complexified_representation (f : Vec2 n ℚ →ₗ[ℚ] MatrixFamily G ℚ) (φ : ℂ →ₗ[ℚ] ℚ) (μ : Vec2 n ℂ) : (hcLe2 f μ).map φ = f (φ ∘ μ) := by
  rw [pi_eq_sum_univ' (φ ∘ μ), map_sum]
  ext i j
  simp [hcLe2, Fintype.linearCombination_apply, Matrix.sum_apply, toC, MixedShimura2.LocalUniformization.map_mul_rat_cast]
theorem linear_functional_comp_rat_cast (φ : ℂ →ₗ[ℚ] ℚ) (x : Vec2 n ℚ) : φ ∘ splitting_map ℂ x = φ 1 • x := funext fun i => by
  simpa [splitting_map, mul_comm] using φ.map_smul (x i) 1
theorem complexification_apply_rat_cast (f : Vec2 n ℚ →ₗ[ℚ] MatrixFamily G ℚ) (x : Vec2 n ℚ) : hcLe2 f (splitting_map ℂ x) = hqMem3 ℂ (f x) := matrix_ext_of_map_dual_eq fun φ => by
  rw [map_complexified_representation, linear_functional_comp_rat_cast, map_smul, ← map_dual_smul_ratCast, one_smul]
theorem map_lie_block (φ : ℂ →ₗ[ℚ] ℚ) (c : ℂ) (a : MatrixFamily g ℂ) (v : MixedShimura2.IsPowerProductForm g r ℂ) (S : MixedShimura2.ReducedFourVertexData r ℂ) :
    (toSubmodule2 c a v S).map φ = toSubmodule2 (φ c) (a.map φ) (v.map φ) (S.map φ) := by
  have : (vᵀ * J (Fin g) ℂ).map φ = (v.map φ)ᵀ * J (Fin g) ℚ := by
    rw [show J (Fin g) ℂ = hqMem3 ℂ (J (Fin g) ℚ) from Matrix.ext fun i j => by
      rcases i with i | i <;> rcases j with j | j <;> simp [J, hqMem3, one_apply, apply_ite], map_dual_mul_ratCast]; rfl
  rw [toSubmodule2, toSubmodule2, ← this]
  ext i j
  obtain ⟨i | i | i, rfl⟩ := (MixedShimura2.e3 g r).surjective i <;> obtain ⟨j | j | j, rfl⟩ := (MixedShimura2.e3 g r).surjective j <;>
    simp [MixedShimura2.matrixBlock, one_apply, apply_ite φ]
theorem complex_span_le {U : RationalSubspace n} {V : Submodule ℂ (Vec2 n ℂ)} (h : ∀ u ∈ U, splitting_map ℂ u ∈ V) : degreeBlock U ≤ V :=
  Submodule.span_le.2 (Set.image_subset_iff.2 h)
theorem cast_mem_complex_span {U : RationalSubspace n} {u} (h : u ∈ U) : splitting_map ℂ u ∈ degreeBlock U := Submodule.subset_span ⟨u, h, rfl⟩
theorem cancel_I_smul {x y : Vec2 n ℂ} (h : I • x = I • y) : x = y := smul_right_injective _ I_ne_zero h
def E (M : SquareMatrix n ℂ) : Submodule ℂ (Vec2 n ℂ) := LinearMap.ker (M + 1).mulVecLin
theorem mem_neg_eigenspace_iff {M : SquareMatrix n ℂ} {x} : x ∈ E M ↔ M *ᵥ x = -x := by simp [E, add_eq_zero_iff_eq_neg]
def Q (M : SquareMatrix n ℂ) (x : Vec2 n ℂ) : Vec2 n ℂ := (2 : ℂ)⁻¹ • (M *ᵥ M *ᵥ x - M *ᵥ x)
def ev (f : Vec2 n ℚ →ₗ[ℚ] MatrixFamily G ℚ) (T : CoordinateFamily G) : Vec2 n ℂ →ₗ[ℂ] CoordinateFamily G where
  toFun x := periodGraphQuotient T * hcLe2 f x * periodGraphInclusion T
  map_add' x y := by rw [map_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' c x := by rw [map_smul, Matrix.mul_smul, Matrix.smul_mul]; rfl
theorem ev_rat_cast (f : Vec2 n ℚ →ₗ[ℚ] MatrixFamily G ℚ) (T : CoordinateFamily G) (x : Vec2 n ℚ) : ev f T (splitting_map ℂ x) = periodGraphQuotient T * toC (f x) * periodGraphInclusion T :=
  congrArg (fun A : MatrixFamily G ℂ => periodGraphQuotient T * A * periodGraphInclusion T) (complexification_apply_rat_cast f x)
theorem complex_structure_mul_self {T : CoordinateFamily (g + r)} (d : (MixedShimura2.periodBasisMatrix T).det ≠ 0) : MixedShimura2.inducedMap T * MixedShimura2.inducedMap T = -1 := by
  have : (fromBlocks (I • 1) 0 0 (-I • 1) : MatrixFamily (g + r) ℂ) * fromBlocks (I • 1) 0 0 (-I • 1) = -1 := by
    simp [fromBlocks_multiply, smul_smul, ← fromBlocks_one, fromBlocks_neg]
  rw [MixedShimura2.inducedMap, mul_assoc, mul_assoc, mul_assoc, nonsing_inv_mul_cancel_left _ _ d.isUnit, ← mul_assoc (fromBlocks _ _ _ _), this, neg_mul,
    one_mul, mul_neg, mul_nonsing_inv _ d.isUnit]
theorem eq_zero_of_commutator_and_evaluation {T : CoordinateFamily (g + r)} (d : (MixedShimura2.periodBasisMatrix T).det ≠ 0) {A : MatrixFamily (g + r) ℂ} (h : MixedShimura2.inducedMap T * A = A * MixedShimura2.inducedMap T - (2 * I) • A)
    (e : periodGraphQuotient T * A * periodGraphInclusion T = 0) : A = 0 := by
  obtain ⟨h1, h2⟩ := (MixedShimura2.LocalUniformization.adapted_iff_eigen T _).1 ((MixedShimura2.LocalUniformization.graph_condition_iff_eq d _).2 rfl)
  have a : A * periodGraphInclusion T = periodGraphInclusion T * (A * periodGraphInclusion T).toRows₂ := by
    rw [Matrix.mul_assoc, ← fromRows_toRows (A * periodGraphInclusion T), periodGraphQuotient, fromCols_mul_fromRows, Matrix.one_mul, Matrix.neg_mul, add_neg_eq_zero] at e
    conv_rhs => rw [periodGraphInclusion, fromRows_mul, Matrix.one_mul, ← periodGraphInclusion, ← e, fromRows_toRows]
  have b : MixedShimura2.inducedMap T * (A * periodGraphInclusion T) = I • (A * periodGraphInclusion T) := by rw [a, ← Matrix.mul_assoc, h1, Matrix.smul_mul]
  rw [← Matrix.mul_assoc, h, Matrix.sub_mul, Matrix.mul_assoc, h1, Matrix.mul_smul, sub_eq_self, Matrix.smul_mul,
    smul_eq_zero_iff_right (by simp)] at b
  have c : MixedShimura2.inducedMap T * (A * MixedShimura2.LocalUniformization.IsPlaneNorm T) = (-3 * I) • (A * MixedShimura2.LocalUniformization.IsPlaneNorm T) := by
    rw [← Matrix.mul_assoc, h, Matrix.sub_mul, Matrix.mul_assoc, h2, Matrix.mul_smul, Matrix.smul_mul, ← sub_smul]; congr 1; ring
  have c' := congrArg (· * (A * MixedShimura2.LocalUniformization.IsPlaneNorm T)) (complex_structure_mul_self d)
  simp only [Matrix.mul_assoc, Matrix.mul_smul, c, smul_smul, Matrix.neg_mul, Matrix.one_mul] at c'
  rw [← neg_one_smul ℂ (A * MixedShimura2.LocalUniformization.IsPlaneNorm T), ← sub_eq_zero, ← sub_smul, smul_eq_zero_iff_right (by
    rw [show -3 * I * (-3 * I) - -1 = -8 by linear_combination 9 * I_mul_I]; simp)] at c'
  rw [← mul_nonsing_inv_cancel_right _ A d.isUnit, MixedShimura2.LocalUniformization.frame_eq_from_cols, mul_fromCols, b, c', fromCols_zero, zero_mul]

variable {D : ActionCompatibilityData n} {μ₀ μ ν : Vec2 n ℂ} {B : MixedDatum g} {𝔲 : MixedShimura2.Sub r} (e : CoordinateRankEmbedding D μ₀ r B 𝔲) {P : Matrix (Fin B.IsDirectSumDecomposition.n) (Fin n) ℚ} {U : RationalSubspace n}
theorem alpha_map_bracket (x y : Vec2 n ℚ) : e.α *ᵥ ad D.L ℚ x *ᵥ y = ad B.D.L ℚ (e.α *ᵥ x) *ᵥ e.α *ᵥ y := by
  rw [mulVec_mulVec, (e.monoElt x).2.1, mulVec_mulVec]
theorem alpha_eq_zero_of_positive_grade2 {k : ℕ} {x : Vec2 n ℚ} (h : x ∈ S.G D ℚ (k + 1)) : e.α *ᵥ x = 0 := by
  have o : ∀ j, ∀ u ∈ S.G D ℚ j, (e.α *ᵥ x) ⬝ᵥ killingMatrix2 B.D.L ℚ *ᵥ e.α *ᵥ u = 0 := fun j u t => by
    have := killing_ad_mulVec_left (L := B.D.L) (e.α *ᵥ D.w) (e.α *ᵥ x) (e.α *ᵥ u)
    rw [← alpha_map_bracket, ← alpha_map_bracket, show ad D.L ℚ D.w *ᵥ x = _ from h, show ad D.L ℚ D.w *ᵥ u = _ from t, mulVec_smul, mulVec_smul, mulVec_smul,
      smul_dotProduct, dotProduct_smul, ← add_eq_zero_iff_eq_neg, ← add_smul] at this
    exact (smul_eq_zero.1 this).resolve_left (by positivity)
  refine eq_zero_of_vecMul_eq_zero (killing_det_ne_zero B.D.mem) (funext fun i => ?_)
  obtain ⟨u, t⟩ := (Submodule.eq_top_of_finrank_eq (e.inj.1.trans (finrank_fin_fun ℚ).symm)).ge (Submodule.mem_top (x := Pi.single i 1))
  have : (e.α *ᵥ x) ⬝ᵥ killingMatrix2 B.D.L ℚ *ᵥ e.α *ᵥ u = 0 := by
    rw [← exists_scaled_trace_projection (D := D) u]; simp only [mulVec_add, dotProduct_add, o _ _ (proj_zero_mul_vec_mem_grade_zero u), o _ _ (proj_one_mul_vec_mem_grade_one u), o _ _ (rho_inv_mul_rho u), add_zero]
  rwa [show e.α *ᵥ u = _ from t, dotProduct_mulVec, dotProduct_single, mul_one] at this
theorem complex_joint_kernel_eq_zero {x : Vec2 n ℂ} (h : hcLe2 e.ρ x = 0) (k : hqMem3 ℂ e.α *ᵥ x = 0) : x = 0 := eq_zero_of_dual_comp fun φ => e.inj.2.1 _
  (by rw [← map_complexified_representation, h, Matrix.map_zero _ φ.map_zero]) (by rw [← dual_comp_ratCast_mulVec, k]; exact funext fun _ => φ.map_zero)
theorem rho_ad_eq_commutator (x y : Vec2 n ℂ) : hcLe2 e.ρ (ad D.L ℂ x *ᵥ y) = hcLe2 e.ρ x * hcLe2 e.ρ y - hcLe2 e.ρ y * hcLe2 e.ρ x :=
  complex_span_le (U := ⊤) (V := LinearMap.eqLocus (hcLe2 e.ρ ∘ₗ (ad D.L ℂ x).mulVecLin)
    ((LinearMap.mulLeft ℂ (hcLe2 e.ρ x) - LinearMap.mulRight ℂ (hcLe2 e.ρ x)) ∘ₗ hcLe2 e.ρ)) (fun u _ => matrix_ext_of_map_dual_eq fun φ => by
      show (hcLe2 e.ρ (ad D.L ℂ x *ᵥ _)).map φ = (_ * hcLe2 e.ρ _ - hcLe2 e.ρ _ * _).map φ
      rw [complexification_apply_rat_cast, Matrix.map_sub _ φ.map_sub, map_dual_mul_ratCast, map_rat_matrix_mul, map_complexified_representation, map_complexified_representation, ← (e.monoElt _).2.2, ← S.functional_comp_ad_mulVec]
      exact congrArg _ (funext fun i => dual_dotProduct_ratCastVec φ _ u)) (mem_rationalSpan_iff_forall_functional.2 fun _ => trivial)
theorem mem_induced_lie_iff (s : ∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) {A} : A ∈ (e.hLabelCoord U).1 ↔ ∃ x ∈ U, e.ρ x = A :=
  ⟨fun h => (LieSubalgebra.lieSpan_le (K := ⟨U.map e.ρ, by
    rintro _ _ ⟨x, a, rfl⟩ ⟨y, b, rfl⟩
    exact ⟨_, s x a y b, (e.monoElt x).2.2 y⟩⟩)).2 (fun _ k => k) h, fun h => LieSubalgebra.subset_lieSpan h⟩
variable (P) in
def H : Matrix (Fin B.E.n) (Fin n) ℚ := of fun i => Sum.elim P e.α (B.e.symm i)
theorem cast_combined_map_mulVec {R : Type} [Field R] (x : Vec2 n R) : hqMem3 R (H e P) *ᵥ x = LinearGroup.prob B.e (hqMem3 R P *ᵥ x) (hqMem3 R e.α *ᵥ x) := funext fun i => by
  obtain ⟨i | i, rfl⟩ := B.e.surjective i <;> simp only [LinearGroup.prob, H, hqMem3, mulVec, dotProduct, map_apply, of_apply, Function.comp_apply,
    Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, Matrix.row] <;> rfl
theorem pair_map_eq_iff {R : Type} {x x' : Vec2 B.IsDirectSumDecomposition.n R} {y y' : Vec2 B.D.n R} : LinearGroup.prob B.e x y = LinearGroup.prob B.e x' y' ↔ x = x' ∧ y = y' :=
  ⟨fun h => ⟨funext fun i => by simpa [LinearGroup.prob] using congrFun h (B.e (.inl i)), funext fun i => by
    simpa [LinearGroup.prob] using congrFun h (B.e (.inr i))⟩, fun h => by rw [h.1, h.2]⟩
theorem combined_map_mulVec_eq_zero_iff {R : Type} [Field R] {x : Vec2 n R} : hqMem3 R (H e P) *ᵥ x = 0 ↔ hqMem3 R P *ᵥ x = 0 ∧ hqMem3 R e.α *ᵥ x = 0 := by
  rw [cast_combined_map_mulVec, ← pair_map_eq_iff, show LinearGroup.prob B.e (0 : Vec2 _ R) 0 = 0 from funext fun i => by obtain ⟨i | i, rfl⟩ := B.e.surjective i <;> simp [LinearGroup.prob]]
theorem paired_period_eq_iff {z : B.P r} : permutationTags (B.flipFirstBlock z) = I • hqMem3 ℂ (H e P) *ᵥ ν ↔ permutationTags (B.π (MixedShimura2.tau2 z.1)) = I • hqMem3 ℂ P *ᵥ ν ∧ permutationTags z.2 = I • hqMem3 ℂ e.α *ᵥ ν := by
  rw [← mulVec_smul, ← mulVec_smul, ← mulVec_smul, cast_combined_map_mulVec, ← pair_map_eq_iff, show permutationTags (B.flipFirstBlock z) = LinearGroup.prob B.e (permutationTags (B.π (MixedShimura2.tau2 z.1))) (permutationTags z.2) from
    funext fun i => by obtain ⟨i | i, rfl⟩ := B.e.surjective i <;> simp [LinearGroup.prob, flipFirstBlock, permutationTags]]
variable (a : OptimalSubvarietyInputs)
include a
theorem exists_projected_rho_lift : ∃ P : Matrix (Fin B.IsDirectSumDecomposition.n) (Fin n) ℚ, ∀ x, B.ρ (P *ᵥ x) = castBlock (e.ρ x) := by
  choose c h using fun i => (B.sum_single_mul_eq.2.1 _).1 (projected_block_condition a (e.monoElt (Pi.single i 1)).1)
  refine ⟨(of c)ᵀ, fun x => ?_⟩
  rw [pi_eq_sum_univ' x]
  ext i j
  simp [mulVec_sum, mulVec_smul, Matrix.sum_apply, show ∀ k, (of c).row k = c k from fun _ => rfl, h, castBlock]
theorem exists_weight_lift_mem (m : μ ∈ domain2 D μ₀ U) : ∃ w ∈ U, e.α *ᵥ w = 0 ∧ ∃ v S, e.ρ w = toSubmodule2 (-1) 0 v S := by
  obtain ⟨k, k1_2, k2⟩ := (e.pt μ _).1 ⟨m.1, rfl⟩
  obtain ⟨ψ, h⟩ := Module.Projective.exists_dual_eq_one ℚ (show (-1 : ℝ) ≠ 0 by simp)
  let φ : ℂ →ₗ[ℚ] ℚ := ψ ∘ₗ imLm.restrictScalars ℚ
  refine ⟨φ ∘ ((2 * I) • μ), mem_rationalSpan_iff_forall_functional.1 ((degreeBlock U).smul_mem _ m.2) φ, ?_, ?_⟩
  · rw [← dual_comp_ratCast_mulVec, mulVec_smul, mul_smul, show I • hqMem3 ℂ e.α *ᵥ μ = _ from k1_2.symm]
    exact funext fun i => by simp [φ, permutationTags]
  · rw [← map_complexified_representation, map_smul, show (2 * I) • hcLe2 e.ρ μ = _ from k2.symm, (a.l.hMFourth g r _ k.1).2.2.1, map_lie_block]
    refine ⟨_, _, congrFun₂ (congrArg₂ toSubmodule2 ?_ (Matrix.ext fun i j => by simp [φ, MixedShimura2.local_rules])) _ _⟩
    simpa [φ, neg_eq_iff_eq_neg] using h
theorem split (s : ∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) (m : μ ∈ domain2 D μ₀ U) {d} (h : d ∈ U) (k : castBlock (e.ρ d) = 0) :
    ∃ d' ∈ U, e.ρ d' = 0 ∧ e.α *ᵥ d' = e.α *ᵥ d := by
  obtain ⟨w, hwMemU, hwSpec, v₀, S₀, hPairSpec⟩ := exists_weight_lift_mem e a m
  obtain ⟨c, b, v, S, -, -, q⟩ := (block_condition_iff_decomposition a).1 (e.monoElt d).1
  obtain rfl : b = 0 := (project_block_matrix a c b v S).symm.trans (q ▸ k)
  have M := (a.l.hML2 g r).1 ℚ
  have st : ∀ (t : ℚ), ∀ x ∈ U, ∀ v S, e.ρ x = toSubmodule2 0 0 v S → ∃ y ∈ U, e.α *ᵥ y = e.α *ᵥ x ∧
      e.ρ y = toSubmodule2 0 0 (v + t • v) (S + t • (MixedShimura2.scaledBoxBudget v₀ v + (2 : ℚ) • S)) := fun t x u v S q =>
    ⟨x + t • ad D.L ℚ w *ᵥ x, add_mem u (U.smul_mem t (s w hwMemU x u)), by simp only [mulVec_add, mulVec_smul, alpha_map_bracket, hwSpec, ad_zero]; simp, by
      rw [map_add, map_smul, (e.monoElt w).2.2, q, hPairSpec, (M _ _ 0 _ _ _ _ _ _).2.2.2.2 (by simp [Siegel2.IsInfinitesimallySymplectic]) (by simp [Siegel2.IsInfinitesimallySymplectic]),
        (M _ _ _ _ _ _ _ _ _).1]; simp⟩
  obtain ⟨x, x1, scaled_C_zero_add_beta_le_C_zero_aux, hxSpec⟩ := st (-1) _ (add_mem h (U.smul_mem c hwMemU)) (v + c • v₀) (S + c • S₀) (by
    rw [map_add, map_smul, q, hPairSpec, (M _ _ _ _ _ _ _ _ _).1]; simp)
  obtain ⟨y, theta_mem_projective_cone, y2, hYStep⟩ := st (-2⁻¹) x x1 _ _ hxSpec
  refine ⟨y, theta_mem_projective_cone, hYStep.trans (.trans ?_ ((M 0 0 (-1) 0 0 0 0 0 0).1.symm.trans (by simp))), by
    rw [y2, scaled_C_zero_add_beta_le_C_zero_aux, mulVec_add, mulVec_smul, hwSpec, smul_zero, add_zero]⟩
  simp only [neg_smul, one_smul, add_neg_cancel, smul_zero, neg_zero, add_zero, mul_zero, show MixedShimura2.scaledBoxBudget v₀ 0 = 0 by simp [MixedShimura2.scaledBoxBudget], zero_add,
    inv_smul_smul₀ (two_ne_zero' ℚ)]
variable (p : ∀ x, B.ρ (P *ᵥ x) = castBlock (e.ρ x))
include p
theorem combined_map_intertwines_ad (x : Vec2 n ℚ) : H e P * ad D.L ℚ x = ad B.E.L ℚ (H e P *ᵥ x) * H e P := matrix_ext_of_mul_vec fun y => by
  have h := cast_combined_map_mulVec (R := ℚ) e (P := P)
  simp only [ratCastMatrix_rat] at h
  rw [← mulVec_mulVec, ← mulVec_mulVec, h, h, h, B.levelPowerOperator_prod.1, alpha_map_bracket, show P *ᵥ ad D.L ℚ x *ᵥ y = ad B.IsDirectSumDecomposition.L ℚ (P *ᵥ x) *ᵥ P *ᵥ y from
    B.sum_single_mul_eq.1 (by rw [B.sum_single_mul_eq.2.2.2.1, p, p, p, (e.monoElt x).2.2]; exact block_projection_lie_bracket a (e.monoElt x).1 (e.monoElt y).1)]
  simp [LinearGroup.shiftedVertexProduct, LinearGroup.prob, submatrix_mulVec_equiv, fromBlocks_mulVec, Function.comp_assoc]
theorem complex_combined_map_bracket (x y : Vec2 n ℂ) : hqMem3 ℂ (H e P) *ᵥ ad D.L ℂ x *ᵥ y = ad B.E.L ℂ (hqMem3 ℂ (H e P) *ᵥ x) *ᵥ hqMem3 ℂ (H e P) *ᵥ y := by
  rw [mulVec_mulVec, mulVec_mulVec]
  exact congrArg (· *ᵥ y) (matrix_ext_of_map_dual_eq fun φ => by rw [map_rat_matrix_mul, map_dual_mul_ratCast, S.functional_comp_ad_mulVec, S.functional_comp_ad_mulVec, dual_comp_ratCast_mulVec, combined_map_intertwines_ad e a p])
omit a in
theorem induced_second_eq_map : (e.hLabelCoord U).2 = U.map (H e P).mulVecLin := le_antisymm (Submodule.span_le.2 fun _ ⟨x, u, _, h, k⟩ =>
  ⟨x, u, (cast_combined_map_mulVec e x).trans (by rw [k, B.sum_single_mul_eq.1 (h.trans (p x).symm)]; rfl)⟩) fun _ ⟨x, u, h⟩ =>
    Submodule.subset_span ⟨x, u, _, p x, h.symm.trans (cast_combined_map_mulVec e x)⟩
theorem period_eq_of_complex_structure_eq {T : CoordinateFamily (g + r)} (k : T ∈ MixedShimura2.siegelBlockMatrices g r) (h : MixedShimura2.inducedMap T = (2 * I) • hcLe2 e.ρ ν) : permutationTags (B.π (MixedShimura2.tau2 T)) = I • hqMem3 ℂ P *ᵥ ν := by
  have := congrArg castBlock h
  rw [(a.l.hMFourth g r _ k).2.2.1, ((a.l.hML2 g r).1 ℂ _ 0 0 _ 0 _ 0 _ 0).2.2.1, B.sum_single_mul_eq.2.2.2.2.2 (MixedShimura2.tau2 T) k.2, ← map_smul,
    show castBlock (hcLe2 e.ρ _) = hcLe2 B.ρ (hqMem3 ℂ P *ᵥ ((2 * I) • ν)) from matrix_ext_of_map_dual_eq fun φ => by rw [map_complexified_representation, dual_comp_ratCast_mulVec, p, ← map_complexified_representation]; rfl,
    show MixedShimura2.local_rules _ = hcLe2 B.ρ ((2 : ℂ) • permutationTags (B.π (MixedShimura2.tau2 T))) from Matrix.ext fun i j => by
      simp [MixedShimura2.local_rules, hcLe2, Fintype.linearCombination_apply, Matrix.sum_apply, permutationTags, Siegel2.toR, toC, Finset.mul_sum, mul_assoc], ← sub_eq_zero, ← map_sub] at this
  have := eq_zero_of_dual_comp fun φ => B.sum_single_mul_eq.1 ((map_complexified_representation B.ρ φ _).symm.trans (by rw [this, Matrix.map_zero _ φ.map_zero, map_zero]))
  rwa [mulVec_smul, mul_smul, ← smul_sub, smul_eq_zero_iff_right two_ne_zero, sub_eq_zero] at this
theorem sigma_mem_and_period_identities (m : μ ∈ hermitianDomain2 D μ₀) : e.σ μ ∈ B.X r ∧ MixedShimura2.inducedMap (e.σ μ).1 = (2 * I) • hcLe2 e.ρ μ ∧ permutationTags (B.flipFirstBlock (e.σ μ)) = I • hqMem3 ℂ (H e P) *ᵥ μ :=
  let ⟨k, k1_2, k2⟩ := (e.pt μ _).1 ⟨m, rfl⟩; ⟨k, k2, (paired_period_eq_iff e).2 ⟨period_eq_of_complex_structure_eq e a p k.1 k2, k1_2⟩⟩
theorem admissible_extension_iff_mem_span {l : B.L r} (m : μ ∈ hermitianDomain2 D μ₀) : IsAdmissibleExtension l (e.σ μ) ↔ (∀ A ∈ l.1, IsParabolicInfinitesimal A) ∧ B.E.Sub l.2 ∧
    μ ∈ degreeBlock (l.1.toSubmodule.comap e.ρ ⊓ l.2.comap (H e P).mulVecLin) := by
  obtain ⟨k, k1_2, k2⟩ := sigma_mem_and_period_identities e a p m
  have h1 : MixedShimura2.inducedMap (e.σ μ).1 ∈ MixedShimura2.degreeBlock l.1 ↔ ∀ φ : ℂ →ₗ[ℚ] ℚ, e.ρ (φ ∘ μ) ∈ l.1 := by
    rw [k1_2, Submodule.smul_mem_iff _ (by simp)]
    exact (MixedShimura2.LocalUniformization.mem_scalar_extension_iff_map_mem (U := l.1.toSubmodule)).trans (forall_congr' fun φ => by rw [map_complexified_representation]; rfl)
  have h2 : B.flipFirstBlock (e.σ μ) ∈ project2 l.2 ↔ ∀ φ : ℂ →ₗ[ℚ] ℚ, H e P *ᵥ (φ ∘ μ) ∈ l.2 := by
    simp only [← LT.A.ofReal_mem_rationalSpan_iff, k2, Submodule.smul_mem_iff _ I_ne_zero, mem_rationalSpan_iff_forall_functional, dual_comp_ratCast_mulVec]
  exact ⟨fun h => ⟨h.1.2.1, h.2.2.1, mem_rationalSpan_iff_forall_functional.2 fun φ => ⟨h1.1 h.1.2.2 φ, h2.1 h.2.2.2 φ⟩⟩, fun h => ⟨⟨k.1, h.1, h1.2 fun φ =>
    (mem_rationalSpan_iff_forall_functional.1 h.2.2 φ).1⟩, (B.levelPowerOperator_prod.2.1 _ _).2 ⟨B.sum_single_mul_eq.2.2.2.2.1.mapsTo k.1.2, k.2⟩, h.2.1, h2.2 fun φ => (mem_rationalSpan_iff_forall_functional.1 h.2.2 φ).2⟩⟩
theorem induced_pair_admissible (s : ∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) (m : μ ∈ domain2 D μ₀ U) : IsAdmissibleExtension (e.hLabelCoord U) (e.σ μ) :=
  (admissible_extension_iff_mem_span e a p m.1).2 ⟨fun A h => let ⟨x, _, k⟩ := (mem_induced_lie_iff e s).1 h; k ▸ (e.monoElt x).1, by
    rw [induced_second_eq_map e p]
    rintro _ ⟨x, u, rfl⟩ _ ⟨y, v, rfl⟩
    exact ⟨_, s x u y v, by simp only [mulVecLin_apply, mulVec_mulVec, combined_map_intertwines_ad e a p]⟩,
  mem_rationalSpan_iff_forall_functional.2 fun φ => have u := mem_rationalSpan_iff_forall_functional.1 m.2 φ; ⟨(mem_induced_lie_iff e s).2 ⟨_, u, rfl⟩, (induced_second_eq_map e p).ge ⟨_, u, rfl⟩⟩⟩
omit a p in
theorem complex_span_map_le {m : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) : degreeBlock (U.map A.mulVecLin) ≤ (degreeBlock U).map (hqMem3 ℂ A).mulVecLin :=
  complex_span_le (by rintro _ ⟨x, u, rfl⟩; exact ⟨_, cast_mem_complex_span u, ratCastMatrix_mulVec_ratCastVec A x⟩)
theorem lift (s : ∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) (m : μ ∈ domain2 D μ₀ U) {z} (h : IsAdmissibleExtension (e.hLabelCoord U) z) :
    z ∈ e.σ '' domain2 D μ₀ U := by
  obtain ⟨x, x1, scaled_C_zero_add_beta_le_C_zero_aux⟩ := (Submodule.span_le (p := (degreeBlock U).map (hcLe2 e.ρ))).2 (by
    rintro _ ⟨A, k, rfl⟩
    obtain ⟨x, u, rfl⟩ := (mem_induced_lie_iff e s).1 k
    exact ⟨_, cast_mem_complex_span u, complexification_apply_rat_cast _ x⟩) ((MixedShimura2.degreeBlock _).smul_mem (2 * I)⁻¹ h.1.2.2)
  obtain ⟨y, theta_mem_projective_cone, y2⟩ := complex_span_map_le _ (induced_second_eq_map e p ▸ (degreeBlock _).smul_mem I⁻¹ (LT.A.ofReal_mem_rationalSpan_iff.2 h.2.2.2))
  rw [eq_inv_smul_iff₀ (by simp), eq_comm] at scaled_C_zero_add_beta_le_C_zero_aux y2
  replace y2 := (paired_period_eq_iff e).1 y2
  obtain ⟨k, ⟨k1_2, k2⟩, hkSpec⟩ := complex_span_le (U := U ⊓ LinearMap.ker P.mulVecLin) (V := ((degreeBlock U ⊓ LinearMap.ker (hcLe2 e.ρ)).map (hqMem3 ℂ e.α).mulVecLin).comap
    (hqMem3 ℂ e.α).mulVecLin) (fun d u => let ⟨d', b, c, q⟩ := split e a s m u.1 (by rw [← p, show P *ᵥ d = 0 from u.2, map_zero])
      ⟨_, ⟨cast_mem_complex_span b, (complexification_apply_rat_cast _ d').trans (c ▸ Matrix.map_zero _ Rat.cast_zero)⟩, (ratCastMatrix_mulVec_ratCastVec _ d').trans (q ▸ (ratCastMatrix_mulVec_ratCastVec _ d).symm)⟩)
    (mem_rationalSpan_iff_forall_functional.2 fun φ => ⟨mem_rationalSpan_iff_forall_functional.1 (sub_mem x1 theta_mem_projective_cone) φ, (dual_comp_ratCast_mulVec φ P _).symm.trans (by
      rw [mulVec_sub, smul_right_injective _ I_ne_zero ((period_eq_of_complex_structure_eq e a p h.1.1 scaled_C_zero_add_beta_le_C_zero_aux).symm.trans y2.1), sub_self]
      exact funext fun _ => φ.map_zero)⟩)
  have := (e.pt (x - k) z).2 ⟨⟨h.1.1, ((B.levelPowerOperator_prod.2.1 _ _).1 h.2.1).2⟩, y2.2.trans (congrArg _ (show _ = hqMem3 ℂ e.α *ᵥ _ by
    rw [mulVec_sub, show hqMem3 ℂ e.α *ᵥ k = hqMem3 ℂ e.α *ᵥ _ from hkSpec, mulVec_sub, sub_sub_cancel])),
    scaled_C_zero_add_beta_le_C_zero_aux.trans (congrArg _ (show _ = hcLe2 e.ρ _ by rw [map_sub, show hcLe2 e.ρ k = 0 from k2, sub_zero]))⟩
  exact ⟨_, ⟨this.1, sub_mem x1 k1_2⟩, this.2.symm⟩
variable (m : μ ∈ hermitianDomain2 D μ₀)
include m
theorem smul_rho_ad_eq_commutator (x) : (2 * I) • hcLe2 e.ρ (ad D.L ℂ μ *ᵥ x) = MixedShimura2.inducedMap (e.σ μ).1 * hcLe2 e.ρ x - hcLe2 e.ρ x * MixedShimura2.inducedMap (e.σ μ).1 := by
  rw [rho_ad_eq_commutator, (sigma_mem_and_period_identities e a p m).2.1, smul_sub, smul_mul_assoc, mul_smul_comm]
theorem bracket_h_e_self (x) : ad B.E.L ℂ (permutationTags (B.flipFirstBlock (e.σ μ))) *ᵥ hqMem3 ℂ (H e P) *ᵥ x = I • hqMem3 ℂ (H e P) *ᵥ ad D.L ℂ μ *ᵥ x := by
  rw [complex_combined_map_bracket e a p, (sigma_mem_and_period_identities e a p m).2.2, ad_smul, smul_mulVec]
theorem top : IsAdmissibleExtension (e.hLabelCoord ⊤) (e.σ μ) := induced_pair_admissible e a p (fun _ _ _ _ => trivial) ⟨m, mem_rationalSpan_iff_forall_functional.2 fun _ => trivial⟩
theorem det_ne_zero_of_embedding : (MixedShimura2.periodBasisMatrix (e.σ μ).1).det ≠ 0 := (a.l.hMFourth g r _ (sigma_mem_and_period_identities e a p m).1.1).1
theorem projection_mem_neg_eigenspace (x) : Q (ad D.L ℂ μ) x ∈ E (ad D.L ℂ μ) := mem_neg_eigenspace_iff.2 (by
  suffices ad D.L ℂ μ *ᵥ ad D.L ℂ μ *ᵥ ad D.L ℂ μ *ᵥ x = ad D.L ℂ μ *ᵥ x by rw [Q, mulVec_smul, mulVec_sub, ← smul_neg, neg_sub, this]
  refine sub_eq_zero.1 (complex_joint_kernel_eq_zero e ?_ ((combined_map_mulVec_eq_zero_iff e (P := P)).1 ?_).2)
  · have := complex_structure_mul_self (det_ne_zero_of_embedding e a p m)
    rw [(sigma_mem_and_period_identities e a p m).2.1, smul_mul_smul_comm, show 2 * I * (2 * I) = -4 by linear_combination 4 * I_mul_I, neg_smul, neg_inj,
      ← eq_inv_smul_iff₀ (by simp)] at this
    simp only [map_sub, rho_ad_eq_commutator, mul_sub, sub_mul, ← mul_assoc, this]
    simp only [mul_assoc, this, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    module
  · have := congrArg (· *ᵥ hqMem3 ℂ (H e P) *ᵥ x) (ad_complex_cube (connectedComponentIn_subset _ _ (top e a p m).2.1))
    simp only [pow_succ, pow_zero, one_mul, ← mulVec_mulVec, neg_mulVec, bracket_h_e_self e a p m, mulVec_smul] at this
    rw [smul_smul, I_mul_I, neg_one_smul, neg_inj] at this
    rw [mulVec_sub, cancel_I_smul this, sub_self])
theorem projection_intertwines (x) : B.E.pm (B.flipFirstBlock (e.σ μ)) *ᵥ hqMem3 ℂ (H e P) *ᵥ x = hqMem3 ℂ (H e P) *ᵥ Q (ad D.L ℂ μ) x := by
  simp only [Q, Datum2.pm, Datum2.complexAdjoint, pow_two, smul_mulVec, sub_mulVec, ← mulVec_mulVec, bracket_h_e_self e a p m, mulVec_smul, mulVec_sub, smul_smul, I_mul_I]
  module
theorem hDeltaLe4 (x) : ev e.ρ (e.σ μ).1 (ad D.L ℂ μ *ᵥ x) = -ev e.ρ (e.σ μ).1 x := (smul_right_inj (show 2 * I ≠ 0 by simp)).1 (by
  have d := det_ne_zero_of_embedding e a p m
  simp only [ev, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, smul_rho_ad_eq_commutator e a p m, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, MixedShimura2.LocalUniformization.period_projection_eigen d, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ (MixedShimura2.inducedMap _), ((MixedShimura2.LocalUniformization.adapted_iff_eigen _ _).1 ((MixedShimura2.LocalUniformization.graph_condition_iff_eq d _).2 rfl)).1, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul]
  module)
theorem slice_eq_map_neg_eigenspace : B.E.slice (e.hLabelCoord ⊤).2 (B.flipFirstBlock (e.σ μ)) = (E (ad D.L ℂ μ)).map (hqMem3 ℂ (H e P)).mulVecLin := by
  rw [induced_second_eq_map e p]
  refine le_antisymm (fun y h => ?_) ?_
  · obtain ⟨x, -, rfl⟩ := complex_span_map_le _ h.1
    obtain ⟨u, t⟩ := h.2
    refine ⟨_, projection_mem_neg_eigenspace e a p m x, (projection_intertwines e a p m x).symm.trans ?_⟩
    simp only [mulVecLin_apply] at t ⊢
    rw [← t, mulVec_mulVec, lowerProj_idempotent (connectedComponentIn_subset _ _ (top e a p m).2.1)]
  · rintro _ ⟨x, h, rfl⟩
    refine ⟨mem_rationalSpan_iff_forall_functional.2 fun φ => ⟨_, trivial, (dual_comp_ratCast_mulVec φ _ x).symm⟩, _, (projection_intertwines e a p m x).trans (congrArg (hqMem3 ℂ (H e P) *ᵥ ·) ?_)⟩
    simp only [Q, mem_neg_eigenspace_iff.1 h, mulVec_neg]; module
theorem e2 : MixedShimura2.hFinMod ((e.hLabelCoord ⊤).1 ⊓ blockKernel g r) (e.σ μ).1 =
    finrank ℂ ((E (ad D.L ℂ μ) ⊓ LinearMap.ker (hqMem3 ℂ (H e P)).mulVecLin).map (ev e.ρ (e.σ μ).1)) := by
  have s : ∀ x ∈ (⊤ : RationalSubspace n), ∀ y ∈ (⊤ : RationalSubspace n), ad D.L ℚ x *ᵥ y ∈ (⊤ : RationalSubspace n) := fun _ _ _ _ => trivial
  refine congrArg (fun W : Submodule ℂ _ => finrank ℂ W) (le_antisymm (Submodule.span_le.2 ?_) (Submodule.map_le_iff_le_comap.2 fun x h =>
    complex_span_le (U := LinearMap.ker (H e P).mulVecLin) (fun u t => ?_) (mem_rationalSpan_iff_forall_functional.2 fun φ => (dual_comp_ratCast_mulVec φ _ x).symm.trans ?_)))
  · rintro _ ⟨A, ⟨u, v⟩, rfl⟩
    obtain ⟨x, -, rfl⟩ := (mem_induced_lie_iff e s).1 u
    have v := ((mem_block_kernel_iff a).1 v).2
    obtain ⟨y, -, theta_mem_projective_cone, y2⟩ := split e a s ⟨m, mem_rationalSpan_iff_forall_functional.2 fun _ => trivial⟩ trivial v
    have t : H e P *ᵥ (x - y) = 0 := (combined_map_mulVec_eq_zero_iff e (R := ℚ)).2 ⟨B.sum_single_mul_eq.1 (by rw [ratCastMatrix_rat, p, map_sub, theta_mem_projective_cone, sub_zero, v, map_zero]), by
      rw [ratCastMatrix_rat, mulVec_sub, y2, sub_self]⟩
    refine ⟨_, ⟨projection_mem_neg_eigenspace e a p m (splitting_map ℂ (x - y)), (projection_intertwines e a p m _).symm.trans (by rw [ratCastMatrix_mulVec_ratCastVec, t]; simp [← Pi.zero_def])⟩, ?_⟩
    rw [Q, map_smul, map_sub, hDeltaLe4 e a p m, hDeltaLe4 e a p m, ev_rat_cast, map_sub, theta_mem_projective_cone, sub_zero]
    beta_reduce
    module
  · exact Submodule.subset_span ⟨e.ρ u, ⟨(mem_induced_lie_iff e s).2 ⟨u, trivial, rfl⟩, (mem_block_kernel_iff a).2 ⟨(e.monoElt u).1, by
      rw [← p, show P *ᵥ u = 0 from ((combined_map_mulVec_eq_zero_iff e (R := ℚ)).1 t).1, map_zero]⟩⟩, (ev_rat_cast _ _ u).symm⟩
  · rw [show hqMem3 ℂ (H e P) *ᵥ x = 0 from h.2]; exact funext fun _ => φ.map_zero
theorem dim (overflow_le_bucket_capacity : F.SpecialLieStructure) : hFinMod (e.hLabelCoord ⊤) (e.σ μ) = n - (ad D.L ℂ μ + 1).rank := by
  have u : (e.hLabelCoord ⊤).2 ≤ Submodule.span ℚ {b | ∃ A ∈ (e.hLabelCoord ⊤).1, castBlock A = B.ρ fun i => b (B.e (.inl i))} := by
    rw [induced_second_eq_map e p]
    rintro _ ⟨x, -, rfl⟩
    exact Submodule.subset_span ⟨_, (mem_induced_lie_iff e (U := ⊤) fun _ _ _ _ => trivial).2 ⟨x, trivial, rfl⟩, (p x).symm.trans (congrArg _ (funext fun i => by
      rw [mulVecLin_apply, show H e P *ᵥ x = _ from cast_combined_map_mulVec (R := ℚ) e x]; simp [LinearGroup.prob, ratCastMatrix_rat]))⟩
  have v := finrank_map_eq_of_ker_trivial_on (ev e.ρ (e.σ μ).1) (E (ad D.L ℂ μ) ⊓ LinearMap.ker (hqMem3 ℂ (H e P)).mulVecLin) fun x h z => complex_joint_kernel_eq_zero e (eq_zero_of_commutator_and_evaluation (det_ne_zero_of_embedding e a p m) (by
    have := smul_rho_ad_eq_commutator e a p m x
    rw [mem_neg_eigenspace_iff.1 h.1, map_neg, smul_neg] at this
    rw [sub_eq_add_neg, this, add_sub_cancel]) z) ((combined_map_mulVec_eq_zero_iff e).1 h.2).2
  have w := (ad D.L ℂ μ + 1).mulVecLin.finrank_range_add_finrank_ker.trans (finrank_fin_fun ℂ)
  rw [hFinMod, inf_eq_left.2 u, ← (overflow_le_bucket_capacity _ _ _ (compatible_of_admissible (top e a p m).2)).2.2.2.2.2.2.1, slice_eq_map_neg_eigenspace e a p m, ← blockKernel, e2 e a p m, v, add_comm, survives]
  exact eq_tsub_of_add_eq ((add_comm _ _).trans w)
omit p e m
theorem embedding_domain_correspondence2 (x : LieAndAnalyticInputs) (l1 : SpecialSubvarietyAxioms) : embeddingDomainCorrespondence := by
  intro n D μ₀ m g r B 𝔲 e
  obtain ⟨P, p⟩ := exists_projected_rho_lift e a
  have M := a.l.hML2 g r
  have u0 : ∀ y ∈ D.u, e.α *ᵥ y = 0 := fun y h => alpha_eq_zero_of_positive_grade2 e (k := 1) (D.low h)
  refine ⟨dim e a p (mem_connectedComponentIn m) x.overflow_le_bucket_capacity, ?_, fun U s μ h => ⟨induced_pair_admissible e a p s h, fun k A u => ?_, Set.ext fun z =>
    ((((l1 g r B).2 _ _).1 (induced_pair_admissible e a p s h)).2 z).trans ⟨lift e a p s h, fun ⟨ν, b, c⟩ => c ▸ induced_pair_admissible e a p s b⟩⟩, fun l μ h k u => ?_⟩
  · have z : toSubmodule2 0 0 0 0 = (0 : MatrixFamily (g + r) ℚ) := by simpa using (M.1 ℚ 0 0 (-1) 0 0 0 0 0 0).1.symm
    let f : MixedShimura2.ReducedFourVertexData r ℚ →ₗ[ℚ] MatrixFamily (g + r) ℚ :=
      { toFun := toSubmodule2 0 0 0
        map_add' := fun S S' => by simpa using (M.1 ℚ         0 0 1 0 0 0 0 S S').1.symm
        map_smul' := fun t S => by simpa [z] using (M.1       ℚ 0 0 t 0 0 0 0 0 S).1.symm }
    rw [← finrank_map_eq_of_ker_trivial_on f 𝔲 fun S _ q => ((M.1 ℚ 0 0 0 0 0 0 0      S 0).2.1.1 (q.trans z.symm)).2.2.2, ← finrank_map_eq_of_ker_trivial_on e.ρ D.u fun y h q => e.inj.2.1 y q (u0 y h),
      show 𝔲.map f = D.u.map e.ρ from Submodule.ext fun       A => by
        simpa only [Submodule.mem_map, eq_comm, f, LinearMap.coe_mk, AddHom.coe_mk] using (M.2.2.1 𝔲 A).symm.trans (e.hyPolar.2 A)]
  · obtain ⟨y, b, rfl⟩ := (e.hyPolar.2 A).1 u
    exact (mem_induced_lie_iff e s).2 ⟨y, k b, rfl⟩
  have t := (admissible_extension_iff_mem_span e a p h).1 k
  refine ⟨l.1.toSubmodule.comap e.ρ ⊓ l.2.comap (H e P).mulVecLin, fun y b z c => ⟨show e.ρ _ ∈ l.1 from (e.monoElt y).2.2 z ▸ l.1.lie_mem b.1 c.1,
    show H e P *ᵥ _ ∈ l.2 by rw [mulVec_mulVec, combined_map_intertwines_ad e a p, ← mulVec_mulVec]; exact t.2.1 _ b.2 _ c.2⟩, fun y b => ?_,
    Set.ext fun ν => and_congr_right fun c => .symm (((((l1 g r B).2 _ _).1 k).2 _).trans ((admissible_extension_iff_mem_span e a p c).trans
      ⟨fun q => q.2.2, fun q => ⟨t.1, t.2.1, q⟩⟩))⟩
  have c := (e.hyPolar.2 _).2 ⟨y, b, rfl⟩
  obtain ⟨S, -, q⟩ := (M.2.2.1 𝔲 _).1 c
  exact ⟨u c, show H e P *ᵥ y ∈ l.2 from ((combined_map_mulVec_eq_zero_iff e (R := ℚ)).2 ⟨B.sum_single_mul_eq.1 (by rw [ratCastMatrix_rat, p, q, project_block_matrix a, map_zero]), u0 y b⟩).symm ▸ zero_mem _⟩

end MixedShimura3.EmbeddingDomains
