/- Reading edition
Lifts integral matrices with integral inverses to general linear group elements, defines
admissible automorphisms of a Lie datum, and shows the induced mapped lift preserves the
associated symplectic form.
-/

import P.Shimura.A.ArithmeticLiftsOfPeriodTransformations

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace MixedShimura3.ProjectiveVarieties2
open Matrix Complex PureShimura2 PureShimura2.L MixedShimura3.S
open Siegel2 (SymplecticIndex IsInfinitesimallySymplectic MatrixFamily hcLe2 intToRat SubFamily EventuallyOnPositiveMultiples)
open MixedShimura2 (toSubmodule2 scaledBoxBudget matrixBlock jacobiBlockMatrix e3 IsPowerProductForm ReducedFourVertexData tau2 local_rules FixesLowVectors IsLowFixingSymplectic)
variable {n g r : ℕ} {D : ActionCompatibilityData n} {μ₀ μ μ' : Vec2 n ℂ} {B : MixedDatum g} {𝔲 : MixedShimura2.Sub r} (e : CoordinateRankEmbedding D μ₀ r B 𝔲)

theorem int_matrix_cast_injective2 {a b : Type} {A A' : Matrix a b ℤ} (h : A.map (Int.castRingHom ℚ) = A'.map (Int.castRingHom ℚ)) : A = A' :=
  Matrix.map_injective Int.cast_injective h
theorem exists_intGL_of_integral_inverse {u u' : SquareMatrix n ℚ} (h : Support2 1 u) (h' : Support2 1 u') (i : u * u' = 1) : ∃ γ : IntGL n, castMap2 γ = u := by
  obtain ⟨Z, rfl⟩ := h.lift
  obtain ⟨Z', rfl⟩ := h'.lift
  have : Z * Z' = 1 := int_matrix_cast_injective2 (by rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]; exact i)
  exact ⟨⟨Z, Z', this, mul_eq_one_comm.1 this⟩, rfl⟩
theorem exists_lift_of_integral2 {β : MatrixFamily (g + r) ℚ} (h : Support2 1 β) (p : IsLowFixingSymplectic β) : ∃ γ : SubFamily (g + r), FixesLowVectors γ ∧ intToRat γ.1 = β := by
  obtain ⟨Z, rfl⟩ := h.lift
  have j : (J (Fin (g + r)) ℤ).map (Int.castRingHom ℚ) = J _ ℚ := by ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite]
  refine ⟨⟨Z, SymplecticGroup.mem_iff.2 (int_matrix_cast_injective2 ?_)⟩, fun k => funext fun i => Int.cast_injective (α := ℚ) ?_, rfl⟩
  · rw [Matrix.map_mul, Matrix.map_mul, j]; exact SymplecticGroup.mem_iff.1 p.1
  · simpa [MixedShimura2.low, Pi.single_apply] using congrFun (p.2 k) i
theorem is_aut_of_preserves_lie_and_mem {E : Datum2} {δ : IntGL E.n} (h : harm E.L (castMap2 δ)) {y} (m : y ∈ E.X) (m' : act2 δ y ∈ E.X) : PureShimura2.IsAut2 E.L E.y₀ δ := by
  have sub : ∀ {δ : IntGL E.n}, harm E.L (castMap2 δ) → ∀ y ∈ E.X, act2 δ y ∈ E.X → act2 δ '' E.X ⊆ E.X := fun {δ} h y m m' => by
    refine .trans ((isPreconnected_connectedComponentIn.image _ (continuous_const.matrix_mulVec continuous_id).continuousOn).subset_connectedComponentIn
      ⟨y, m, rfl⟩ ?_) (connectedComponentIn_eq m').ge
    rintro _ ⟨x, o, rfl⟩
    exact harm.periodPoints2 (by rw [hgZero2, ← cast_rational_matrix_eq_int_cast]; exact hRatioBound5.1 h) (cast_integral_matrix_inv_products δ).1 (connectedComponentIn_subset _ _ o)
  refine ⟨fun x => int_matrix_cast_injective2 ?_, (sub h y m m').antisymm fun z o => ⟨act2 δ⁻¹ z, sub (h.inv2 (rational_matrix_mul_inv δ).1) _ m' ?_ ⟨z, o, rfl⟩, ?_⟩⟩
  · have c : ∀ x, (ad E.L ℤ x).map (Int.castRingHom ℚ) = ad E.L ℚ (Int.castRingHom ℚ ∘ x) := fun x => by
      ext; simp only [ad, map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]; simp
    rw [Matrix.map_mul, Matrix.map_mul, c, c, show Int.castRingHom ℚ ∘ (δ.1 *ᵥ x) = _ from funext (RingHom.map_mulVec _ _ _)]
    exact h _
  · rwa [act2, act2, mulVec_mulVec, (cast_integral_matrix_inv_products δ).2, one_mulVec]
  · rw [act2, act2, mulVec_mulVec, (cast_integral_matrix_inv_products δ).1, one_mulVec]
theorem posDef_sum_conj {a ι : Type} [Fintype a] [DecidableEq a] [Fintype ι] {Q : Matrix a a ℝ} {E : ι → Matrix a a ℝ} (p : Q.PosDef)
    (h : ∑ j, E j = 1) : (∑ j, (E j)ᵀ * Q * E j).PosDef :=
  .of_dotProduct_mulVec_pos (show _ᵀ = _ by simp [transpose_sum, transpose_mul, posDef_transpose_eq p, mul_assoc]) fun x z => by
    simp only [sum_mulVec, dotProduct_sum, ← mulVec_mulVec, star_trivial, dotProduct_mulVec x, vecMul_transpose]
    obtain ⟨j, o⟩ := not_forall.1 fun c : ∀ j, E j *ᵥ x = 0 => z (by rw [← one_mulVec x, ← h, sum_mulVec]; simp [c])
    exact Finset.sum_pos' (fun j _ => p.posSemidef.dotProduct_mulVec_nonneg _) ⟨j, Finset.mem_univ _, p.dotProduct_mulVec_pos o⟩
theorem denominator_mul_inv_height_pow_le {a : Type} [Fintype a] [DecidableEq a] {K K' : Matrix a a ℚ} {θ} (s : Kᵀ = -K) (s' : K'ᵀ = -K') (p : (hqMem3 ℝ K * θ).PosDef)
    (p' : (hqMem3 ℝ K' * θ).PosDef) : hqMem3 ℝ (K⁻¹ * K') * θ = θ * hqMem3 ℝ (K⁻¹ * K') := by
  have k : hqMem3 ℝ K⁻¹ * hqMem3 ℝ K = 1 := by rw [← ratCastMatrix_mul2, inv_mul_of_pos_def_mul p, ratCastMatrix_one]
  have t : ∀ {K : Matrix a a ℚ}, Kᵀ = -K → (hqMem3 ℝ K * θ).PosDef → hqMem3 ℝ K * θ = -(θᵀ * hqMem3 ℝ K) := fun s p => by
    rw [← posDef_transpose_eq p, transpose_mul, ← cast_transpose, s, ← mul_neg]; exact congrArg _ (Matrix.ext fun _ _ => Rat.cast_neg _)
  rw [ratCastMatrix_mul2]
  linear_combination (norm := noncomm_ring) hqMem3 ℝ K⁻¹ * t s' p' - hqMem3 ℝ K⁻¹ * t s p * hqMem3 ℝ K⁻¹ * hqMem3 ℝ K' + k * θ * hqMem3 ℝ K⁻¹ * hqMem3 ℝ K' +
    hqMem3 ℝ K⁻¹ * θᵀ * mul_eq_one_comm.1 k * hqMem3 ℝ K'
theorem symplectic_pairing_eq_half_diagonal (j : Fin r) (x y : Vec2 n ℚ) : (valClosure e j *ᵥ x) ⬝ᵥ (-J (Fin g) ℚ) *ᵥ valClosure e j *ᵥ y = 2⁻¹ * scaledBoxBudget (translationBlock e x) (translationBlock e y) j j := by
  rw [scaledBoxBudget, Matrix.sub_apply, ← transpose_apply ((translationBlock e y)ᵀ * _ * _), transpose_mul, transpose_mul, J_transpose, transpose_transpose,
    Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg, neg_mulVec, dotProduct_neg, mul_vec_eq_translation_block_column, mul_vec_eq_translation_block_column, Matrix.neg_apply]
  exact (show ∀ t : ℚ, -t = 2⁻¹ * (-t - t) from fun _ => by ring) _

variable (D μ₀) in
structure IsAdmissible10 (u : SquareMatrix n ℚ) : Prop where
  hm : harm D.L u
  fix : ∀ s ∈ G D ℚ 2, u *ᵥ s = s
  hi : ∀ y, jNumeratorPoly2 D ℚ *ᵥ y = 0 → jNumeratorPoly2 D ℚ *ᵥ u *ᵥ y = 0
  w : jNumeratorPoly2 D ℚ *ᵥ u *ᵥ D.w = D.w
  mem : hqMem3 ℂ u *ᵥ μ₀ ∈ hermitianDomain2 D μ₀
theorem scale2 : jNumeratorPoly2 D ℚ *ᵥ D.w = D.w := (proj_of_mem_grade_zero w0).1
theorem ad_decomp (x : Vec2 n ℚ) : ad D.L ℚ D.w *ᵥ x = hMulBound6 D ℚ *ᵥ x + (2 : ℚ) • BinaryPolynomial2 D ℚ *ᵥ x := by
  conv_lhs => rw [← exists_scaled_trace_projection (D := D) x, mulVec_add, mulVec_add, show ad D.L ℚ D.w *ᵥ _ = _ from proj_zero_mul_vec_mem_grade_zero x, show ad D.L ℚ D.w *ᵥ _ = _ from proj_one_mul_vec_mem_grade_one x,
    show ad D.L ℚ D.w *ᵥ _ = _ from rho_inv_mul_rho x]
  simp
def inducedAction2 (F : Fin r → Matrix (Fin n) (SymplecticIndex g) ℚ) (u : SquareMatrix n ℚ) : MatrixFamily g ℚ := ∑ j, valClosure e j * u * F j
variable {u u' : SquareMatrix n ℚ}
theorem IsAdmissible10.slotDegree (q : IsAdmissible10 D μ₀ u) (i : u * u' = 1) (x : Vec2 n ℚ) : slotDegree D ℚ (u *ᵥ x) = slotDegree D ℚ x := by
  have : killingMatrix2 D.L ℚ *ᵥ D.w = killingMatrix2 D.L ℚ *ᵥ u *ᵥ D.w := by
    have := congrArg (· *ᵥ (hMulBound6 D ℚ *ᵥ u *ᵥ D.w + (2 : ℚ)⁻¹ • BinaryPolynomial2 D ℚ *ᵥ u *ᵥ D.w)) (exists_parity_vector (D := D) (R := ℚ))
    simp only [← mulVec_mulVec, mulVec_add (W D ℚ), mulVec_smul (W D ℚ), mem_grade_iff2.1 (proj_one_mul_vec_mem_grade_one _), mem_grade_iff2.1 (rho_inv_mul_rho _), smul_smul, zero_mulVec] at this
    rw [← exists_scaled_trace_projection (D := D) (u *ᵥ D.w), q.w, add_assoc, mulVec_add, left_eq_add]
    simpa using this
  rw [weight_eq_killing_quotient, weight_eq_killing_quotient, ratCastVec_rat, show (u *ᵥ x) ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ D.w = _ by
    rw [this, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, q.hm.killingMatrix2 i]]
theorem IsAdmissible10.flagWeightsSatisfy_of_poly (q : IsAdmissible10 D μ₀ u) (i : u * u' = 1) {s : Matrix (Fin n) (Fin B.D.n) ℚ} (hs : e.α * s = 1) : e.α * u = e.α * u * s * e.α :=
  matrix_ext_of_mul_vec fun v => by
    have := (alpha_eq_zero_iff_projected_ad_zero e).1 (show e.α *ᵥ (v - s *ᵥ e.α *ᵥ v) = 0 by rw [mulVec_sub, mulVec_mulVec, hs, one_mulVec, sub_self])
    simp only [← mulVec_mulVec]
    rw [← sub_eq_zero, ← mulVec_sub, ← mulVec_sub, alpha_eq_zero_iff_projected_ad_zero, q.hm.ad_mulVec_eq_conj i]
    exact matrix_ext_of_mul_vec fun t => by
      simp only [← mulVec_mulVec, zero_mulVec]
      exact q.hi _ (by rw [mulVec_mulVec, this, zero_mulVec])
variable (a : OptimalSubvarietyInputs) (h₀ : μ₀ ∈ periodPoints2 D)
include a h₀
include e in
theorem of_is_aut_int_cast {γ : IntGL n} (h : IsAut2 D μ₀ (γ.1.map Int.cast)) : IsAdmissible10 D μ₀ (castMap2 γ) := by
  rw [← cast_rational_matrix_eq_int_cast] at h
  generalize castMap2 γ = u at h
  have m := mem_connectedComponentIn h₀
  have m' : hqMem3 ℂ u *ᵥ μ₀ ∈ hermitianDomain2 D μ₀ := h.2.2.2.subset ⟨_, m, congrArg (· *ᵥ μ₀) (map_rat_matrix ofRealHom u)⟩
  have hm : harm D.L u := hRatioBound5.2 h.2.1
  have fix : ∀ s ∈ G D ℚ 2, u *ᵥ s = s := fun s o => funext fun i => Rat.cast_injective (α := ℝ)
    (congrFun ((ratCastMatrix_mulVec_ratCastVec u s).symm.trans (h.2.2.1 _ (map_mem_grade (Rat.castHom ℝ) o))) i)
  obtain ⟨φ, q⟩ := exists_uniform_period_probe e a
  have p := (q _ m _ rfl).2
  have p' := (q _ m' _ (by rw [← mulVec_smul, dual_comp_ratCast_mulVec])).2
  generalize φ ∘ ((2 * I) • μ₀) = x at p p'
  have k : ∀ x z, jNumeratorPoly2 D ℚ *ᵥ x = -D.w → jNumeratorPoly2 D ℚ *ᵥ ad D.L ℚ x *ᵥ z = 0 := fun x z p => by
    rw [(minimalBreakpoints x z).1, p, ad_neg, neg_mulVec, show ad D.L ℚ D.w *ᵥ _ = _ from proj_zero_mul_vec_mem_grade_zero z]; simp
  have hi : ∀ y, jNumeratorPoly2 D ℚ *ᵥ y = 0 → jNumeratorPoly2 D ℚ *ᵥ u *ᵥ y = 0 := fun y o => by
    have d := exists_scaled_trace_projection (D := D) (ad D.L ℚ x *ᵥ hMulBound6 D ℚ *ᵥ y)
    rw [k _ _ p, (minimalBreakpoints x _).2.1, p, (projections_of_mem_grade_one (proj_one_mul_vec_mem_grade_one y)).1, (projections_of_mem_grade_one (proj_one_mul_vec_mem_grade_one y)).2.1, ad_neg, neg_mulVec, show ad D.L ℚ D.w *ᵥ _ = _ from proj_one_mul_vec_mem_grade_one y, mulVec_zero] at d
    have s := add_mem (rho_inv_mul_rho (D := D) (ad D.L ℚ x *ᵥ hMulBound6 D ℚ *ᵥ y)) (rho_inv_mul_rho y)
    rw [show y = BinaryPolynomial2 D ℚ *ᵥ ad D.L ℚ x *ᵥ hMulBound6 D ℚ *ᵥ y + BinaryPolynomial2 D ℚ *ᵥ y - ad D.L ℚ x *ᵥ hMulBound6 D ℚ *ᵥ y by
      linear_combination (norm := module) o - d - exists_scaled_trace_projection (D := D) y, mulVec_sub, fix _ s, hm.monoElt, mulVec_sub, k _ _ p', (projections_of_mem_grade_two s).1, sub_zero]
  refine ⟨hm, fix, hi, ?_, m'⟩
  have := hi (x + D.w) (by rw [mulVec_add, p, scale2, neg_add_cancel])
  rwa [mulVec_add, mulVec_add, p', neg_add_eq_zero, eq_comm] at this
section
variable {e} {F : Fin r → Matrix (Fin n) (SymplecticIndex g) ℚ} (hF : IsColumnSplitting e F)
include hF
omit a h₀ in
theorem IsColumnSplitting.ext {A A' : MatrixFamily g ℚ} (h : ∀ y, jNumeratorPoly2 D ℚ *ᵥ y = 0 → A * translationBlock e y = A' * translationBlock e y) : A = A' := matrix_ext_of_mul_vec fun v => by
  rw [← one_mulVec v, ← hF.1, sum_mulVec, mulVec_sum, mulVec_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mulVec_mulVec, mul_vec_eq_translation_block_column]
  exact funext fun i => congrFun (congrFun (h _ (projections_of_mem_grade_one (hF.2.1 j v)).1) i) j
omit a h₀ in
theorem IsColumnSplitting.induced_action_mul_column (j) : inducedAction2 e F u * valClosure e j = valClosure e j * (u * hMulBound6 D ℚ) := by
  rw [inducedAction2, Matrix.sum_mul, Finset.sum_eq_single j (fun k _ o => ?_) (by simp)] <;> rw [Matrix.mul_assoc, hF.2.2]
  exacts [by rw [if_pos rfl, Matrix.mul_assoc], by simp [o]]
variable (q : IsAdmissible10 D μ₀ u) (i : u * u' = 1)
include q
omit h₀ in
theorem IsColumnSplitting.induced_action_mul_translation_block (y) : inducedAction2 e F u * translationBlock e y = translationBlock e (u *ᵥ hMulBound6 D ℚ *ᵥ y) ∧ (jNumeratorPoly2 D ℚ *ᵥ y = 0 → inducedAction2 e F u * translationBlock e y = translationBlock e (u *ᵥ y)) := by
  have := (mul_translation_block_eq_iff e (A := inducedAction2 e F u) (x := y) (y := u *ᵥ hMulBound6 D ℚ *ᵥ y)).2 fun j => by simp only [mulVec_mulVec, hF.induced_action_mul_column]
  refine ⟨this, fun o => ?_⟩
  conv_rhs => rw [← exists_scaled_trace_projection (D := D) y, o, zero_add, mulVec_add, q.fix _ (rho_inv_mul_rho y), map_add, (blocks_eq_of_rho_eq e a (complex_rho_grade_two_blocks e a (rho_inv_mul_rho y))).2.1, add_zero, ← this]
theorem IsColumnSplitting.profileSeq : (inducedAction2 e F u)ᵀ * (∑ j, (valClosure e j * F j)ᵀ * -J (Fin g) ℚ * (valClosure e j * F j)) * inducedAction2 e F u =
    ∑ j, (valClosure e j * F j)ᵀ * -J (Fin g) ℚ * (valClosure e j * F j) := by
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => matrix_ext_of_dot_mul_vec fun x y => ?_
  have o := fun x => (projections_of_mem_grade_one (hF.2.1 j x)).1
  rw [← mul_assoc, ← mul_assoc, ← transpose_mul, mul_assoc _ _ (inducedAction2 e F u), ← (hF.exists_intertwiner_iff_commutes a).1 ⟨_, hF.induced_action_mul_column⟩]
  simp only [← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose, (mul_translation_block_eq_iff e).1 ((hF.induced_action_mul_translation_block a q _).2 (o _)), symplectic_pairing_eq_half_diagonal]
  rw [pairing_eq_central_block_of_bracket e a h₀ (o _) (o _), pairing_eq_central_block_of_bracket e a h₀ (q.hi _ (o _)) (q.hi _ (o _)), ← q.hm.monoElt, q.fix _ (ad_mem_grade_add (hF.2.1 j x) (hF.2.1 j y))]
include i
theorem IsColumnSplitting.gaussianDeriv (x) : inducedAction2 e F u * symplecticBlock e x = symplecticBlock e (u *ᵥ x) * inducedAction2 e F u := hF.ext fun y o => by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, transformedAction e a h₀ x o, (hF.induced_action_mul_translation_block a q y).2 o, transformedAction e a h₀ _ (q.hi _ o), q.slotDegree i, ← q.hm.monoElt, ← mulVec_smul, ← mulVec_sub,
    (hF.induced_action_mul_translation_block a q _).2 (by rw [mulVec_sub, mulVec_smul, (minimalBreakpoints x y).1, o]; simp)]
theorem IsColumnSplitting.rel (s : inducedAction2 e F u ∈ symplecticGroup (Fin g) ℚ) (x) : e.ρ (u *ᵥ x) * jacobiBlockMatrix (inducedAction2 e F u) (-translationBlock e (u *ᵥ D.w)) (-(2 : ℚ)⁻¹ • hOrderAux e (u *ᵥ D.w)) =
    jacobiBlockMatrix (inducedAction2 e F u) (-translationBlock e (u *ᵥ D.w)) (-(2 : ℚ)⁻¹ • hOrderAux e (u *ᵥ D.w)) * e.ρ x := by
  have w := (rho_eq_block_matrix e a h₀ (u *ᵥ D.w)).trans (((a.l.hML2 g r).1 ℚ _ (-1) 0 _ _ _ _ _ _).2.1.2 ⟨by
    rw [q.slotDegree i]; exact (((a.l.hML2 g r).1 ℚ _ _ 0 _ _ _ _ _ _).2.1.1 ((rho_eq_block_matrix e a h₀ _).symm.trans (rho_weight_vector e a))).1, rfl, rfl, rfl⟩)
  have k := fun x => (blocks_eq_of_rho_eq e a (rho_bracket_blocks e a w (rho_eq_block_matrix e a h₀ (u *ᵥ x)))).2
  simp only [← q.hm.monoElt, q.slotDegree i, show symplecticBlock e (u *ᵥ D.w) = 0 by rw [← (blocks_of_graded_projections e a _).1, q.w, (blocks_eq_of_rho_eq e a (rho_weight_vector e a)).1], ad_decomp, mulVec_add, mulVec_smul,
    q.fix _ (rho_inv_mul_rho _), map_add, map_smul, (blocks_of_graded_projections e a _).2.2, (blocks_eq_of_rho_eq e a (complex_rho_grade_two_blocks e a (rho_inv_mul_rho _))).2.1, ← (hF.induced_action_mul_translation_block a q _).1] at k
  obtain ⟨hAdjointPairs, hSnd⟩ := k x
  have hImage := (k (hMulBound6 D ℚ *ᵥ x)).2
  rw [(projections_of_mem_grade_one (proj_one_mul_vec_mem_grade_one x)).2.1, (blocks_eq_of_rho_eq e a (complex_rho_grade_one_blocks e a (proj_one_mul_vec_mem_grade_one x))).2.2, slotDegree_of_positive_grade (k := 0) (proj_one_mul_vec_mem_grade_one x), ← (hF.induced_action_mul_translation_block a q _).1] at hImage
  rw [rho_eq_block_matrix e a h₀ x, powAct a s _ _ _ _ _ (rho_block_decomposition e a x).2.1, rho_eq_block_matrix e a h₀ (u *ᵥ x), q.slotDegree i, hF.gaussianDeriv a h₀ q i,
    mul_nonsing_inv_cancel_right _ _ (SymplecticGroup.symplectic_det s)]
  replace hAdjointPairs : translationBlock e (u *ᵥ x) = inducedAction2 e F u * translationBlock e x - symplecticBlock e (u *ᵥ x) * -translationBlock e (u *ᵥ D.w) + -slotDegree D ℚ x • -translationBlock e (u *ᵥ D.w) := by
    rw [Matrix.mul_neg]; rw [Matrix.zero_mul] at hAdjointPairs; linear_combination (norm := module) -hAdjointPairs
  rw [hAdjointPairs] at hSnd ⊢
  congr 2
  simp only [scaledBoxBudget, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_neg, Matrix.mul_smul, Matrix.add_mul, Matrix.sub_mul, Matrix.neg_mul, Matrix.smul_mul,
    transpose_add, transpose_sub, transpose_neg, transpose_smul] at hSnd hImage ⊢
  linear_combination (norm := module) -(2 : ℚ)⁻¹ • hSnd - (2 : ℚ)⁻¹ • hImage
end
theorem lift : ∃ N, 0 < N ∧ ∀ γ : IntGL n, IsAut2 D μ₀ (γ.1.map Int.cast) → IsAut2 D μ₀ (γ⁻¹.1.map Int.cast) → sameValueAt N γ.1 1 →
    ∃ (β : SubFamily (g + r)) (δ : IntGL B.D.n), FixesLowVectors β ∧ PureShimura2.IsAut2 B.D.L B.D.y₀ δ ∧ IsTranslationBound e (intToRat β.1) (castMap2 δ) (castMap2 γ) := by
  obtain ⟨F, hF⟩ := exists_column_splitting e a
  obtain ⟨s, hs⟩ := filteredWindow e
  generalize hK : ∑ j, (valClosure e j * F j)ᵀ * -J (Fin g) ℚ * (valClosure e j * F j) = K
  have pd : ∀ μ ∈ hermitianDomain2 D μ₀, (hqMem3 ℝ K * hcLe2 (tau2 (e.σ μ).1)).PosDef := fun μ m => by
    convert posDef_sum_conj (neg_symplectic_mul_period_posDef e a m) (E := fun j => hqMem3 ℝ (valClosure e j * F j))
      ((map_sum (Rat.castHom ℝ).mapMatrix _ _).symm.trans (by rw [hF.1, map_one])) using 1
    rw [← hK, show hqMem3 ℝ _ = _ from map_sum (Rat.castHom ℝ).mapMatrix _ _, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    change hqMem3 ℝ _ * _ = _
    rw [ratCastMatrix_mul2 _ (valClosure e j * F j), ratCastMatrix_mul2 _ (-J _ ℚ), cast_transpose, mul_assoc, hF.column_section_commutes_period a h₀ m]
    simp only [mul_assoc]
  have cm := fun μ (m : μ ∈ hermitianDomain2 D μ₀) => denominator_mul_inv_height_pow_le (by simp [← hK, transpose_sum, mul_assoc, -transpose_mul, transpose_mul (_ : MatrixFamily g ℚ)])
    (by simp) (pd μ m) (neg_symplectic_mul_period_posDef e a m)
  obtain ⟨M, hM, h⟩ := exists_pos_of_eventually_div (eventually_commute_of_intertwining K (K⁻¹ * -J (Fin g) ℚ))
  have hLinear : IsLinearMap ℚ (inducedAction2 e F) := ⟨by simp [inducedAction2, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib], by simp [inducedAction2, Finset.smul_sum]⟩
  obtain ⟨N, hN, ⟨h1, h2⟩, h3, h4⟩ := exists_pos_of_eventually_div (eventually_and2 (eventually_and2 (linear_preserves_congruence hLinear hM) (linear_preserves_congruence (f := fun X : SquareMatrix n ℚ => e.α * X * s)
    ⟨by simp [Matrix.mul_add, Matrix.add_mul], by simp⟩ one_pos)) (eventually_and2
    (linear_preserves_congruence (f := fun X : SquareMatrix n ℚ => translationBlock e (X *ᵥ D.w)) ⟨by simp [add_mulVec], by simp [smul_mulVec]⟩ two_pos)
    (linear_preserves_congruence (f := fun X : SquareMatrix n ℚ => hOrderAux e (X *ᵥ D.w)) ⟨by simp [add_mulVec], by simp [smul_mulVec]⟩ two_pos)))
  refine ⟨N, hN, fun γ A A' c => ?_⟩
  have q := of_is_aut_int_cast e a h₀ A
  have q' := of_is_aut_int_cast e a h₀ A'
  obtain ⟨i, i'⟩ := rational_matrix_mul_inv γ
  have c : Support2 N (castMap2 γ - 1) := supportedOn_sub_one_of_dvd c
  have c' : Support2 N (castMap2 γ⁻¹ - 1) := by simpa [sub_mul, i] using (c.realSquareMatrix (B := castMap2 γ⁻¹) (int_cast_supported_on_one _)).neg2
  generalize castMap2 γ = u, castMap2 γ⁻¹ = u' at q q' i i' c c'
  have m := mem_connectedComponentIn h₀
  replace h1 : ∀ X, Support2 N (X - 1) → Support2 M (inducedAction2 e F X - 1) ∧ Support2 1 (inducedAction2 e F X) ∧ Support2 1 (e.α * X * s) := fun X c => by
    have := h1 _ c
    rw [hLinear.map_sub, show inducedAction2 e F 1 = 1 by simpa [inducedAction2] using hF.1] at this
    exact ⟨this, by simpa using this.one2.add one_supported_on_one, by simpa [Matrix.mul_sub, Matrix.sub_mul, hs] using (h2 _ c).one2.add one_supported_on_one⟩
  have hMapMulVec : realScaledPeriod (hqMem3 ℂ u *ᵥ μ₀) = hqMem3 ℝ u *ᵥ realScaledPeriod μ₀ := eq_of_rational_linear_probes fun φ => by
    rw [dual_comp_ratCast_mulVec]
    exact .trans (by rw [mulVec_smul]; rfl) (dual_comp_ratCast_mulVec (φ ∘ₗ reLm.restrictScalars ℚ) u ((2 * I) • μ₀))
  have sp : inducedAction2 e F u ∈ symplecticGroup (Fin g) ℚ := SymplecticGroup.mem_iff'.2 (by
    have k := hK ▸ hF.profileSeq a h₀ q
    have k' := mul_eq_one_comm.1 (inv_mul_of_pos_def_mul (pd _ m))
    have := h _ _ _ _ (hF.ext fun y o => by
      rw [Matrix.mul_assoc, (hF.induced_action_mul_translation_block a q' y).2 o, (hF.induced_action_mul_translation_block a q _).2 (q'.hi _ o), mulVec_mulVec, i, one_mulVec, Matrix.one_mul])
      (h1 _ c).1 (h1 _ c').2.1 k (pd _ q.mem) (cm _ m) (cm _ q.mem)
      (matrix_ext_of_map_dual_eq fun φ => by rw [map_rat_matrix_mul, map_dual_mul_ratCast, period_probe_eq_leading_block e a m, period_probe_eq_leading_block e a q.mem, hMapMulVec, dual_comp_ratCast_mulVec, hF.gaussianDeriv a h₀ q i])
    linear_combination (norm := noncomm_ring) (inducedAction2 e F u)ᵀ * K * this + k * K⁻¹ * J (Fin g) ℚ + k' * J (Fin g) ℚ -
      (inducedAction2 e F u)ᵀ * k' * J (Fin g) ℚ * inducedAction2 e F u)
  have b := (h3 _ c).neg2
  have d := (h4 _ c).scaleChain (-2⁻¹)
  rw [sub_mulVec, one_mulVec, map_sub] at b d
  rw [(blocks_eq_of_rho_eq e a (rho_weight_vector e a)).2.1, sub_zero] at b
  rw [(blocks_eq_of_rho_eq e a (rho_weight_vector e a)).2.2, sub_zero] at d
  obtain ⟨β, p, e1⟩ := exists_lift_of_integral2 (by simpa using Support2.add (block_transform_sub_one_supported (h1 _ c).1.one2 b.one2 ((b.one2.translateWitt.realSquareMatrix symplectic_form_supported_one).realSquareMatrix (h1 _ c).2.1)
      ((d.mono (-1) (by simp)).sub2 ((((b.translateWitt.realSquareMatrix symplectic_form_supported_one).realSquareMatrix b.one2).scaleChain _).mono 1 (by simp)))) one_supported_on_one)
    ((((a.l.hOptimalInput g r).1 ℚ).1 _).2 ⟨_, sp, -translationBlock e (u *ᵥ D.w), -(2 : ℚ)⁻¹ • hOrderAux e (u *ᵥ D.w), (rho_block_decomposition e a _).2.2.smul _, rfl⟩)
  obtain ⟨δ, e2⟩ := exists_intGL_of_integral_inverse (h1 _ c).2.2 (h1 _ c').2.2 (by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← q.flagWeightsSatisfy_of_poly e i hs, Matrix.mul_assoc e.α, i, Matrix.mul_one, hs])
  have R : IsTranslationBound e (intToRat β.1) (castMap2 δ) u := ⟨e2 ▸ q.flagWeightsSatisfy_of_poly e i hs, e1 ▸ hF.rel a h₀ q i sp⟩
  refine ⟨β, δ, p, is_aut_of_preserves_lie_and_mem (fun x => matrix_ext_of_mul_vec fun y => ?_) (sigma_coordinates e m).1.2 ?_, R⟩
  · rw [← one_mulVec x, ← one_mulVec y, ← hs]
    simp only [← mulVec_mulVec, ← alpha_mul_ad_comm, ← R.flagWeightsSatisfy_of_poly, q.hm.monoElt]
  · convert (sigma_coordinates e q.mem).1.2 using 1
    refine smul_right_injective _ (two_ne_zero (α := ℝ)) ?_
    simp only [act2, ← cast_rational_matrix_eq_int_cast, ← mulVec_smul, ← alpha_real_scaled_period e m, ← alpha_real_scaled_period e q.mem, hMapMulVec, mulVec_mulVec, ← ratCastMatrix_mul2, R.1]
end MixedShimura3.ProjectiveVarieties2
