/- Reading edition
Characterizes the embedding through its two coordinate maps, proves injectivity and
equivariance, and describes translations arising from the second graded piece.
-/

import P.Shimura.G.GradedSymplecticRepresentationBlocks

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace MixedShimura3.ProjectiveVarieties2
open Matrix Complex PureShimura2 PureShimura2.L MixedShimura3.S
open Siegel2 (SymplecticIndex IsInfinitesimallySymplectic MatrixFamily hcLe2 intToRat SubFamily)
open MixedShimura2 (toSubmodule2 scaledBoxBudget matrixBlock jacobiBlockMatrix e3 IsPowerProductForm ReducedFourVertexData tau2 local_rules FixesLowVectors IsLowFixingSymplectic)
variable {n g r : ℕ} {D : ActionCompatibilityData n} {μ₀ μ μ' : Vec2 n ℂ} {B : MixedDatum g} {𝔲 : MixedShimura2.Sub r} (e : CoordinateRankEmbedding D μ₀ r B 𝔲)

theorem cast_rational_matrix_eq_int_cast {R : Type} [Field R] [CharZero R] (γ : IntGL n) : hqMem3 R (castMap2 γ) = γ.1.map Int.cast := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem rational_matrix_mul_inv (γ : IntGL n) : castMap2 γ * castMap2 γ⁻¹ = 1 ∧ castMap2 γ⁻¹ * castMap2 γ = 1 := cast_integral_matrix_inv_products γ
theorem rational_symplectic_mul {G : ℕ} (β β' : SubFamily G) : intToRat (β * β').1 = intToRat β.1 * intToRat β'.1 := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem rational_symplectic_one {G : ℕ} : intToRat (1 : SubFamily G).1 = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem rational_symplectic_mul_inv {G : ℕ} (β : SubFamily G) : intToRat β.1 * intToRat β⁻¹.1 = 1 ∧ intToRat β⁻¹.1 * intToRat β.1 = 1 := by
  rw [← rational_symplectic_mul, ← rational_symplectic_mul, mul_inv_cancel, inv_mul_cancel, rational_symplectic_one, and_self]
theorem hRatioBound5 {L : LieLattice2 n} {G : SquareMatrix n ℚ} : harm L G ↔ harm L (hqMem3 ℝ G) :=
  ⟨fun h x => matrix_ext_of_map_dual_eq fun φ => by rw [map_rat_matrix_mul, map_dual_mul_ratCast, S.functional_comp_ad_mulVec, S.functional_comp_ad_mulVec, dual_comp_ratCast_mulVec, h], fun h x => cast_injective5 (R := ℝ) (by
    rw [ratCastMatrix_mul2, ratCastMatrix_mul2, show hqMem3 ℝ (ad L ℚ x) = _ from ad_map_ringHom (Rat.castHom ℝ) x, show hqMem3 ℝ (ad L ℚ _) = _ from ad_map_ringHom (Rat.castHom ℝ) _, h,
      show (Rat.castHom ℝ ∘ x) = splitting_map ℝ x from rfl, ratCastMatrix_mulVec_ratCastVec]; rfl)⟩
theorem hLe4 {E : Datum2} {δ : IntGL E.n} (h : PureShimura2.IsAut2 E.L E.y₀ δ) : harm E.L (castMap2 δ) := cast_matrix_intertwines_ad h
theorem grade_two_comp_rational_linear {R : Type} [Field R] [CharZero R] {s : Vec2 n R} (h : s ∈ G D R 2) (φ : R →ₗ[ℚ] ℚ) : φ ∘ s ∈ G D ℚ 2 := by
  rw [← (projections_of_mem_grade_two h).2.2, ← ratCast_projTwo, dual_comp_ratCast_mulVec]; exact rho_inv_mul_rho _
theorem eq_of_rational_linear_probes {R a : Type} [Field R] [CharZero R] {x y : a → R} (h : ∀ φ : R →ₗ[ℚ] ℚ, φ ∘ x = φ ∘ y) : x = y :=
  sub_eq_zero.1 (eq_zero_of_dual_comp fun φ => funext fun i => (map_sub φ _ _).trans (sub_eq_zero.2 (congrFun (h φ) i)))
theorem sigma_eq_iff_coordinates {x : B.P r} : (μ ∈ hermitianDomain2 D μ₀ ∧ x = e.σ μ) ↔
    x ∈ B.X r ∧ permutationTags x.2 = hqMem3 ℂ e.α *ᵥ (I • μ) ∧ MixedShimura2.inducedMap x.1 = ex ℂ e.ρ ((2 * I) • μ) := by
  rw [e.pt, mulVec_smul, map_smul]; rfl
theorem sigma_coordinates (m : μ ∈ hermitianDomain2 D μ₀) : e.σ μ ∈ B.X r ∧ permutationTags (e.σ μ).2 = hqMem3 ℂ e.α *ᵥ (I • μ) ∧ MixedShimura2.inducedMap (e.σ μ).1 = ex ℂ e.ρ ((2 * I) • μ) :=
  (sigma_eq_iff_coordinates e).1 ⟨m, rfl⟩
theorem sigma_injective_on_domain (m : μ ∈ hermitianDomain2 D μ₀) (m' : μ' ∈ hermitianDomain2 D μ₀) (h : e.σ μ = e.σ μ') : μ = μ' := by
  obtain ⟨-, p, q⟩ := sigma_coordinates e m
  obtain ⟨-, p', q'⟩ := sigma_coordinates e m'
  rw [h, p', mulVec_smul, mulVec_smul] at p
  rw [h, q', map_smul, map_smul] at q
  refine eq_of_rational_linear_probes fun φ => inj e ?_ ?_
  · rw [← map_scalar_extension, ← map_scalar_extension, smul_right_injective _ (by simp) q]
  · rw [← dual_comp_ratCast_mulVec, ← dual_comp_ratCast_mulVec, smul_right_injective _ I_ne_zero p]
theorem degree_block_eq_mapped_span : MixedShimura2.degreeBlock (MixedShimura2.modular_uniform_below_budget g 𝔲) = (MixedShimura2.spanOver2 ℂ (D.u : Set (Vec2 n ℚ))).map (ex ℂ e.ρ) := by
  rw [MixedShimura2.spanOver2, Submodule.map_span, Set.image_image, MixedShimura2.degreeBlock, show (MixedShimura2.modular_uniform_below_budget g 𝔲 : Set _) = e.ρ '' D.u from
    Set.ext fun A => (e.hyPolar.2 A).trans (by simp [eq_comm]), Set.image_image]
  refine congrArg _ (Set.image_congr fun x _ => matrix_ext_of_map_dual_eq fun φ => ?_)
  rw [map_scalar_extension, ← one_smul ℂ (MixedShimura2.toC _), show MixedShimura2.toC (e.ρ x) = hqMem3 ℂ _ from rfl, map_dual_smul_ratCast, ← map_smul]
  exact congrArg _ (funext fun i => by simpa [mul_comm] using (φ.map_smul (x i) 1).symm)
theorem span_u_mem_grade_two {s} (h : s ∈ MixedShimura2.spanOver2 ℂ (D.u : Set (Vec2 n ℚ))) : s ∈ G D ℂ 2 :=
  Submodule.span_le.2 (by rintro _ ⟨x, m, rfl⟩; exact map_mem_grade (Rat.castHom ℂ) (D.low m)) h
theorem alpha_vanishes_on_grade_two {s} (h : s ∈ G D ℂ 2) : hqMem3 ℂ e.α *ᵥ s = 0 := eq_zero_of_dual_comp fun φ => by rw [dual_comp_ratCast_mulVec, alpha_eq_zero_of_positive_grade e (grade_two_comp_rational_linear h φ)]
def realScaledPeriod (μ : Vec2 n ℂ) : Vec2 n ℝ := fun i => (2 * I * μ i).re
theorem alpha_real_scaled_period (m : μ ∈ hermitianDomain2 D μ₀) : hqMem3 ℝ e.α *ᵥ realScaledPeriod μ = (2 : ℝ) • (e.σ μ).2 := eq_of_rational_linear_probes fun φ => by
  have := dual_comp_ratCast_mulVec (φ ∘ₗ reLm.restrictScalars ℚ) e.α ((2 * I) • μ)
  rw [dual_comp_ratCast_mulVec]
  refine this.symm.trans ?_
  rw [mul_smul, mulVec_smul, ← (sigma_coordinates e m).2.1]
  exact funext fun i => by simp [permutationTags]

def IsTranslationBound (β : MatrixFamily (g + r) ℚ) (δ : SquareMatrix B.D.n ℚ) (γ : SquareMatrix n ℚ) : Prop := e.α * γ = δ * e.α ∧ ∀ x, e.ρ (γ *ᵥ x) * β = β * e.ρ x
theorem identity_intertwines : IsTranslationBound e 1 1 1 := ⟨by simp, by simp⟩
section
variable {e} {β β' : MatrixFamily (g + r) ℚ} {δ δ' : SquareMatrix B.D.n ℚ} {γ γ' : SquareMatrix n ℚ}
theorem IsTranslationBound.one2 (h : IsTranslationBound e 1 1 γ) : γ = 1 := matrix_ext_of_mul_vec fun v => inj e (by simpa using h.2 v) (by rw [mulVec_mulVec, h.1]; simp)
variable (h : IsTranslationBound e β δ γ)
include h
theorem IsTranslationBound.flagWeightsSatisfy_of_poly (x : Vec2 n ℚ) : e.α *ᵥ γ *ᵥ x = δ *ᵥ e.α *ᵥ x := by rw [mulVec_mulVec, h.1, mulVec_mulVec]
theorem IsTranslationBound.mul (h' : IsTranslationBound e β' δ' γ') : IsTranslationBound e (β * β') (δ * δ') (γ * γ') :=
  ⟨by rw [← Matrix.mul_assoc, h.1, Matrix.mul_assoc, h'.1, Matrix.mul_assoc],
    fun x => by rw [← mulVec_mulVec, ← mul_assoc, h.2, mul_assoc, h'.2, mul_assoc]⟩
theorem IsTranslationBound.inv2 (i : β' * β = 1) (j : δ' * δ = 1) (k : γ * γ' = 1) : IsTranslationBound e β' δ' γ' := by
  refine ⟨by rw [← Matrix.one_mul e.α, ← j, Matrix.mul_assoc δ', ← h.1, Matrix.mul_assoc, Matrix.mul_assoc, k, h.1, ← Matrix.mul_assoc δ' δ, j]; simp,
    fun x => ?_⟩
  have := h.2 (γ' *ᵥ x)
  rw [mulVec_mulVec, k, one_mulVec] at this
  rw [← one_mul (_ * β'), ← i, mul_assoc, ← mul_assoc β, ← this, mul_assoc, mul_eq_one_comm.1 i, mul_one]
theorem IsTranslationBound.ext (i : β * β' = 1) {x y} (p : e.ρ y * β = β * e.ρ x) (q : e.α *ᵥ y = δ *ᵥ e.α *ᵥ x) : γ *ᵥ x = y :=
  inj e (by rw [← mul_one (e.ρ _), ← i, ← mul_assoc, h.2, ← p, mul_assoc, i, mul_one]) (by rw [h.flagWeightsSatisfy_of_poly, q])
theorem IsTranslationBound.smooth_hypersurfaces_result (i : β * β' = 1) (j : harm B.D.L δ) : harm D.L γ := fun x => matrix_ext_of_mul_vec fun y => by
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  refine h.ext i ?_ (by rw [alpha_mul_ad_comm, alpha_mul_ad_comm, h.flagWeightsSatisfy_of_poly, h.flagWeightsSatisfy_of_poly, j.monoElt])
  simp only [(e.monoElt _).2.2, sub_mul, mul_sub, mul_assoc, h.2]
  simp only [← mul_assoc, h.2]
end
variable (a : OptimalSubvarietyInputs)
include a
theorem powAct {γ₀ : MatrixFamily g ℚ} (s : γ₀ ∈ symplecticGroup (Fin g) ℚ) (b : IsPowerProductForm g r ℚ) (c t) {A} (v S) (h : IsInfinitesimallySymplectic A) :
    jacobiBlockMatrix γ₀ b c * toSubmodule2 t A v S = toSubmodule2 t (γ₀ * A * γ₀⁻¹) (γ₀ * v - γ₀ * A * γ₀⁻¹ * b + t • b)
      (S + scaledBoxBudget b (γ₀ * v) - (2 : ℚ)⁻¹ • scaledBoxBudget b (γ₀ * A * γ₀⁻¹ * b) + (2 * t) • c) * jacobiBlockMatrix γ₀ b c :=
  (((a.l.hOptimalInput g r).1 ℚ).2.2 γ₀ s b c).2.2 t A v S h
section
variable {e} {β : SubFamily (g + r)} {δ : IntGL B.D.n} (p : FixesLowVectors β) (q : PureShimura2.IsAut2 B.D.L B.D.y₀ δ)
include p
theorem graph_equivariant_under_action {T} (m : T ∈ MixedShimura2.siegelBlockMatrices g r) : Siegel2.act2 β.1 T ∈ MixedShimura2.siegelBlockMatrices g r ∧ MixedShimura2.inducedMap (Siegel2.act2 β.1 T) * hqMem3 ℂ (intToRat β.1) = hqMem3 ℂ (intToRat β.1) * MixedShimura2.inducedMap T := by
  obtain ⟨u, v, -⟩ := (a.l.hMFourth g r T m).2.2.2 _ ((a.l.hOptimalInput g r).2.2.1 β p).1
  rw [(a.G.f.hLTwo _).1, v, mul_assoc, show (MixedShimura2.toC _)⁻¹ * hqMem3 ℂ (intToRat β.1) = 1 from nonsing_inv_mul _
    (isUnit_det_of_right_inverse (B := hqMem3 ℂ (intToRat β⁻¹.1)) ((ratCastMatrix_mul2 _ _).symm.trans (by rw [(rational_symplectic_mul_inv β).1, ratCastMatrix_one]))), mul_one]
  exact ⟨u, rfl⟩
include q
theorem IsTranslationBound.sigma_equivariant {γ} (h : IsTranslationBound e (intToRat β.1) (castMap2 δ) γ) (m : μ ∈ hermitianDomain2 D μ₀) :
    hqMem3 ℂ γ *ᵥ μ ∈ hermitianDomain2 D μ₀ ∧ (Siegel2.act2 β.1 (e.σ μ).1, act2 δ (e.σ μ).2) = e.σ (hqMem3 ℂ γ *ᵥ μ) := by
  obtain ⟨x, u, v⟩ := sigma_coordinates e m
  obtain ⟨y, z⟩ := graph_equivariant_under_action a p x.1
  refine (sigma_eq_iff_coordinates e).2 ⟨⟨y, q.2.subset ⟨_, x.2, rfl⟩⟩, ?_, ?_⟩
  · rw [← mulVec_smul, mulVec_mulVec, ← ratCastMatrix_mul2, h.1, ratCastMatrix_mul2, ← mulVec_mulVec, ← u, act2, complexify_mulVec2, ← cast_rational_matrix_eq_int_cast, ← map_rat_matrix ofRealHom]; rfl
  · rw [← mul_one (MixedShimura2.inducedMap _), ← mul_one (ex _ _ _), ← ratCastMatrix_one, ← (rational_symplectic_mul_inv β).1, ratCastMatrix_mul2, ← mul_assoc, ← mul_assoc, z, v, ← mulVec_smul]
    exact congrArg (· * _) (matrix_ext_of_map_dual_eq fun φ => by rw [map_rat_matrix_mul, map_dual_mul_ratCast, map_scalar_extension, map_scalar_extension, dual_comp_ratCast_mulVec, h.2])
theorem IsTranslationBound.isAut_unipotent_real {γ : IntGL n} (h : IsTranslationBound e (intToRat β.1) (castMap2 δ) (castMap2 γ)) (p' : FixesLowVectors β⁻¹) (q' : PureShimura2.IsAut2 B.D.L B.D.y₀ δ⁻¹) :
    IsAut2 D μ₀ (γ.1.map Int.cast) := by
  rw [← cast_rational_matrix_eq_int_cast]
  refine ⟨(isUnit_det_of_right_inverse (B := hqMem3 ℝ (castMap2 γ⁻¹)) (by rw [← ratCastMatrix_mul2, (rational_matrix_mul_inv γ).1, ratCastMatrix_one])).ne_zero,
    hRatioBound5.1 (h.smooth_hypersurfaces_result (rational_symplectic_mul_inv β).1 (hLe4 q)), fun s m => eq_of_rational_linear_probes fun φ => ?_, ?_⟩
  · obtain ⟨γ₀, u, b, c, -, v⟩ := (((a.l.hOptimalInput g r).1 ℚ).1 _).1 ((a.l.hOptimalInput g r).2.2.1 β p).1
    have m := grade_two_comp_rational_linear m φ
    rw [dual_comp_ratCast_mulVec]
    refine h.ext (rational_symplectic_mul_inv β).1 ?_ (by rw [alpha_eq_zero_of_positive_grade e m, mulVec_zero])
    rw [complex_rho_grade_two_blocks e a m, v, powAct a u _ _ _ _ _ (by simp [IsInfinitesimallySymplectic])]; simp [scaledBoxBudget]
  · rw [show (hqMem3 ℝ (castMap2 γ)).map ofReal = _ from map_rat_matrix ofRealHom _]
    refine Set.Subset.antisymm (by rintro _ ⟨μ, m, rfl⟩; exact (h.sigma_equivariant a p q m).1) fun μ m =>
      ⟨_, ((h.inv2 (rational_symplectic_mul_inv β).2 (rational_matrix_mul_inv δ).2 (rational_matrix_mul_inv γ).1).sigma_equivariant a p' q' m).1, ?_⟩
    simp only [mulVec_mulVec, ← ratCastMatrix_mul2, (rational_matrix_mul_inv γ).1, ratCastMatrix_one, one_mulVec]
end
variable (m : μ ∈ hermitianDomain2 D μ₀)
include m
theorem rho_rational_probe_blocks (φ : ℂ →ₗ[ℚ] ℚ) : e.ρ (φ ∘ ((2 * I) • μ)) =
    toSubmodule2 (φ I) ((local_rules (hcLe2 (tau2 (e.σ μ).1))).map φ) (translationBlock e (φ ∘ ((2 * I) • μ))) (hOrderAux e (φ ∘ ((2 * I) • μ))) := by
  obtain ⟨x, -, v⟩ := sigma_coordinates e m
  obtain ⟨t, h⟩ := (rho_block_decomposition e a (φ ∘ ((2 * I) • μ))).1
  have k := map_scalar_extension e.ρ φ ((2 * I) • μ)
  rw [← v, (a.l.hMFourth g r _ x.1).2.2.1] at k
  refine h.trans (((a.l.hML2 g r).1 ℚ _ _ 0 _ _ _ _ _ _).2.1.2 ⟨(Nat.eq_zero_or_pos r).imp_right fun o => ?_, ?_, rfl, rfl⟩)
  · have := congrFun (congrFun (k.trans h) (e3 g r (.inr (.inr ⟨0, o⟩)))) (e3 g r (.inr (.inr ⟨0, o⟩)))
    rwa [map_apply, block_matrix_last_diagonal, block_matrix_last_diagonal, eq_comm] at this
  · exact (congrArg MixedShimura2.castBlock k).symm.trans (congrArg (Matrix.map · φ) ((a.l.hML2 g r).1 ℂ _ 0 0 _ 0 _ 0 _ 0).2.2.1)
theorem period_probe_eq_leading_block (φ : ℝ →ₗ[ℚ] ℚ) : (hcLe2 (tau2 (e.σ μ).1)).map φ = symplecticBlock e (φ ∘ realScaledPeriod μ) :=
  .trans (Matrix.ext fun _ _ => rfl) (blocks_eq_of_rho_eq e a (rho_rational_probe_blocks e a m (φ ∘ₗ reLm.restrictScalars ℚ))).1.symm
omit m in
theorem exists_uniform_period_probe : ∃ φ : ℂ →ₗ[ℚ] ℚ, ∀ μ ∈ hermitianDomain2 D μ₀, ∀ x, x = φ ∘ ((2 * I) • μ) → e.ρ x = toSubmodule2 1 0 (translationBlock e x) (hOrderAux e x) ∧ jNumeratorPoly2 D ℚ *ᵥ x = -D.w := by
  obtain ⟨φ, h⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℝ).injective)
  replace h : φ 1 = 1 := by simpa using LinearMap.congr_fun h 1
  refine ⟨φ ∘ₗ imLm.restrictScalars ℚ, fun μ m x hx => ?_⟩
  have k := rho_rational_probe_blocks e a m (φ ∘ₗ imLm.restrictScalars ℚ)
  rw [← hx, show (local_rules _).map (φ ∘ₗ imLm.restrictScalars ℚ) = 0 from Matrix.ext fun _ _ => φ.map_zero, show (φ ∘ₗ imLm.restrictScalars ℚ) I = 1 from h] at k
  refine ⟨k, inj e ?_ ?_⟩
  · rw [show jNumeratorPoly2 D ℚ *ᵥ x = x + (-1 : ℚ) • hMulBound6 D ℚ *ᵥ x + (-1 : ℚ) • BinaryPolynomial2 D ℚ *ᵥ x by linear_combination (norm := module) exists_scaled_trace_projection (D := D) x]
    simp only [map_add, map_smul, map_neg, e.inj.2.2.1, neg_neg]
    rw [k, complex_rho_grade_one_blocks e a (proj_one_mul_vec_mem_grade_one x), complex_rho_grade_two_blocks e a (rho_inv_mul_rho x), (blocks_of_graded_projections e a x).2.1, (blocks_of_graded_projections e a x).2.2]
    simp only [((a.l.hML2 g r).1 ℚ _ _ _ _ _ _ _ _ _).1]
    simp [MixedShimura2.lowerRightBlock2]
  · rw [alpha_grade_zero_projection, mulVec_neg, annihilates_weight_vector, hx, ← dual_comp_ratCast_mulVec, mul_smul, mulVec_smul, ← (sigma_coordinates e m).2.1]
    exact funext fun i => by simp [permutationTags]
include e in
theorem one_add_ad_acts_by_translation (h₀ : μ₀ ∈ periodPoints2 D) {s} (h : s ∈ G D ℂ 2) : (1 + ad D.L ℂ s) *ᵥ μ = μ + s := by
  rw [add_mulVec, one_mulVec, ad_mul_vec_antisymm, ad_mulVec_of_grade_two (weight_zero_or_degree_one h₀) μ h]
  by_cases o : r = 0
  · subst o
    rw [show s = 0 from eq_zero_of_dual_comp fun φ => inj e (by
      rw [complex_rho_grade_two_blocks e a (grade_two_comp_rational_linear h φ), complex_rho_grade_two_blocks e a (G D ℚ 2).zero_mem, Subsingleton.elim (hOrderAux e _) (hOrderAux e 0)]) (by rw [alpha_eq_zero_of_positive_grade e (grade_two_comp_rational_linear h φ), mulVec_zero])]
    simp
  · have : slotDegree D ℂ ((2 * I) • μ) + I = 0 := (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => by
      rw [map_add, ← (((a.l.hML2 g r).1 ℚ _ _ 0 _ _ _ _ _ _).2.1.1 ((rho_eq_block_matrix e a h₀ _).symm.trans (rho_rational_probe_blocks e a m φ))).1.resolve_left o, slotDegree, dual_dotProduct_ratCastVec]
      exact add_neg_cancel _
    rw [slotDegree, smul_dotProduct, ← slotDegree, smul_eq_mul] at this
    rw [show 2 * slotDegree D ℂ μ = -1 from mul_left_cancel₀ I_ne_zero (by linear_combination this)]
    simp
end MixedShimura3.ProjectiveVarieties2
