/- Reading edition
Constructs a polynomial nonvanishing on period frames with prescribed determinant weight
and arithmetic transformation law by factoring an auxiliary linear map.
-/

import P.Shimura.C.ComplexRepresentationsAndFrameTransport

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace MixedShimura3.PeriodFrames
open Matrix Complex PureShimura2 PureShimura2.L MixedShimura3.S MixedDatum
open Siegel2 (SymplecticIndex MatrixFamily CoordinateFamily IsInfinitesimallySymplectic periodGraphQuotient periodGraphInclusion)
open MixedShimura2 (toSubmodule2 scaledBoxBudget IsPowerProductForm ReducedFourVertexData LieBlockAlgebraStatement JacobiGroupLiftStatement MixedCoordinateStatement ComplexStructureEquivariance e3 local_rules)
variable {n g r k : ℕ} {D : ActionCompatibilityData n} {μ₀ μ x y s s' : Vec2 n ℂ} {B : MixedDatum g} {𝔲 : MixedShimura2.Sub r} (e : CoordinateRankEmbedding D μ₀ r B 𝔲)

section
variable {q d : ℕ} (ε : Fin r → Fin q)
def blockColumnSumMap : (Fin q → Vec2 n ℂ) →ₗ[ℂ] SymplecticIndex g → ℂ where
  toFun x i := ∑ j, complexRho e (x (ε j)) (e3 g r (.inl i)) (e3 g r (.inr (.inr j)))
  map_add' x y := by ext; simp [Finset.sum_add_distrib]
  map_smul' t x := by ext; simp [Finset.mul_sum]
theorem mulVec_column_sum_apply {x : Fin q → Vec2 n ℂ} {v : Fin q → IsPowerProductForm g r ℂ} {S : Fin q → ReducedFourVertexData r ℂ}
    (h : ∀ t, complexRho e (x t) = toSubmodule2 0 0 (v t) (S t)) {κ : Type} (A : Matrix κ (SymplecticIndex g) ℂ) (i : κ) :
    (A *ᵥ blockColumnSumMap e ε x) i = ∑ j, (A * v (ε j)) i j := by
  simp only [blockColumnSumMap, LinearMap.coe_mk, AddHom.coe_mk, h, block_apply_inl_inr_inr, mulVec, dotProduct, mul_apply, Finset.mul_sum]
  exact Finset.sum_comm
theorem exists_grade_one_column_section (h : Function.Injective ε) : ∃ fiberTranslationCentralizer : Vec2 g ℂ →ₗ[ℂ] Fin q → Vec2 n ℂ, ∀ b, (∀ t, fiberTranslationCentralizer b t ∈ G D ℂ 1) ∧
    blockColumnSumMap e ε (fiberTranslationCentralizer b) = fromRows (1 : CoordinateFamily g) (0 : CoordinateFamily g) *ᵥ b := by
  choose v hWitness ev using fun i : Fin g => e.col.surjOn (Set.mem_univ (Pi.single (.inl i) 1))
  refine ⟨Fintype.linearCombination ℂ fun i => Function.extend ε (fun j => splitting_map ℂ (v i j)) 0, fun b => ⟨fun t => ?_, ?_⟩⟩
  · rw [Fintype.linearCombination_apply, Finset.sum_apply]
    refine sum_mem fun i _ => Submodule.smul_mem _ _ ?_
    by_cases c : ∃ j, ε j = t
    · obtain ⟨j, rfl⟩ := c
      rw [h.extend_apply]; exact map_mem_grade (Rat.castHom ℂ) (hWitness i j)
    · rw [Function.extend_apply' _ _ _ c]; exact zero_mem _
  have : ∀ i, blockColumnSumMap e ε (Function.extend ε (fun j => splitting_map ℂ (v i j)) 0) = Pi.single (.inl i) 1 := fun i => funext fun k => by
    have := congrArg (Rat.cast : ℚ → ℂ) (congrFun (ev i) k)
    simp only [blockColumnSumMap, LinearMap.coe_mk, AddHom.coe_mk, h.extend_apply, complex_rho_on_rational, hqMem3, map_apply]
    rw [← Rat.cast_sum, this, Pi.single_apply, Pi.single_apply]; split_ifs <;> simp
  rw [Fintype.linearCombination_apply, map_sum]
  ext (k | k) <;> simp [this, Pi.single_apply]
theorem exists_grade_two_left_inverse (M : LieBlockAlgebraStatement) : ∃ lam : CoordinateFamily (g + r) →ₗ[ℂ] G D ℂ 2, ∀ T (s : G D ℂ 2), lam (Y e T s) = s := by
  let lowerBlock : CoordinateFamily (g + r) →ₗ[ℂ] ReducedFourVertexData r ℂ :=
    { toFun X := X.submatrix (Fin.natAdd g) (Fin.natAdd g), map_add' _ _ := rfl, map_smul' _ _ := rfl }
  have : ∀ s : G D ℂ 2, ∃ S, complexRho e s = toSubmodule2 0 0 0 S ∧ ∀ T, lowerBlock (Y e T s) = S := fun s => (complex_rho_grade_two_blocks e M s.2).imp fun S h =>
    ⟨h, fun T => Matrix.ext fun i j => by rw [← graph_eval_symmetric_block S T, tangent_map_apply, h]; rfl⟩
  obtain ⟨l, h⟩ := (lowerBlock ∘ₗ Y e 0 ∘ₗ (G D ℂ 2).subtype).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun s z => by
    obtain ⟨S, a, b⟩ := this s
    exact Subtype.ext (eq_zero_of_rho_alpha_zero e (by rw [a, ← b 0, show lowerBlock (Y e 0 s) = 0 from z, lie_block_zero]) (alpha_vanishes_on_positive_grade e s.2)))
  refine ⟨l ∘ₗ lowerBlock, fun T s => ?_⟩
  obtain ⟨S, -, b⟩ := this s
  rw [LinearMap.comp_apply, b, ← b 0]; exact LinearMap.congr_fun h s
abbrev FrameParameters (D : ActionCompatibilityData n) (g q d : ℕ) := (Fin q → Vec2 d ℂ) × Vec2 g ℂ × (Fin q → G D ℂ 2)
def hNLeMul3 (lam : CoordinateFamily (g + r) →ₗ[ℂ] G D ℂ 2) (K : Matrix (Fin d) (Fin n) ℂ) (T : CoordinateFamily (g + r)) : (Fin q → Vec2 n ℂ) →ₗ[ℂ] FrameParameters D g q d where
  toFun x := (liftToGenericFiber q K x, fun i => ∑ j, Y e T (x (ε j)) (Fin.castAdd r i) (Fin.natAdd g j), fun t => lam (Y e T (x t)))
  map_add' x y := by ext <;> simp [Finset.sum_add_distrib]
  map_smul' t x := by ext <;> simp [Finset.mul_sum]
def complexParameters (C₁ : Matrix (Fin n) (Fin d) ℂ) (fiberTranslationCentralizer : Vec2 g ℂ →ₗ[ℂ] Fin q → Vec2 n ℂ) : FrameParameters D g q d →ₗ[ℂ] Fin q → Vec2 n ℂ where
  toFun p t := C₁ *ᵥ p.1 t + (fiberTranslationCentralizer p.2.1 t + p.2.2 t)
  map_add' x y := by ext; simp [mulVec_add]; ring
  map_smul' t x := by ext; simp [mulVec_smul]; ring
variable (M : LieBlockAlgebraStatement) {lam : CoordinateFamily (g + r) →ₗ[ℂ] G D ℂ 2} (hl : ∀ T (s : G D ℂ 2), lam (Y e T s) = s)
include M hl
theorem det_frame_composite {fiberTranslationCentralizer : Vec2 g ℂ →ₗ[ℂ] Fin q → Vec2 n ℂ} (hm : ∀ b, (∀ t, fiberTranslationCentralizer b t ∈ G D ℂ 1) ∧
      blockColumnSumMap e ε (fiberTranslationCentralizer b) = fromRows (1 : CoordinateFamily g) (0 : CoordinateFamily g) *ᵥ b) (K : Matrix (Fin d) (Fin B.D.n) ℂ) (C₁ : Matrix (Fin n) (Fin d) ℂ)
    (T : CoordinateFamily (g + r)) {Γ : SquareMatrix n ℂ} {δ : SquareMatrix B.D.n ℂ} {γ : MatrixFamily g ℂ} {b₀ : IsPowerProductForm g r ℂ} (ha : hqMem3 ℂ e.α * Γ = δ * hqMem3 ℂ e.α)
    (hr : ∀ x v S, complexRho e x = toSubmodule2 0 0 v S → complexRho e (Γ *ᵥ x) = toSubmodule2 0 0 (γ * v) (S + scaledBoxBudget b₀ (γ * v))) :
    LinearMap.det (hNLeMul3 e ε lam (K * hqMem3 ℂ e.α) T ∘ₗ liftToGenericFiber q Γ ∘ₗ complexParameters C₁ fiberTranslationCentralizer) =
      (K * δ * (hqMem3 ℂ e.α * C₁)).det ^ q * (periodGraphQuotient (MixedShimura2.tau2 T) * γ * fromRows (1 : CoordinateFamily g) (0 : CoordinateFamily g)).det := by
  rw [det_lower_block_triangular _ (liftToGenericFiber q (K * δ * (hqMem3 ℂ e.α * C₁))), det_pointwise_mulVec, det_lower_block_triangular _ (toLin' (periodGraphQuotient (MixedShimura2.tau2 T) * γ * fromRows (1 : CoordinateFamily g) (0 : CoordinateFamily g))),
    LinearMap.det_toLin', (LinearMap.ext fun c => funext fun t => ?_ : LinearMap.snd ℂ (Vec2 g ℂ) _ ∘ₗ _ = LinearMap.id),
    LinearMap.det_id, mul_one]
  · change lam (Y e T (Γ *ᵥ (C₁ *ᵥ 0 + (fiberTranslationCentralizer 0 t + c t)))) = c t
    obtain ⟨S, h⟩ := complex_rho_grade_two_blocks e M (c t).2
    rw [mulVec_zero, map_zero, Pi.zero_apply, zero_add, zero_add, tangent_map_apply, hr _ _ _ h, ← hl T (c t), tangent_map_apply, h]
    simp [scaledBoxBudget]
  · refine fun b c => funext fun i => ?_
    change ∑ j, Y e T (Γ *ᵥ (C₁ *ᵥ 0 + (fiberTranslationCentralizer b (ε j) + c (ε j)))) _ _ = (_ *ᵥ b) i
    choose v S hWitness using fun t => complex_rho_grade_one_blocks e M ((hm b).1 t)
    choose S' hS using fun t => complex_rho_grade_two_blocks e M (c t).2
    rw [← mulVec_mulVec, ← (hm b).2, mulVec_column_sum_apply e ε hWitness]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mulVec_zero, zero_add, tangent_map_apply, hr _ (v (ε j)) (S (ε j) + S' (ε j)) (by rw [map_add, hWitness, hS, lie_block_add _ _ _ _ M]; simp), graph_eval_vector_block,
      Matrix.mul_assoc]
  · refine fun x y => funext fun t => ?_
    change (K * hqMem3 ℂ e.α) *ᵥ Γ *ᵥ (C₁ *ᵥ x t + (fiberTranslationCentralizer y.1 t + y.2 t)) = _ *ᵥ x t
    rw [mulVec_mulVec, Matrix.mul_assoc, ha]
    simp only [← mulVec_mulVec, mulVec_add, alpha_vanishes_on_positive_grade e ((hm _).1 _), alpha_vanishes_on_positive_grade e (y.2 t).2, mulVec_zero, add_zero]
theorem frame_coordinates_eq_zero_iff (hwLe : ComplexStructureEquivariance) (l1 : Siegel2.coefficientNorm2) (hc : Lie.Comparison2) (idealUnit : domainAutomorphismProperties) (h₀ : μ₀ ∈ periodPoints2 D) (hs : ∀ t, (∃ j, ε j = t) ∨ IsEmpty (Fin r))
    {F : Frame2 D μ₀} (f : IsAdaptedFrame2 D μ₀ μ F) {frameMatrix3 : PureShimura2.Frame2 B.D.L B.D.y₀} (f' : PureShimura2.IsAdaptedFrame2 B.D.L B.D.y₀ (e.σ μ).2 frameMatrix3) (x : Fin q → Vec2 n ℂ) :
    hNLeMul3 e ε lam ((of frameMatrix3)ᵀ * killingMatrix2 B.D.L ℂ * hqMem3 ℂ e.α) (e.σ μ).1 x = 0 ↔ liftToGenericFiber q (of F)ᵀ x = 0 := by
  have h := f.1
  have z0 : ∀ z : Fin q → Vec2 n ℂ, hNLeMul3 e ε lam ((of frameMatrix3)ᵀ * killingMatrix2 B.D.L ℂ * hqMem3 ℂ e.α) (e.σ μ).1 (fun t => (ad D.L ℂ μ + 1) *ᵥ z t) = 0 :=
    fun z => by
      simp only [hNLeMul3, LinearMap.coe_mk, AddHom.coe_mk, tangent_map_kills_ad_add_one e hwLe h, map_zero]
      exact Prod.mk_eq_zero.2 ⟨funext fun t => by rw [pointwise_mulVec_apply, mulVec_mulVec, killing_frame_annihilates_ad_add_one e h f', zero_mulVec]; rfl,
        Prod.mk_eq_zero.2 ⟨funext fun i => by simp, rfl⟩⟩
  refine ⟨fun N => funext fun t => (frame_kernel_iff_mem_ad_range (x := x t) idealUnit h₀ f).2 ?_, fun N => ?_⟩
  swap
  · choose z a using fun t => (frame_kernel_iff_mem_ad_range (x := x t) idealUnit h₀ f).1 (congrFun N t)
    exact (congrArg _ (funext a).symm).trans (z0 z)
  choose x' z a b using fun t => split e hwLe h (x t)
  rw [show x = x' + fun t => (ad D.L ℂ μ + 1) *ᵥ z t from funext b, map_add, z0, add_zero] at N
  suffices x' t = 0 from ⟨z t, by rw [b t, this, zero_add]⟩
  have p : ∀ t, x' t = hMulBound6 D ℂ *ᵥ x' t + BinaryPolynomial2 D ℂ *ᵥ x' t := fun t => by
    conv_lhs => rw [← exists_scaled_trace_projection (D := D) (x' t), projection_zero_of_neg_eigenvector e (a t) (alpha_zero_of_killing_frame_kernel e h f' hc (a t) (congrFun (congrArg Prod.fst N) t)), zero_add]
  choose v S hWitness using fun t => complex_rho_grade_one_blocks e M (proj_one_mul_vec_mem_grade_one (x' t))
  choose S' hS using fun t => complex_rho_grade_two_blocks e M (rho_inv_mul_rho (x' t))
  have hx : ∀ t, complexRho e (x' t) = toSubmodule2 0 0 (v t) (S t + S' t) := fun t => by rw [p t, map_add, hWitness, hS, lie_block_add _ _ _ _ M]; simp
  have hActNegI : ∀ t, local_rules (Siegel2.hcLe2 (MixedShimura2.tau2 (e.σ μ).1)) * v t = -I • v t := fun t => Matrix.ext fun i j => by
    have := graph_commutator_eq_scaled_ad e h (x' t)
    rw [(hwLe g r _ (sigma_complex_coordinates e h).1).2.2.1, a, map_neg, hx, ((M g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.2.2.2 (sigma_period_block_condition e l1 h) exists_representation_and_projection] at this
    replace this := congrFun (congrFun this (e3 g r (.inl i))) (e3 g r (.inr (.inr j)))
    rw [block_apply_inl_inr_inr, Matrix.smul_apply, Matrix.neg_apply, block_apply_inl_inr_inr] at this
    simp at this ⊢
    linear_combination this
  have c0 : blockColumnSumMap e ε (fun t => hMulBound6 D ℂ *ᵥ x' t) = 0 := by
    refine eq_zero_of_neg_eigenvector_and_ker (X := local_rules (Siegel2.hcLe2 (MixedShimura2.tau2 (e.σ μ).1))) (T := MixedShimura2.tau2 (e.σ μ).1) ((((l1 g).1 _ (sigma_complex_coordinates e h).1.2).2.2.2.2 _).2 rfl)
      (funext fun i => ?_) (funext fun i => ?_)
    · rw [mulVec_column_sum_apply e ε hWitness, ← one_mulVec (blockColumnSumMap _ _ _), Pi.smul_apply, mulVec_column_sum_apply e ε hWitness]
      simp [hActNegI, Finset.mul_sum]
    · rw [mulVec_column_sum_apply e ε hWitness]
      exact Eq.trans (Finset.sum_congr rfl fun j _ => by rw [tangent_map_apply, hx, graph_eval_vector_block]) (congrFun (congrArg (·.2.1) N) i)
  have p1 : hMulBound6 D ℂ *ᵥ x' t = 0 := by
    obtain ⟨j, rfl⟩ | c := hs t
    · have o := e.col.injOn
      refine eq_zero_of_dual_comp fun φ => congrFun (@o (fun j => φ ∘ (hMulBound6 D ℂ *ᵥ x' (ε j)))
        (fun j => by beta_reduce; rw [← ratCast_projOne, dual_comp_ratCast_mulVec]; exact proj_one_mul_vec_mem_grade_one _) 0 (fun _ => zero_mem (G D ℚ 1)) (funext fun i => ?_)) j
      have := congrArg φ (congrFun c0 i)
      simp only [← complex_rho_map_rational_linear, map_apply, ← map_sum]
      simpa [blockColumnSumMap] using this
    · exact eq_zero_of_rho_alpha_zero e (by rw [hWitness, show v t = 0 from Matrix.ext fun _ j => isEmptyElim j,
        show S t = 0 from  Matrix.ext fun _ j => isEmptyElim j, lie_block_zero]) (alpha_vanishes_on_positive_grade e (proj_one_mul_vec_mem_grade_one _))
  exact congrArg Subtype.val ((hl _ ⟨x' t, by rw [p t, p1, zero_add]; exact rho_inv_mul_rho _⟩).symm.trans (congrFun (congrArg (·.2.2) N) t))
end
theorem queryKey {a b : Type} (A : Matrix a b ℤ) : hqMem3 ℂ (A.map Int.cast) = A.map Int.cast := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem tau_point_to_model (τ : CoordinateFamily g) (v : IsPowerProductForm g r ℝ) (s : CoordinateFamily r) : MixedShimura2.tau2 (MixedShimura2.point2 τ v s) = τ := by ext; simp [MixedShimura2.tau2, MixedShimura2.point2]
theorem complex_cast_arithmetic_action {m : ℕ} (δ : IntGL m) (y : Vec2 m ℝ) : permutationTags (act2 δ y) = hgZero2 ℂ δ *ᵥ permutationTags y :=
  (complexify_mulVec2 _ _).trans (congrArg (· *ᵥ permutationTags y) (Matrix.ext fun _ _ => ofReal_intCast _))
theorem sigma_equivariant (M2 : JacobiGroupLiftStatement) (hCubeMul : MixedCoordinateStatement) (hwLe : ComplexStructureEquivariance) (routing_lower_bound : Siegel2.GramDeterminantBounds) {γ : IntGL n} {β : Siegel2.SubFamily (g + r)} {δ : IntGL B.D.n} (pairing2 : MixedShimura2.FixesLowVectors β)
    (hδ : PureShimura2.IsAut2 B.D.L B.D.y₀ δ) (ha : e.α * hgZero2 ℚ γ = hgZero2 ℚ δ * e.α)
    (hr : ∀ x, e.ρ (hgZero2 ℚ γ *ᵥ x) * Siegel2.intToRat β.1 = Siegel2.intToRat β.1 * e.ρ x) (h : μ ∈ hermitianDomain2 D μ₀) :
    e.σ (hgZero2 ℂ γ *ᵥ μ) = modularAction β δ (e.σ μ) ∧ hqMem3 ℂ e.α * hgZero2 ℂ γ = hgZero2 ℂ δ * hqMem3 ℂ e.α ∧ ∃ (γ₀ : MatrixFamily g ℂ) (b₀ : IsPowerProductForm g r ℂ),
      (∀ x v S, complexRho e x = toSubmodule2 0 0 v S → complexRho e (hgZero2 ℂ γ *ᵥ x) = toSubmodule2 0 0 (γ₀ * v) (S + scaledBoxBudget b₀ (γ₀ * v))) ∧
      (periodGraphQuotient (MixedShimura2.tau2 (Siegel2.act2 β.1 (e.σ μ).1)) * γ₀ * fromRows (1 : CoordinateFamily g) (0 : CoordinateFamily g)).det * (Siegel2.den β.1 (e.σ μ).1).det = 1 := by
  replace ha : hqMem3 ℂ e.α * hgZero2 ℂ γ = hgZero2 ℂ δ * hqMem3 ℂ e.α := by rw [hgZero2, hgZero2, ← queryKey, ← queryKey δ.1, ← ratCastMatrix_mul2, ← ratCastMatrix_mul2]; exact congrArg _ ha
  replace hr : ∀ x, complexRho e (hgZero2 ℂ γ *ᵥ x) * β.1.map Int.cast = β.1.map Int.cast * complexRho e x := fun x => matrix_ext_of_map_dual_eq fun φ => by
    rw [hgZero2, ← queryKey, ← queryKey β.1, map_dual_mul_ratCast, map_rat_matrix_mul, complex_rho_map_rational_linear, complex_rho_map_rational_linear, dual_comp_ratCast_mulVec]; exact hr _
  obtain ⟨hXMem, my, -, hMyProp⟩ := sigma_complex_coordinates e h
  obtain ⟨ratTorsionRep, γ₀, -, -, pu, -⟩ := (M2 g r).2.2.1 β pairing2
  have u := SymplecticGroup.symplectic_det (cast_mem_symplectic_group β)
  obtain ⟨m1, rho_inv_mul_rho, -⟩ := (hwLe g r _ hXMem).2.2.2 _ ratTorsionRep
  rw [← (routing_lower_bound _).1] at m1 rho_inv_mul_rho
  refine ⟨((e.pt _ (modularAction β δ (e.σ μ))).2 ⟨⟨m1, hδ.2.subset ⟨_, my, rfl⟩⟩, ?_, rho_inv_mul_rho.trans ?_⟩).2.symm, ha, ?_⟩
  · change permutationTags (act2 δ _) = I • hqMem3 ℂ e.α *ᵥ _
    rw [complex_cast_arithmetic_action, ((e.pt μ _).1 ⟨h, rfl⟩).2.1, mulVec_smul, mulVec_mulVec, mulVec_mulVec, ha]; rfl
  · rw [show MixedShimura2.toC (Siegel2.intToRat β.1) = _ from queryKey β.1, hMyProp, mul_smul_comm, ← hr, smul_mul_assoc, mul_nonsing_inv_cancel_right _ _ u]; rfl
  obtain ⟨γ', s', b, c, -, eg⟩ := (((M2 g r).1 ℂ).1 _).1 ⟨cast_mem_symplectic_group β, fun j => funext fun i => by
    have := congrFun (pairing2 j) i
    simp [MixedShimura2.low, Pi.single_apply] at this ⊢
    rw [this]; split_ifs <;> simp⟩
  obtain ⟨p1, -, p2⟩ := ((M2 g r).1 ℂ).2.2 γ' s' b c
  obtain ⟨repData, sq, hRepProp, ratCast, hRepEq, eq⟩ := (((M2 g r).1 ℚ).1 _).1 ratTorsionRep
  obtain rfl : Siegel2.intToRat γ₀.1 = repData := by rw [← (((M2 g r).1 ℚ).2.2 repData sq hRepProp ratCast).1, ← eq, pu]; rfl
  obtain rfl : γ₀.1.map Int.cast = γ' := by rw [← p1, ← eg, pu]; rfl
  have ta : MixedShimura2.tau2 (Siegel2.act2 β.1 (e.σ μ).1) = Siegel2.act2 γ₀.1 (MixedShimura2.tau2 (e.σ μ).1) := by
    conv_lhs => rw [(routing_lower_bound _).1, eq, ← ((hCubeMul g r).1 _ hXMem).1,
      ((hCubeMul g r).2.1 (MixedShimura2.tau2 _) hXMem.2 _ _ ((hCubeMul g r).1 _ hXMem).2.1).2.2.2.2 _ sq hRepProp ratCast hRepEq, tau_point_to_model, ← (routing_lower_bound _).1]
  refine ⟨γ₀.1.map Int.cast, b, fun x v S k => ((isUnit_iff_isUnit_det _).2 u).mul_right_cancel ?_, ?_⟩
  · rw [hr, k, eg, p2 0 0 v S exists_representation_and_projection]; simp [scaledBoxBudget]
  · rw [(hCubeMul g r).2.2.1 β pairing2, ← pu, ta]
    exact det_transformed_block_mul_det_den γ₀ (((routing_lower_bound g).2.1 γ₀).2 _ hXMem.2).1 hXMem.2.1 (ta ▸ m1.2.1)
def evalMatrix3 {a b : Type} (s : MvPolynomial (a × b) ℂ) (F : Matrix a b ℂ) : ℂ := s.eval fun p => F p.1 p.2
theorem exists_frame_polynomial_transformation_law (hBase50 : LieBlockAlgebraStatement) (M2 : JacobiGroupLiftStatement) (hCubeMul : MixedCoordinateStatement) (hwLe : ComplexStructureEquivariance) (l1 : Siegel2.coefficientNorm2) (routing_lower_bound : Siegel2.GramDeterminantBounds) (hc : Lie.Comparison2) (height_condition_of_subgroup_vanishing : HasLocalProductExpansion.LocalStructureStatement) (idealUnit : domainAutomorphismProperties)
    (h₀ : μ₀ ∈ periodPoints2 D) : ∃ (q : ℕ) (s : MvPolynomial (Fin n × Fin (complexDimension2 D μ₀)) ℂ), 0 < q ∧
      (∀ (F : Matrix (Fin n) _ ℂ) (u : SquareMatrix (complexDimension2 D μ₀) ℂ), evalMatrix3 s (F * u) = u.det ^ q * evalMatrix3 s F) ∧ ∀ μ F, IsAdaptedFrame2 D μ₀ μ F → evalMatrix3 s (of F) ≠ 0 ∧
        ∀ (γ : IntGL n) (β : Siegel2.SubFamily (g + r)) (δ : IntGL B.D.n), MixedShimura2.FixesLowVectors β → PureShimura2.IsAut2 B.D.L B.D.y₀ δ → e.α * hgZero2 ℚ γ = hgZero2 ℚ δ * e.α →
          (∀ x, e.ρ (hgZero2 ℚ γ *ᵥ x) * Siegel2.intToRat β.1 = Siegel2.intToRat β.1 * e.ρ x) → ∀ μ' ∈ hermitianDomain2 D μ₀, μ = hgZero2 ℂ γ *ᵥ μ' →
            e.σ μ = modularAction β δ (e.σ μ') ∧ evalMatrix3 s ((hgZero2 ℂ γ)ᵀ * of F) * (Siegel2.den β.1 (e.σ μ').1).det *
              B.D.idx5 (hgZero2 ℂ δ) (e.σ μ').2 ^ q = evalMatrix3 s (of F) := by
  obtain ⟨q, ε, q0, hε, hs⟩ : ∃ (q : ℕ) (ε : Fin r → Fin q), 0 < q ∧ Function.Injective ε ∧ ∀ t, (∃ j, ε j = t) ∨ IsEmpty (Fin r) := by
    cases r with
    | zero => exact ⟨1, isEmptyElim, one_pos, fun j => isEmptyElim j, fun _ => .inr inferInstance⟩
    | succ r => exact ⟨_, id, r.succ_pos, fun _ _ => id, fun t => .inl ⟨t, rfl⟩⟩
  obtain ⟨B₀, _, d, _, -, -, ⟨C, hC⟩, fr⟩ := height_condition_of_subgroup_vanishing B.D
  replace hC : ∀ F : Matrix _ _ ℂ, d F = (C * F).det := hC
  obtain ⟨β, hβ⟩ := exists_alpha_right_inverse e
  obtain ⟨fiberTranslationCentralizer, hm⟩ := exists_grade_one_column_section e ε hε
  obtain ⟨lam, hl⟩ := exists_grade_two_left_inverse e hBase50
  have top : ∀ (F : Matrix (Fin B.D.n) (Fin (PureShimura2.complexDimension2 B.D.L B.D.y₀)) ℂ) (δ δ' : SquareMatrix B.D.n ℂ), δᵀ * killingMatrix2 B.D.L ℂ * δ = killingMatrix2 B.D.L ℂ → δ * δ' = 1 →
      (Fᵀ * killingMatrix2 B.D.L ℂ * δ * (hqMem3 ℂ e.α * (β * ((killingMatrix2 B.D.L ℂ)⁻¹ * Cᵀ)))).det = (C * (δ' * F)).det := fun F δ δ' a b => by
    have : killingMatrix2 B.D.L ℂ * δ = δ'ᵀ * killingMatrix2 B.D.L ℂ := by
      conv_rhs => rw [← a, ← mul_assoc, ← mul_assoc, ← transpose_mul, b, transpose_one, one_mul]
    rw [← Matrix.mul_assoc (hqMem3 ℂ e.α), hβ, Matrix.one_mul, Matrix.mul_assoc Fᵀ, this, ← Matrix.mul_assoc Fᵀ, Matrix.mul_assoc,
      mul_nonsing_inv_cancel_left _ _ (killing_det_ne_zero B.D.mem).isUnit, ← transpose_mul, ← transpose_mul, det_transpose]
  have d1 : ∀ y ∈ B.D.X, (C * HasLocalProductExpansion.parameterFiber B.D B₀ y).det = 1 := fun y m => by
    obtain ⟨-, u, a, b, c⟩ := (fr y m).2.2.2.2.2 _ (fr y m).1
    replace b : HasLocalProductExpansion.parameterFiber B.D B₀ y = HasLocalProductExpansion.parameterFiber B.D B₀ y * u := b
    rw [hC] at c
    have := c
    rw [congrArg (C * ·) b, ← Matrix.mul_assoc, det_mul] at this
    exact mul_right_cancel₀ a (this.trans (one_mul _).symm)
  have d0 : ∀ μ ∈ hermitianDomain2 D μ₀, LinearMap.det (hNLeMul3 e ε lam ((HasLocalProductExpansion.parameterFiber B.D B₀ (e.σ μ).2)ᵀ * killingMatrix2 B.D.L ℂ * hqMem3 ℂ e.α) (e.σ μ).1 ∘ₗ
      complexParameters (β * ((killingMatrix2 B.D.L ℂ)⁻¹ * Cᵀ)) fiberTranslationCentralizer) = 1 := fun μ h => by
    rw [← LinearMap.id_comp (complexParameters _ _), show LinearMap.id = liftToGenericFiber q (1 : SquareMatrix n ℂ) from
      LinearMap.ext fun _ => funext fun _ => (one_mulVec _).symm, det_frame_composite e ε hBase50 hl hm _ _ _ (δ := 1) (γ := 1) (b₀ := 0) (by simp)
      (fun x v S k => by simp [k, scaledBoxBudget]), top _ 1 1 (by simp) (one_mul _), Matrix.one_mul, d1 _ (sigma_complex_coordinates e h).2.1, periodGraphQuotient]
    simp [fromCols_mul_fromRows]
  have A := fun μ F (f : IsAdaptedFrame2 D μ₀ μ F) => det_comparison_of_same_kernel (liftToGenericFiber q (of F)ᵀ) _ _ (fun p =>
    (exists_right_inverse_of_full_row_rank (((rank_transpose _).trans f.2.2).trans (Fintype.card_fin _).symm)).elim fun R a =>
      ⟨liftToGenericFiber q R p, funext fun t => by rw [pointwise_mulVec_apply, pointwise_mulVec_apply, mulVec_mulVec, a, one_mulVec]⟩)
    (frame_coordinates_eq_zero_iff e ε hBase50 hl hwLe l1 hc idealUnit h₀ hs f (fr _ (sigma_complex_coordinates e f.1).2.1).1) ((d0 μ f.1).trans_ne one_ne_zero)
  by_cases ex : Nonempty ((Fin q → Vec2 (complexDimension2 D μ₀) ℂ) ≃ₗ[ℂ] FrameParameters D g q (PureShimura2.complexDimension2 B.D.L B.D.y₀))
  swap
  · exact ⟨q, 0, q0, fun _ _ => by simp [evalMatrix3], fun μ F f => (ex (A μ F f).1).elim⟩
  obtain ⟨κ⟩ := ex
  obtain ⟨s, ev⟩ := right_base_of_compatible_forms (κ := Fin n × Fin (complexDimension2 D μ₀))
    { toFun c := liftToGenericFiber q (of fun i j => c (i, j))ᵀ ∘ₗ complexParameters (β * ((killingMatrix2 B.D.L ℂ)⁻¹ * Cᵀ)) fiberTranslationCentralizer ∘ₗ κ.toLinearMap
      map_add' a b := LinearMap.ext fun _ => funext fun _ => add_mulVec (of fun i j => a (i, j))ᵀ (of fun i j => b (i, j))ᵀ _
      map_smul' t a := LinearMap.ext fun _ => funext fun _ => smul_mulVec t (of fun i j => a (i, j))ᵀ _ }
  replace ev : ∀ F, evalMatrix3 s F = LinearMap.det (liftToGenericFiber q Fᵀ ∘ₗ complexParameters (β * ((killingMatrix2 B.D.L ℂ)⁻¹ * Cᵀ)) fiberTranslationCentralizer ∘ₗ κ.toLinearMap) := fun _ => ev _
  refine ⟨q, s, q0, fun F u => by
    rw [ev, ev, transpose_mul, lift_mul_eq_comp, LinearMap.comp_assoc, LinearMap.det_comp, det_pointwise_mulVec, det_transpose], fun μ F f => ?_⟩
  obtain ⟨c, k⟩ := (A μ F f).2 κ
  have h1 : 1 = c * evalMatrix3 s (of F) := ((d0 μ f.1).symm.trans (k LinearMap.id)).trans (by rw [ev]; rfl)
  refine ⟨fun z => by simp [z] at h1, ?_⟩
  rintro γ β' δ pairing2 hδ ha hr μ' h' rfl
  obtain ⟨witness, ha, γ₀, b₀, hr, h4⟩ := sigma_equivariant e M2 hCubeMul hwLe routing_lower_bound pairing2 hδ ha hr h'
  have h2 := (det_frame_composite e ε hBase50 hl hm _ _ _ ha hr).symm.trans (k (liftToGenericFiber q (hgZero2 ℂ γ)))
  rw [← LinearMap.comp_assoc, ← lift_mul_eq_comp, ← transpose_transpose (hgZero2 ℂ γ), ← transpose_mul, ← ev, transpose_transpose,
    top _ _ _ (cast_matrix_preserves_killing hδ) (cast_integral_matrix_inv_products δ).1, witness] at h2
  have my := (sigma_complex_coordinates e h').2.1
  have hDeltaMem : act2 δ (e.σ μ').2 ∈ B.D.X := hδ.2.subset ⟨_, my, rfl⟩
  obtain ⟨-, u, -, b, du⟩ := (fr _ hDeltaMem).2.2.2.2.2 (hgZero2 ℂ δ * HasLocalProductExpansion.parameterFiber B.D B₀ (e.σ μ').2 :) ⟨hDeltaMem, by
    change (ad B.D.L ℝ (act2 δ (e.σ μ').2)).map ofReal * (hgZero2 ℂ δ * HasLocalProductExpansion.parameterFiber B.D B₀ (e.σ μ').2) = I • (hgZero2 ℂ δ * HasLocalProductExpansion.parameterFiber B.D B₀ (e.σ μ').2)
    rw [← ad_complexify, complex_cast_arithmetic_action, ← Matrix.mul_assoc, ← cast_matrix_intertwines_ad hδ, Matrix.mul_assoc, ad_complexify, ← Matrix.mul_smul]
    exact congrArg _ (fr _ my).1.2.1,
    (rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_of_right_inverse (cast_integral_matrix_inv_products δ).1)).trans (fr _ my).1.2.2⟩
  replace b : hgZero2 ℂ δ * HasLocalProductExpansion.parameterFiber B.D B₀ (e.σ μ').2 = HasLocalProductExpansion.parameterFiber B.D B₀ (act2 δ (e.σ μ').2) * u := b
  have h3 : (C * (hgZero2 ℂ δ⁻¹ * HasLocalProductExpansion.parameterFiber B.D B₀ (act2 δ (e.σ μ').2))).det * B.D.idx5 (hgZero2 ℂ δ) (e.σ μ').2 = 1 := by
    rw [← (fr _ my).2.2.2.2.1, du, ← det_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← b, ← Matrix.mul_assoc (hgZero2 ℂ δ⁻¹), (cast_integral_matrix_inv_products δ).2,
      Matrix.one_mul, d1 _ my]
  have fin : ∀ s s' c X j m t : ℂ, 1 = c * s → X ^ q * m = c * s' → X * j = 1 → m * t = 1 → s' * t * j ^ q = s :=
    fun s s' c X j m t h1 h2 h3 h4 => by
      have : X ^ q * j ^ q = 1 := by rw [← mul_pow, h3, one_pow]
      linear_combination s' * t * j ^ q * h1 - s * t * j ^ q * h2 + s * m * t * this + s * h4
  exact ⟨witness, fin _ _ _ _ _ _ _ h1 h2 h3 h4⟩
end MixedShimura3.PeriodFrames
