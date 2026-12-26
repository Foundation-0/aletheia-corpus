/- Reading edition
Shows the Siegel space is preconnected, relates real lifts to Siegel points through
symplectic conjugation of the upper block, and characterises points of the Hermitian
domain by period data.
-/

import P.Shimura.S.SiegelLiftPositivityLemmas
import P.Shimura.P.PolynomialGrowthAndArithmeticSubgroups

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace MixedShimura3.FinalAssembly
open Matrix Complex PureShimura2 PureShimura2.L MixedShimura3.S Set
open Siegel2 (MatrixFamily IsInfinitesimallySymplectic siegelProof hcLe2 coefficientNorm2 CoordinateFamily)
open MixedShimura2 (toSubmodule2 scaledBoxBudget jacobiBlockMatrix castBlock local_rules siegelBlockMatrices tau2 lowerUnit hSignSq LieBlockAlgebraStatement JacobiGroupLiftStatement MixedCoordinateStatement ComplexStructureEquivariance IsPowerProductForm ReducedFourVertexData)
open NormedSpace (exp)
variable {n g r : ℕ} {𝔲 : MixedShimura2.Sub r} {D : ActionCompatibilityData n} {ρ : Vec2 n ℚ →ₗ[ℚ] MatrixFamily (g + r) ℚ} {τ τ₀ : CoordinateFamily g} {x y y₀ v t : Vec2 n ℝ} {s μ μ₀ : Vec2 n ℂ}
  {T T₀ : CoordinateFamily (g + r)} {γ γ' : MatrixFamily g ℝ} {p p' : MatrixFamily (g + r) ℝ} {a a' : SquareMatrix n ℝ} {b : IsPowerProductForm g r ℝ} {c : ReducedFourVertexData r ℝ}

theorem exists_siegel_conjugate (l : coefficientNorm2) (h : τ ∈ siegelProof g) (m : γ ∈ symplecticGroup (Fin g) ℝ) (e : γ * γ' = 1) : ∃ τ' ∈ siegelProof g, hcLe2 τ' = γ * hcLe2 τ * γ' := by
  obtain ⟨hFirst, -, hThird, -⟩ := (l g).1 τ h
  have e' := mul_eq_one_comm.1 e
  have q := SymplecticGroup.mem_iff'.1 m
  have hTranspose := congrArg transpose e
  rw [transpose_mul, transpose_one] at hTranspose
  refine exists_siegel_point_of_compatible_complex (by linear_combination (norm := noncomm_ring) γ * hcLe2 τ * e' * hcLe2 τ * γ' + γ * hFirst * γ' - e) ?_
  convert hThird.conjTranspose_mul_mul_same (B := γ') (mulVec_injective_iff_isUnit.2 (IsUnit.of_mul_eq_one _ e')) using 1
  rw [conjTranspose_eq_transpose_of_trivial, Siegel2.extendModuli]
  linear_combination (norm := noncomm_ring) hTranspose * J (Fin g) ℝ * γ * hcLe2 τ * γ' - γ'ᵀ * q * hcLe2 τ * γ'
open scoped Matrix.Norms.Operator in
theorem exp_ad_conjugation_symplectic {L : LieLattice2 n} (π : Vec2 n ℝ →ₗ[ℝ] MatrixFamily g ℝ) (h : ∀ x y, π (ad L ℝ x *ᵥ y) = π x * π y - π y * π x) {Y : Vec2 n ℝ}
    (s : IsInfinitesimallySymplectic (π Y)) (y : Vec2 n ℝ) : ∃ γ ∈ symplecticGroup (Fin g) ℝ, ∃ γ', γ * γ' = 1 ∧ π (exp (ad L ℝ Y) *ᵥ y) = γ * π y * γ' := by
  have i : exp (-π Y) * exp (π Y) = 1 := exp_neg_mul_exp ℝ (π Y)
  have i' := mul_eq_one_comm.1 i
  have : exp (-π Y) * π (exp ((1 : ℝ) • ad L ℝ Y) *ᵥ y) * exp (π Y) = π (exp ((0 : ℝ) • ad L ℝ Y) *ᵥ y) :=
    ode_mem_invariant (𝕂 := ℝ) (π Y) (φ := fun t => π (exp (t • ad L ℝ Y) *ᵥ y)) fun t =>
    ((LinearMap.toContinuousLinearMap (π ∘ₗ (mulVecBilin ℝ ℝ).flip y)).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_exp_smul_const' (ad L ℝ Y) t)).congr_deriv ((congrArg π (mulVec_mulVec y (ad L ℝ Y) (exp (t • ad L ℝ Y))).symm).trans (h Y _))
  simp only [one_smul, zero_smul, NormedSpace.exp_zero, one_mulVec] at this
  refine ⟨exp (π Y), SymplecticGroup.mem_iff'.2 ?_, _, i', by rw [← this, ← mul_assoc, ← mul_assoc, i', one_mul, mul_assoc, i', mul_one]⟩
  have c : SemiconjBy (J (Fin g) ℝ) (-π Y) (π Y)ᵀ := (mul_neg _ _).trans (eq_neg_of_add_eq_zero_left s).symm
  have c' : J (Fin g) ℝ * exp (-π Y) = (exp (π Y))ᵀ * J (Fin g) ℝ := c.exp_right.eq.trans (congrArg (· * _) (Matrix.exp_transpose _))
  rw [← c', mul_assoc, i, mul_one]
theorem siegel_isPreconnected : IsPreconnected (siegelProof g) := Convex.isPreconnected (convex_iff_forall_pos.2 fun A a B b s t hs ht _ =>
  ⟨(a.1.smul s).add (b.1.smul t), by convert (a.2.smul hs).add (b.2.smul ht) using 1; ext; simp⟩)
variable (ρ) in
def realSymplecticComponent : Vec2 n ℝ →ₗ[ℝ] MatrixFamily g ℝ where
  toFun x := castBlock (growthRate ρ ℝ x)
  map_add' x y := by rw [map_add]; rfl
  map_smul' c x := by rw [map_smul]; rfl
theorem rep_complexify_real (x : Vec2 n ℝ) : growthRate ρ ℂ (permutationTags x) = (growthRate ρ ℝ x).map ofRealHom := (map_extended_representation ofRealHom x).symm
theorem rep_imag_part (x : Vec2 n ℂ) : growthRate ρ ℝ (imLm ∘ x) = (growthRate ρ ℂ x).map im := by ext; simp [extended_representation_eq_sum, hqMem3, Matrix.sum_apply]
theorem IsSymplecticIntertwiner.mul (h : IsSymplecticIntertwiner ρ ℝ p a) (h' : IsSymplecticIntertwiner ρ ℝ p' a') : IsSymplecticIntertwiner ρ ℝ (p * p') (a * a') :=
  ⟨mul_mem h.1 h'.1, fun j => by rw [← mulVec_mulVec, h'.2.1, h.2.1], fun x => by
    rw [← mulVec_mulVec, ← mul_assoc, h.2.2, mul_assoc, h'.2.2, mul_assoc]⟩
theorem IsSymplecticIntertwiner.scaleParameter (h : IsSymplecticIntertwiner ρ ℝ p a) : IsUnit p := (isUnit_iff_isUnit_det p).2 (SymplecticGroup.symplectic_det h.1)
def HasPeriodCoordinates (D : ActionCompatibilityData n) (ρ : Vec2 n ℚ →ₗ[ℚ] MatrixFamily (g + r) ℚ) (T : CoordinateFamily (g + r)) (μ : Vec2 n ℂ) : Prop := ∃ y v s, coordY ρ (tau2 T) y ∧
  growthRate ρ ℝ v = toSubmodule2 0 0 (lowerUnit T) 0 ∧ growthRate ρ ℂ s = toSubmodule2 0 0 0 (hSignSq T) ∧ μ = periodPoint D y v s
namespace RepresentationData
variable (P : RepresentationData 𝔲 D ρ) (M : LieBlockAlgebraStatement) (l : coefficientNorm2)
include P
theorem uniqueness_of_components (h : IsSymplecticIntertwiner ρ ℝ p a) (h' : IsSymplecticIntertwiner ρ ℝ p a') : a = a' :=
  matrix_ext_of_mul_vec fun x => P.rep_injective (h.scaleParameter.mul_left_injective ((h.2.2 x).trans (h'.2.2 x).symm))
theorem preserves_ad_of_intertwiner (h : IsSymplecticIntertwiner ρ ℝ p a) : harm D.L a := fun x => matrix_ext_of_mul_vec fun y => P.rep_injective (h.scaleParameter.mul_left_injective (by
  simp only [← mulVec_mulVec, P.rep_bracket2, sub_mul, mul_assoc, h.2.2, mul_sub]
  simp only [← mul_assoc, h.2.2]))
include M
theorem upperBlock_bracket (x y : Vec2 n ℝ) : realSymplecticComponent ρ (ad D.L ℝ x *ᵥ y) = realSymplecticComponent ρ x * realSymplecticComponent ρ y - realSymplecticComponent ρ y * realSymplecticComponent ρ x := by
  obtain ⟨_, _, _, _, -, -, e⟩ := P.ex M x
  obtain ⟨_, _, _, _, -, -, e'⟩ := P.ex M y
  simp only [realSymplecticComponent, LinearMap.coe_mk, AddHom.coe_mk, P.rep_bracket_blocks M e e', e, e', upper_left_blocks M]
theorem hInvLogMulLe2 (h : IsHodgeGenerator D y) (q : τ ∈ siegelProof g) (e : realSymplecticComponent ρ y = (2 : ℝ)⁻¹ • hcLe2 τ) : coordY ρ τ y := by
  obtain ⟨c, a, u⟩ := (P.mem_grade_zero_iff_diagonal_blocks M).1 h.1
  obtain ⟨z, w⟩ := P.jet_block_map_eq_top M (0 : ℝ) exists_representation_and_projection 0 isSymm_one
  have := P.rep_bracket_blocks M u w
  rw [h.2.2.2 z ((P.mem_grade_two_iff_central_block M).2 ⟨_, w⟩), map_zero, ← blocks_zero M, blocks_eq_iff M] at this
  exact ⟨q, u.trans ((blocks_eq_iff M).2 ⟨or_iff_not_imp_left.2 fun hNotLeft => by
    simpa [scaledBoxBudget] using congrFun (congrFun this.2.2.2 ⟨0, Nat.pos_of_ne_zero hNotLeft⟩) ⟨0, Nat.pos_of_ne_zero hNotLeft⟩,
      (upper_left_blocks M).symm.trans ((congrArg castBlock u).symm.trans e), rfl, rfl⟩)⟩
theorem representation_im_of_central_block {S : CoordinateFamily r} (e : growthRate ρ ℂ s = toSubmodule2 0 0 0 S) : growthRate ρ ℝ (imLm ∘ s) = toSubmodule2 0 0 0 (S.map im) := by
  obtain ⟨S', q⟩ := (P.mem_grade_two_iff_central_block M).1 (comp_mem_real_grade imLm ((P.mem_grade_two_iff_central_block M).2 ⟨_, e⟩))
  rw [q, show S' = S.map im from Matrix.ext fun i j => by rw [← blocks_corner_entry (c := 0) (a := (0 : MatrixFamily g ℝ)) (v := 0) (S := S'), ← q, rep_imag_part, e, map_apply, blocks_corner_entry, map_apply]]
include l
theorem exists_siegelLift (h : τ ∈ siegelProof g) : ∃ y, coordY ρ τ y := (P.jet_block_map_eq_top M 0 (by
  rw [IsInfinitesimallySymplectic, transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, ((l g).1 τ h).2.1, smul_zero]) 0 isSymm_zero).imp fun _ e => ⟨h, e⟩
theorem conj (h₀ : coordY ρ τ₀ y₀) (m : y ∈ tailComplementSum D y₀) :
    ∃ γ ∈ symplecticGroup (Fin g) ℝ, ∃ γ', γ * γ' = 1 ∧ realSymplecticComponent ρ y = (2 : ℝ)⁻¹ • (γ * hcLe2 τ₀ * γ') := by
  obtain ⟨Y, -, -, rfl⟩ := exists_exp_ad_of_mem_component (P.is_integral_saturated M l h₀) m
  obtain ⟨_, _, _, _, s, -, e⟩ := P.ex M Y
  obtain ⟨γ, u, γ', v, w⟩ := exp_ad_conjugation_symplectic (realSymplecticComponent ρ) (P.upperBlock_bracket M) (Y := Y) (((congrArg castBlock e).trans (upper_left_blocks M)).symm ▸ s :) y₀
  exact ⟨γ, u, γ', v, by rw [w, show realSymplecticComponent ρ y₀ = _ from (congrArg castBlock h₀.2).trans (upper_left_blocks M), mul_smul_comm, smul_mul_assoc]⟩
theorem mem_component_iff_exists_coord_y (h₀ : coordY ρ τ₀ y₀) : y ∈ tailComplementSum D y₀ ↔ ∃ τ, coordY ρ τ y := by
  refine ⟨fun m => ?_, fun ⟨τ, h⟩ => ?_⟩
  · obtain ⟨γ, u, γ', v, w⟩ := P.conj M l h₀ m
    obtain ⟨τ, q, e⟩ := exists_siegel_conjugate l h₀.1 u v
    exact ⟨τ, P.hInvLogMulLe2 M (tailComplementSum.is_integral_saturated m) q (e ▸ w)⟩
  obtain ⟨Λ, k⟩ := (growthRate ρ ℝ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 P.rep_injective)
  let E : MatrixFamily g ℝ →ₗ[ℝ] MatrixFamily (g + r) ℝ := ⟨⟨fun a => toSubmodule2 0 a 0 0, fun _ _ => by simp [blocks_add M]⟩, fun _ _ => by simp [blocks_smul M]⟩
  have f : ∀ {τ y}, coordY ρ τ y → (Λ ∘ₗ E) ((2 : ℝ)⁻¹ • hcLe2 τ) = y := fun h => (congrArg Λ h.2.symm).trans (LinearMap.congr_fun k _)
  refine (siegel_isPreconnected.image (fun τ => (Λ ∘ₗ E) ((2 : ℝ)⁻¹ • hcLe2 τ)) ((Λ ∘ₗ E).continuous_of_finiteDimensional.comp_continuousOn
    ((l g).2.2.1.const_smul (2 : ℝ)⁻¹))).subset_connectedComponentIn ⟨τ₀, h₀.1, f h₀⟩ ?_ ⟨τ, h.1, f h⟩
  rintro _ ⟨τ, q, rfl⟩
  obtain ⟨y, h⟩ := P.exists_siegelLift M l q
  exact (congrArg (IsHodgeGenerator D) (f h)).mpr (P.is_integral_saturated M l h)
variable (hCubeMul : MixedCoordinateStatement) (hwLe : ComplexStructureEquivariance)
include hwLe
theorem change_support_weight_bound (q : T ∈ siegelBlockMatrices g r) (h : HasPeriodCoordinates D ρ T μ) : IsSiegelLift ρ T μ := by
  obtain ⟨y, v, s, h, ev, hSpec, rfl⟩ := h
  have hGrowthY : growthRate ρ ℂ (permutationTags y) = toSubmodule2 0 ((2 : ℂ)⁻¹ • local_rules (hcLe2 (tau2 T))) 0 0 := by
    rw [rep_complexify_real, h.2, map_blockMatrix, blocks_eq_iff M]; exact ⟨by simp, by ext; simp [local_rules], by simp, by simp⟩
  have hGrowthV : growthRate ρ ℂ (permutationTags v) = toSubmodule2 0 0 (local_rules (lowerUnit T)) 0 := by rw [rep_complexify_real, ev, map_blockMatrix, blocks_eq_iff M]; exact ⟨by simp, by simp, rfl, by simp⟩
  have hResult := P.rep_bracket_blocks M hGrowthY hGrowthV
  refine ⟨q, ?_⟩
  rw [(hwLe g r T q).2.2.1, liftPair_expansion (P.is_integral_saturated M l h) ((P.mem_grade_one_iff_vector_block M).2 ⟨_, ev⟩) ((P.mem_grade_two_iff_central_block M).2 ⟨_, hSpec⟩), m₀, sub_eq_add_neg (_ • permutationTags y),
    show local_rules (scaledBoxBudget _ _) = scaledBoxBudget (local_rules _) (local_rules _) from map_symplectic_bracket ofRealHom _ _, of_real_matrix_mul]
  simp only [map_add, map_neg, map_smul, P.rep_bracket_blocks M hGrowthV hResult, hResult, hGrowthY, hGrowthV, hSpec, P.scaledEntry2 M, blocks_smul M, blocks_neg M, blocks_add M, blocks_eq_iff M]
  simp only [scaledBoxBudget, Matrix.smul_mul, Matrix.mul_smul, transpose_smul, Matrix.zero_mul, Matrix.mul_zero, transpose_zero, smul_zero,
    zero_smul, sub_zero, add_zero, zero_add, neg_zero, mul_zero, sub_self]
  refine ⟨.inr (by ring), ?_, ?_, ?_⟩ <;> match_scalars <;> ring_nf <;> norm_num [I_sq]
include hCubeMul
theorem co (h : IsSiegelLift ρ T μ) : HasPeriodCoordinates D ρ T μ := by
  obtain ⟨y, a⟩ := P.exists_siegelLift M l h.1.2
  obtain ⟨v, b⟩ := P.jet_block_map_eq_top M (0 : ℝ) exists_representation_and_projection (lowerUnit T) isSymm_zero
  obtain ⟨s, c⟩ := P.jet_block_map_eq_top M (0 : ℂ) exists_representation_and_projection 0 ((hCubeMul g r).1 T h.1).2.1
  exact ⟨y, v, s, a, b, c, P.rep_injective (smul_right_injective _ (mul_ne_zero two_ne_zero I_ne_zero)
    (h.2.symm.trans (P.change_support_weight_bound M l hwLe h.1 ⟨y, v, s, a, b, c, rfl⟩).2))⟩
theorem periodPoints2 (h₀ : IsSiegelLift ρ T₀ μ₀) : μ₀ ∈ periodPoints2 D ∧ ∀ μ, μ ∈ hermitianDomain2 D μ₀ ↔ ∃ T, IsSiegelLift ρ T μ := by
  obtain ⟨y₀, v₀, s₀, h, hEv, hs, rfl⟩ := P.co M l hCubeMul hwLe h₀
  have u := (P.mem_grade_one_iff_vector_block M).2 ⟨_, hEv⟩
  have w := (P.mem_grade_two_iff_central_block M).2 ⟨_, hs⟩
  refine ⟨⟨_, _, _, P.is_integral_saturated M l h, u, w, rfl⟩, fun μ => (mem_hermitian_domain_iff_exists_period (P.is_integral_saturated M l h) u w).trans ⟨?_, fun ⟨T, q⟩ => ?_⟩⟩
  · rintro ⟨y, a, v, b, s, c, rfl⟩
    obtain ⟨τ, a⟩ := (P.mem_component_iff_exists_coord_y M l h).1 a
    obtain ⟨V, b⟩ := (P.mem_grade_one_iff_vector_block M).1 b
    obtain ⟨S, c⟩ := (P.mem_grade_two_iff_central_block M).1 c
    obtain ⟨q, e1, e2, hqProp, -⟩ := (hCubeMul g r).2.1 τ a.1 V S (P.toFamily2 M c).2
    exact ⟨_, P.change_support_weight_bound M l hwLe q ⟨y, v, s, by rwa [e1], by rwa [e2], by rwa [hqProp], rfl⟩⟩
  · obtain ⟨y, v, s, a, b, c, rfl⟩ := P.co M l hCubeMul hwLe q
    exact ⟨y, (P.mem_component_iff_exists_coord_y M l h).2 ⟨_, a⟩, v, (P.mem_grade_one_iff_vector_block M).2 ⟨_, b⟩, s, (P.mem_grade_two_iff_central_block M).2 ⟨_, c⟩, rfl⟩
end RepresentationData
theorem periodPoints2 (A : OptimalSubvarietyInputs) : DomainPointsHaveHermitianLifts := fun _ _ _ _ _ _ _ _ P h => P.periodPoints2 A.l.hML2 A.G.f.hCoefficientNorm A.l.hSymmetricInput A.l.hMFourth h
end MixedShimura3.FinalAssembly
