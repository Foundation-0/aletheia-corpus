/- Reading edition
Computes the action of the adjoint of the base period point on graded pieces, showing it
is a tripotent with eigenvalue −1 on suitable vectors, and describes domain points as
images of the base point.
-/

import P.Shimura.G.GradedAutomorphismsOfHermitianDomain

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace MixedShimura3.S
open Matrix Complex PureShimura2 PureShimura2.L Set
open MixedShimura2 (local_rules)
variable {n m k : ℕ} {D : ActionCompatibilityData n} {y y₀ v : Vec2 n ℝ} {s u ξ ν μ : Vec2 n ℂ}

theorem complex_mul_vec_eq_of_eq_on_real_grade {M N : SquareMatrix n ℝ} (h : ∀ u ∈ G D ℝ k, M *ᵥ u = N *ᵥ u) (q : u ∈ G D ℂ k) : local_rules M *ᵥ u = local_rules N *ᵥ u := by
  rw [eq_re_add_i_smul_im u, mulVec_add, mulVec_add, mulVec_smul, mulVec_smul, complexify_mulVec3, complexify_mulVec3, complexify_mulVec3, complexify_mulVec3, h _ (comp_mem_real_grade _ q), h _ (comp_mem_real_grade _ q)]
theorem eq_zero_of_comp_real_dual_eq_zero (h : ∀ f : ℂ →ₗ[ℝ] ℝ, f ∘ u = 0) : u = 0 := by rw [eq_re_add_i_smul_im u, h, h, complexify_zero2]; simp
theorem ad_basePoint_mulVec_grade (q : u ∈ G D ℂ k) : ad D.L ℂ (m₀ D y) *ᵥ u = -I • ad D.L ℂ (permutationTags y) *ᵥ u - ((2 : ℂ)⁻¹ * k) • u := by
  rw [m₀, ad_sub, ad_smul, ad_smul, sub_mulVec, smul_mulVec, smul_mulVec, ← W, mem_grade_iff2.1 q, smul_smul]
theorem ad_neg_eigenvector_projections {x : Vec2 n ℂ} (h : x ∈ G D ℂ 0) (e : ad D.L ℂ x *ᵥ ξ = -ξ) : ad D.L ℂ x *ᵥ jNumeratorPoly2 D ℂ *ᵥ ξ = -(jNumeratorPoly2 D ℂ *ᵥ ξ) ∧
    ad D.L ℂ x *ᵥ hMulBound6 D ℂ *ᵥ ξ = -(hMulBound6 D ℂ *ᵥ ξ) := by
  have := minimalBreakpoints (D := D) x ξ
  simp only [e, proj_of_mem_grade_zero h, ad_zero, zero_mulVec, add_zero, mulVec_neg] at this
  exact ⟨this.1.symm, this.2.1.symm⟩
theorem ad_neg_eigen_nilpotent (c : ad D.L ℂ μ * ad D.L ℂ μ * ad D.L ℂ μ = ad D.L ℂ μ) (e : ad D.L ℂ μ *ᵥ ξ = -ξ) :
    ad D.L ℂ ξ * negProj (ad D.L ℂ μ) = 0 ∧ ad D.L ℂ ξ ^ 3 = 0 :=
  (weight_relations c (by rw [← ad_bracket_eq_commutator, e, ad_neg])).imp_right And.right
theorem neg_eigenproj_mul_ad_eq_zero (c : ad D.L ℂ μ * ad D.L ℂ μ * ad D.L ℂ μ = ad D.L ℂ μ) (e : ad D.L ℂ μ *ᵥ ν = ν) : negProj (ad D.L ℂ μ) * ad D.L ℂ ν = 0 := by
  have k := ad_bracket_eq_commutator (L := D.L) μ ν
  rw [e] at k
  have := (weight_relations (H := -ad D.L ℂ μ) (W := ad D.L ℂ ν) (by linear_combination (norm := noncomm_ring) -c)
    (by linear_combination (norm := noncomm_ring) k)).2.1
  rwa [posProj, neg_mul_neg, neg_add_eq_sub] at this
theorem liftPair_eq_e2_product_mulVec (hWitness : v ∈ G D ℝ 1) (hs : s ∈ G D ℂ 2) : harm D.L (e2 D s * e2 D (permutationTags v)) ∧
    e2 D s * e2 D (permutationTags v) * (e2 D (-permutationTags v) * e2 D (-s)) = 1 ∧ periodPoint D y v s = (e2 D s * e2 D (permutationTags v)) *ᵥ m₀ D y :=
  have a := e2_aut_and_inverse_of_ad_cube_zero (ad_cube_nilpotent_of_eigen_neg_I hs)
  have b := e2_aut_and_inverse_of_ad_cube_zero (ad_cube_nilpotent_of_eigen_neg_I (of_real_mem_grade hWitness))
  ⟨a.1.mul b.1, by rw [mul_assoc, ← mul_assoc (e2 D (permutationTags v)), b.2, one_mul, a.2], by rw [liftPair_eq_mulVec_basePoint, e2_grade_two_eq_one_add_ad hs, mulVec_mulVec]⟩
section
variable (h : IsHodgeGenerator D y)
include h
theorem basePoint_mem_grade_zero : m₀ D y ∈ G D ℂ 0 := sub_mem (Submodule.smul_mem _ _ (of_real_mem_grade (k := 0) h.1)) (Submodule.smul_mem _ _ w0)
theorem pre_finiteness_statement_holds (q : u ∈ G D ℂ 1) : ad D.L ℂ (m₀ D y) *ᵥ ad D.L ℂ (m₀ D y) *ᵥ u = -(ad D.L ℂ (m₀ D y) *ᵥ u) := by
  have := complex_mul_vec_eq_of_eq_on_real_grade (M := ad D.L ℝ y * ad D.L ℝ y) (N := (-4⁻¹ : ℝ) • 1) (fun v m => by
    have := (h.2.2.1.choose_spec v m).1
    rw [smul_mulVec, pow_two] at this
    rw [smul_mulVec, one_mulVec]; linear_combination (norm := module) (4⁻¹ : ℝ) • this) q
  rw [of_real_matrix_mul, complexify_ad2, ← mulVec_mulVec, show local_rules ((-4⁻¹ : ℝ) • 1 : SquareMatrix n ℝ) = (-4⁻¹ : ℂ) • 1 by
    ext i j; by_cases e : i = j <;> simp [local_rules, e], smul_mulVec, one_mulVec] at this
  rw [ad_basePoint_mulVec_grade (ad_mem_grade (basePoint_mem_grade_zero h) q), ad_basePoint_mulVec_grade q, mulVec_sub, mulVec_smul, mulVec_smul, this]
  match_scalars <;> ring_nf
  rw [I_sq]; norm_num
theorem finiteness_statement_holds (q : u ∈ G D ℂ 2) : ad D.L ℂ (m₀ D y) *ᵥ u = -u := by rw [ad_basePoint_mulVec_grade q, ad_mulVec_of_grade_two (normalizedDeviationSum h) _ q, complex_degree_eq_zero_of_base_point h]; simp
theorem ad_basePoint_cube_eq_self : ad D.L ℂ (m₀ D y) * ad D.L ℂ (m₀ D y) * ad D.L ℂ (m₀ D y) = ad D.L ℂ (m₀ D y) := matrix_ext_of_mul_vec fun u => by
  have a := of_real_mem_grade (k := 0) h.1
  have := complex_mul_vec_eq_of_eq_on_real_grade (M := ad D.L ℝ y * (ad D.L ℝ y * ad D.L ℝ y)) (N := ad D.L ℝ (-y)) (fun v m => by
    rw [← pow_three, (h.2.1 v m).1, ad_neg, neg_mulVec]) (proj_zero_mul_vec_mem_grade_zero u)
  rw [of_real_matrix_mul, of_real_matrix_mul, complexify_ad2, complexify_ad2, complexify_neg2, ad_neg, neg_mulVec, ← mulVec_mulVec, ← mulVec_mulVec] at this
  rw [← exists_scaled_trace_projection (D := D) u]
  simp only [← mulVec_mulVec, mulVec_add, pre_finiteness_statement_holds h (proj_one_mul_vec_mem_grade_one u), finiteness_statement_holds h (rho_inv_mul_rho u), mulVec_neg, neg_neg, ad_basePoint_mulVec_grade (proj_zero_mul_vec_mem_grade_zero u), ad_basePoint_mulVec_grade (ad_mem_grade a (proj_zero_mul_vec_mem_grade_zero u)),
    ad_basePoint_mulVec_grade (ad_mem_grade a (ad_mem_grade a (proj_zero_mul_vec_mem_grade_zero u))), mulVec_smul, this, Nat.cast_zero, mul_zero, zero_smul, sub_zero]
  match_scalars <;> simp
theorem projector_basePoint_grade_one (q : u ∈ G D ℂ 1) : negProj (ad D.L ℂ (m₀ D y)) *ᵥ u = -(ad D.L ℂ (m₀ D y) *ᵥ u) := by
  rw [negProj, smul_mulVec, sub_mulVec, ← mulVec_mulVec, pre_finiteness_statement_holds h q]; module
theorem hEigenCoord (q : v ∈ G D ℝ 1) : ((-2 : ℝ) • reLm : ℂ →ₗ[ℝ] ℝ) ∘ (ad D.L ℂ (m₀ D y) *ᵥ permutationTags v) = v := by
  rw [ad_basePoint_mulVec_grade (of_real_mem_grade q), ad_complexify_mulVec]; funext i; simp [permutationTags]
end
theorem ad_mul_ad_mul_ad_eq_ad_of_mem_periods (h : μ ∈ periodPoints2 D) : ad D.L ℂ μ * ad D.L ℂ μ * ad D.L ℂ μ = ad D.L ℂ μ := by
  obtain ⟨y, v, s, h, hWitness, hs, rfl⟩ := h
  obtain ⟨a, b, c⟩ := liftPair_eq_e2_product_mulVec (y := y) hWitness hs
  have b' := mul_eq_one_comm.1 b
  have := ad_basePoint_cube_eq_self h
  rw [← periodPoint, c, a.ad_mulVec_eq_conj b]
  generalize e2 D s * e2 D (permutationTags v) = g, e2 D (-permutationTags v) * e2 D (-s) = g', ad D.L ℂ (m₀ D y) = M at *
  linear_combination (norm := noncomm_ring) g * this * g' + g * M * b' * M * g' * g * M * g' + g * M * M * b' * M * g'
def AdFixesOffset (D : ActionCompatibilityData n) (μ₀ ξ μ : Vec2 n ℂ) : Prop := ad D.L ℂ μ *ᵥ (μ - (μ₀ + ξ)) = μ - (μ₀ + ξ)
theorem AdFixesOffset.map {μ₀ : Vec2 n ℂ} {g : SquareMatrix n ℂ} (t : AdFixesOffset D μ₀ ξ μ) (a : harm D.L g) : AdFixesOffset D (g *ᵥ μ₀) (g *ᵥ ξ) (g *ᵥ μ) := by
  rw [AdFixesOffset, ← mulVec_add, ← mulVec_sub, ← a.monoElt, t]
section
variable (h₀ : IsHodgeGenerator D y₀) (h : IsHodgeGenerator D y) (x0 : ξ ∈ G D ℂ 0) (e : ad D.L ℂ (m₀ D y₀) *ᵥ ξ = -ξ) (t : AdFixesOffset D (m₀ D y₀) ξ (m₀ D y))
include h₀ h x0 e t
theorem HeightSizeComparisons (q : u ∈ G D ℂ 1) : ad D.L ℂ u *ᵥ (m₀ D y₀ + ξ) ∈ G D ℂ 1 ∧
    ad D.L ℂ (m₀ D y₀) *ᵥ ad D.L ℂ u *ᵥ (m₀ D y₀ + ξ) = -(ad D.L ℂ u *ᵥ (m₀ D y₀ + ξ)) ∧
    ad D.L ℂ (m₀ D y) *ᵥ ad D.L ℂ u *ᵥ (m₀ D y₀ + ξ) = ad D.L ℂ (m₀ D y) *ᵥ u := by
  have a := congrArg (· *ᵥ u) (ad_neg_eigen_nilpotent (ad_basePoint_cube_eq_self h₀) e).1
  have b := congrArg (· *ᵥ u) (neg_eigenproj_mul_ad_eq_zero (ad_basePoint_cube_eq_self h) t)
  have k := add_mem (basePoint_mem_grade_zero h₀) x0
  simp only [← mulVec_mulVec, projector_basePoint_grade_one h₀ q, projector_basePoint_grade_one h (ad_mem_grade (sub_mem (basePoint_mem_grade_zero h) k) q), mulVec_neg, zero_mulVec, neg_eq_zero] at a b
  rw [ad_sub, sub_mulVec, mulVec_sub, pre_finiteness_statement_holds h q, sub_eq_zero] at b
  rw [ad_mul_vec_antisymm u, mulVec_neg, mulVec_neg, ← b, neg_neg, neg_neg]
  exact ⟨neg_mem (ad_mem_grade k q), by rw [ad_add, add_mulVec, mulVec_add, pre_finiteness_statement_holds h₀ q, base_scale_input _ ξ, e, a, ad_neg, neg_mulVec]; abel, rfl⟩
theorem SliceAndProjectionIdentities {χ : Vec2 n ℝ} (p₀ : ArithmeticCompatibleForms D y₀ χ) (p : ArithmeticCompatibleForms D y χ) (q : u ∈ G D ℂ 1) (f : ad D.L ℂ (m₀ D y₀) *ᵥ u = -u) :
    ad D.L ℂ (permutationTags (((-2 : ℝ) • reLm : ℂ →ₗ[ℝ] ℝ) ∘ (ad D.L ℂ (m₀ D y) *ᵥ u))) *ᵥ (m₀ D y₀ + ξ) = u := by
  have hWitness := comp_mem_real_grade ((-2 : ℝ) • reLm) (ad_mem_grade (basePoint_mem_grade_zero h) q)
  have r := hEigenCoord h hWitness
  obtain ⟨a, b, c⟩ := HeightSizeComparisons h₀ h x0 e t (of_real_mem_grade hWitness)
  rw [← c] at r
  generalize ad D.L ℂ (permutationTags _) *ᵥ (m₀ D y₀ + ξ) = u' at a b r ⊢
  have d := sub_mem a q
  have d' := ad_mem_grade (basePoint_mem_grade_zero h) d
  have z : ad D.L ℂ (m₀ D y) *ᵥ (u' - u) = 0 := by
    have e1 := pre_finiteness_statement_holds h d
    have e2 : reLm ∘ (ad D.L ℂ (m₀ D y) *ᵥ (u' - u)) = 0 := funext fun i => by
      simpa [mulVec_sub, sub_eq_zero] using congrFun r i
    generalize ad D.L ℂ (m₀ D y) *ᵥ (u' - u) = x at *
    have hDerivedRelation := hEigenCoord h (comp_mem_real_grade imLm d')
    rw [eq_re_add_i_smul_im x, e2, complexify_zero2, zero_add] at e1 ⊢
    rw [mulVec_smul, ← smul_neg, smul_right_inj I_ne_zero] at e1
    rw [e1] at hDerivedRelation
    rw [show imLm ∘ x = 0 from funext fun i => by have := congrFun hDerivedRelation i; simp [permutationTags] at this ⊢; linarith, complexify_zero2, smul_zero]
  have z' : ad D.L ℂ (m₀ D y₀) *ᵥ (u' - u) = -(u' - u) := by rw [mulVec_sub, b, f]; abel
  rw [ad_basePoint_mulVec_grade d] at z z'
  have hAdSumKillsDiff : local_rules (ad D.L ℝ y₀ + ad D.L ℝ y) *ᵥ (u' - u) = 0 := smul_right_injective _ (neg_ne_zero.2 I_ne_zero) (by
    rw [← ad_add, complexify_ad2, show permutationTags (y₀ + y) = permutationTags y₀ + permutationTags y from map_add (complexifyLinear n) _ _, ad_add, add_mulVec]
    linear_combination (norm := module) z + z')
  refine sub_eq_zero.1 (eq_zero_of_comp_real_dual_eq_zero fun φ => by_contra fun c => (add_pos (p₀ _ (comp_mem_real_grade φ d) c) (p _ (comp_mem_real_grade φ d) c)).ne' ?_)
  rw [← dotProduct_add, ← mulVec_add, ← add_mulVec, ← comp_complexify_mulVec φ (_ + _), hAdSumKillsDiff, show φ ∘ (0 : Vec2 n ℂ) = 0 from funext fun _ => φ.map_zero]
  simp
theorem hMulLe17 (hWitness : v ∈ G D ℝ 1) (hs : s ∈ G D ℂ 2) (f : ad D.L ℂ (permutationTags v) *ᵥ (m₀ D y₀ + ξ) = u) :
    AdFixesOffset D (m₀ D y₀) (ξ + u + (s + (2 : ℂ)⁻¹ • ad D.L ℂ (permutationTags v) *ᵥ u)) (periodPoint D y v s) := by
  obtain ⟨a, -, c⟩ := liftPair_eq_e2_product_mulVec (y := y) hWitness hs
  have q := f ▸ (HeightSizeComparisons h₀ h x0 e t (of_real_mem_grade hWitness)).1
  have z : slotDegree D ℂ ξ = 0 := by rw [← neg_neg ξ, ← e, ← mulVec_neg, slotDegree_ad_eq_zero]
  have := t.map a
  rw [AdFixesOffset, ← c, ← mulVec_add] at this
  rw [AdFixesOffset, show m₀ D y₀ + (ξ + u + _) = (e2 D s * e2 D (permutationTags v)) *ᵥ (m₀ D y₀ + ξ) from ?_, this]
  simp only [e2_grade_two_eq_one_add_ad hs, ← mulVec_mulVec]
  simp only [e2, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, f, mulVec_add (ad D.L ℂ s), mulVec_smul, ad_grade_two_one_eq_zero hs q,
    ad_grade_two_two_eq_zero hs (ad_mem_grade_two2 (of_real_mem_grade hWitness) q), ad_mul_vec_antisymm s ξ, ad_mul_vec_antisymm s (m₀ D y₀), finiteness_statement_holds h₀ hs, ad_mulVec_of_grade_two (normalizedDeviationSum h) ξ hs, z]
  module
end
end MixedShimura3.S
