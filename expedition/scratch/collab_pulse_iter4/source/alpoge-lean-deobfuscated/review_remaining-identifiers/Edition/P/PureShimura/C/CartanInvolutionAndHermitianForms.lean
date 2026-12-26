/- Reading edition
Studies the involution one plus twice the squared adjoint, its preservation of adapted
subspaces and negativity of the Killing form, and builds invariant positive definite forms
and complex structures for representations.
-/

import P.PureShimura.R.RationalRepresentationsOfComplexBlocks
import P.PureShimura.C.CartanInvolutionPositiveForms
import P.PureShimura.S.SlTwoEigenvalueStructure

set_option autoImplicit false
noncomputable section
namespace PureShimura2.HasPermutationExpansion
open Matrix Complex PureShimura2.L PureShimura2.BinaryPolynomial2 Polynomial
open Lie (monoElt)
open scoped ComplexOrder
variable {D : Datum2} {y : Vec2 D.n ℝ} {U : RationalSubspace D.n} {m : ℕ} {ρ : Vec2 D.n ℚ →ₗ[ℚ] SquareMatrix m ℚ}

open scoped MatrixOrder in
theorem posDef_complexify {ι : Type} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℝ} (p : H.PosDef) : (complexifyMatrixHom H).PosDef := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 p.posSemidef.nonneg
  have u := p.det_pos.ne'
  rw [det_mul] at u
  rw [map_mul, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, ← conjTranspose_complexify]
  exact PosDef.conjTranspose_mul_self _ (mulVec_injective_of_isUnit
    (((isUnit_iff_isUnit_det B).2 (right_ne_zero_of_mul u).isUnit).map complexifyMatrixHom))
theorem mem_periodPoints2 (h : y ∈ D.X) : y ∈ periodPoints2 D.L := connectedComponentIn_subset _ _ h
theorem involution_mulVec_eq (x : Vec2 D.n ℝ) : twistMatrix D.L y *ᵥ x = x + (2 : ℝ) • ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ x := by
  rw [twistMatrix, add_mulVec, one_mulVec, smul_mulVec, pow_two, mulVec_mulVec]
theorem involution_mem_of_adapted (h : D.TorsionMatrixCompatibility U y) : ∀ x ∈ project2 U, twistMatrix D.L y *ᵥ x ∈ project2 U := fun x a => by
  rw [involution_mulVec_eq]; exact add_mem a (Submodule.smul_mem _ _ (ad_mulVec_mem_of_generators h.2.2 _ (ad_mulVec_mem_of_generators h.2.2 x a)))
theorem killing_twist_neg_definite (h : y ∈ D.X) {x : Vec2 D.n ℝ} (n : x ≠ 0) : x ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ twistMatrix D.L y *ᵥ x < 0 := by
  have := (mem_periodPoints2 h).2.dotProduct_mulVec_pos n
  rwa [star_trivial, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, neg_pos] at this
theorem mem_of_brackets_mem (d : D.shiftDerivation U = U) {K M : Type} [Field K] [Algebra ℝ K] [AddCommGroup M] [Module ℝ M] [Module K M]
    [IsScalarTower ℝ K M] (f : Vec2 D.n ℝ →ₗ[ℝ] M) {W : Submodule K M}
    (h : ∀ x ∈ project2 U, ∀ z ∈ project2 U, f (ad D.L ℝ x *ᵥ z) ∈ W) : ∀ x ∈ project2 U, f x ∈ W := by
  refine (realSpan_le_iff (W := (W.restrictScalars ℝ).comap f)).2 fun x a => ?_
  rw [← d] at a
  refine Submodule.span_le (p := (((W.restrictScalars ℝ).comap f).restrictScalars ℚ).comap
    ((Algebra.linearMap ℚ ℝ).compLeft _)).2 ?_ a
  rintro _ ⟨x, a, z, b, rfl⟩
  have := h _ (cast_mem_realSpan a) _ (cast_mem_realSpan b)
  rwa [ad_cast_mulVec_cast] at this
theorem exists_pth_power_decomp (h : D.TorsionMatrixCompatibility U y) (d : D.shiftDerivation U = U) {z : Vec2 D.n ℝ} (a : z ∈ project2 U)
    (o : ∀ x ∈ project2 U, ∀ x' ∈ project2 U, (ad D.L ℝ x *ᵥ x') ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ z = 0) : z = 0 := by_contra fun n => (killing_twist_neg_definite h.1 n).ne (by
  rw [killing_symm]
  exact mem_of_brackets_mem d ((dotProductBilin ℝ ℝ).flip (killingMatrix2 D.L ℝ *ᵥ z)) (W := (⊥ : Submodule ℝ ℝ)) o _ (involution_mem_of_adapted h z a))
theorem linearExtension_complexify_eq (x : Vec2 D.n ℝ) : guardedPhi ρ ℂ (permutationTags x) = complexifyMatrixHom (guardedPhi ρ ℝ x) := linearExtension_complexify ρ x
theorem guardedPhi_bracket_complex (s : SpecialSet2 y U (guardedPhi ρ ℂ)) {x z : Vec2 D.n ℝ} (a : x ∈ project2 U) (b : z ∈ project2 U) :
    guardedPhi ρ ℝ (ad D.L ℝ x *ᵥ z) = guardedPhi ρ ℝ x * guardedPhi ρ ℝ z - guardedPhi ρ ℝ z * guardedPhi ρ ℝ x := complexifyMatrix_injective (by
  rw [← linearExtension_complexify_eq, complexify_ad, (s _ (complexify_mem_iff_mem_real.2 a)).1 _ (complexify_mem_iff_mem_real.2 b), map_sub, map_mul, map_mul, linearExtension_complexify_eq, linearExtension_complexify_eq])
variable (t : D.TorsionMatrixCompatibility U y) (d : D.shiftDerivation U = U) (s : SpecialSet2 y U (guardedPhi ρ ℂ)) (i : Set.InjOn (guardedPhi ρ ℂ) (degreeBlock U))
include t d s i
theorem exists_posDef_twisted_invariant (w : WeylCompleteReducibility) {v₀ : Fin m → ℂ}
    (c : Set.BijOn (fun A : SquareMatrix m ℂ => A *ᵥ v₀) (Algebra.adjoin ℂ (guardedPhi ρ ℂ '' degreeBlock U)) Set.univ) :
    ∃ H : SquareMatrix m ℝ, H.PosDef ∧ ∀ x ∈ project2 U, (guardedPhi ρ ℝ x)ᵀ * H = -(H * guardedPhi ρ ℝ (twistMatrix D.L y *ᵥ x)) := by
  have hAdjoinSpec := (mem_periodPoints2 t.1).1
  have e : Algebra.adjoin ℂ (guardedPhi ρ ℂ '' degreeBlock U) = Algebra.adjoin ℂ (Set.range fun x : project2 U => complexifyMatrixHom (guardedPhi ρ ℝ x)) := by
    refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_mono ?_)
    · rintro _ ⟨x, a, rfl⟩
      refine span_le_of_real_mem (W := (Algebra.adjoin ℂ (Set.range fun x : project2 U => complexifyMatrixHom (guardedPhi ρ ℝ x))).toSubmodule.comap (guardedPhi ρ ℂ))
        (fun x a => Algebra.subset_adjoin ?_) a
      exact ⟨⟨_, cast_mem_realSpan a⟩, (linearExtension_complexify_eq _).symm⟩
    · rintro _ ⟨x, rfl⟩; exact ⟨_, complexify_mem_iff_mem_real.2 x.2, linearExtension_complexify_eq _⟩
  rw [e] at c
  obtain ⟨β, hβ⟩ : ∃ β : project2 U →ₗ[ℝ] project2 U →ₗ[ℝ] project2 U, ∀ x z, (β x z).1 = ad D.L ℝ x *ᵥ z :=
    ⟨LinearMap.mk₂ ℝ (fun x z => ⟨_, realSpan_isSub t.2.1 x x.2 z z.2⟩)
      (fun x x' z => Subtype.ext (by simp only [monoElt, Submodule.coe_add, ad_add, add_mulVec]))
      (fun c x z => Subtype.ext (by simp only [monoElt, Submodule.coe_smul, ad_smul, smul_mulVec]))
      (fun _ _ _ => Subtype.ext (by simp only [monoElt, Submodule.coe_add, mulVec_add]))
      fun _ _ _ => Subtype.ext (by simp only [monoElt, Submodule.coe_smul, mulVec_smul]), fun _ _ => rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : project2 U →ₗ[ℝ] project2 U, ∀ x, (θ x).1 = twistMatrix D.L y *ᵥ x :=
    ⟨(twistMatrix D.L y).mulVecLin.restrict (involution_mem_of_adapted t), fun _ => rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : LinearMap.BilinForm ℝ (project2 U), ∀ x z, κ x z = x.1 ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ z :=
    ⟨(Matrix.toBilin' (killingMatrix2 D.L ℝ)).restrict _, fun x z => Matrix.toBilin'_apply' _ x.1 z.1⟩
  obtain ⟨H, p, h⟩ := exists_posDef_cartan_invariant_form w β θ κ (guardedPhi ρ ℝ ∘ₗ (project2 U).subtype) (v₀ := v₀)
    (fun x z => Subtype.ext (by rw [Submodule.coe_neg, hβ, hβ, ad_mul_vec_antisymm]))
    (fun x => Subtype.ext (by rw [hθ, hθ, mulVec_mulVec, involution_mul_self hAdjoinSpec, one_mulVec]))
    (fun x z => Subtype.ext (by rw [hθ, hβ, hβ, hθ, hθ, (isAut_involution hAdjoinSpec).monoElt])) (fun x z => by rw [hκ, hκ, killing_symm])
    (fun x z u => by rw [hκ, hκ, hβ, hβ, killing_ad_mulVec_left, ad_mul_vec_antisymm u.1, neg_dotProduct, killing_symm])
    (fun x z => by
      simp only [hκ, hθ, involution_mulVec_eq, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
        killing_ad_mulVec_left, neg_neg])
    (fun x n => by rw [hκ, hθ]; exact killing_twist_neg_definite t.1 fun o => n (Subtype.ext o))
    (fun z o => Subtype.ext (exists_pth_power_decomp t d z.2 fun x a x' b => by rw [← o ⟨x, a⟩ ⟨x', b⟩, hκ, hβ]))
    (fun x z o => Subtype.ext (funext fun k => ofReal_injective (congrFun (i (complexify_mem_iff_mem_real.2 x.2) (complexify_mem_iff_mem_real.2 z.2) (by
      rw [linearExtension_complexify_eq, linearExtension_complexify_eq]; exact congrArg complexifyMatrixHom o)) k)))
    (fun x z => (congrArg _ (hβ x z)).trans (guardedPhi_bracket_complex s x.2 z.2)) (fun v => c.2.2 trivial)
    fun a m o => c.2.1 m (zero_mem _) (o.trans (zero_mulVec _).symm)
  exact ⟨H, p, fun x a => (h ⟨x, a⟩).trans (by rw [← hθ ⟨x, a⟩]; rfl)⟩
theorem exists_polynomial_complex_structure_of_cartan {H : SquareMatrix m ℝ} (p : H.PosDef) (h : ∀ x ∈ project2 U, (guardedPhi ρ ℝ x)ᵀ * H = -(H * guardedPhi ρ ℝ (twistMatrix D.L y *ᵥ x)))
    {a : Vec2 D.n ℝ} (a1 : a ∈ project2 U) (a2 : ∀ x ∈ project2 U, ad D.L ℝ a *ᵥ x = ad D.L ℝ y *ᵥ x) :
    ∃ r : ℝ[X], ∀ J, J = guardedPhi ρ ℝ a * aeval (guardedPhi ρ ℝ a * guardedPhi ρ ℝ a) r → J * J * J = -J ∧
      ∀ x ∈ project2 U ⊓ D.pp y, J * guardedPhi ρ ℝ x = guardedPhi ρ ℝ (ad D.L ℝ y *ᵥ x) ∧ guardedPhi ρ ℝ x * J = -guardedPhi ρ ℝ (ad D.L ℝ y *ᵥ x) := by
  have hMemAdjoin := complexify_mem_iff_mem_real.2 a1
  have a3 : ∀ z ∈ degreeBlock U, monoElt D.L ℂ (permutationTags a) z = D.complexAdjoint y *ᵥ z := span_le_of_real_mem (W := LinearMap.eqLocus (ad D.L ℂ (permutationTags a)).mulVecLin
    (D.complexAdjoint y).mulVecLin) fun x b => (complexify_ad _ _).symm.trans ((congrArg permutationTags (a2 _ (cast_mem_realSpan b))).trans (complexify_ad _ _))
  have m : ∀ z ∈ degreeBlock U, -I • D.complexAdjoint y *ᵥ z ∈ degreeBlock U := fun z b => Submodule.smul_mem _ _ (a3 z b ▸ complexBlock_isLieSub t.2.1 _ hMemAdjoin z b)
  have k : ∀ z ∈ degreeBlock U, -I • guardedPhi ρ ℂ (permutationTags a) * guardedPhi ρ ℂ z - guardedPhi ρ ℂ z * -I • guardedPhi ρ ℂ (permutationTags a) = guardedPhi ρ ℂ (-I • D.complexAdjoint y *ᵥ z) :=
    fun z b => by rw [map_smul, ← a3 z b, (s _ hMemAdjoin).1 z b, smul_sub, smul_mul_assoc, mul_smul_comm]
  have h' : ∀ x ∈ project2 U, (guardedPhi ρ ℂ (permutationTags x))ᴴ * complexifyMatrixHom H = complexifyMatrixHom H * guardedPhi ρ ℂ (-permutationTags (twistMatrix D.L y *ᵥ x)) := fun x b => by
    rw [map_neg, linearExtension_complexify_eq, linearExtension_complexify_eq, conjTranspose_complexify, ← map_mul, h x b, map_neg, map_mul, mul_neg]
  obtain ⟨r, hr⟩ := exists_polynomial_complex_structure (μ := -I • guardedPhi ρ ℂ (permutationTags a)) (𝔘 := (degreeBlock U).map (guardedPhi ρ ℂ)) (H := complexifyMatrixHom H) (by
      rintro _ ⟨x, b, rfl⟩ _ ⟨z, c, rfl⟩; exact ⟨_, complexBlock_isLieSub t.2.1 x b z c, (s x b).1 z c⟩)
    (Submodule.smul_mem _ _ (by
      rw [linearExtension_complexify_eq]
      refine mem_of_brackets_mem d (complexifyMatrixHom.toLinearMap ∘ₗ guardedPhi ρ ℝ) (fun x b z c => Submodule.subset_span ?_) a a1
      exact ⟨_, ⟨_, complexify_mem_iff_mem_real.2 b, rfl⟩, _, ⟨_, complexify_mem_iff_mem_real.2 c, rfl⟩, by
        rw [← (s _ (complexify_mem_iff_mem_real.2 b)).1 _ (complexify_mem_iff_mem_real.2 c), ← complexify_ad]; exact linearExtension_complexify_eq _⟩))
    (by
      rintro _ ⟨x, b, rfl⟩ _ _ rfl rfl
      rw [k x b, k _ (m x b), k _ (m _ (m x b))]
      have : D.complexAdjoint y *ᵥ D.complexAdjoint y *ᵥ D.complexAdjoint y *ᵥ x = -(D.complexAdjoint y *ᵥ x) := by
        rw [mulVec_mulVec, mulVec_mulVec, ← pow_three', Datum2.complexAdjoint, ad_complex_cube (mem_periodPoints2 t.1), neg_mulVec]
      simp only [mulVec_smul, this]
      congr 1; match_scalars; linear_combination I * I_mul_I)
    (by
      rintro _ ⟨x, b, rfl⟩ c c1 e
      rw [k x b, ← map_smul] at e
      rw [← pow_two]
      refine (s x b).2 (hodge_projection_fixes_eigenvector c1 ?_) (.refl ℂ)
      rw [mul_smul, ← i (m x b) (Submodule.smul_mem _ _ b) e, smul_smul]; simp)
    (posDef_complexify p)
    (by
      rw [conjTranspose_smul, smul_mul_assoc, h' a a1, involution_mulVec_eq, ← a2 a a1, ad_mulVec_self, mulVec_zero, smul_zero, add_zero]
      simp)
    (by
      rintro _ ⟨x, b, rfl⟩
      induction b using Submodule.span_induction with
      | mem _ b =>
        obtain ⟨x, b, rfl⟩ := b
        exact ⟨_, ⟨_, neg_mem (complexify_mem_iff_mem_real.2 (involution_mem_of_adapted t _ (cast_mem_realSpan b))), rfl⟩, h' _ (cast_mem_realSpan b)⟩
      | zero => exact ⟨0, zero_mem _, by simp⟩
      | add _ _ _ _ p q =>
        obtain ⟨Y, p, p'⟩ := p
        obtain ⟨Z, q, q'⟩ := q
        exact ⟨Y + Z, add_mem p q, by rw [map_add, conjTranspose_add, add_mul, p', q', mul_add]⟩
      | smul c _ _ p =>
        obtain ⟨Y, p, p'⟩ := p
        exact ⟨star c • Y, Submodule.smul_mem _ _ p, by rw [map_smul, conjTranspose_smul, smul_mul_assoc, p', mul_smul_comm]⟩)
  refine ⟨r, fun J hJMem => ?_⟩
  obtain ⟨hrLeft, hrRight⟩ := hr (complexifyMatrixHom J) (by
    rw [smul_smul, mul_neg, I_mul_I, neg_neg, one_smul, linearExtension_complexify_eq, hJMem, map_mul, ← aeval_algHom_apply, map_mul])
  refine ⟨complexifyMatrix_injective (by simpa only [map_mul, map_neg] using hrLeft), fun x b => ?_⟩
  have hConjMem := fun (c : ℝ) (c1 : c = 1 ∨ c = -1) => by
    have o := sub_mem (complexify_mem_iff_mem_real.2 b.1) (Submodule.smul_mem _ (I * c) (complexify_mem_iff_mem_real.2 (ad_mulVec_mem_of_generators t.2.2 x b.1)))
    exact hrRight _ ⟨_, o, rfl⟩ c c1 (by
      rw [k _ o, ← map_smul, Datum2.complexAdjoint, mulVec_sub, mulVec_smul, ad_complexify, ← complexify_mulVec2, ← complexify_mulVec2, ad_sq_on_pp_eq_neg t.1 b.2,
        show permutationTags (-x) = -permutationTags x from funext fun _ => ofReal_neg _]
      congr 1
      rcases c1 with rfl | rfl <;> match_scalars <;> simp)
  obtain ⟨p1, p2⟩ := hConjMem 1 (.inl rfl)
  obtain ⟨hMemSub, hMemNeg⟩ := hConjMem (-1) (.inr rfl)
  simp only [map_sub, map_smul, linearExtension_complexify_eq, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, ofReal_one, ofReal_neg, mul_one,
    mul_neg, smul_sub, smul_smul, neg_mul, I_mul_I, neg_neg] at p1 p2 hMemSub hMemNeg
  constructor <;> apply complexifyMatrix_injective <;> simp only [map_mul, map_neg]
  · linear_combination (norm := module) (2 : ℂ)⁻¹ • p1 + (2 : ℂ)⁻¹ • hMemSub
  · linear_combination (norm := module) (2 : ℂ)⁻¹ • p2 + (2 : ℂ)⁻¹ • hMemNeg

end PureShimura2.HasPermutationExpansion
