/- Reading edition
Introduces structures bounding nilpotent unipotent coordinates on Siegel space, proves
period graph identities, symplecticity of upper blocks and continuity of a parameter fiber
map.
-/

import P.PureShimura.S.SymplecticLieAlgebraIntegralBasis
import P.PureShimura.A.AdjointRepresentationEigenvectors
import P.PureShimura.A.AnalyticMatricesAndEigenprojections
import P.Siegel.S.SiegelGermCountingReduction

set_option autoImplicit false
noncomputable section
namespace MixedShimura3.N
open Matrix Complex PureShimura2 PureShimura2.LinearGroup.ResidueSubspaceFamily
open Siegel2 (CoordinateFamily MatrixFamily siegelProof hcLe2 periodGraphQuotient periodGraphInclusion toC)
open Siegel2.Count2.flagWeightsSatisfy (upperRightBlock2 upperBlock_mul_upperBlock upperBlock_apply exists_inverse_bounded)
variable {g : ℕ}

structure hDivMul2 (D : Datum2) (π : CoordinateFamily g → Vec2 D.n ℝ) (n : CoordinateFamily g →ₗ[ℂ] Vec2 D.n ℂ) : Prop where
  mem : ∀ τ ∈ siegelProof g, π τ ∈ D.X
  nil : ∀ S, ad D.L ℂ (n S) ^ 3 = 0
  add : ∀ S S', D.e2 (n (S + S')) = D.e2 (n S) * D.e2 (n S')
  tr : ∀ τ ∈ siegelProof g, ∀ τ' ∈ siegelProof g, D.IsAdjointDomainShift (n (τ' - τ)) (π τ) (π τ')
  int : ∀ S : CoordinateFamily g, S.IsSymm → (∀ i j, S i j ∈ (⊥ : Subring ℂ)) → ∀ i, n S i ∈ (⊥ : Subring ℂ)
  rowSchedule : ∀ c : ℝ, 0 < c → ∃ C : ℝ, ∀ τ, Siegel2.IsReduced3 c τ → ‖n τ + (2 * I) • permutationTags (π τ)‖ ≤ C
  inj : ∀ τ ∈ siegelProof g, ∀ S : CoordinateFamily g, S.IsSymm → D.pm (π τ) *ᵥ n S = 0 → S = 0

theorem exists_period_bound {c : ℝ} (hc : 0 < c) {τ : CoordinateFamily g} (h : Siegel2.IsReduced3 c τ) : Siegel2.Count2.ActiveKeysBounded (c * c) τ := fun m => by
  refine le_trans ?_ (h.2.2.2.1 m)
  rw [mul_assoc, Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (h.2.1 a) (sq_nonneg _)) hc.le

def local_rules : Matrix (Fin g) (Fin g) ℝ →+* CoordinateFamily g := ofRealHom.mapMatrix
theorem re_im_decomposition_and_block_formula (τ : CoordinateFamily g) : τ = local_rules (τ.map re) + I • local_rules (τ.map im) ∧ toC (hcLe2 τ) = fromBlocks (local_rules (τ.map re) * local_rules (τ.map im)⁻¹)
    (-(local_rules (τ.map im) + local_rules (τ.map re) * local_rules (τ.map im)⁻¹ * local_rules (τ.map re))) (local_rules (τ.map im)⁻¹) (-(local_rules (τ.map im)⁻¹ * local_rules (τ.map re))) := by
  refine ⟨Matrix.ext fun i j => by simp [local_rules, mul_comm I], ?_⟩
  simp only [← map_mul, ← map_add, ← map_neg]
  exact fromBlocks_map _ _ _ _ _
theorem complex_structure_mul {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) : toC (hcLe2 τ) * periodGraphInclusion τ = I • periodGraphInclusion τ ∧ periodGraphQuotient τ * toC (hcLe2 τ) = -I • periodGraphQuotient τ := by
  have u := (isUnit_iff_isUnit_det _).1 h.2.isUnit
  have a := congrArg local_rules (mul_nonsing_inv _ u)
  have b := congrArg local_rules (nonsing_inv_mul _ u)
  obtain ⟨e, e'⟩ := re_im_decomposition_and_block_formula τ
  rw [map_mul, map_one] at a b
  rw [e']
  generalize local_rules (τ.map re) = X, local_rules (τ.map im) = Y, local_rules (τ.map im)⁻¹ = Z at *
  subst e
  have s : ∀ (c : ℂ) (A B : CoordinateFamily g), c • fromRows A B = fromRows (c • A) (c • B) ∧ c • fromCols A B = fromCols (c • A) (c • B) :=
    fun c A B => ⟨by ext (i | i) j <;> rfl, by ext i (j | j) <;> rfl⟩
  have a' : Y * (Z * X) = X := by rw [← mul_assoc, a, one_mul]
  rw [periodGraphQuotient, periodGraphInclusion, fromBlocks_mul_fromRows, fromCols_mul_fromBlocks, (s _ _ _).1, (s _ _ _).2]
  refine ⟨congrArg₂ _ ?_ ?_, congrArg₂ _ ?_ ?_⟩ <;>
    simp only [mul_add, add_mul, neg_mul, mul_neg, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, a, b, a', smul_add,
      smul_neg, smul_smul, I_mul_I, neg_smul, one_smul] <;> abel
theorem periodGraph_quotient_identity (τ : CoordinateFamily g) : periodGraphInclusion τ * fromCols (0 : CoordinateFamily g) (1 : CoordinateFamily g) + fromRows (1 : CoordinateFamily g) (0 : CoordinateFamily g) * periodGraphQuotient τ = 1 := by
  rw [periodGraphQuotient, periodGraphInclusion, fromRows_mul_fromCols, fromRows_mul_fromCols, fromBlocks_add]
  simp
theorem translation_identities (τ S : CoordinateFamily g) : upperRightBlock2 S * periodGraphInclusion τ = periodGraphInclusion (τ + S) - periodGraphInclusion τ ∧ periodGraphQuotient τ * upperRightBlock2 S = periodGraphQuotient (τ - S) - periodGraphQuotient τ ∧ periodGraphQuotient τ * upperRightBlock2 S * periodGraphInclusion τ = S := by
  refine ⟨?_, ?_, ?_⟩
  · rw [upperBlock_apply, periodGraphInclusion, fromBlocks_mul_fromRows]
    ext (i | i) j <;> simp [periodGraphInclusion]
  · rw [upperBlock_apply, periodGraphQuotient, fromCols_mul_fromBlocks]
    ext i (j | j) <;> simp [periodGraphQuotient]
  · simp [upperBlock_apply, periodGraphQuotient, periodGraphInclusion, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
theorem upperBlock_infinitesimally_symplectic {R : Type} [CommRing R] {S : Matrix (Fin g) (Fin g) R} (h : S.IsSymm) : Siegel2.IsInfinitesimallySymplectic (fromBlocks 0 S 0 0) := by
  simp [Siegel2.IsInfinitesimallySymplectic, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add, h.eq]

def parameterFiber (p : Matrix (Fin g) (Fin g) ℝ × Matrix (Fin g) (Fin g) ℝ) : MatrixFamily g ℂ :=
  fromBlocks (I • (local_rules p.1 * local_rules p.2)) (local_rules p.1 - I • (local_rules p.1 * local_rules p.2 * local_rules p.1)) (I • local_rules p.2) (-I • (local_rules p.2 * local_rules p.1))
theorem continuous_parameterFiber : Continuous (parameterFiber (g := g)) := by
  have r : Continuous (local_rules (g := g)) := continuous_id.matrix_map continuous_ofReal
  unfold parameterFiber
  fun_prop

theorem nu2 {D : Datum2} {ρ : Vec2 D.n ℚ →ₗ[ℚ] MatrixFamily g ℚ} {π : CoordinateFamily g → Vec2 D.n ℝ} (s : LinearGroup.IsSiegelModel D ρ π) : ∃ n, hDivMul2 D π n := by
  obtain ⟨b, -, h⟩ := exists_basis_of_siegelModel s
  have j := h.basisCombination_injective (R := ℂ)
  obtain ⟨l, hl⟩ := (taggedConsistencyRows ℂ b).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 j)
  replace hl : ∀ x, l (taggedConsistencyRows ℂ b x) = x := LinearMap.congr_fun hl
  obtain ⟨n, E, e0, e1, e2⟩ : ∃ (n : CoordinateFamily g →ₗ[ℂ] Vec2 D.n ℂ) (E : CoordinateFamily g →ₗ[ℂ] MatrixFamily g ℂ), (∀ S, taggedConsistencyRows ℂ b (n S) = E S) ∧
      (∀ S S', E S * E S' = 0) ∧ ∀ S : CoordinateFamily g, S.IsSymm → E S = upperRightBlock2 S := by
    let σ : CoordinateFamily g →ₗ[ℂ] CoordinateFamily g := (2 : ℂ)⁻¹ • (LinearMap.id + (transposeLinearEquiv _ _ ℂ ℂ).toLinearMap)
    refine ⟨l ∘ₗ upperRightBlock2 ∘ₗ σ, upperRightBlock2 ∘ₗ σ, fun S => ?_, fun _ _ => upperBlock_mul_upperBlock _ _, fun S u => congrArg upperRightBlock2 ?_⟩
    · obtain ⟨x, e⟩ := h.exists_coords_of_symplectic (A := upperRightBlock2 (σ S)) (upperBlock_infinitesimally_symplectic (S := (2 : ℂ)⁻¹ • (S + Sᵀ)) ((isSymm_add_transpose_self S).smul _))
      change taggedConsistencyRows ℂ b (l (upperRightBlock2 (σ S))) = upperRightBlock2 (σ S)
      rw [← e, hl]
    · change (2 : ℂ)⁻¹ • (S + Sᵀ) = S
      rw [u.eq]
      module
  have hNestedMulZero : ∀ S S' (A : MatrixFamily g ℂ), E S * (E S' * A) = 0 := fun S S' A => by rw [← mul_assoc, e1, zero_mul]
  have hConjugationFormula : ∀ S x, taggedConsistencyRows ℂ b (D.e2 (n S) *ᵥ x) = (1 + E S) * taggedConsistencyRows ℂ b x * (1 - E S) := fun S x => by
    simp only [negStep.exp_mulVec_expand, map_add, map_smul, h.monoElt, e0, mul_add, add_mul, mul_sub, sub_mul, mul_assoc, e1, hNestedMulZero, mul_one, one_mul,
      mul_zero]
    module
  have hHalfLiftEq : ∀ τ ∈ siegelProof g, taggedConsistencyRows ℂ b (permutationTags (π τ)) = (2 : ℂ)⁻¹ • toC (hcLe2 τ) := fun τ t => by
    rw [h.hcLe2 τ t, show permutationTags (π τ) = ofRealHom ∘ π τ from rfl, ← basisCombination_map]
    ext p q
    simp [toC]
  refine ⟨n, fun τ t => h.bij.1 t, fun S => ext_of_mulVec fun x => j ?_, fun S S' => ext_of_mulVec fun x => j ?_, fun τ t τ' t' => ⟨h.bij.1 t',
    N.ComplexStructureProjections.plusProj_mulVec_of_eigen_I (j ?_)⟩, fun S u z i => ?_, fun c hc => ?_, fun τ t S u k => ?_⟩
  · simp only [pow_three, ← mulVec_mulVec, h.monoElt, e0, mul_sub, sub_mul, mul_assoc, e1, hNestedMulZero, mul_zero, zero_mul, zero_mulVec, map_zero,
      sub_self]
  · simp only [← mulVec_mulVec, hConjugationFormula, map_add E, mul_add, add_mul, mul_sub, sub_mul, mul_assoc, e1, hNestedMulZero, mul_one, one_mul, mul_zero]
    abel
  · obtain ⟨a1, a2⟩ := complex_structure_mul t
    obtain ⟨hTauLeft, hTauRight⟩ := complex_structure_mul t'
    have c1 : (1 - upperRightBlock2 (τ' - τ)) * periodGraphInclusion τ' = periodGraphInclusion τ := by
      rw [sub_eq_add_neg 1, ← map_neg, Matrix.add_mul, (translation_identities _ _).1]; simp
    have c2 : (1 + upperRightBlock2 (τ' - τ)) * periodGraphInclusion τ = periodGraphInclusion τ' := by rw [Matrix.add_mul, (translation_identities _ _).1]; simp
    have hMulOneAddEq : periodGraphQuotient τ' * (1 + upperRightBlock2 (τ' - τ)) = periodGraphQuotient τ := by rw [Matrix.mul_add, (translation_identities _ _).2.1]; simp
    have hMulOneSubEq : periodGraphQuotient τ * (1 - upperRightBlock2 (τ' - τ)) = periodGraphQuotient τ' := by
      rw [sub_eq_add_neg 1, ← map_neg, Matrix.mul_add, (translation_identities _ _).2.1]; simp
    rw [Datum2.complexAdjoint, h.monoElt, map_smul, map_sub, hConjugationFormula, hHalfLiftEq τ t, hHalfLiftEq τ' t', e2 _ (t'.1.sub t.1), mul_smul_comm, smul_mul_assoc _ (_ * _), ← smul_sub]
    obtain ⟨V, hV⟩ : ∃ V, V = toC (hcLe2 τ') - (1 + upperRightBlock2 (τ' - τ)) * toC (hcLe2 τ) * (1 - upperRightBlock2 (τ' - τ)) := ⟨_, rfl⟩
    have d1 : V * periodGraphInclusion τ' = 0 := by
      rw [hV, Matrix.sub_mul, Matrix.mul_assoc, c1, Matrix.mul_assoc, a1, Matrix.mul_smul, c2, hTauLeft, sub_self]
    have d2 : periodGraphQuotient τ' * V = 0 := by
      rw [hV, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hMulOneAddEq, a2, Matrix.smul_mul, hMulOneSubEq, hTauRight, sub_self]
    have d3 : toC (hcLe2 τ') * V = I • V := by
      rw [← one_mul V, ← periodGraph_quotient_identity τ', add_mul, Matrix.mul_assoc _ (periodGraphQuotient τ'), d2, Matrix.mul_zero, add_zero, Matrix.mul_assoc,
        ← Matrix.mul_assoc (toC _), hTauLeft, Matrix.smul_mul]
    have hNegIEigenvalue : V * toC (hcLe2 τ') = -I • V := by
      rw [← mul_one V, ← periodGraph_quotient_identity τ', mul_add, ← Matrix.mul_assoc V (periodGraphInclusion τ'), d1, Matrix.zero_mul, zero_add, ← Matrix.mul_assoc V,
        Matrix.mul_assoc _ (periodGraphQuotient τ'), hTauRight, Matrix.mul_smul]
    simp only [← hV, mul_smul_comm, smul_mul_assoc, d3, hNegIEigenvalue]
    module
  · choose S' hS using fun p q => Subring.mem_bot.1 (z p q)
    obtain ⟨a, e⟩ := h.hSurj13 _ (upperBlock_infinitesimally_symplectic (S := of S') (IsSymm.ext fun p q => Int.cast_injective (α := ℂ)
      ((hS _ _).trans ((u.apply _ _).trans (hS _ _).symm))))
    refine Subring.mem_bot.2 ⟨a i, congrFun (j (a₁ := Int.castRingHom ℂ ∘ a) ?_) i⟩
    rw [e0, e2 _ u, ← basisCombination_map, e]
    ext (p | p) (q | q) <;> simp [upperBlock_apply, hS]
  · obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : Fin g → Fin g → ℝ) 1).prod
      (isCompact_closedBall (0 : Fin g → Fin g → ℝ) (1 / (c * c)))).exists_bound_of_continuousOn
      (f := l ∘ parameterFiber) (l.continuous_of_finiteDimensional.comp continuous_parameterFiber).continuousOn
    refine ⟨C, fun τ t => ?_⟩
    obtain ⟨Z, hZCondition, -, hZBound⟩ := exists_inverse_bounded (τ.map im) _ (mul_pos hc hc) (exists_period_bound hc t)
    refine le_of_eq_of_le (congrArg _ ?_) (hC (τ.map re, Z) ⟨mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2
      fun p => (pi_norm_le_iff_of_nonneg zero_le_one).2 fun q => (t.2.2.2.2 p q).trans (by norm_num)), mem_closedBall_zero_iff.2
        ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun p => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun q => hZBound p q)⟩)
    rw [← hl (_ + _), map_add, map_smul, e0, e2 _ t.1.1, hHalfLiftEq _ t.1, (re_im_decomposition_and_block_formula τ).2, inv_eq_right_inv hZCondition, upperBlock_apply, smul_smul,
      fromBlocks_smul, fromBlocks_add, show 2 * I * 2⁻¹ = I by ring, zero_add, zero_add, zero_add]
    change _ = l (parameterFiber (τ.map re, Z))
    rw [parameterFiber]
    congr 2
    · conv_lhs => lhs; rw [(re_im_decomposition_and_block_formula τ).1]
      module
    · module
  · obtain ⟨a1, a2⟩ := complex_structure_mul t
    have f : ∀ x, periodGraphQuotient τ * taggedConsistencyRows ℂ b (D.complexAdjoint (π τ) *ᵥ x) * periodGraphInclusion τ = -I • (periodGraphQuotient τ * taggedConsistencyRows ℂ b x * periodGraphInclusion τ) := fun x => by
      rw [Datum2.complexAdjoint, h.monoElt, hHalfLiftEq τ t, Matrix.mul_sub, Matrix.sub_mul, smul_mul_assoc, mul_smul_comm, Matrix.mul_smul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.smul_mul, ← Matrix.mul_assoc, a2, ← Matrix.mul_assoc, Matrix.mul_assoc _ (toC _), a1,
        Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul]
      module
    have := congrArg (fun x => periodGraphQuotient τ * taggedConsistencyRows ℂ b x * periodGraphInclusion τ) k
    simp only [Datum2.pm, pow_two, smul_mulVec, sub_mulVec, ← mulVec_mulVec, map_smul, map_sub, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_sub, Matrix.sub_mul, f, e0, e2 S u, (translation_identities τ S).2.2, map_zero, Matrix.mul_zero, Matrix.zero_mul, smul_smul,
      mul_neg, neg_mul, I_mul_I, neg_neg] at this
    rw [← this]
    module
end MixedShimura3.N
