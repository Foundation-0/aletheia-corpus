/- Reading edition
Proves compatibility of the arithmetic action with equivalence and upper half space
membership, exponent-domination estimates, and assembles paired monodromy representations
from component actions on a connected family.
-/

import P.Siegel.E.ElementaryExponentDominationLemmas
import P.MixedShimura.B.BlockDiagonalProductEmbeddings
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.Special2
open Matrix Complex Filter Topology Metric Siegel2 Siegel2.uniformHeightOrSubspace
open Siegel2.AnalyticUniformization (hNLeMul3 Point3 sym upperTriangularCoords heightSubmodule act5 imagPartMatrix repMatrix conjAction3 StepFiber ParameterFiberPair actFiber IsEquivariantSheetCover upperHalf)
open MvPolynomial (eval)
open Siegel2.IsKeyConsistent
open Siegel2.AnalyticUniformization (PeriodicAnalyticData)
open MixedShimura2.Special2.MainReduction3 (imaginaryCornerShift ArcReductionData ExistsBoundedCommonLieAlgebra)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {κ κ' : ℝ} {a b c : CoordinateFamily g}
theorem eqv_symm (h : Eqv κ a b) : Eqv κ b a := fun x => (h x).symm
theorem eqv_trans (h : Eqv κ a b) (h' : Eqv κ' b c) (h0 : 0 ≤ κ) (h1 : 0 ≤ κ') : Eqv (κ * κ') a c := fun x =>
  ⟨(h' x).1.trans ((mul_le_mul_of_nonneg_left (h x).1 h1).trans_eq (by ring)),
    (h x).2.trans ((mul_le_mul_of_nonneg_left (h' x).2 h0).trans_eq (by ring))⟩
theorem eqv_mono (h : Eqv κ a b) (ha : a ∈ siegelProof g) (hb : b ∈ siegelProof g) (e : κ ≤ κ') : Eqv κ' a b := fun x =>
  ⟨(h x).1.trans (mul_le_mul_of_nonneg_right e (quadratic_form_nonneg a ha x)),
    (h x).2.trans (mul_le_mul_of_nonneg_right e (quadratic_form_nonneg b hb x))⟩
theorem eqv_arithmeticAction2 (gram_bound_holds : heightComparison3) (h : Eqv κ a b) (ha : a ∈ siegelProof g) (hb : b ∈ siegelProof g) (h1 : 1 ≤ κ) (γ : SubFamily g) :
    Eqv κ (act2 γ.1 a) (act2 γ.1 b) :=
  let ⟨_, _, E⟩ := gram_bound_holds g; (((E a ha).2.2.2 b hb).2 κ h1 h).2.2.2.1 γ
theorem arithmeticAction_mem_and_inv_cancel (routing_lower_bound : GramDeterminantBounds) (γ : SubFamily g) (h : a ∈ siegelProof g) : act2 γ.1 a ∈ siegelProof g ∧ act2 γ⁻¹.1 (act2 γ.1 a) = a := by
  have h1 := ((routing_lower_bound g).2.2.2 _ ((routing_lower_bound g).2.1 γ).1).2 a h
  have e : intToRat γ⁻¹.1 * intToRat γ.1 = 1 := (Matrix.map_mul (f := Int.castRingHom ℚ)).symm.trans
    ((congrArg (fun x : SubFamily g => intToRat x.1) (inv_mul_cancel γ)).trans (Matrix.map_one _ Int.cast_zero Int.cast_one))
  rw [(routing_lower_bound g).1, (routing_lower_bound g).1, ← h1.2.2 _ ((routing_lower_bound g).2.1 γ⁻¹).1, e]
  exact ⟨h1.1, ((routing_lower_bound g).2.2.1 a).1⟩
end
theorem bound_mono8 {m n E : Type} [Norm E] {A : Matrix m n E} {B B' : ℝ} (h : Control B A) (e : B ≤ B') : Control B' A :=
  fun p q => (h p q).trans e
theorem blockDiag_apply_of_forall {R : Type} [Zero R] {m n : ℕ} {P : R → Prop} {A B : Matrix (Fin m) (Fin n) R} (h0 : P 0)
    (hA : ∀ a b, P (A a b)) (hB : ∀ a b, P (B a b)) (a b) : P (blockDiagonalPair A B a b) := by
  simp only [blockDiagonalPair, submatrix_apply]
  rcases finSumFinEquiv.symm a with a | a <;> rcases finSumFinEquiv.symm b with b | b
  exacts [hA a b, h0, h0, hB a b]
theorem exists_power_bound_after_shift (l1 : coefficientNorm2) (routing_lower_bound : GramDeterminantBounds) (rho_inv_mul_rho : JacobiGroupLiftStatement) (base_ad_cube_mul_vec : MixedCoordinateStatement) (hPullData : ComplexStructureEquivariance) (g r : ℕ) : ∃ c : ℕ, ∀ T ∈ siegelBlockMatrices g r, ∀ (lam B : ℝ)
    (γ : SubFamily (g + r)), FixesLowVectors γ → 2 ≤ B → |lam + 1| ≤ B → up lam T ∈ siegelProof (g + r) → Control B (inducedMap (act2 γ.1 T)) →
    Control (B ^ c) (hcLe2 (act2 γ.1 (up (lam + 1) T))) := by
  obtain ⟨c, H⟩ := exists_pow_bound_up_succ l1 base_ad_cube_mul_vec hPullData g r
  refine ⟨c, fun T hT lam B γ hγ h1 h2 h3 h4 => ?_⟩
  obtain ⟨a1, -, a3⟩ := action_mem_mixed_and_compat routing_lower_bound rho_inv_mul_rho base_ad_cube_mul_vec hγ hT
  have := (arithmeticAction_mem_and_inv_cancel routing_lower_bound γ h3).1
  rw [up, a3 _ (isSymm_smul_one _)] at this ⊢
  exact H _ a1 lam B h1 h2 (upImagPosSemidef_of_mem this) h4
theorem exists_exponent_dominating_polynomial (c₀ c₁ c₂ c₄ : ℕ) (C : ℝ) : ∃ c : ℕ, ∀ X Y : ℝ, 2 ≤ X →
    Y = c₂ * ((X + X ^ c₁) ^ c₀ + X * X ^ c₁ + 1) + 4 * (X ^ c₁ + 2 * X + 2) + C → 2 * (Y + Y ^ c₄) ≤ X ^ c := by
  have hB : ∀ i : {X : ℝ // 2 ≤ X}, 2 ≤ i.1 := fun i => i.2
  have x := NormBoundedByPower.base7 hB
  have w := x.pow hB c₁
  have y := (((NormBoundedByPower.const hB (c₂ : ℝ)).mul (((((x.add hB w).pow hB c₀).add hB (x.mul w))).add hB (NormBoundedByPower.const hB 1))).add hB
    ((NormBoundedByPower.const hB 4).mul ((w.add hB ((NormBoundedByPower.const hB 2).mul x)).add hB (NormBoundedByPower.const hB 2)))).add hB (NormBoundedByPower.const hB C)
  obtain ⟨c, hc⟩ := (NormBoundedByPower.const hB 2).mul (y.add hB (y.pow hB c₄))
  exact ⟨c, fun X Y hX e => e ▸ (le_abs_self _).trans (hc ⟨X, hX⟩)⟩
theorem exp_le_two_pow_of_two_mul_le {t : ℝ} {n : ℕ} (h : 2 * t ≤ n) : Real.exp t ≤ 2 ^ n := by
  have := Real.exp_bound_div_one_sub_of_interval (x := 1 / 2) (by norm_num) (by norm_num)
  calc Real.exp t ≤ Real.exp (n * (1 / 2)) := Real.exp_le_exp.2 (by linarith)
    _ ≤ 2 ^ n := by rw [Real.exp_nat_mul]; gcongr; linarith
theorem shifted_limit_mem_and_tendsto {β : ℂ → CoordinateFamily (g + r)} {b : CoordinateFamily (g + r)} (lam : ℝ) (h : isCuspLimit β b)
    (hβ : ∀ u ∈ upperHalf, up lam (β u) ∈ siegelProof (g + r)) : up (lam + 1) b ∈ siegelProof (g + r) ∧
      Tendsto (fun y : ℝ => upperTriangularCoords (up (lam + 1) (β (y * I)))) atTop (𝓝 (upperTriangularCoords (up (lam + 1) b))) := by
  refine ⟨up_add_one_mem h.1 fun x => ?_, ?_⟩
  · have c1 : Continuous fun T : CoordinateFamily (g + r) => x ⬝ᵥ (up lam T).map im *ᵥ x :=
      continuous_const.dotProduct (((continuous_id.add continuous_const).matrix_map continuous_im).matrix_mulVec
        continuous_const)
    refine ge_of_tendsto ((c1.tendsto b).comp h.2) ?_
    filter_upwards [eventually_gt_atTop 0] with y hy
    exact upImagPosSemidef_of_mem (hβ _ (by simpa [upperHalf] using hy)) x
  · have c1 : Continuous fun T : CoordinateFamily (g + r) => upperTriangularCoords (up (lam + 1) T) :=
      continuous_pi fun p => (continuous_id.add continuous_const).matrix_elem p.1.1 p.1.2
    exact (c1.tendsto b).comp h.2

section
variable {d e : Type} [Fintype d] [Fintype e] {c₀ : ℕ} {X : ℝ} {h : MvPolynomial d ℤ} {S : Set (ParameterFiberPair (augmentedCoordinates g r) d e)}
  {Γ : Subgroup (SubFamily (augmentedCoordinates g r))} {ρ : Bool → Γ →* SubFamily (g + r)} (intCast_mulVec_eq : ApproximableFamily c₀ X h S Γ ρ)
include intCast_mulVec_eq
theorem principal_block_mem_domain (hRegular18 : ProductCompatibilityStatement) {p} (hp : p ∈ S) (j : Bool) : principalSymmetricBlock j p.2.1 ∈ siegelBlockMatrices g r := by
  have := ((hRegular18 g r g r).1 _ _).1.1 ((intCast_mulVec_eq.matrixBlock p hp).2 ▸ (intCast_mulVec_eq.matrixBlock p hp).1)
  cases j
  exacts [this.1, this.2]
theorem fixesLowVectors_of_product (hRegular18 : ProductCompatibilityStatement) (γ : Γ) : FixesLowVectors (g := g + g) (r := r + r) γ.1 := by
  obtain ⟨δ, h1, h2, -⟩ := (hRegular18 g r g r).2.1 _ _ ((intCast_mulVec_eq.grp γ).2.2 false) ((intCast_mulVec_eq.grp γ).2.2 true)
  rwa [show γ.1 = δ from Subtype.ext ((intCast_mulVec_eq.grp γ).1.trans h2.symm)]
theorem sym_action_eq_arithmeticAction (hAnalyticInput9 : AnalyticUniformization.ActionCocycleIdentities) (γ : Γ) {p} (hp : p ∈ S) : sym (act5 γ.1 p.2.1) = act2 γ.1.1 (sym p.2.1) :=
  ((hAnalyticInput9 _ p.2.1).2 γ.1 ((intCast_mulVec_eq.cast_val_of_dvd.mem p hp).2 _ γ.2)).2.1
theorem component_action_eq_rho_action (hAnalyticInput9 : AnalyticUniformization.ActionCocycleIdentities) (hRegular18 : ProductCompatibilityStatement) (γ : Γ) {p} (hp : p ∈ S) (j : Bool) :
    principalSymmetricBlock j (act5 γ.1 p.2.1) = act2 (ρ j γ).1 (principalSymmetricBlock j p.2.1) := by
  obtain ⟨δ, -, e, h⟩ := (hRegular18 g r g r).2.1 _ _ ((intCast_mulVec_eq.grp γ).2.2 false) ((intCast_mulVec_eq.grp γ).2.2 true)
  have h2 := h _ (principal_block_mem_domain intCast_mulVec_eq hRegular18 hp false) _ (principal_block_mem_domain intCast_mulVec_eq hRegular18 hp true)
  rw [← (intCast_mulVec_eq.matrixBlock p hp).2, e, ← (intCast_mulVec_eq.grp γ).1, ← sym_action_eq_arithmeticAction intCast_mulVec_eq hAnalyticInput9 γ hp] at h2
  ext a b
  rw [principalSymmetricBlock, h2, submatrix_apply, pairSum_apply_finiteIndex]; cases j <;> rfl
theorem isNearInteger_rho (j : Bool) (γ : Γ) : CongruentMod 4 (ρ j γ).1 1 := by
  have := isNearInteger_submatrix (finite_index_injective2 j) (intCast_mulVec_eq.grp γ).2.1
  rwa [(intCast_mulVec_eq.grp γ).1, show (left_auxiliary_condition_proof (ρ false γ).1 (ρ true γ).1).submatrix (Sum.map (finiteIndex j) (finiteIndex j)) (Sum.map (finiteIndex j) (finiteIndex j)) =
    (ρ j γ).1 by ext p q; rw [submatrix_apply, pairMatrix_apply_map_finiteIndex]; cases j <;> rfl] at this
theorem shifted_mem_of_norm_bound (base_ad_cube_mul_vec : MixedCoordinateStatement) (hRegular18 : ProductCompatibilityStatement) {p} (hp : p ∈ S) {R : ℝ} (h1 : 1 ≤ R) (h2 : ‖p.1‖ ≤ Real.exp R) :
    up (g := g + g) (r := r + r) (X * R) (sym p.2.1) ∈ siegelProof (augmentedCoordinates g r) ∧ ∀ j, up (X * R) (principalSymmetricBlock j p.2.1) ∈ siegelProof (g + r) := by
  refine ⟨(up_mem_iff_imaginary_part_pos_def base_ad_cube_mul_vec (intCast_mulVec_eq.matrixBlock p hp).1 _).2 ?_, fun j => (up_mem_iff_imaginary_part_pos_def base_ad_cube_mul_vec (principal_block_mem_domain intCast_mulVec_eq hRegular18 hp j) _).2 (intCast_mulVec_eq.low p hp R h1 h2 j)⟩
  rw [(intCast_mulVec_eq.matrixBlock p hp).2, schur_complement_product (principal_block_mem_domain intCast_mulVec_eq hRegular18 hp false) (principal_block_mem_domain intCast_mulVec_eq hRegular18 hp true), map_block_diagonal_pair _ _ im rfl, ← blockDiag_one (m := r),
    blockDiag_smul, blockDiag_add]
  exact (fromBlocks_posDef (intCast_mulVec_eq.low p hp R h1 h2 false) (intCast_mulVec_eq.low p hp R h1 h2 true)).submatrix finSumFinEquiv.symm.injective

theorem exists_paired_monodromy (routing_lower_bound : GramDeterminantBounds) (overflow_le_bucket_capacity : SpecialLieStructure) (hSum8 : AnalyticUniformization.hLambdaBounds) (hStep53 : AnalyticUniformization.hJCube) (hAnalyticInput9 : AnalyticUniformization.ActionCocycleIdentities) (hDiffInput2 : SiegelProductProjections) (hUniform12 : AnalyticUniformization.AdjointRepresentationExists) (ht : TensorSquareRepresentation)
    (hPowEq19 : AnalyticUniformization.LatticeSpanProperty) (mon : AnalyticUniformization.CanonicalHeightBoundForInducedHom) (hRigidity : AnalyticUniformization.RationalLieSubalgebraExists) (rho_inv_mul_rho : JacobiGroupLiftStatement) (base_ad_cube_mul_vec : MixedCoordinateStatement) (hRegular18 : ProductCompatibilityStatement) (hReduction12 : AlgebraicMonodromyLieStatement) :
    (∃ π, PairedMonodromyData ρ π (paired_common_condition_proof S)) ∧ (∃ π : Γ →* SubFamily (g + g), (∀ γ, (π γ).1 = castBlock (g := g + g) (r := r + r) γ.1.1) ∧
      StructuralData (fun _ => π) ((fun (T : CoordinateFamily ((g + g) + (r + r))) _ => tau2 T) '' ((fun p => sym p.2.1) '' S))) ∧
    ∀ p ∈ S, ∀ q ∈ S, ∃ (n : ℕ) (c : Fin n → ℂ) (γ : Fin n → Γ), ∀ Y : MatrixFamily ((g + g) + (r + r)) ℚ, IsParabolicInfinitesimal Y →
      (inducedMap (sym p.2.1) - inducedMap (sym q.2.1)) * MixedShimura2.toC Y - MixedShimura2.toC Y * (inducedMap (sym p.2.1) - inducedMap (sym q.2.1)) =
        ∑ i, c i • MixedShimura2.toC (intToRat (γ i).1.1 * Y * intToRat (γ i)⁻¹.1.1 - Y) := by
  choose π hπ using fun j => exists_projected_hom rho_inv_mul_rho (ρ j) fun γ => (intCast_mulVec_eq.grp γ).2.2 j
  obtain ⟨π₂, hπ₂⟩ := exists_projected_hom (g := g + g) (r := r + r) rho_inv_mul_rho Γ.subtype (fixesLowVectors_of_product intCast_mulVec_eq hRegular18)
  let Z : PeriodicAnalyticData S Γ (g + g) := ⟨restrictSymmetricCoordinates (Fin.castAdd (r + r)), π₂,
    fun p hp => ⟨analyticAt_restrictCoords _ _, show sym _ ∈ siegelProof _ by rw [sym_restrictCoords]; exact (intCast_mulVec_eq.matrixBlock p hp).1.2⟩, fun γ p hp => by
      show upperTriangularCoords (tau2 (g := g + g) (r := r + r) (sym (act5 γ.1 p.2.1))) = upperTriangularCoords (act2 (π₂ γ).1 (sym (restrictSymmetricCoordinates _ p.2.1)))
      rw [sym_action_eq_arithmeticAction intCast_mulVec_eq hAnalyticInput9 γ hp, (action_mem_mixed_and_compat routing_lower_bound rho_inv_mul_rho base_ad_cube_mul_vec (fixesLowVectors_of_product intCast_mulVec_eq hRegular18 γ) (intCast_mulVec_eq.matrixBlock p hp).1).2.1, hπ₂, sym_restrictCoords]
      rfl⟩
  have hDiagBound : ∀ γ : Γ, CongruentMod 4 (Z.π γ).1 1 := fun γ => by
    show CongruentMod 4 (π₂ γ).1 1
    rw [hπ₂]; exact isNearInteger_submatrix (Fin.castAdd_injective _ _) (intCast_mulVec_eq.grp γ).2.1
  obtain ⟨C, hC⟩ := intCast_mulVec_eq.two
  obtain ⟨𝔩, d1, d2⟩ := hReduction12 (g + g) (r + r) d e _ S Γ |C| intCast_mulVec_eq.cast_val_of_dvd intCast_mulVec_eq.conn (fun p hp => (intCast_mulVec_eq.matrixBlock p hp).1)
    (fun γ hγ => fixesLowVectors_of_product intCast_mulVec_eq hRegular18 ⟨γ, hγ⟩) fun p hp R h1 h2 h3 => by
      have := fun j a b => (hC p hp R h1 h2 h3 j a b).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith))
      rw [(intCast_mulVec_eq.matrixBlock p hp).2, schur_complement_product (principal_block_mem_domain intCast_mulVec_eq hRegular18 hp false) (principal_block_mem_domain intCast_mulVec_eq hRegular18 hp true)]
      exact blockDiag_apply_of_forall (P := fun z : ℂ => |z.im| ≤ |C| * R) (by rw [zero_im, abs_zero]; positivity) (this false) (this true)
  have hm := fun p hp q hq => exists_conjugation_span_of_degreeBlock d2 (d1 p hp q hq)
  refine ⟨⟨π, ?_, fun j γ => ⟨(intCast_mulVec_eq.grp γ).2.2 j, hπ j γ⟩, ?_, ?_, ?_⟩, ⟨π₂, hπ₂, ?_⟩, hm⟩
  · rintro _ ⟨p, hp, rfl⟩ j; exact principal_block_mem_domain intCast_mulVec_eq hRegular18 hp j
  · rintro γ _ ⟨p, hp, rfl⟩
    exact ⟨_, intCast_mulVec_eq.cast_val_of_dvd.exists_stabilize_of_monotone γ.1 γ.2 p hp, funext fun j => component_action_eq_rho_action intCast_mulVec_eq hAnalyticInput9 hRegular18 γ hp j⟩
  · have := paired_relation_of_split_monodromy hSum8 hStep53 hDiffInput2 hUniform12 ht hPowEq19 mon hRigidity overflow_le_bucket_capacity intCast_mulVec_eq.cast_val_of_dvd intCast_mulVec_eq.conn Z π ⟨fun p hp => ⟨fun j => upperTriangularCoords (tau2 (principalSymmetricBlock j p.2.1)), ?_⟩,
      fun γ => ?_⟩ hDiagBound
    · rw [paired_common_condition_proof, Set.image_image]
      convert this using 4 with p _ j
      show _ = sym (restrictSymmetricCoordinates (copyIndex j) (restrictSymmetricCoordinates (Fin.castAdd (r + r)) p.2.1))
      rw [sym_restrictCoords, sym_restrictCoords]
      ext a b
      simp only [tau2, principalSymmetricBlock, submatrix_apply, finiteIndex_castAdd]
    · show upperTriangularCoords (tau2 (g := g + g) (r := r + r) (sym p.2.1)) =
        upperTriangularCoords (blockDiagonalPair (sym (upperTriangularCoords (tau2 (principalSymmetricBlock false p.2.1)))) (sym (upperTriangularCoords (tau2 (principalSymmetricBlock true p.2.1)))))
      rw [sym_of_isSymm (τ := tau2 _) (principal_block_mem_domain intCast_mulVec_eq hRegular18 hp false).2.1, sym_of_isSymm (τ := tau2 _) (principal_block_mem_domain intCast_mulVec_eq hRegular18 hp true).2.1,
        ← tau_product2, ← (intCast_mulVec_eq.matrixBlock p hp).2]
    · simp only [hπ]
      exact (hπ₂ γ).trans ((congrArg castBlock (intCast_mulVec_eq.grp γ).1).trans (projection_block_diagonal fun j => (ρ j γ).1))
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    obtain ⟨n, c, γ, H⟩ := hm p hp q hq
    refine ⟨n, c, γ, fun Y hY => ?_⟩
    have := H Y hY
    simp only [fun γ => (intCast_mulVec_eq.grp γ).1, map_inv] at this
    simp only [← (intCast_mulVec_eq.matrixBlock p hp).2, ← (intCast_mulVec_eq.matrixBlock q hq).2]
    exact this
  · have := monodromy_compat_of_connected_family hSum8 hStep53 hUniform12 ht hPowEq19 mon hRigidity overflow_le_bucket_capacity intCast_mulVec_eq.cast_val_of_dvd intCast_mulVec_eq.conn Z hDiagBound
    rw [Set.image_image]
    convert this using 4 with p j
    exact (sym_restrictCoords _ _).symm
end
end MixedShimura2.Special2
