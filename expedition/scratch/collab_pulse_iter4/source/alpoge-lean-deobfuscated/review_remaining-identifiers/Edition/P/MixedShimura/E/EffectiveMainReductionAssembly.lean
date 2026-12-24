/- Reading edition
Gives effective versions of level propagation, admissibility, parameter choice and many
translates with explicit tower bounds, then combines them to establish the effective main
reduction statement.
-/

import P.Siegel.E.EffectiveTransferStatements
import P.Siegel.U.UniformHeightOrSubspaceAssembly
import P.MixedShimura.C.CompatibleArithmeticActionsReduction
import P.MixedShimura.E.EffectiveExponentBounds
set_option autoImplicit false
noncomputable section
section
namespace MixedShimura2.Special2.MainReduction3
open Matrix Complex Siegel2 Filter Topology Metric
open Siegel2.AnalyticUniformization (Point3 sym heightSubmodule act5 imagPartMatrix repMatrix conjAction3)
open Siegel2.uniformHeightOrSubspace (Control SubmoduleReindexing RelChain IntegralAdjoints StructuralData IsShortProduct Eqv conjHom)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open Siegel2.uniformHeightOrSubspace.G
theorem effective_level_propagation_proof (hSum8 : AnalyticUniformization.hLambdaBounds) (locUnif : LocalUniformization) (overflow_le_bucket_capacity : SpecialLieStructure) (hBlock5 : BlockLieProducts) (hGLe4 : ThetaAndLieBounds.LieSizeExponentBound) (hEstimate13 : uniformHeightOrSubspace.CellProjectionCommutatorBounds) (exists_point_coord : uniformHeightOrSubspace.HolomorphicCommutatorKernelLift)
    (vanishingReduction2 : uniformHeightOrSubspace.SmallOrbitCommutatorVanishes) : EffectiveLevelPropagationStatement := by
  intro g r R₀ hF₀
  obtain ⟨κ, k₁, hκ⟩ := hGLe4 g 1 one_pos R₀ hF₀.hundred_le_lam hF₀.le_of_restriction (by
    rw [inv_one]; exact Nat.one_le_cast.2 (le_trans (by norm_num) hF₀.hundred_le_lam))
  obtain ⟨C, k₂, hC, hT⟩ := hEstimate13 g R₀ hF₀.hundred_le_lam hF₀.le_of_restriction
  obtain ⟨cF, k₃, hF⟩ := exists_point_coord g R₀ hF₀.hundred_le_lam hF₀.le_of_restriction
  obtain ⟨c₂, k₄, h₂⟩ := vanishingReduction2 g R₀ hF₀.hundred_le_lam hF₀.le_of_restriction
  obtain ⟨e, hConstPos8, he⟩ := GrowthBounds.exists_pow_bound_const_mul C (2 * κ + 4)
  refine ⟨(e + 1) * (2 * cF + 1 + c₂), (by
    have exists_injective_family_of_distinct_fibers := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.up (k := 13) k₁)
    have b1 := fun j => GrowthBounds.AbsLe.pairSub (j := j) (zero_le_one.trans hC) (GrowthBounds.real_le_E_of_le_E (k := 13) k₂)
    have b2 := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.up (k := 13) k₃)
    have first_index_card_le_two_pow_T := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.up (k := 13) k₄)
    refine GrowthBounds.up (GrowthBounds.le_E_succ_of_Le (k := 13) hF₀.hundred_le_lam ?_)
    rw [hConstPos8]
    repeat' first
      | with_reducible exact exists_injective_family_of_distinct_fibers _
      | with_reducible exact b1 _
      | with_reducible exact b2 _
      | with_reducible exact first_index_card_le_two_pow_T _
      | with_reducible apply GrowthBounds.Le.add
      | with_reducible apply GrowthBounds.Le.mul
      | with_reducible apply GrowthBounds.Le.pow
      | with_reducible apply GrowthBounds.Le.factorial3
      | with_reducible apply GrowthBounds.Le.max
      | with_reducible apply GrowthBounds.AbsLe.nat_ceil_le
      | with_reducible apply GrowthBounds.AbsLe.splitting_map
      | with_reducible apply GrowthBounds.AbsLe.add
      | with_reducible apply GrowthBounds.AbsLe.mul
      | with_reducible apply GrowthBounds.AbsLe.pow
      | with_reducible apply GrowthBounds.AbsLe.max
      | (apply GrowthBounds.Le.of_nat2; decide)
      | (apply GrowthBounds.AbsLe.of_nat2; norm_num; done)), ?_⟩
  clear k₁ k₂ k₃ k₄ hConstPos8 hF₀
  intro Γ _ ρ π 𝒯 A B ε N 𝔥 𝔮 T₀ F hA hB hN hS hMem105 hq h0 hm hb hact hBoundsAll hε hSmall32
  have hImpl : ∀ τ, Siegel2.IsAdmissibleExtension 𝔥 τ → Siegel2.TorsionMatrixCompatibility 𝔥 τ := fun τ h => ((hBlock5 g τ).2.1 𝔥 h).1
  have a0 := hq _ h0
  obtain ⟨N', hD, hN'⟩ := (hκ 𝔥 _ (hImpl _ a0)).2 N (by positivity) fun x hx => Submodule.span_mono (by
    rintro y ⟨h1, z, h2, h3⟩
    exact ⟨h1, z, h3.symm, fun i j => by exact_mod_cast h2 i j⟩) (hMem105 hx)
  obtain ⟨v, hWitness⟩ := ((overflow_le_bucket_capacity g 𝔥 _ (hImpl _ a0)).2.2.2.1 N').1 hD
  have x1 : B ≤ B ^ (e + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  have first_index_card_le_two_pow_T : Control (B ^ (e + 1)) v := by
    refine bound_mono8 ((hT 𝔥 _ N' v (hImpl _ a0) hWitness).2.2.1 B (by linarith) hb.2.2.1)
      (le_trans ?_ ((he B hB).trans (pow_le_pow_right₀ (by linarith) (Nat.le_succ _))))
    have : (N' : ℝ) ≤ B ^ (2 * κ) := by
      rw [pow_mul]; exact hN'.trans (pow_le_pow_left₀ (by positivity) (by nlinarith) κ)
    rw [pow_add, ← mul_assoc]
    gcongr
  rw [pow_mul] at hSmall32
  generalize B ^ (e + 1) = X at x1 first_index_card_le_two_pow_T hSmall32
  have hX : 2 ≤ X := hB.trans x1
  obtain ⟨Φ, hΦ, hPhiSpec⟩ := hF (uniformHeightOrSubspace.toReal2 v)
  have hw : ∀ T ∈ siegelBlockMatrices g r, AnalyticUniformization.upperTriangularCoords (tau2 T) ∈ heightSubmodule g ∧ imagPartMatrix (AnalyticUniformization.upperTriangularCoords (tau2 T)) = hcLe2 (tau2 T) := fun T hT => by
    have e1 := (hSum8 g).1 (tau2 T) hT.2
    exact ⟨by change sym _ ∈ siegelProof g; rw [e1]; exact hT.2, congrArg hcLe2 e1⟩
  have key := h₂ Γ (fun _ => π) 𝒯 A X (X ^ cF * (X ^ cF * X * ε)) v F hA hX
    (fun γ hγ => ⟨bound_mono8 (hS γ hγ).1 x1, bound_mono8 (hS γ hγ).2 x1⟩) first_index_card_le_two_pow_T _ hm (bound_mono8 hb.2.2.1 x1)
    (hT 𝔥 _ N' v (hImpl _ a0) hWitness).1 (le_trans (le_of_eq (by ring)) hSmall32) fun γ ⟨L, hWidthBound, hLSpec⟩ => by
      obtain ⟨b1, b2⟩ := hBoundsAll γ ⟨L, hWidthBound.trans (by nlinarith), hLSpec⟩
      rw [← hact, ← (hw _ b1.1).2]
      refine ((hPhiSpec _ (hw _ b1.1).1).2 X _ hX (by rw [(hw _ b1.1).2]; exact bound_mono8 b1.2.2.1 x1)).2 fun p q => ?_
      refine b2 (fun T => Φ (AnalyticUniformization.upperTriangularCoords (tau2 T)) p q) _
        (fun T hT => (hΦ p q).comp (differentiable_pi.2 fun a => hT _ _))
        (fun T hT => ((hPhiSpec _ (hw _ hT.1).1).2 X X hX (by rw [(hw _ hT.1).2]; exact bound_mono8 hT.2.2.1 x1)).1
          (entryBound_intCast_iff.2 first_index_card_le_two_pow_T) p q) fun T h => ?_
      rw [(hPhiSpec _ (hw _ h.1).1).1 (by rw [(hw _ h.1).2]; exact (hT 𝔥 _ N' v (hImpl _ (hq T h)) hWitness).1)]
      rfl
  intro τ hτ
  obtain ⟨-, -, d1, d2, -⟩ := (hBlock5 g _).2.1 𝔥 a0
  exact (d2 _).1 ((d1 _).2 ⟨F.mem τ hτ false, a0.2.1,
    ((locUnif g).2.2.1 𝔥 _).1 ((hT 𝔥 _ N' v (hImpl _ a0) hWitness).2.2.2.1 _ (key τ hτ))⟩)
end MixedShimura2.Special2.MainReduction3
end
section
namespace MixedShimura2.Special2.MainReduction3
open Matrix Complex Siegel2 Filter Topology Metric
open Siegel2.AnalyticUniformization (Point3 sym heightSubmodule act5 imagPartMatrix repMatrix conjAction3)
open Siegel2.uniformHeightOrSubspace (Control SubmoduleReindexing RelChain IntegralAdjoints StructuralData IsShortProduct Eqv conjHom)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open Siegel2.uniformHeightOrSubspace.G
theorem effective_admissibility_proof (l1 : coefficientNorm2) (routing_lower_bound : GramDeterminantBounds) (rho_inv_mul_rho : JacobiGroupLiftStatement) (base_ad_cube_mul_vec : MixedCoordinateStatement) (adm : AdmissibleLocusCharacterization) (left_independent_input_proof : AnalyticCurveCounting) (hSecondBound21 : BoundedEquivariantProjection) : EffectiveAdmissibilityStatement := by
  intro g r R₀ hF₀
  obtain ⟨e₁, k₁, h₁⟩ := hSecondBound21 g r R₀ hF₀
  obtain ⟨e₂, k₂, h₂⟩ := left_independent_input_proof (SymplecticIndex g) (Fin r) R₀ hF₀.hundred_le_lam (by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; exact hF₀.c (by omega) (by omega))
  obtain ⟨e₃, k₃, h₃⟩ := left_independent_input_proof (Fin r) (Fin r) R₀ hF₀.hundred_le_lam (by
    rw [Fintype.card_fin]; exact hF₀.c (by omega) (by omega))
  obtain ⟨e₄, k₄, h₄⟩ := GrowthBounds.exists_pow_bound_const_mul (Fintype.card (SymplecticIndex g) + Fintype.card (Fin r)) 0
  refine ⟨(1 + e₁ + 2 * e₂ + 2 * e₃ + e₄) * 21, (by
    have exists_injective_family_of_distinct_fibers := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.up (k := 11) k₁)
    have b1 := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.up (k := 11) k₂)
    have b2 := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.up (k := 11) k₃)
    have first_index_card_le_two_pow_T := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.le_E_of_le 11 hF₀.le_of_restriction)
    have hBoundR3 := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.le_E_of_le 11 hF₀.r)
    refine GrowthBounds.up (GrowthBounds.le_E_succ_of_Le (k := 11) hF₀.hundred_le_lam ?_)
    rw [k₄, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    repeat' first
      | with_reducible exact exists_injective_family_of_distinct_fibers _
      | with_reducible exact b1 _
      | with_reducible exact b2 _
      | with_reducible exact first_index_card_le_two_pow_T _
      | with_reducible exact hBoundR3 _
      | with_reducible apply GrowthBounds.Le.add
      | with_reducible apply GrowthBounds.Le.mul
      | with_reducible apply GrowthBounds.Le.pow
      | with_reducible apply GrowthBounds.Le.factorial3
      | with_reducible apply GrowthBounds.Le.max
      | with_reducible apply GrowthBounds.AbsLe.nat_ceil_le
      | with_reducible apply GrowthBounds.AbsLe.splitting_map
      | with_reducible apply GrowthBounds.AbsLe.add
      | with_reducible apply GrowthBounds.AbsLe.mul
      | with_reducible apply GrowthBounds.AbsLe.pow
      | with_reducible apply GrowthBounds.AbsLe.max
      | (apply GrowthBounds.Le.of_nat2; decide)
      | (apply GrowthBounds.AbsLe.of_nat2; norm_num; done)), ?_⟩
  clear k₁ k₂ k₃ k₄ hF₀
  rintro B ε N q v₀ s₀ 𝔥 U L 𝔮 T₀ γ hB hN ⟨hq, hQAux, hs₀, hWitness, hs, ht, hj, -, sU, hUAux⟩ h0 hγ ⟨⟨hT₁, -, hTAux, -⟩, hBoundsAll⟩ hA hcomm hε hSmall32
  obtain ⟨P, p1, p2, hPSpec⟩ := h₁ 𝔥 U _ B hB hA hTAux ht.2.2.1
  have up : ∀ k ≤ 1 + e₁ + 2 * e₂ + 2 * e₃ + e₄, B ^ k ≤ B ^ (1 + e₁ + 2 * e₂ + 2 * e₃ + e₄) :=
    fun k hk => pow_le_pow_right₀ (by linarith) hk
  have neg_one_zpow_mul_self3 : ∀ e : ℕ, ((N : ℝ) + 2) ^ e ≤ B ^ (2 * e) := fun e => by
    rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) (by nlinarith) e
  have x1 := up 1 (by omega)
  have hExpLe27 := up e₁ (by omega)
  have hPowLe59 := (neg_one_zpow_mul_self3 e₂).trans (up _ (by omega))
  have hThirdExponentBound := (neg_one_zpow_mul_self3 e₃).trans (up _ (by omega))
  have hFourthBound := (h₄ B hB).trans (up _ (by omega))
  rw [pow_mul] at hSmall32
  rw [pow_one] at x1
  rw [pow_zero, mul_one] at hFourthBound
  generalize B ^ (1 + e₁ + 2 * e₂ + 2 * e₃ + e₄) = X at x1 hExpLe27 hPowLe59 hThirdExponentBound hFourthBound hSmall32
  have hX : 2 ≤ X := hB.trans x1
  have hg : (Fintype.card (SymplecticIndex g) : ℝ) ≤ X := le_trans (le_add_of_nonneg_right (by positivity)) hFourthBound
  have hr : (Fintype.card (Fin r) : ℝ) ≤ X := le_trans (le_add_of_nonneg_left (by positivity)) hFourthBound
  have hg' : (g : ℝ) ≤ X := le_trans (by simp) hg
  have hqX : (q : ℝ) ≤ X := le_trans (by exact_mod_cast hQAux) (hN.trans x1)
  have small : ∀ k ≤ 20, ¬ 1 ≤ X ^ k * ε := fun k hk h => by
    have a1 := mul_le_mul_of_nonneg_right ((pow_add_self_le_pow_succ hX k).trans
      (pow_le_pow_right₀ (by linarith) (show k + 1 ≤ 21 by omega))) hε
    linarith
  have hc : (rationalMatrixQuotient q s₀).IsSymm := (hs₀.map _).smul _
  have ad := adm g r _ _ 𝔥 U L 𝔮 hc ht hj
  have hfb := fun T (hT : SubstitutionDerivativeSystem B T) => pairedRow_binaryField_height_bounds hX hg hr (P := fun j k => ratMatrixToComplex3 (P j k)) (T := T)
    (fun j k a b => by
      have : ‖ratMatrixToComplex3 (P j k) a b‖ = ‖P j k a b‖ := by simp [ratMatrixToComplex3, ← Rat.norm_cast_real]
      rw [this, pow_one]
      exact ((hPSpec j k).1 a b).trans hExpLe27)
    (scaled_int_matrix_height_le hq hWitness (hN.trans x1)) (scaled_int_matrix_height_le hq hs (hN.trans x1)) (bound_mono8 hT.2.1 (by rwa [pow_one]))
  have hem := pairedRow_binaryField_extend (fun j k => ratMatrixToComplex3 (P j k)) (ratMatrixToComplex3 (rationalMatrixQuotient q v₀)) (ratMatrixToComplex3 (rationalMatrixQuotient q s₀))
  have hI : Support2 ((q : ℚ) • rationalMatrixQuotient q v₀) := by
    rw [rationalMatrixQuotient, smul_inv_smul₀ (Nat.cast_ne_zero.2 hq.ne')]
    exact Support2.map v₀
  generalize rationalMatrixQuotient q v₀ = b₀ at ad hfb hem hI
  generalize rationalMatrixQuotient q s₀ = c₀ at ad hfb hem
  have ge := fun T (hT : T ∈ siegelBlockMatrices g r) (h : Siegel2.IsAdmissibleExtension 𝔥 (tau2 T)) =>
    interp l1 base_ad_cube_mul_vec hT P (fun j k => real_matrix_commutes_of_commutes (hPSpec j k).2 h.2.2) (ratMatrixToComplex3 b₀) (ratMatrixToComplex3 c₀)
  have hCastWeightedCopies : ∀ x, weightedCopiesLinear (fun j k => ratMatrixToComplex3 (P j k)) (ratMatrixToComplex3 x) = ratMatrixToComplex3 (blockMatrixAction P x) := fun x => (map_block_matrix_action (Rat.castHom ℂ) P x).symm
  have fix : ∀ y ∈ baseChangeSubmodule ℂ U, weightedCopiesLinear (fun j k => ratMatrixToComplex3 (P j k)) y = y := fun y hy => sub_eq_zero.1
    (linear_map_mem_of_mem_scalar_extension (weightedCopiesLinear (fun j k => ratMatrixToComplex3 (P j k)) - LinearMap.id) ⊥
      (fun x hx => sub_eq_zero.2 ((hCastWeightedCopies x).trans (congrArg ratMatrixToComplex3 (p2 x hx)))) y hy)
  have hMapMemComplexU : ∀ y, weightedCopiesLinear (fun j k => ratMatrixToComplex3 (P j k)) y ∈ baseChangeSubmodule ℂ U := fun y =>
    linear_map_mem_of_mem_scalar_extension _ _ (fun x _ => (hCastWeightedCopies x).symm ▸ rat_cast_mem_scalar_extension2 ℂ (p1 x)) y (mem_rationalSpan_top y)
  have hMapSubRealMatrix : ∀ v : MixedShimura2.IsPowerProductForm g r ℝ, local_rules (v - realMatrix b₀) = local_rules v - ratMatrixToComplex3 b₀ := fun v => by rw [of_real_matrix_sub, of_real_matrix_real_matrix]
  have cS : ∀ (c : ReducedFourVertexData r ℚ) (b : MixedShimura2.IsPowerProductForm g r ℚ) (v : MixedShimura2.IsPowerProductForm g r ℝ),
      local_rules (realMatrix c + (2 : ℝ)⁻¹ • scaledBoxBudget (realMatrix b) v) = ratMatrixToComplex3 c + (2 : ℂ)⁻¹ • symplecticBracket ℂ (ratMatrixToComplex3 b) (local_rules v) := fun c b v => by
    rw [of_real_matrix_add, of_real_matrix_smul, of_real_matrix_real_matrix, ← of_real_matrix_real_matrix b, show local_rules (scaledBoxBudget (realMatrix b) v) = scaledBoxBudget (local_rules (realMatrix b)) (local_rules v) from map_symplectic_bracket2 ofRealHom _ _]
    push_cast
    rfl
  have hRelationsAtBase : ∀ T, MixedShimura2.IsAdmissibleExtension 𝔮 T → pairedRowProduct (fun j k => ratMatrixToComplex3 (P j k)) (ratMatrixToComplex3 b₀) T = 0 ∧
      BinaryField (fun j k => ratMatrixToComplex3 (P j k)) (ratMatrixToComplex3 b₀) (ratMatrixToComplex3 c₀) T ∈ baseChangeSubmodule ℂ L := fun T hT => by
    obtain ⟨a1, a2, a3⟩ := (ad T hT.1).1 hT
    have hEqZero3 := complexify_mem_rationalSpan a2
    rw [hMapSubRealMatrix] at hEqZero3
    rw [cS] at a3
    obtain ⟨g1, g2⟩ := ge T hT.1 a1
    obtain ⟨f, hf⟩ := g2 (fix _ hEqZero3)
    exact ⟨by rw [g1, fix _ hEqZero3, sub_self, Matrix.mul_zero],
      hf ▸ sub_mem a3 (Submodule.smul_mem _ _ (bracket_mem_complex_span ht.2.2.2 hEqZero3 (hMapMemComplexU f)))⟩
  obtain ⟨hPQ, γ₀, b, c, hBlockCondition, eγ⟩ := (rho_inv_mul_rho g r).2.2.1 γ hγ
  have hMem105 := ((routing_lower_bound g).2.1 γ₀).1
  have hcs : ((2 : ℚ)⁻¹ • c.map (Int.cast : ℤ → ℚ)).IsSymm := by
    obtain ⟨γ', -, b', c', hc', e⟩ := (((rho_inv_mul_rho g r).1 ℚ).1 _).1 hPQ
    rw [eγ] at e
    obtain ⟨-, e1, -, e2⟩ := fromBlocks_inj.1 ((reindex _ _).injective e)
    have e3 := (fromBlocks_inj.1 e2).2.1
    rw [(fromCols_inj e1).2, sub_left_inj] at e3
    rwa [e3]
  have hb := Support2.map b
  have hMappedCSupported := Support2.map c
  have hMappedGammaSupported : Support2 (intToRat γ₀.1) := Support2.map γ₀.1
  rw [← hBlockCondition] at hcomm
  generalize b.map (Int.cast : ℤ → ℚ) = b₁ at eγ hb
  generalize c.map (Int.cast : ℤ → ℚ) = c₁ at eγ hMappedCSupported hcs
  generalize intToRat γ₀.1 = γ₁ at eγ hMem105 hMappedGammaSupported hcomm
  obtain ⟨z0, hZBaseSpec, -⟩ := (base_ad_cube_mul_vec g r).1 T₀ h0.1
  have e1 := ((base_ad_cube_mul_vec g r).2.1 (tau2 T₀) h0.1.2 (lowerUnit T₀) _ hZBaseSpec).2.2.2.2 γ₁ hMem105 b₁ _ hcs
  rw [z0, ← eγ, ← (routing_lower_bound (g + r)).1] at e1
  have hsy : (hSignSq T₀ + local_rules (realMatrix ((2 : ℚ)⁻¹ • c₁) + (2 : ℝ)⁻¹ • scaledBoxBudget (realMatrix b₁) (toR γ₁ * lowerUnit T₀))).IsSymm := by
    refine hZBaseSpec.add (IsSymm.map ((hcs.map _).add (IsSymm.smul ?_ _)) _)
    simp only [Matrix.IsSymm, scaledBoxBudget, transpose_sub, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul,
      Matrix.mul_neg, Matrix.mul_assoc]
    abel
  obtain ⟨-, -, ev, hTransformedSpec, -⟩ := (base_ad_cube_mul_vec g r).2.1 _ (((routing_lower_bound g).2.2.2 γ₁ hMem105).2 (tau2 T₀) h0.1.2).1 (toR γ₁ * lowerUnit T₀ + realMatrix b₁) _ hsy
  rw [← e1] at ev hTransformedSpec
  generalize act2 γ.1 T₀ = T₁ at ev hTransformedSpec hT₁ hTAux hBoundsAll hA
  obtain ⟨-, a2, a3⟩ := (ad T₀ h0.1).1 h0
  have hu : realMatrix γ₁ * (lowerUnit T₀ - realMatrix b₀) ∈ baseChangeSubmodule ℝ U := by
    refine linear_map_mem_of_mem_scalar_extension ⟨⟨fun y => realMatrix γ₁ * y, Matrix.mul_add _⟩, fun a y => Matrix.mul_smul _ a y⟩ _ (fun x hx => ?_) _ a2
    have : γ₁ * x = blockMatrixAction P (γ₁ * x) := by
      conv_lhs => rw [← p2 x hx]
      simp only [blockMatrixAction, Matrix.mul_sum, ← Matrix.mul_assoc, hcomm _ (hPSpec _ _).2]
    change realMatrix γ₁ * realMatrix x ∈ _
    rw [← real_matrix_mul, this]
    exact rat_cast_mem_scalar_extension2 ℝ (p1 _)
  have hv1 : lowerUnit T₁ - realMatrix b₀ = realMatrix γ₁ * (lowerUnit T₀ - realMatrix b₀) + realMatrix (γ₁ * b₀ + b₁ - b₀) := by
    rw [ev, real_matrix_sub, real_matrix_add, real_matrix_mul, Matrix.mul_sub]
    change realMatrix γ₁ * lowerUnit T₀ + _ - _ = _
    abel
  obtain ⟨g1, g2⟩ := ge T₁ hT₁ hA
  have hb' : γ₁ * b₀ + b₁ - b₀ ∈ U := by
    by_contra hn
    obtain ⟨l, hlMem5, hSmall25, hA3Lt⟩ := (h₂ N).2 U _ sU hn
    have d := one_le_denom_mul_norm_pairing l _ q hq (by
      rw [smul_sub, smul_add, ← Matrix.mul_smul]; exact ((hMappedGammaSupported.mul hI).add (hb.smul q)).sub2 hI) hSmall25
    generalize γ₁ * b₀ + b₁ - b₀ = b' at hv1 d
    rw [← hMapSubRealMatrix, hv1, of_real_matrix_add, map_add, fix _ (complexify_mem_rationalSpan hu), of_real_matrix_real_matrix, hCastWeightedCopies, add_sub_add_left_eq_sub, ← rat_matrix_to_complex_sub2, ← of_real_matrix_real_matrix] at g1
    have s1 := bound_of_period_mul_bound base_ad_cube_mul_vec (τ := tau2 T₁) hT₁.2 (realMatrix (b' - blockMatrixAction P b')) hX hg' (by positivity) (bound_mono8 hTAux x1) (η := X ^ 10 * ε) fun i j =>
      g1 ▸ hBoundsAll _ _ (hem.1 i j) (fun T hT => (hfb T hT).1 i j) fun T hT => by rw [(hRelationsAtBase T hT).1]; rfl
    have s2 := norm_integerPairing_le hX (by positivity) hg hr (bound_mono8 hlMem5 hPowLe59) s1
    rw [of_real_matrix_real_matrix, rat_matrix_to_complex_sub2, map_sub, integerPairing_ratCast l (blockMatrixAction P b'), hA3Lt _ (p1 _), Rat.cast_zero, sub_zero] at s2
    exact small 17 (by norm_num) (d.trans ((mul_le_mul hqX s2 (norm_nonneg _) (by linarith)).trans (le_of_eq (by ring))))
  have hLowerSubMemU : lowerUnit T₁ - realMatrix b₀ ∈ baseChangeSubmodule ℝ U := hv1 ▸ add_mem hu (rat_cast_mem_scalar_extension2 ℝ hb')
  refine (ad T₁ hT₁).2 ⟨hA, hLowerSubMemU, ?_⟩
  have hEqZero3 := complexify_mem_rationalSpan hLowerSubMemU
  have hNLe25 := bracket_mem_complex_span ht.2.2.2 (p := ratMatrixToComplex3 (γ₁ * b₀ + b₁ - b₀)) (rat_cast_mem_scalar_extension2 ℂ hb') (complexify_mem_rationalSpan hu)
  rw [hMapSubRealMatrix] at hEqZero3
  obtain ⟨f, hf⟩ := g2 (fix _ hEqZero3)
  rw [cS] at a3 hTransformedSpec ⊢
  have hIndexJ : (ratMatrixToComplex3 γ₁)ᵀ * J (Fin g) ℂ * ratMatrixToComplex3 γ₁ = J (Fin g) ℂ := by
    have := congrArg ratMatrixToComplex3 (SymplecticGroup.mem_iff'.1 hMem105)
    rwa [rat_matrix_to_complex_mul2, rat_matrix_to_complex_mul2, show ratMatrixToComplex3 (J (Fin g) ℚ) = J (Fin g) ℂ from map_J2 (Rat.castHom ℂ)] at this
  have hCastBinaryOp : ∀ p p' : MixedShimura2.IsPowerProductForm g r ℚ, ratMatrixToComplex3 (symplecticBracket ℚ p p') = symplecticBracket ℂ (ratMatrixToComplex3 p) (ratMatrixToComplex3 p') := map_symplectic_bracket2 (Rat.castHom ℂ)
  have key : hSignSq T₁ - (ratMatrixToComplex3 c₀ + (2 : ℂ)⁻¹ • symplecticBracket ℂ (ratMatrixToComplex3 b₀) (local_rules (lowerUnit T₁))) =
      hSignSq T₀ - (ratMatrixToComplex3 c₀ + (2 : ℂ)⁻¹ • symplecticBracket ℂ (ratMatrixToComplex3 b₀) (local_rules (lowerUnit T₀))) +
      (2 : ℂ)⁻¹ • symplecticBracket ℂ (ratMatrixToComplex3 (γ₁ * b₀ + b₁ - b₀)) (local_rules (realMatrix γ₁ * (lowerUnit T₀ - realMatrix b₀))) +
      ratMatrixToComplex3 ((2 : ℚ)⁻¹ • (c₁ + symplecticBracket ℚ b₁ (γ₁ * b₀) - symplecticBracket ℚ b₀ (γ₁ * b₀ + b₁))) := by
    rw [hTransformedSpec, ev, show toR γ₁ = realMatrix γ₁ from rfl]
    simp only [of_real_matrix_add, of_real_matrix_mul4, of_real_matrix_sub, of_real_matrix_real_matrix, rat_matrix_to_complex_add, rat_matrix_to_complex_sub2, rat_matrix_to_complex_mul2, rat_matrix_to_complex_smul, hCastBinaryOp, Matrix.mul_sub, map_add, map_sub,
      LinearMap.add_apply, LinearMap.sub_apply, bracket_symplectic_invariant hIndexJ, bracket_self3, Rat.cast_inv, Rat.cast_ofNat]
    module
  have hMem84 := add_mem a3 (Submodule.smul_mem _ (2 : ℂ)⁻¹ hNLe25)
  rw [key] at hf ⊢
  refine add_mem hMem84 (rat_cast_mem_scalar_extension2 ℂ ?_)
  by_contra hn
  obtain ⟨l, hlMem5, hSmall25, hA3Lt⟩ := (h₃ N).2 L _ hUAux hn
  have d := one_le_denom_mul_norm_pairing l _ (2 * (q * q)) (by positivity) (by
    have := (((hMappedCSupported.smul q).smul q).add ((supportedOn_altBilinear hb (hMappedGammaSupported.mul hI)).smul q)).sub2 (supportedOn_altBilinear hI ((hMappedGammaSupported.mul hI).add (hb.smul q)))
    convert this using 1
    simp only [Matrix.mul_smul, map_add, map_smul, LinearMap.smul_apply]
    push_cast
    module) hSmall25
  have s2 := hBoundsAll _ (X ^ 3 * X ^ 14) (hem.2.prob l)
    (fun T hT => norm_integerPairing_le hX (by positivity) hr hr (bound_mono8 hlMem5 hThirdExponentBound) (hfb T hT).2) fun T hT => integerPairing_eq_zero_on_span hA3Lt _ (hRelationsAtBase T hT).2
  rw [hf, map_sub, map_add, integerPairing_eq_zero_on_span hA3Lt _ hMem84, integerPairing_eq_zero_on_span hA3Lt _ (Submodule.smul_mem _ _ (bracket_mem_complex_span ht.2.2.2 hEqZero3 (hMapMemComplexU f))),
    zero_add, sub_zero] at s2
  refine small 20 le_rfl (d.trans ((mul_le_mul (b := X * (X * X)) ?_ s2 (norm_nonneg _) (by positivity)).trans
    (le_of_eq (by ring))))
  push_cast
  gcongr
end MixedShimura2.Special2.MainReduction3
end
section
namespace MixedShimura2.Special2.MainReduction3
open Matrix Complex Siegel2 Filter Topology Metric
open Siegel2.AnalyticUniformization (Point3 sym heightSubmodule act5 imagPartMatrix repMatrix conjAction3)
open Siegel2.uniformHeightOrSubspace (Control SubmoduleReindexing RelChain IntegralAdjoints StructuralData IsShortProduct Eqv conjHom)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open Siegel2.uniformHeightOrSubspace.G
theorem effective_parameter_choice (c₀ p R₀ : ℕ) (hR₀ : GrowthBounds.ScaleAtLeast65536 R₀) (k₁ : c₀ ≤ R₀) (k₂ : p ≤ R₀) : ∃ m c : ℕ, m ≤ GrowthBounds.E 1 R₀ ∧ c ≤ GrowthBounds.E 1 R₀ ∧
    ∀ Y Z R : ℝ, 2 ≤ Y → Y ≤ Z → Real.exp (-Y) ≤ R → ∃ Q J : ℕ, 0 < Q ∧ J ≤ Q ∧
    (∀ j < J, (j : ℝ) / Q ≤ R / 18) ∧ (Y + Real.log Q) ^ c₀ ≤ Z ^ c ∧ (Y + Real.log Q) ^ c₀ ≤ Real.exp Z ^ (m + 1) ∧
    (Real.exp Z ^ (m + 1)) ^ p * Real.exp Z ≤ J := by
  obtain ⟨k, k₃, hk⟩ := uniformHeightOrSubspace.exists_linear_le_two_pow2 (c₀ * p) (c₀ * p + p + 7)
  obtain ⟨D, hD⟩ : ∃ D, D = ((k + 1) * c₀ + 1) * p + 1 := ⟨_, rfl⟩
  have hDAddSixLePow : (D + 6 : ℝ) ≤ 2 ^ k := by
    have : D + 6 ≤ 2 ^ k := le_trans (le_of_eq (by rw [hD]; ring)) hk
    exact_mod_cast this
  obtain ⟨c, k₄, hc⟩ := GrowthBounds.exists_pow_bound_const_mul ((D + 6) ^ c₀) c₀
  refine ⟨(k + 1) * c₀, c, (by
    have exists_injective_family_of_distinct_fibers := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.le_E_of_le 0 k₁)
    have b1 := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.le_E_of_le 0 k₂)
    refine GrowthBounds.up (GrowthBounds.le_E_succ_of_Le (k := 0) hR₀ ?_)
    rw [k₃]
    repeat' first
      | with_reducible exact exists_injective_family_of_distinct_fibers _
      | with_reducible exact b1 _
      | with_reducible apply GrowthBounds.Le.add
      | with_reducible apply GrowthBounds.Le.mul
      | with_reducible apply GrowthBounds.Le.pow
      | with_reducible apply GrowthBounds.Le.factorial3
      | with_reducible apply GrowthBounds.Le.max
      | with_reducible apply GrowthBounds.AbsLe.nat_ceil_le
      | with_reducible apply GrowthBounds.AbsLe.splitting_map
      | with_reducible apply GrowthBounds.AbsLe.add
      | with_reducible apply GrowthBounds.AbsLe.mul
      | with_reducible apply GrowthBounds.AbsLe.pow
      | with_reducible apply GrowthBounds.AbsLe.max
      | (apply GrowthBounds.Le.of_nat2; decide)
      | (apply GrowthBounds.AbsLe.of_nat2; norm_num; done)), (by
    have exists_injective_family_of_distinct_fibers := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.le_E_of_le 0 k₁)
    have b1 := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.le_E_of_le 0 k₂)
    refine GrowthBounds.up (GrowthBounds.le_E_succ_of_Le (k := 0) hR₀ ?_)
    rw [k₄, hD, k₃]
    repeat' first
      | with_reducible exact exists_injective_family_of_distinct_fibers _
      | with_reducible exact b1 _
      | with_reducible apply GrowthBounds.Le.add
      | with_reducible apply GrowthBounds.Le.mul
      | with_reducible apply GrowthBounds.Le.pow
      | with_reducible apply GrowthBounds.Le.factorial3
      | with_reducible apply GrowthBounds.Le.max
      | with_reducible apply GrowthBounds.AbsLe.nat_ceil_le
      | with_reducible apply GrowthBounds.AbsLe.splitting_map
      | with_reducible apply GrowthBounds.AbsLe.add
      | with_reducible apply GrowthBounds.AbsLe.mul
      | with_reducible apply GrowthBounds.AbsLe.pow
      | with_reducible apply GrowthBounds.AbsLe.max
      | (apply GrowthBounds.Le.of_nat2; decide)
      | (apply GrowthBounds.AbsLe.of_nat2; norm_num; done)), fun Y Z R hY hPos49 first_index_card_le_two_pow_T => ?_⟩
  clear k₁ k₂ k₃ k₄ hR₀
  have hR : 0 < R := (Real.exp_pos _).trans_le first_index_card_le_two_pow_T
  set E := Real.exp Z with hOneLeExp2
  have hExpGe2 : Z + 1 ≤ E := Real.add_one_le_exp Z
  have hOneLeE : 1 ≤ E := by linarith
  have hYE : Real.exp Y ≤ E := Real.exp_le_exp.2 hPos49
  set q := ⌈18 * E⌉₊ with hq
  set J := ⌈E ^ D⌉₊ with hIndexJ
  have hqGe2 : 18 * E ≤ q := Nat.le_ceil _
  have q0 : 0 < q := Nat.ceil_pos.2 (by positivity)
  have hJPos : 0 < J := Nat.ceil_pos.2 (by positivity)
  have hQJPos : (0 : ℝ) < (q * J : ℕ) := by exact_mod_cast mul_pos q0 hJPos
  have hQ : Real.log (q * J : ℕ) ≤ (D + 5) * Z := by
    have hqLe7 : (q : ℝ) ≤ E ^ 4 := by
      have := (Nat.ceil_lt_add_one (show 0 ≤ 18 * E by positivity)).le
      have h4 : (3 : ℝ) ^ 3 ≤ E ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      rw [pow_succ]
      nlinarith
    have hLambdaBounds : (J : ℝ) ≤ E ^ (D + 1) := by
      have := (Nat.ceil_lt_add_one (show 0 ≤ E ^ D by positivity)).le
      have h4 : 1 ≤ E ^ D := one_le_pow₀ hOneLeE
      rw [pow_succ]
      nlinarith
    rw [Real.log_le_iff_le_exp hQJPos, show (D + 5 : ℝ) = (4 + (D + 1) : ℕ) by push_cast; ring, Real.exp_nat_mul,
      pow_add, Nat.cast_mul]
    exact mul_le_mul hqLe7 hLambdaBounds (Nat.cast_nonneg _) (by positivity)
  have hEqZero3 : (Y + Real.log (q * J : ℕ)) ^ c₀ ≤ ((D + 6) * Z) ^ c₀ :=
    pow_le_pow_left₀ (add_nonneg (by linarith) (Real.log_natCast_nonneg _)) (by linarith) _
  refine ⟨q * J, J, mul_pos q0 hJPos, Nat.le_mul_of_pos_left J q0, fun j hj => ?_, hEqZero3.trans ?_, hEqZero3.trans ?_, ?_⟩
  · have h4 : 1 ≤ R * E := by
      have : Real.exp (-Y) * Real.exp Y = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      exact this.ge.trans (mul_le_mul first_index_card_le_two_pow_T hYE (Real.exp_pos _).le hR.le)
    have h5 : (j : ℝ) ≤ J := by exact_mod_cast hj.le
    rw [div_le_iff₀ hQJPos, Nat.cast_mul, ← mul_assoc]
    refine h5.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) ?_)
    nlinarith
  · rw [mul_pow]
    exact hc Z (by linarith)
  · refine le_trans ?_ (pow_le_pow_right₀ hOneLeE (Nat.le_succ _))
    rw [pow_mul]
    refine pow_le_pow_left₀ (mul_nonneg (by positivity) (by linarith)) ?_ _
    rw [pow_succ]
    exact mul_le_mul (hDAddSixLePow.trans (pow_le_pow_left₀ zero_le_two (by linarith) k)) (by linarith) (by linarith)
      (by positivity)
  · rw [← pow_mul, ← pow_succ, ← hD]
    exact Nat.le_ceil _
theorem exists_bounded_split_presentation (rho_inv_mul_rho : JacobiGroupLiftStatement) (auxInput6 : ConjugationTransportStatement) (hAdmissible42 : UnipotentDecompositionStatement) (ms : EffectiveNormalFormStatement) (g r : ℕ) (c : ℝ) (hc : 0 < c) (R₀ : ℕ)
    (hF₀ : IsSufficientlyLarge (g + r) R₀) (hc₀ : c⁻¹ ≤ R₀) : ∃ e : ℕ, e ≤ GrowthBounds.E 25 R₀ ∧
    ∀ (𝔩 : Lie (g + r)) T N, IsReducedMixedPoint c T → MixedShimura2.TorsionMatrixCompatibility 𝔩 T → MixedShimura2.IsAdmissibleExtension 𝔩 T → SizeAtMost2 𝔩 N →
      ∃ q v₀ s₀ 𝔥 U L, BoundedSplitPresentation ((N + 2) ^ e) q v₀ s₀ 𝔥 U L 𝔩 := by
  obtain ⟨e, k₁, he⟩ := ms g r c hc R₀ hF₀.hundred_le_lam hF₀.le_of_restriction hF₀.r hc₀
  refine ⟨e, k₁, fun 𝔩 T N h1 h2 h3 h4 => ?_⟩
  obtain ⟨q, v₀, s₀, liePrime, a1, a2, a3, hEqZero3, hNLe25, hMem84, a7, hBoundQ, hBoundV, hBoundS, hFinalCondition⟩ := he 𝔩 T N h1 h2 h4
  have hα : IsLowFixingSymplectic (jacobiBlockMatrix 1 (rationalMatrixQuotient q v₀) (rationalMatrixQuotient q s₀)) := (((rho_inv_mul_rho g r).1 ℚ).1 _).2 ⟨1, one_mem _, _, _, (a3.map _).smul _, rfl⟩
  have hu : IsUnit (jacobiBlockMatrix 1 (rationalMatrixQuotient q v₀) (rationalMatrixQuotient q s₀)).det := SymplecticGroup.symplectic_det hα.1
  have hLiePrimeRelation : Siegel2.HasBoundedDuplicationModel (jacobiBlockMatrix 1 (rationalMatrixQuotient q v₀) (rationalMatrixQuotient q s₀)) liePrime 𝔩 := hMem84
  have b1 := (((auxInput6 g r _ (auxInput6 g r _ hα).1).2.2.2 𝔩 liePrime fun A => by
    rw [hLiePrimeRelation, nonsing_inv_nonsing_inv _ hu, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ hu,
      Matrix.one_mul, Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.mul_one]).2.2 T h1.1).2.1 h3
  obtain ⟨b2, -, first_index_card_le_two_pow_T, -⟩ := (hAdmissible42 g r T h1.1).2.2.1 liePrime b1.2.1 a7
  exact ⟨q, v₀, s₀, _, _, _, a1, a2, a3, fun i j => by exact_mod_cast hEqZero3 i j, fun i j => by exact_mod_cast hNLe25 i j, b2,
    first_index_card_le_two_pow_T (hBoundQ h3) ▸ hLiePrimeRelation, hBoundV, hBoundS, hFinalCondition⟩
theorem effective_many_translates_proof (red : EffectiveReductionStatement) (hSum8 : AnalyticUniformization.hLambdaBounds) (hStep53 : AnalyticUniformization.hJCube) (haAux6 : uniformHeightOrSubspace.AnalyticDiscDistortion) (gram_bound_holds : uniformHeightOrSubspace.heightComparison3) (rho_inv_mul_rho : JacobiGroupLiftStatement) (base_ad_cube_mul_vec : MixedCoordinateStatement) (hPullCompat : MumfordTateAlgebraStatement)
    (auxInput6 : ConjugationTransportStatement) (hAdmissible42 : UnipotentDecompositionStatement) (ms : EffectiveNormalFormStatement) (statement_of_frame_bot : SelfNormalizingFrameStatement) (pow_bound_le_counting_bound : EffectiveLiftStatement) (hLinearGrowth2 : EffectiveReductionHeightStatement) (hAux69 : EffectiveLatticeSpanStatement) (left_independent_input_proof : AnalyticCurveCounting) : ManyTranslatesStatement := by
  classical
  intro g r c₀ R₀ hF₀ k₀
  obtain ⟨c, k₁, hc, hRed⟩ := red g R₀ hF₀.hundred_le_lam hF₀.le_of_restriction
  obtain ⟨_, -, hE⟩ := gram_bound_holds (g + r)
  obtain ⟨exponent24, k₂, hB⟩ := pow_bound_le_counting_bound g r R₀ hF₀
  obtain ⟨rBound, k₃, hR⟩ := hLinearGrowth2 g r c hc _ (hF₀.up 1) k₁
  obtain ⟨mBound, k₄, hM⟩ := exists_bounded_split_presentation rho_inv_mul_rho auxInput6 hAdmissible42 ms g r c hc _ (hF₀.up 1) k₁
  obtain ⟨e, hConstPos8, s1, s2⟩ := hAux69 g r R₀ hF₀
  obtain ⟨cBound, hConstPos7, hC⟩ := left_independent_input_proof (SymplecticIndex (g + r)) (SymplecticIndex (g + r)) R₀ hF₀.hundred_le_lam (by
    rw [Fintype.card_sum, Fintype.card_fin]; exact hF₀.sq)
  obtain ⟨a1, hFirstExponentDef⟩ : ∃ a, a = 2 * (exponent24 + 1) * rBound + 2 * mBound := ⟨_, rfl⟩
  obtain ⟨a3, hThirdExponentDef⟩ : ∃ a, a = ((a1 + 1 + 2) * (e + 1) + 2) * (e + 1) := ⟨_, rfl⟩
  have hA3Le : a3 ≤ GrowthBounds.E 27 R₀ := (by
    have exists_injective_family_of_distinct_fibers := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.up (k := 26) k₂)
    have b1 := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.up (k := 26) (le_tower_add_of_le_tower_comp k₃))
    have b2 := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.up (k := 26) (le_tower_add_of_le_tower_comp k₄))
    have first_index_card_le_two_pow_T := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.up (k := 26) hConstPos8)
    refine GrowthBounds.up (GrowthBounds.le_E_succ_of_Le (k := 26) hF₀.hundred_le_lam ?_)
    rw [hThirdExponentDef, hFirstExponentDef]
    repeat' first
      | with_reducible exact exists_injective_family_of_distinct_fibers _
      | with_reducible exact b1 _
      | with_reducible exact b2 _
      | with_reducible exact first_index_card_le_two_pow_T _
      | with_reducible apply GrowthBounds.Le.add
      | with_reducible apply GrowthBounds.Le.mul
      | with_reducible apply GrowthBounds.Le.pow
      | with_reducible apply GrowthBounds.Le.factorial3
      | with_reducible apply GrowthBounds.Le.max
      | with_reducible apply GrowthBounds.AbsLe.nat_ceil_le
      | with_reducible apply GrowthBounds.AbsLe.splitting_map
      | with_reducible apply GrowthBounds.AbsLe.add
      | with_reducible apply GrowthBounds.AbsLe.mul
      | with_reducible apply GrowthBounds.AbsLe.pow
      | with_reducible apply GrowthBounds.AbsLe.max
      | (apply GrowthBounds.Le.of_nat2; decide)
      | (apply GrowthBounds.AbsLe.of_nat2; norm_num; done))
  obtain ⟨m, c1, hMBound, hCapacity2, hp⟩ := effective_parameter_choice c₀ ((a3 + 2) * cBound) (GrowthBounds.E 27 R₀) (hF₀.hundred_le_lam.E 27) (GrowthBounds.le_E_of_le 27 k₀) (by
    have exists_injective_family_of_distinct_fibers := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.up (k := 26) k₂)
    have b1 := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.up (k := 26) (le_tower_add_of_le_tower_comp k₃))
    have b2 := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.up (k := 26) (le_tower_add_of_le_tower_comp k₄))
    have first_index_card_le_two_pow_T := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.up (k := 26) hConstPos8)
    have hBoundR3 := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.up (k := 26) hConstPos7)
    refine GrowthBounds.up (GrowthBounds.le_E_succ_of_Le (k := 26) hF₀.hundred_le_lam ?_)
    rw [hThirdExponentDef, hFirstExponentDef]
    repeat' first
      | with_reducible exact exists_injective_family_of_distinct_fibers _
      | with_reducible exact b1 _
      | with_reducible exact b2 _
      | with_reducible exact first_index_card_le_two_pow_T _
      | with_reducible exact hBoundR3 _
      | with_reducible apply GrowthBounds.Le.add
      | with_reducible apply GrowthBounds.Le.mul
      | with_reducible apply GrowthBounds.Le.pow
      | with_reducible apply GrowthBounds.Le.factorial3
      | with_reducible apply GrowthBounds.Le.max
      | with_reducible apply GrowthBounds.AbsLe.nat_ceil_le
      | with_reducible apply GrowthBounds.AbsLe.splitting_map
      | with_reducible apply GrowthBounds.AbsLe.add
      | with_reducible apply GrowthBounds.AbsLe.mul
      | with_reducible apply GrowthBounds.AbsLe.pow
      | with_reducible apply GrowthBounds.AbsLe.max
      | (apply GrowthBounds.Le.of_nat2; decide)
      | (apply GrowthBounds.AbsLe.of_nat2; norm_num; done))
  obtain ⟨c2, k', h2⟩ := GrowthBounds.exists_pow_bound_const_mul (((m + 1) * a3 : ℕ) : ℝ) 1
  refine ⟨c1 + c2, (by
    have exists_injective_family_of_distinct_fibers := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.up (k := 28) hA3Le)
    have b1 := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.up (k := 28) (le_tower_add_of_le_tower_comp hMBound))
    have b2 := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.up (k := 28) (le_tower_add_of_le_tower_comp hCapacity2))
    refine GrowthBounds.up (GrowthBounds.le_E_succ_of_Le (k := 28) hF₀.hundred_le_lam ?_)
    rw [k']
    repeat' first
      | with_reducible exact exists_injective_family_of_distinct_fibers _
      | with_reducible exact b1 _
      | with_reducible exact b2 _
      | with_reducible apply GrowthBounds.Le.add
      | with_reducible apply GrowthBounds.Le.mul
      | with_reducible apply GrowthBounds.Le.pow
      | with_reducible apply GrowthBounds.Le.factorial3
      | with_reducible apply GrowthBounds.Le.max
      | with_reducible apply GrowthBounds.AbsLe.nat_ceil_le
      | with_reducible apply GrowthBounds.AbsLe.splitting_map
      | with_reducible apply GrowthBounds.AbsLe.add
      | with_reducible apply GrowthBounds.AbsLe.mul
      | with_reducible apply GrowthBounds.AbsLe.pow
      | with_reducible apply GrowthBounds.AbsLe.max
      | (apply GrowthBounds.Le.of_nat2; decide)
      | (apply GrowthBounds.AbsLe.of_nat2; norm_num; done)), fun Γ _ ρ π 𝒯 A a lam Y Z δ D hδ hb hPos49 => ?_⟩
  clear k₀ k₁ k₂ k₃ k₄ hConstPos8 hConstPos7 hA3Le hMBound hCapacity2 k' hF₀
  obtain ⟨b1, b2, first_index_card_le_two_pow_T⟩ := D.base
  have hY := D.two
  have hOneLeZ : 1 ≤ Z := by linarith
  obtain ⟨Q, J, q0, hqGe2, ht, hqLe7, hParamBound, hParamCondition⟩ := hp Y Z a.R hY hPos49 first_index_card_le_two_pow_T
  have hExpGe2 := Real.add_one_le_exp Z
  have x1 : Real.exp Z ≤ Real.exp Z ^ (m + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  have hExpLe27 : (Real.exp Z ^ (m + 1)) ^ a3 ≤ Real.exp (Z ^ (c1 + c2)) := by
    rw [← pow_mul, ← Real.exp_nat_mul, Real.exp_le_exp]
    have := h2 Z (by linarith)
    rw [pow_one] at this
    exact this.trans (pow_le_pow_right₀ hOneLeZ (by omega))
  generalize Real.exp Z ^ (m + 1) = X at hParamBound hParamCondition x1 hExpLe27
  have hX : 2 ≤ X := by linarith
  have hYX : Real.exp Y ≤ X := (Real.exp_le_exp.2 hPos49).trans x1
  have st : ∀ (N k l : ℕ), (N : ℝ) ≤ X ^ k → (((N + 2) ^ l : ℕ) : ℝ) ≤ X ^ ((k + 2) * l) := fun N k l h => by
    have h1 : 1 ≤ X ^ k := one_le_pow₀ (by linarith)
    have h2 := pow_add_self_le_pow_succ hX k
    have h3 := pow_add_self_le_pow_succ hX (k + 1)
    push_cast
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith) l
  have hSuccPowBounds : ∀ N : ℕ, N ≤ (N + 2) ^ (e + 1) ∧ (N + 2) ^ e ≤ (N + 2) ^ (e + 1) := fun N =>
    ⟨(Nat.le_add_right N 2).trans (Nat.le_self_pow (Nat.succ_ne_zero _) _), Nat.pow_le_pow_right (by omega) (by omega)⟩
  obtain ⟨natBound, n1, neg_one_zpow_mul_self3⟩ : ∃ N : ℕ, X ^ a1 ≤ N ∧ (N : ℝ) ≤ X ^ (a1 + 1) :=
    ⟨_, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le.trans
      (le_trans (by linarith [one_le_pow₀ (n := a1) (show (1 : ℝ) ≤ X by linarith)]) (pow_add_self_le_pow_succ hX a1))⟩
  have hIteratedPowBound := st _ _ (e + 1) (st natBound _ (e + 1) neg_one_zpow_mul_self3)
  rw [← hThirdExponentDef] at hIteratedPowBound
  have hNatBoundLeSuccPow := (hSuccPowBounds natBound).1
  have hSuccPowLeIteratedPow := (hSuccPowBounds ((natBound + 2) ^ (e + 1))).1
  have hnm : ∀ j : ℕ, ‖(j : ℂ) / Q - a.c‖ = (j : ℝ) / Q := fun j => by
    rw [b2, sub_zero, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  have key : ∀ j < J, imaginaryCornerShift lam (a.β (j / Q)) ∈ 𝒯 ∧
      SpannedByBounded (beta2 ⊥ (act2 δ.1 (imaginaryCornerShift lam (a.β (j / Q))))).toSubmodule (((natBound + 2) ^ (e + 1) + 2) ^ (e + 1)) ∧
      ∃ (N : ℕ) (γ : SubFamily (g + r)), (N : ℝ) ≤ Z ^ (c1 + c2) ∧ SizeAtMost2 (beta2 ⊥ (imaginaryCornerShift lam (a.β (j / Q)))) N ∧ FixesLowVectors γ ∧ Control natBound γ.1 ∧
        Control natBound γ⁻¹.1 ∧ ∃ q v₀ s₀ 𝔥 U L, BoundedSplitPresentation natBound q v₀ s₀ 𝔥 U L (beta2 ⊥ (act2 γ.1 (act2 δ.1 (imaginaryCornerShift lam (a.β (j / Q)))))) := by
    intro j hj
    have t1 := ht j hj
    have t0 : 0 ≤ (j : ℝ) / Q := by positivity
    have hFirstCondition := b1.1
    obtain ⟨m1, N, hSchemeWitness, hSchemeBound⟩ := D.exists_scheme_bound_of_orthogonality j Q q0 (hj.le.trans hqGe2) (by linarith)
    have hball : (j : ℂ) / Q ∈ ball a.c a.R := by rw [mem_ball, dist_eq_norm, hnm]; linarith
    have ok := disc_property_map_action hSum8 hStep53 b1 δ
    have e1 : Eqv ((a.R + ‖(j : ℂ) / Q - a.c‖) / (a.R - ‖(j : ℂ) / Q - a.c‖)) (sym (act5 δ (a.β a.c)))
      (sym (act5 δ (a.β (j / Q)))) := haAux6 _ _ ok _ hball
    have w0 : sym (act5 δ (a.β a.c)) ∈ siegelProof _ := ok.2.2 (mem_ball_self hFirstCondition)
    have hWidthBound : act5 δ (a.β (j / Q)) ∈ heightSubmodule _ := ok.2.2 hball
    rw [hnm] at e1
    have e2 := ((hE _ w0).2.2.2 _ hWidthBound).2
    have e3 := (e2 2 one_le_two ((e2 _ (by rw [le_div_iff₀ (by linarith)]; linarith) e1).2.1 2 (by
      rw [div_le_iff₀ (by linarith)]; linarith))).2.2.2.2.1 _ (b2 ▸ hb)
    have hX2 : 2 * X ≤ X ^ 2 := by nlinarith
    obtain ⟨u1, -, hLeMul3⟩ := hB lam _ hWidthBound
    have hSquareEstimate := (hLeMul3 (X ^ 2) (by linarith) (by linarith [D.sz]) (bound_mono8 e3 (by linarith))).2
    rw [(hB lam _ (b1.2.2 hball)).2.1 δ hδ] at u1 hSquareEstimate
    obtain ⟨γ, hγ, hr⟩ := (base_ad_cube_mul_vec g r).2.2.2.2.2.2 c hRed _ u1
    have up : (X ^ 2) ^ exponent24 ≤ (X ^ 2) ^ (exponent24 + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
    obtain ⟨g1, g2⟩ := hR _ u1 γ ((X ^ 2) ^ (exponent24 + 1))
      (le_trans (by linarith) (le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)))
      ⟨bound_mono8 hSquareEstimate.1 up, bound_mono8 hSquareEstimate.2.1 up, bound_mono8 hSquareEstimate.2.2 up⟩ hγ hr
    have hScaledPowLeNatBound : ((X ^ 2) ^ (exponent24 + 1)) ^ rBound ≤ natBound := by
      rw [← pow_mul, ← pow_mul, ← mul_assoc]
      exact (pow_le_pow_right₀ (by linarith) (by omega)).trans n1
    have hDeltaCondition := (statement_of_frame_bot g r _ (D.mem m1)).2.2.2 δ hδ
    have hGammaCondition := (statement_of_frame_bot g r _ u1).2.2.2 γ hγ
    have hGammaEstimate := ((auxInput6 g r _ ((rho_inv_mul_rho g r).2.2.1 γ hγ).1).2.2.2 _ _ hGammaCondition).1 γ rfl N
      (((auxInput6 g r _ ((rho_inv_mul_rho g r).2.2.1 δ hδ).1).2.2.2 _ _ hDeltaCondition).1 δ rfl N hSchemeWitness)
    have ad := (statement_of_frame_bot g r _ hr.1).1
    obtain ⟨q, v₀, s₀, 𝔥, U, L, hG⟩ := hM _ _ N hr (((hPullCompat g r).2.2 _ hr.1).2.2.1 _ ad).1 ad hGammaEstimate
    have hG' := hG.mono (show (N + 2) ^ mBound ≤ natBound by
      have : ((N : ℝ) + 2) ^ mBound ≤ natBound := by
        refine le_trans ?_ ((pow_le_pow_right₀ (by linarith) (show 2 * mBound ≤ a1 by omega)).trans n1)
        rw [pow_mul]
        exact pow_le_pow_left₀ (by positivity) (by linarith) _
      exact_mod_cast this)
    have hCastLeSuccPow : (natBound : ℝ) ≤ ((natBound + 2) ^ (e + 1) : ℕ) := Nat.cast_le.2 hNatBoundLeSuccPow
    exact ⟨m1, row_span_bound_mono (s2 _ γ _ _ (bound_mono8 g1 (hScaledPowLeNatBound.trans hCastLeSuccPow)) (bound_mono8 g2 (hScaledPowLeNatBound.trans hCastLeSuccPow)) hGammaCondition
      (row_span_bound_mono (s1 _ _ _ _ _ _ _ _ hG') (hSuccPowBounds natBound).2)) (hSuccPowBounds _).2, N, γ,
      (hSchemeBound.trans hqLe7).trans (pow_le_pow_right₀ hOneLeZ (by omega)), hSchemeWitness, hγ, bound_mono8 g1 hScaledPowLeNatBound, bound_mono8 g2 hScaledPowLeNatBound, _, _, _, _, _, _, hG'⟩
  obtain ⟨𝒰, u1, hLeMul3⟩ := (hC (((natBound + 2) ^ (e + 1) + 2) ^ (e + 1))).1
  obtain ⟨W, -, hW⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to (s := Finset.range J)
    (f := fun j : ℕ => (beta2 ⊥ (act2 δ.1 (imaginaryCornerShift lam (a.β (j / Q))))).toSubmodule) (t := 𝒰) (b := Real.exp Z)
    (fun j hj => hLeMul3 _ (key j (Finset.mem_range.1 hj)).2.1) ⟨⊥, hLeMul3 _ bot_le⟩ (by
      rw [Finset.card_range, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right ((Nat.cast_le.2 u1).trans (st _ _ cBound hIteratedPowBound)) (Real.exp_pos _).le).trans hParamCondition)
  obtain ⟨sampleIndex, hj0⟩ := Finset.card_pos.1 (Nat.cast_pos.1 ((Real.exp_pos Z).trans_le hW))
  refine ⟨beta2 ⊥ (act2 δ.1 (imaginaryCornerShift lam (a.β (sampleIndex / Q)))), Finset.map ⟨fun j : ℕ => (j : ℂ) / Q, fun i j h => by
    exact_mod_cast (div_left_inj' (Nat.cast_ne_zero.2 q0.ne')).1 h⟩ _, by rw [Finset.card_map]; exact hW, fun t h => ?_⟩
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 h
  obtain ⟨f1, f2⟩ := Finset.mem_filter.1 hj
  obtain ⟨hIndexMemRange, hFilterPred⟩ := Finset.mem_filter.1 hj0
  obtain ⟨keyWitness, -, N, γ, hKeyCondition, hLower, hFirstTerm, hMulLe, hLeMulLeft, q, v₀, s₀, 𝔥, U, L, hKeyConclusion⟩ := key j (Finset.mem_range.1 f1)
  have hCastLeIteratedPow : (natBound : ℝ) ≤ (((natBound + 2) ^ (e + 1) + 2) ^ (e + 1) : ℕ) := Nat.cast_le.2 (hNatBoundLeSuccPow.trans hSuccPowLeIteratedPow)
  exact ⟨by rw [mem_closedBall, dist_eq_norm]; exact (hnm j).trans_le (ht j (Finset.mem_range.1 f1)), keyWitness,
    LieSubalgebra.toSubmodule_injective (f2.trans hFilterPred.symm), N, _, γ, hKeyCondition, hIteratedPowBound.trans hExpLe27, hLower,
    (key sampleIndex (Finset.mem_range.1 hIndexMemRange)).2.1, hFirstTerm, bound_mono8 hMulLe hCastLeIteratedPow, bound_mono8 hLeMulLeft hCastLeIteratedPow, _, _, _, _, _, _, hKeyConclusion.mono (hNatBoundLeSuccPow.trans hSuccPowLeIteratedPow)⟩
end MixedShimura2.Special2.MainReduction3
end
section
namespace MixedShimura2.Special2.MainReduction3
open Matrix Complex Siegel2 Filter Topology Metric
open Siegel2.AnalyticUniformization (Point3 sym heightSubmodule act5 imagPartMatrix repMatrix conjAction3)
open Siegel2.uniformHeightOrSubspace (Control SubmoduleReindexing RelChain IntegralAdjoints StructuralData IsShortProduct Eqv conjHom)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open Siegel2.uniformHeightOrSubspace.G
theorem effective_main_assembly (en : uniformHeightOrSubspace.SiegelQuadraticNormComparisons) (routing_lower_bound : GramDeterminantBounds) (hSum8 : AnalyticUniformization.hLambdaBounds) (hStep53 : AnalyticUniformization.hJCube) (gram_bound_holds : uniformHeightOrSubspace.heightComparison3) (ch : uniformHeightOrSubspace.BoundedFrobeniusPrime) (prop : uniformHeightOrSubspace.ChainPropagationBound) (rho_inv_mul_rho : JacobiGroupLiftStatement) (base_ad_cube_mul_vec : MixedCoordinateStatement)
    (hPullData : ComplexStructureEquivariance) (auxInput6 : ConjugationTransportStatement) (statement_of_frame_bot : SelfNormalizingFrameStatement) (pow_bound_le_counting_bound : EffectiveLiftStatement) (fix : CommutationCriterion) (adm : AdmissibleLocusCharacterization) (c1 : EffectiveLevelPropagationStatement) (c2 : EffectiveAdmissibilityStatement) (many_translates_proof : ManyTranslatesStatement) (generator_invariance_proof : GeneratorInvarianceStatement) :
    EffectiveSpecialAlgebraStatement := by
  intro g r c₀ R₀ hF₀ k₀
  obtain ⟨C, k₁, hC, hE⟩ := en g R₀ hF₀.hundred_le_lam hF₀.le_of_restriction
  obtain ⟨_, -, hOneLeExp2⟩ := gram_bound_holds (g + r)
  obtain ⟨exponent24, k₂, hB⟩ := pow_bound_le_counting_bound g r R₀ hF₀
  obtain ⟨c₁, k₃, h₁⟩ := c1 g r R₀ hF₀
  obtain ⟨c₂, k₄, h₂⟩ := c2 g r R₀ hF₀
  obtain ⟨aBound, hConstPos8, hA⟩ := many_translates_proof g r c₀ R₀ hF₀ k₀
  obtain ⟨c, hConstPos7, hc⟩ := uniformHeightOrSubspace.IntegerRelationBound.exists_pow_exp_dominates (((c₁ + c₂) * (exponent24 + 1) * 2 : ℕ) : ℝ) (C + Fintype.card (SymplecticIndex (g + r)) + 2 * c₁ + 8)
    (2 * c₁ + 3) (Nat.cast_nonneg _) (by clear * - hC; positivity) (by clear * - hC; positivity) aBound
  refine ⟨c * aBound, (by
    have exists_injective_family_of_distinct_fibers := fun j => GrowthBounds.AbsLe.pairSub (j := j) (zero_le_one.trans hC) (GrowthBounds.real_le_E_of_le_E (k := 29) k₁)
    have b1 := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.up (k := 29) k₂)
    have b2 := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.up (k := 29) k₃)
    have first_index_card_le_two_pow_T := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.up (k := 29) k₄)
    have hBoundR3 := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.up (k := 29) hConstPos8)
    have hBoundE3 := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.le_E_of_le 29 hF₀.s)
    refine GrowthBounds.up (GrowthBounds.le_E_succ_of_Le (k := 29) hF₀.hundred_le_lam ?_)
    rw [hConstPos7, Fintype.card_sum, Fintype.card_fin]
    repeat' first
      | with_reducible exact exists_injective_family_of_distinct_fibers _
      | with_reducible exact b1 _
      | with_reducible exact b2 _
      | with_reducible exact first_index_card_le_two_pow_T _
      | with_reducible exact hBoundR3 _
      | with_reducible exact hBoundE3 _
      | with_reducible apply GrowthBounds.Le.add
      | with_reducible apply GrowthBounds.Le.mul
      | with_reducible apply GrowthBounds.Le.pow
      | with_reducible apply GrowthBounds.Le.factorial3
      | with_reducible apply GrowthBounds.Le.max
      | with_reducible apply GrowthBounds.AbsLe.nat_ceil_le
      | with_reducible apply GrowthBounds.AbsLe.splitting_map
      | with_reducible apply GrowthBounds.AbsLe.add
      | with_reducible apply GrowthBounds.AbsLe.mul
      | with_reducible apply GrowthBounds.AbsLe.pow
      | with_reducible apply GrowthBounds.AbsLe.max
      | (apply GrowthBounds.Le.of_nat2; decide)
      | (apply GrowthBounds.AbsLe.of_nat2; norm_num; done)), fun Γ _ ρ π 𝒯 A a lam Y δ D hδ hb => ?_⟩
  clear k₀ k₁ k₂ k₃ k₄ hConstPos8 hConstPos7 hF₀
  have hY := D.two
  obtain ⟨hPos49, hnum⟩ := hc Y hY
  obtain ⟨𝔮, P, hP, hImportedBoundSpec⟩ := hA Γ ρ π 𝒯 A a lam Y (Y ^ c) δ D hδ hb hPos49
  obtain ⟨t₀, ht₀⟩ : P.Nonempty := Finset.card_pos.1 (Nat.cast_pos.1 ((Real.exp_pos _).trans_le hP))
  obtain ⟨hball, hT₀, hBasePointAux, N, N', γ, hN, hN', hGammaCondition2, hSp, hγ, g1, g2, q, v₀, s₀, 𝔥, U, L, hG⟩ := hImportedBoundSpec t₀ ht₀
  refine ⟨_, hT₀, N, N', by rwa [pow_mul], by rwa [pow_mul], hGammaCondition2, hBasePointAux ▸ hSp,
    generator_invariance_proof g r c₀ Γ ρ π 𝒯 A a lam Y D _ hT₀ ?_⟩
  obtain ⟨baseConstant, hc0, -⟩ := D.base
  obtain ⟨k, hk, hch⟩ := D.ch
  obtain ⟨k', hk'⟩ : ∃ k', k' = (c₁ + 1) * (k + 1) + 1 := ⟨_, rfl⟩
  have hTwoPowLeExp : (2 : ℝ) ^ k' ≤ Real.exp ((2 * c₁ + 3) * Y) := (uniformHeightOrSubspace.IntegerRelationBound.two_pow_le_exp k').trans (Real.exp_le_exp.2 (by
    have : (0 : ℝ) ≤ c₁ := Nat.cast_nonneg _
    rw [hk']; push_cast; nlinarith))
  have hW : 0 ≤ (Y ^ c) ^ aBound := by positivity
  obtain ⟨B, eB⟩ : ∃ B, B = Real.exp (2 * ((Y ^ c) ^ aBound + (C + Fintype.card (SymplecticIndex (g + r)) + 2 * c₁ + 8) * Y)) := ⟨_, rfl⟩
  obtain ⟨b1, b2, first_index_card_le_two_pow_T, hBoundR3, hBoundE3⟩ := parameter_bound_choice C _ _ Y c₁ k' N' hC (Nat.cast_nonneg _) hW hY hTwoPowLeExp hN' eB
  obtain ⟨n, n1, neg_one_zpow_mul_self3⟩ : ∃ n : ℕ, n * 2 ^ k' ≤ P.card ∧ (1 / 4) ^ n * (B ^ (exponent24 + 1)) ^ (c₁ + c₂) ≤ 1 := by
    have hU : 0 ≤ (Y ^ c) ^ aBound + (C + Fintype.card (SymplecticIndex (g + r)) + 2 * c₁ + 8) * Y := by positivity
    generalize (Y ^ c) ^ aBound + (C + Fintype.card (SymplecticIndex (g + r)) + 2 * c₁ + 8) * Y = V at hU eB hnum
    refine ⟨⌈(((c₁ + c₂) * (exponent24 + 1) * 2 : ℕ) : ℝ) * V⌉₊, ?_, ?_⟩
    · have := (mul_le_mul (Nat.ceil_lt_add_one (by positivity)).le hTwoPowLeExp (by positivity) (by positivity)).trans
        (hnum.trans hP)
      exact_mod_cast this
    · have h1 := Nat.le_ceil ((((c₁ + c₂) * (exponent24 + 1) * 2 : ℕ) : ℝ) * V)
      generalize ⌈(((c₁ + c₂) * (exponent24 + 1) * 2 : ℕ) : ℝ) * V⌉₊ = n at h1 ⊢
      have h2 : (B ^ (exponent24 + 1)) ^ (c₁ + c₂) ≤ 4 ^ n := by
        rw [eB, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
        refine (Real.exp_le_exp.2 (le_trans (le_of_eq (by push_cast; ring)) h1)).trans ?_
        rw [← mul_one (n : ℝ), Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) n
      calc _ ≤ (1 / 4 : ℝ) ^ n * 4 ^ n := by gcongr
        _ = 1 := by rw [← mul_pow]; norm_num
  clear eB hnum hTwoPowLeExp hN' hW hP
  have x1 : B ≤ B ^ (exponent24 + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  have hExpLe27 : C * B ^ exponent24 * 1 ≤ B ^ (exponent24 + 1) := by
    rw [mul_one, pow_succ']; exact mul_le_mul_of_nonneg_right b2 (by positivity)
  have hPowLe59 : B ^ exponent24 ≤ B ^ (exponent24 + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
  have hQuarterPowMulPowLeOne : ∀ e ≤ c₁ + c₂, (1 / 4) ^ n * (B ^ (exponent24 + 1)) ^ e ≤ 1 := fun e he =>
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) he) (by positivity)).trans neg_one_zpow_mul_self3
  obtain ⟨γ₀, p0⟩ := exists_compatible_base_lift rho_inv_mul_rho hγ
  obtain ⟨δ₀, p1⟩ := exists_compatible_base_lift rho_inv_mul_rho hδ
  have pp := p0.mul routing_lower_bound rho_inv_mul_rho p1
  have hBetaMemOnClosedBall : ∀ t ∈ closedBall a.c (a.R / 18), a.β t ∈ heightSubmodule (g + r) := fun t ht =>
    baseConstant.2.2 (closedBall_subset_ball (by linarith [baseConstant.1]) ht)
  have w0 := baseConstant.2.2 (mem_ball_self baseConstant.1)
  have hIndexJ : Control (Fintype.card (SymplecticIndex (g + r)) * (Fintype.card (SymplecticIndex (g + r)) * (N' * Real.exp Y) * N'))
      (imagPartMatrix (act5 (γ * δ) (a.β a.c))) := by
    rw [((hSum8 _).2.2.2 δ _ w0).2.2.2 γ, ((hStep53 _).2.2 γ).2 _ ((hSum8 _).2.2.2 δ _ w0).2.1, hc0]
    exact coeff_degree_bound_mul (coeff_degree_bound_mul (entryBound_intCast_iff.2 g1) hb) (entryBound_intCast_iff.2 g2)
  have z0 : ∀ t ∈ P, MixedShimura2.IsAdmissibleExtension (beta2 ⊥ (act2 (γ * δ).1 (imaginaryCornerShift lam (a.β t₀)))) (act2 (γ * δ).1 (imaginaryCornerShift lam (a.β t))) := fun t ht => by
    obtain ⟨-, a1, a2, -⟩ := hImportedBoundSpec t ht
    obtain ⟨a3, hEqZero3⟩ := action_mem_and_mul_eq routing_lower_bound rho_inv_mul_rho hPullData hγ hδ (D.mem a1)
    obtain ⟨hNLe25, hMem84⟩ := action_mem_and_mul_eq routing_lower_bound rho_inv_mul_rho hPullData hγ hδ (D.mem hT₀)
    rw [hEqZero3, hMem84]
    exact admissible_preserved_by_action routing_lower_bound rho_inv_mul_rho auxInput6 hγ ((statement_of_frame_bot g r _ hNLe25).2.2.2 γ hγ) (by rw [hBasePointAux, ← a2]; exact (statement_of_frame_bot g r _ a3).1)
  rw [← (action_mem_and_mul_eq routing_lower_bound rho_inv_mul_rho hPullData hγ hδ (D.mem hT₀)).2] at hG
  generalize γ * δ = κ at pp hIndexJ z0 hG
  generalize γ₀ * δ₀ = pairParam at pp
  have pc : ∀ ω, SubmoduleModel (conjHom κ ρ ω) (conjHom pairParam π ω) := fun ω => (pp.mul routing_lower_bound rho_inv_mul_rho (D.rho_spec ω)).mul routing_lower_bound rho_inv_mul_rho (pp.inv2 routing_lower_bound rho_inv_mul_rho)
  have hConjugateActionEq : ∀ ω, act2 (conjHom κ ρ ω).1 (act2 κ.1 (imaginaryCornerShift lam (a.β t₀))) = act2 κ.1 (act2 (ρ ω).1 (imaginaryCornerShift lam (a.β t₀))) := fun ω => by
    rw [← (action_mem_and_mul_eq routing_lower_bound rho_inv_mul_rho hPullData (pc ω).1 pp.1 (D.mem hT₀)).2, ← (action_mem_and_mul_eq routing_lower_bound rho_inv_mul_rho hPullData pp.1 (D.rho_spec ω).1 (D.mem hT₀)).2,
      uniformHeightOrSubspace.conjHom_apply2, inv_mul_cancel_right]
  have hLiftShiftBoundOfEqv : ∀ w ∈ heightSubmodule (g + r), Eqv (3 * 2 ^ k') (sym (act5 κ (a.β a.c))) (sym w) → SubstitutionDerivativeSystem (B ^ exponent24) (imaginaryCornerShift lam w) := by
    intro w hw he
    have h1 : (1 : ℝ) ≤ 2 ^ k' := one_le_pow₀ one_le_two
    exact ⟨(hB lam w hw).1, (hB lam w hw).2.2 B b1 (D.sz.trans first_index_card_le_two_pow_T) (bound_mono8
      ((((hOneLeExp2 _ ((hSum8 _).2.2.2 κ _ w0).2.1).2.2.2 _ hw).2 _ (by linarith) he).2.2.2.2.1 _ hIndexJ) hBoundE3)⟩
  have up : ∀ T : CoordinateFamily (g + r), SubstitutionDerivativeSystem (B ^ exponent24) T → SubstitutionDerivativeSystem (B ^ (exponent24 + 1)) T := fun T h =>
    ⟨h.1, bound_mono8 h.2.1 hPowLe59, bound_mono8 h.2.2.1 hPowLe59, bound_mono8 h.2.2.2.1 hPowLe59, bound_mono8 h.2.2.2.2 hPowLe59⟩
  have hLiftShiftDifferentiable : ∀ i j, Differentiable ℂ fun w : Point3 (g + r) => imaginaryCornerShift lam w i j := fun i j => by
    have : Differentiable ℂ fun w : Point3 (g + r) => sym w i j := by
      simp only [sym, Matrix.of_apply]
      split_ifs <;> exact differentiable_apply _
    exact this.add_const _
  have hBoundsAll : ∀ ω, IsShortProduct A (c₁ + 1) ω → SubstitutionDerivativeSystem (B ^ exponent24) (act2 (conjHom κ ρ ω).1 (act2 κ.1 (imaginaryCornerShift lam (a.β t₀)))) ∧
      HolomorphicVanishingBound (beta2 ⊥ (act2 κ.1 (imaginaryCornerShift lam (a.β t₀)))) (B ^ (exponent24 + 1)) ((1 / 4) ^ n)
        (act2 (conjHom κ ρ ω).1 (act2 κ.1 (imaginaryCornerShift lam (a.β t₀)))) := fun ω hω => by
    have s1 := (ch _ k a baseConstant).2.2 Γ ρ A _ ω hch hω
    rw [← hk'] at s1
    obtain ⟨s2, hChartAux⟩ := ((ch _ k' a baseConstant).1 _ s1).2.2 _ _ ((hStep53 _).2.2 κ).1 fun v hWitness => ((hSum8 _).2.2.2 κ v hWitness).2.1
    have hWidthBound := ((hSum8 _).2.2.2 (ρ ω) _ (hBetaMemOnClosedBall t₀ hball)).2.1
    rw [hConjugateActionEq, ← (hB lam _ (hBetaMemOnClosedBall t₀ hball)).2.1 _ (D.rho_spec ω).1, ← (hB lam _ hWidthBound).2.1 κ pp.1]
    have hActionEstimate := hLiftShiftBoundOfEqv _ ((hSum8 _).2.2.2 κ _ hWidthBound).2.1 (prop _ k' 0 _ _ (fun _ => 0) 0 ∅ s2 (differentiable_const _) hChartAux
      (fun _ _ _ => norm_zero.le) (fun z hz => absurd hz (Finset.notMem_empty z)) (by simp) t₀ hball).2
    exact ⟨hActionEstimate, up _ hActionEstimate, fun F M hF hM h0 => (prop _ k' n _ _ (fun w => F (imaginaryCornerShift lam w)) M P s2 (hF _ hLiftShiftDifferentiable) hChartAux
      (fun w hw he => hM _ (up _ (hLiftShiftBoundOfEqv w hw he))) (fun t ht => ⟨(hImportedBoundSpec t ht).1, h0 _ (by
        rw [uniformHeightOrSubspace.map_beta, (hB lam _ (hBetaMemOnClosedBall t (hImportedBoundSpec t ht).1)).2.1 κ pp.1]; exact z0 t ht)⟩) n1 t₀ hball).1⟩
  have wd : ∀ ω ∈ A, IsShortProduct A (c₁ + 1) ω := fun ω hω => ⟨[ω], by simp, by simpa using hω, by simp⟩
  have v1 := (hBoundsAll 1 ⟨[], by simp, by simp, rfl⟩).1
  rw [map_one, arithmeticAction_one_apply] at v1
  have s0 : MixedShimura2.tau2 (act2 κ.1 (imaginaryCornerShift lam (a.β t₀))) ∈ siegelProof g := v1.1.right
  have F := uniformHeightOrSubspace.graded_family_conj routing_lower_bound D.pure fun _ => pairParam
  have hm : ∀ T ∈ 𝒯, (fun _ => MixedShimura2.tau2 (act2 κ.1 T)) ∈ uniformHeightOrSubspace.modularAction (fun _ => pairParam) '' ((fun T _ => MixedShimura2.tau2 T) '' 𝒯) := fun T hT =>
    ⟨_, ⟨T, hT, rfl⟩, funext fun _ => (pp.tau2 routing_lower_bound rho_inv_mul_rho base_ad_cube_mul_vec (D.mem hT)).symm⟩
  have ad := adm g r _ _ 𝔥 U L _ ((hG.2.2.1.map _).smul _) hG.2.2.2.2.2.1 hG.2.2.2.2.2.2.1
  have pu := h₁ Γ (conjHom κ ρ) (conjHom pairParam π) _ A _ _ N' 𝔥 _ _ F D.gen (b1.trans x1) (hBoundR3.trans x1) (fun ω hω => by
      obtain ⟨a1, -, a2, -⟩ := (hBoundsAll ω (wd ω hω)).1
      have a3 : MixedShimura2.tau2 _ ∈ siegelProof g := a1.2
      rw [(pc ω).tau2 routing_lower_bound rho_inv_mul_rho base_ad_cube_mul_vec v1.1] at a2 a3
      have hEqZero3 := (hE _ s0).1 (conjHom pairParam π ω)
      exact ⟨entryBound_intCast_iff.1 (bound_mono8 (((hE _ s0).2.2.2 _ a3).1 _ 1 _ zero_le_one v1.2.2.1 a2 fun x => by
          rw [one_pow, one_mul]; exact (hEqZero3 x).le) hExpLe27),
        entryBound_intCast_iff.1 (bound_mono8 (((hE _ a3).2.2.2 _ s0).1 _ 1 (repMatrix ℝ (conjHom pairParam π ω)⁻¹) zero_le_one a2 v1.2.2.1 fun x => by
          rw [one_pow, one_mul, ← hEqZero3, Matrix.mulVec_mulVec, castMatrix_mul_inv, Matrix.one_mulVec]) hExpLe27)⟩)
    hG.2.2.2.2.2.2.2.1 (fun T hT => ((ad T hT.1).1 hT).1) (z0 t₀ ht₀) (hm _ hT₀) (up _ v1)
    (fun ω => (pc ω).tau2 routing_lower_bound rho_inv_mul_rho base_ad_cube_mul_vec v1.1) (fun ω ⟨L, a1, a2⟩ => (hBoundsAll ω ⟨L, a1.trans (Nat.le_succ _), a2⟩).2)
    (by positivity) (hQuarterPowMulPowLeOne _ (Nat.le_add_right _ _))
  intro ω hω
  have a1 := h₂ _ _ N' q v₀ s₀ 𝔥 U L _ _ _ (b1.trans x1) (hBoundR3.trans x1) hG (z0 t₀ ht₀) (pc ω).1 (hBoundsAll ω (wd ω hω)).2
    (by rw [hConjugateActionEq]; exact pu _ (hm _ (D.diagonal_equalizer_stable ω _ hT₀))) (fun x hx => by
      rw [← (pc ω).2]
      refine fix g ((fun τ => τ false) '' _) _ x ⟨_, _, hm _ hT₀, rfl⟩ ?_ (F.four false ω) ?_ ?_
      · rintro _ ⟨τ, hτ, rfl⟩
        exact F.mem τ hτ false
      · rintro _ ⟨τ, hτ, rfl⟩
        exact ⟨_, F.diagonal_equalizer_stable ω⁻¹ τ hτ, by rw [← map_inv]⟩
      · rintro _ ⟨τ, hτ, rfl⟩
        exact real_matrix_commutes_of_commutes hx (pu τ hτ).2.2) (by positivity) (hQuarterPowMulPowLeOne _ (Nat.le_add_left _ _))
  have a2 := admissible_preserved_by_action routing_lower_bound rho_inv_mul_rho auxInput6 (pp.inv2 routing_lower_bound rho_inv_mul_rho).1 (lie_conjugacy_inv κ ((statement_of_frame_bot g r _ (D.mem hT₀)).2.2.2 κ pp.1)) a1
  rwa [hConjugateActionEq, ← (action_mem_and_mul_eq routing_lower_bound rho_inv_mul_rho hPullData (pp.inv2 routing_lower_bound rho_inv_mul_rho).1 pp.1 (D.mem (D.diagonal_equalizer_stable ω _ hT₀))).2, inv_mul_cancel, arithmeticAction_one_apply] at a2
end MixedShimura2.Special2.MainReduction3
end
