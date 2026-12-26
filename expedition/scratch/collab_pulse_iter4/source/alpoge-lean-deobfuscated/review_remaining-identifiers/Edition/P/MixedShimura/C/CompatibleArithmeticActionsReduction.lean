/- Reading edition
Relates arithmetic group elements to compatible lower-genus elements, shows closure under
products and inverses, transports admissibility under the action, and assembles many
component statements into the main reduction.
-/

import P.MixedShimura.M.ManyTranslatesConstruction
import P.MixedShimura.A.AlgebraicityOfCommutingLifts
import P.Siegel.C.ConjugationInvarianceOfData
import P.Siegel.E.ExponentialDominanceBounds
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.Special2.MainReduction3
open Matrix Complex Siegel2 Filter Topology Metric
open Siegel2.AnalyticUniformization (Point3 sym heightSubmodule act5 imagPartMatrix repMatrix conjAction3)
open Siegel2.uniformHeightOrSubspace (Control SubmoduleReindexing RelChain IntegralAdjoints StructuralData IsShortProduct Eqv conjHom)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open Siegel2.uniformHeightOrSubspace.G

def SubmoduleModel (γ : SubFamily (g + r)) (γ₀ : SubFamily g) : Prop := FixesLowVectors γ ∧ γ₀.1 = castBlock γ.1
section
variable (routing_lower_bound : GramDeterminantBounds) (rho_inv_mul_rho : JacobiGroupLiftStatement) {γ δ : SubFamily (g + r)} {γ₀ δ₀ : SubFamily g}
include rho_inv_mul_rho
theorem SubmoduleModel.exists_symmetric_block_factorization (h : SubmoduleModel γ γ₀) : ∃ b c, c.IsSymm ∧ intToRat γ.1 = jacobiBlockMatrix (intToRat γ₀.1) b c := by
  obtain ⟨γ', h1, b, c, hc, e⟩ := (((rho_inv_mul_rho g r).1 ℚ).1 _).1 ((rho_inv_mul_rho g r).2.2.1 γ h.1).1
  have e1 : intToRat γ₀.1 = γ' := by
    rw [h.2, ← (((rho_inv_mul_rho g r).1 ℚ).2.2 γ' h1 b c).1, ← e]
    rfl
  exact ⟨b, c, hc, e1 ▸ e⟩
theorem exists_compatible_base_lift (h : FixesLowVectors γ) : ∃ γ₀, SubmoduleModel γ γ₀ :=
  let ⟨_, γ₀, _, _, e, _⟩ := (rho_inv_mul_rho g r).2.2.1 γ h
  ⟨γ₀, h, e⟩
include routing_lower_bound
theorem SubmoduleModel.mul (h : SubmoduleModel γ γ₀) (h' : SubmoduleModel δ δ₀) : SubmoduleModel (γ * δ) (γ₀ * δ₀) := by
  obtain ⟨P, hP⟩ := (rho_inv_mul_rho g r).2.1
  refine ⟨(hP _).1 (P.mul_mem ((hP _).2 h.1) ((hP _).2 h'.1)), Matrix.map_injective (Int.cast_injective (α := ℚ)) ?_⟩
  obtain ⟨b, c, -, e⟩ := h.exists_symmetric_block_factorization rho_inv_mul_rho
  obtain ⟨b', c', -, e'⟩ := h'.exists_symmetric_block_factorization rho_inv_mul_rho
  change intToRat (γ₀ * δ₀).1 = castBlock (intToRat (γ * δ).1)
  rw [MixedShimura2.rat_matrix_mul, MixedShimura2.rat_matrix_mul, e, e', (((rho_inv_mul_rho g r).1 ℚ).2.2 _ ((routing_lower_bound g).2.1 γ₀).1 b c).2.1,
    (((rho_inv_mul_rho g r).1 ℚ).2.2 _ (mul_mem ((routing_lower_bound g).2.1 γ₀).1 ((routing_lower_bound g).2.1 δ₀).1) _ _).1]
theorem SubmoduleModel.inv2 (h : SubmoduleModel γ γ₀) : SubmoduleModel γ⁻¹ γ₀⁻¹ := by
  obtain ⟨P, hP⟩ := (rho_inv_mul_rho g r).2.1
  obtain ⟨γ', h'⟩ := exists_compatible_base_lift rho_inv_mul_rho ((hP _).1 (P.inv_mem ((hP _).2 h.1)))
  have e := (h'.mul routing_lower_bound rho_inv_mul_rho h).2
  rw [inv_mul_cancel] at e
  have e1 : γ' * γ₀ = 1 := Subtype.ext (e.trans
    (Matrix.submatrix_one _ ((Fin.castAdd_injective g r).sumMap (Fin.castAdd_injective g r))))
  rwa [← eq_inv_of_mul_eq_one_left e1]
theorem SubmoduleModel.tau2 (base_ad_cube_mul_vec : MixedCoordinateStatement) (h : SubmoduleModel γ γ₀) {T : CoordinateFamily (g + r)} (hT : T ∈ siegelBlockMatrices g r) :
    MixedShimura2.tau2 (act2 γ.1 T) = act2 γ₀.1 (MixedShimura2.tau2 T) := by
  obtain ⟨b, c, hc, e⟩ := h.exists_symmetric_block_factorization rho_inv_mul_rho
  obtain ⟨z0, hZZeroSpec, -⟩ := (base_ad_cube_mul_vec g r).1 T hT
  have e1 := ((base_ad_cube_mul_vec g r).2.1 (MixedShimura2.tau2 T) hT.2 (lowerUnit T) _ hZZeroSpec).2.2.2.2 _ ((routing_lower_bound g).2.1 γ₀).1 b c hc
  rw [z0, ← e, ← (routing_lower_bound (g + r)).1, ← (routing_lower_bound g).1] at e1
  rw [e1]
  ext i j
  simp [MixedShimura2.tau2, point2]
theorem action_mem_and_mul_eq (hPullData : ComplexStructureEquivariance) (h : FixesLowVectors γ) (h' : FixesLowVectors δ) {T : CoordinateFamily (g + r)} (hT : T ∈ siegelBlockMatrices g r) :
    act2 δ.1 T ∈ siegelBlockMatrices g r ∧ act2 (γ * δ).1 T = act2 γ.1 (act2 δ.1 T) := by
  obtain ⟨a, -, b⟩ := (hPullData g r T hT).2.2.2 _ ((rho_inv_mul_rho g r).2.2.1 δ h').1
  rw [(routing_lower_bound (g + r)).1, (routing_lower_bound (g + r)).1, (routing_lower_bound (g + r)).1, MixedShimura2.rat_matrix_mul]
  exact ⟨a, b _ ((rho_inv_mul_rho g r).2.2.1 γ h).1⟩
theorem admissible_preserved_by_action (auxInput6 : ConjugationTransportStatement) (h : FixesLowVectors γ) {𝔩 liePrime : Lie (g + r)} (c : Siegel2.HasBoundedDuplicationModel (intToRat γ.1) 𝔩 liePrime) {T : CoordinateFamily (g + r)} (a : MixedShimura2.IsAdmissibleExtension 𝔩 T) :
    MixedShimura2.IsAdmissibleExtension liePrime (act2 γ.1 T) := by
  rw [(routing_lower_bound (g + r)).1]
  exact (((auxInput6 g r _ ((rho_inv_mul_rho g r).2.2.1 γ h).1).2.2.2 _ _ c).2.2 T a.1).2.1 a
end

theorem parameter_bound_choice (C n W Y : ℝ) (c k N : ℕ) (hC : 1 ≤ C) (hn : 0 ≤ n) (hW : 0 ≤ W) (hY : 2 ≤ Y)
    (hk : (2 : ℝ) ^ k ≤ Real.exp ((2 * c + 3) * Y)) (hN : (N : ℝ) ≤ Real.exp W) {B : ℝ}
    (hB : B = Real.exp (2 * (W + (C + n + 2 * c + 8) * Y))) :
    2 ≤ B ∧ C ≤ B ∧ Real.exp Y ≤ B ∧ N ≤ B ∧ 3 * 2 ^ k * (n * (n * (N * Real.exp Y) * N)) ≤ B := by
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have a1 : 0 ≤ c * Y := by positivity
  have a2 : C ≤ C * Y := by nlinarith
  have a3 : n ≤ n * Y := by nlinarith
  subst hB
  refine ⟨(uniformHeightOrSubspace.IntegerRelationBound.le_exp_self 2).trans (Real.exp_le_exp.2 (by linarith)), (uniformHeightOrSubspace.IntegerRelationBound.le_exp_self C).trans (Real.exp_le_exp.2 (by linarith)),
    Real.exp_le_exp.2 (by linarith), hN.trans (Real.exp_le_exp.2 (by linarith)), ?_⟩
  calc _ ≤ Real.exp 3 * Real.exp ((2 * c + 3) * Y) * (Real.exp n * (Real.exp n * (Real.exp W * Real.exp Y) * Real.exp W)) := by
        gcongr <;> exact uniformHeightOrSubspace.IntegerRelationBound.le_exp_self _
    _ ≤ _ := by
        simp only [← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith)

theorem main_reduction_of_components (routing_lower_bound : GramDeterminantBounds) (hSum8 : AnalyticUniformization.hLambdaBounds) (hStep53 : AnalyticUniformization.hJCube) (gram_bound_holds : uniformHeightOrSubspace.heightComparison3) (ch : uniformHeightOrSubspace.BoundedFrobeniusPrime) (prop : uniformHeightOrSubspace.ChainPropagationBound) (rho_inv_mul_rho : JacobiGroupLiftStatement) (base_ad_cube_mul_vec : MixedCoordinateStatement)
    (hPullData : ComplexStructureEquivariance) (auxInput6 : ConjugationTransportStatement) (statement_of_frame_bot : SelfNormalizingFrameStatement) (pow_bound_le_counting_bound : ShiftedMatrixEquivarianceAndBounds) (fix : CommutationCriterion) (adm : AdmissibleLocusCharacterization) (c1 : PointMorphisms) (c2 : hTwoLeC) (many_translates_proof : BoundedGeneratorsStatement) (generator_invariance_proof : GeneratorInvarianceStatement) :
    ExistsBoundedCommonLieAlgebra := by
  intro g r c₀
  obtain ⟨C, hC, hE⟩ := gram_bound_holds g
  obtain ⟨_, -, hDimensionAux⟩ := gram_bound_holds (g + r)
  obtain ⟨relationDegreeBound, hB⟩ := pow_bound_le_counting_bound g r
  obtain ⟨c₁, h₁⟩ := c1 g r
  obtain ⟨c₂, h₂⟩ := c2 g r
  obtain ⟨auxConstant, hA⟩ := many_translates_proof g r c₀
  obtain ⟨c, hc⟩ := uniformHeightOrSubspace.IntegerRelationBound.exists_exp_power_dominance (((c₁ + c₂) * (relationDegreeBound + 1) * 2 : ℕ) : ℝ) (C + Fintype.card (SymplecticIndex (g + r)) + 2 * c₁ + 8)
    (2 * c₁ + 3) (Nat.cast_nonneg _) (by positivity) (by positivity) auxConstant
  refine ⟨c * auxConstant, fun Γ _ ρ π 𝒯 A a lam Y δ D hδ hb => ?_⟩
  have hY := D.two
  obtain ⟨hYBound, hnum⟩ := hc Y hY
  obtain ⟨𝔮, P, hP, hImportedBoundSpec⟩ := hA Γ ρ π 𝒯 A a lam Y (Y ^ c) δ D hδ hb hYBound
  obtain ⟨t₀, ht₀⟩ : P.Nonempty := Finset.card_pos.1 (Nat.cast_pos.1 ((Real.exp_pos _).trans_le hP))
  obtain ⟨hball, hT₀, hBasePointAux, N, N', γ, hN, hN', hGammaCondition, hSp, hγ, g1, g2, q, v₀, s₀, 𝔥, U, L, hG⟩ := hImportedBoundSpec t₀ ht₀
  refine ⟨_, hT₀, N, N', by rwa [pow_mul], by rwa [pow_mul], hGammaCondition, hBasePointAux ▸ hSp,
    generator_invariance_proof g r c₀ Γ ρ π 𝒯 A a lam Y D _ hT₀ ?_⟩
  obtain ⟨baseConstant, hc0, -⟩ := D.base
  obtain ⟨k, hk, hch⟩ := D.ch
  obtain ⟨k', hk'⟩ : ∃ k', k' = (c₁ + 1) * (k + 1) + 1 := ⟨_, rfl⟩
  have hTwoPowLeExp : (2 : ℝ) ^ k' ≤ Real.exp ((2 * c₁ + 3) * Y) := (uniformHeightOrSubspace.IntegerRelationBound.two_pow_le_exp k').trans (Real.exp_le_exp.2 (by
    have : (0 : ℝ) ≤ c₁ := Nat.cast_nonneg _
    rw [hk']; push_cast; nlinarith))
  have hW : 0 ≤ (Y ^ c) ^ auxConstant := by positivity
  obtain ⟨B, eB⟩ : ∃ B, B = Real.exp (2 * ((Y ^ c) ^ auxConstant + (C + Fintype.card (SymplecticIndex (g + r)) + 2 * c₁ + 8) * Y)) := ⟨_, rfl⟩
  obtain ⟨hScaledNLeKTwoPowT, hAMulNLeTagCapacity, hFirstIndexCardLeTwoPowT, hFirstCostLeSize, hFirstSizeLeTwoPowT⟩ := parameter_bound_choice C _ _ Y c₁ k' N' hC (Nat.cast_nonneg _) hW hY hTwoPowLeExp hN' eB
  obtain ⟨n, n1, hQuarterPowMulLeOne⟩ : ∃ n : ℕ, n * 2 ^ k' ≤ P.card ∧ (1 / 4) ^ n * (B ^ (relationDegreeBound + 1)) ^ (c₁ + c₂) ≤ 1 := by
    have hU : 0 ≤ (Y ^ c) ^ auxConstant + (C + Fintype.card (SymplecticIndex (g + r)) + 2 * c₁ + 8) * Y := by positivity
    generalize (Y ^ c) ^ auxConstant + (C + Fintype.card (SymplecticIndex (g + r)) + 2 * c₁ + 8) * Y = V at hU eB hnum
    refine ⟨⌈(((c₁ + c₂) * (relationDegreeBound + 1) * 2 : ℕ) : ℝ) * V⌉₊, ?_, ?_⟩
    · have := (mul_le_mul (Nat.ceil_lt_add_one (by positivity)).le hTwoPowLeExp (by positivity) (by positivity)).trans
        (hnum.trans hP)
      exact_mod_cast this
    · have h1 := Nat.le_ceil ((((c₁ + c₂) * (relationDegreeBound + 1) * 2 : ℕ) : ℝ) * V)
      generalize ⌈(((c₁ + c₂) * (relationDegreeBound + 1) * 2 : ℕ) : ℝ) * V⌉₊ = n at h1 ⊢
      have h2 : (B ^ (relationDegreeBound + 1)) ^ (c₁ + c₂) ≤ 4 ^ n := by
        rw [eB, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
        refine (Real.exp_le_exp.2 (le_trans (le_of_eq (by push_cast; ring)) h1)).trans ?_
        rw [← mul_one (n : ℝ), Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) n
      calc _ ≤ (1 / 4 : ℝ) ^ n * 4 ^ n := by gcongr
        _ = 1 := by rw [← mul_pow]; norm_num
  clear eB hnum hTwoPowLeExp hN' hW hP
  have x1 : B ≤ B ^ (relationDegreeBound + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  have hCMulBPowLeSuccPow : C * B ^ relationDegreeBound * 1 ≤ B ^ (relationDegreeBound + 1) := by
    rw [mul_one, pow_succ']; exact mul_le_mul_of_nonneg_right hAMulNLeTagCapacity (by positivity)
  have hBPowLeSuccPow : B ^ relationDegreeBound ≤ B ^ (relationDegreeBound + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
  have hQuarterPowMulPowLeOne : ∀ e ≤ c₁ + c₂, (1 / 4) ^ n * (B ^ (relationDegreeBound + 1)) ^ e ≤ 1 := fun e he =>
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) he) (by positivity)).trans hQuarterPowMulLeOne
  obtain ⟨γ₀, p0⟩ := exists_compatible_base_lift rho_inv_mul_rho hγ
  obtain ⟨δ₀, p1⟩ := exists_compatible_base_lift rho_inv_mul_rho hδ
  have pp := p0.mul routing_lower_bound rho_inv_mul_rho p1
  have hBetaMemOnClosedBall : ∀ t ∈ closedBall a.c (a.R / 18), a.β t ∈ heightSubmodule (g + r) := fun t ht =>
    baseConstant.2.2 (closedBall_subset_ball (by linarith [baseConstant.1]) ht)
  have hValidAtCenter := baseConstant.2.2 (mem_ball_self baseConstant.1)
  have hCardProductBound : Control (Fintype.card (SymplecticIndex (g + r)) * (Fintype.card (SymplecticIndex (g + r)) * (N' * Real.exp Y) * N'))
      (imagPartMatrix (act5 (γ * δ) (a.β a.c))) := by
    rw [((hSum8 _).2.2.2 δ _ hValidAtCenter).2.2.2 γ, ((hStep53 _).2.2 γ).2 _ ((hSum8 _).2.2.2 δ _ hValidAtCenter).2.1, hc0]
    exact coeff_degree_bound_mul (coeff_degree_bound_mul (entryBound_intCast_iff.2 g1) hb) (entryBound_intCast_iff.2 g2)
  have z0 : ∀ t ∈ P, MixedShimura2.IsAdmissibleExtension (beta2 ⊥ (act2 (γ * δ).1 (imaginaryCornerShift lam (a.β t₀)))) (act2 (γ * δ).1 (imaginaryCornerShift lam (a.β t))) := fun t ht => by
    obtain ⟨-, a1, a2, -⟩ := hImportedBoundSpec t ht
    obtain ⟨a3, hEqZero3⟩ := action_mem_and_mul_eq routing_lower_bound rho_inv_mul_rho hPullData hγ hδ (D.mem a1)
    obtain ⟨hRoutingAux, hIterateAckBound⟩ := action_mem_and_mul_eq routing_lower_bound rho_inv_mul_rho hPullData hγ hδ (D.mem hT₀)
    rw [hEqZero3, hIterateAckBound]
    exact admissible_preserved_by_action routing_lower_bound rho_inv_mul_rho auxInput6 hγ ((statement_of_frame_bot g r _ hRoutingAux).2.2.2 γ hγ) (by rw [hBasePointAux, ← a2]; exact (statement_of_frame_bot g r _ a3).1)
  rw [← (action_mem_and_mul_eq routing_lower_bound rho_inv_mul_rho hPullData hγ hδ (D.mem hT₀)).2] at hG
  generalize γ * δ = κ at pp hCardProductBound z0 hG
  generalize γ₀ * δ₀ = pairParam at pp
  have pc : ∀ ω, SubmoduleModel (conjHom κ ρ ω) (conjHom pairParam π ω) := fun ω => (pp.mul routing_lower_bound rho_inv_mul_rho (D.rho_spec ω)).mul routing_lower_bound rho_inv_mul_rho (pp.inv2 routing_lower_bound rho_inv_mul_rho)
  have hConjugateActionEq : ∀ ω, act2 (conjHom κ ρ ω).1 (act2 κ.1 (imaginaryCornerShift lam (a.β t₀))) = act2 κ.1 (act2 (ρ ω).1 (imaginaryCornerShift lam (a.β t₀))) := fun ω => by
    rw [← (action_mem_and_mul_eq routing_lower_bound rho_inv_mul_rho hPullData (pc ω).1 pp.1 (D.mem hT₀)).2, ← (action_mem_and_mul_eq routing_lower_bound rho_inv_mul_rho hPullData pp.1 (D.rho_spec ω).1 (D.mem hT₀)).2,
      uniformHeightOrSubspace.conjHom_apply2, inv_mul_cancel_right]
  have hLiftShiftBoundOfEqv : ∀ w ∈ heightSubmodule (g + r), Eqv (3 * 2 ^ k') (sym (act5 κ (a.β a.c))) (sym w) → SubstitutionDerivativeSystem (B ^ relationDegreeBound) (imaginaryCornerShift lam w) := by
    intro w hw he
    have h1 : (1 : ℝ) ≤ 2 ^ k' := one_le_pow₀ one_le_two
    exact ⟨(hB lam w hw).1, (hB lam w hw).2.2 B hScaledNLeKTwoPowT (D.sz.trans hFirstIndexCardLeTwoPowT) (bound_mono8
      ((((hDimensionAux _ ((hSum8 _).2.2.2 κ _ hValidAtCenter).2.1).2.2.2 _ hw).2 _ (by linarith) he).2.2.2.2.1 _ hCardProductBound) hFirstSizeLeTwoPowT)⟩
  have up : ∀ T : CoordinateFamily (g + r), SubstitutionDerivativeSystem (B ^ relationDegreeBound) T → SubstitutionDerivativeSystem (B ^ (relationDegreeBound + 1)) T := fun T h =>
    ⟨h.1, bound_mono8 h.2.1 hBPowLeSuccPow, bound_mono8 h.2.2.1 hBPowLeSuccPow, bound_mono8 h.2.2.2.1 hBPowLeSuccPow, bound_mono8 h.2.2.2.2 hBPowLeSuccPow⟩
  have hLiftShiftDifferentiable : ∀ i j, Differentiable ℂ fun w : Point3 (g + r) => imaginaryCornerShift lam w i j := fun i j => by
    have : Differentiable ℂ fun w : Point3 (g + r) => sym w i j := by
      simp only [sym, Matrix.of_apply]
      split_ifs <;> exact differentiable_apply _
    exact this.add_const _
  have hActionBound : ∀ ω, IsShortProduct A (c₁ + 1) ω → SubstitutionDerivativeSystem (B ^ relationDegreeBound) (act2 (conjHom κ ρ ω).1 (act2 κ.1 (imaginaryCornerShift lam (a.β t₀)))) ∧
      HolomorphicVanishingBound (beta2 ⊥ (act2 κ.1 (imaginaryCornerShift lam (a.β t₀)))) (B ^ (relationDegreeBound + 1)) ((1 / 4) ^ n)
        (act2 (conjHom κ ρ ω).1 (act2 κ.1 (imaginaryCornerShift lam (a.β t₀)))) := fun ω hω => by
    have s1 := (ch _ k a baseConstant).2.2 Γ ρ A _ ω hch hω
    rw [← hk'] at s1
    obtain ⟨s2, hChartAux⟩ := ((ch _ k' a baseConstant).1 _ s1).2.2 _ _ ((hStep53 _).2.2 κ).1 fun v hVMem => ((hSum8 _).2.2.2 κ v hVMem).2.1
    have hRhoActionMem := ((hSum8 _).2.2.2 (ρ ω) _ (hBetaMemOnClosedBall t₀ hball)).2.1
    rw [hConjugateActionEq, ← (hB lam _ (hBetaMemOnClosedBall t₀ hball)).2.1 _ (D.rho_spec ω).1, ← (hB lam _ hRhoActionMem).2.1 κ pp.1]
    have hActionEstimate := hLiftShiftBoundOfEqv _ ((hSum8 _).2.2.2 κ _ hRhoActionMem).2.1 (prop _ k' 0 _ _ (fun _ => 0) 0 ∅ s2 (differentiable_const _) hChartAux
      (fun _ _ _ => norm_zero.le) (fun z hz => absurd hz (Finset.notMem_empty z)) (by simp) t₀ hball).2
    exact ⟨hActionEstimate, up _ hActionEstimate, fun F M hF hM h0 => (prop _ k' n _ _ (fun w => F (imaginaryCornerShift lam w)) M P s2 (hF _ hLiftShiftDifferentiable) hChartAux
      (fun w hw he => hM _ (up _ (hLiftShiftBoundOfEqv w hw he))) (fun t ht => ⟨(hImportedBoundSpec t ht).1, h0 _ (by
        rw [uniformHeightOrSubspace.map_beta, (hB lam _ (hBetaMemOnClosedBall t (hImportedBoundSpec t ht).1)).2.1 κ pp.1]; exact z0 t ht)⟩) n1 t₀ hball).1⟩
  have wd : ∀ ω ∈ A, IsShortProduct A (c₁ + 1) ω := fun ω hω => ⟨[ω], by simp, by simpa using hω, by simp⟩
  have v1 := (hActionBound 1 ⟨[], by simp, by simp, rfl⟩).1
  rw [map_one, arithmeticAction_one_apply] at v1
  have s0 : MixedShimura2.tau2 (act2 κ.1 (imaginaryCornerShift lam (a.β t₀))) ∈ siegelProof g := v1.1.right
  have F := uniformHeightOrSubspace.graded_family_conj routing_lower_bound D.pure fun _ => pairParam
  have hm : ∀ T ∈ 𝒯, (fun _ => MixedShimura2.tau2 (act2 κ.1 T)) ∈ uniformHeightOrSubspace.modularAction (fun _ => pairParam) '' ((fun T _ => MixedShimura2.tau2 T) '' 𝒯) := fun T hT =>
    ⟨_, ⟨T, hT, rfl⟩, funext fun _ => (pp.tau2 routing_lower_bound rho_inv_mul_rho base_ad_cube_mul_vec (D.mem hT)).symm⟩
  have ad := adm g r _ _ 𝔥 U L _ ((hG.2.2.1.map _).smul _) hG.2.2.2.2.2.1 hG.2.2.2.2.2.2.1
  have pu := h₁ Γ (conjHom κ ρ) (conjHom pairParam π) _ A _ _ N' 𝔥 _ _ F D.gen (hScaledNLeKTwoPowT.trans x1) (hFirstCostLeSize.trans x1) (fun ω hω => by
      obtain ⟨a1, -, a2, -⟩ := (hActionBound ω (wd ω hω)).1
      have a3 : MixedShimura2.tau2 _ ∈ siegelProof g := a1.2
      rw [(pc ω).tau2 routing_lower_bound rho_inv_mul_rho base_ad_cube_mul_vec v1.1] at a2 a3
      have hEqZero3 := (hE _ s0).1 (conjHom pairParam π ω)
      exact ⟨entryBound_intCast_iff.1 (bound_mono8 (((hE _ s0).2.2.2 _ a3).1 _ 1 _ zero_le_one v1.2.2.1 a2 fun x => by
          rw [one_pow, one_mul]; exact (hEqZero3 x).le) hCMulBPowLeSuccPow),
        entryBound_intCast_iff.1 (bound_mono8 (((hE _ a3).2.2.2 _ s0).1 _ 1 (repMatrix ℝ (conjHom pairParam π ω)⁻¹) zero_le_one a2 v1.2.2.1 fun x => by
          rw [one_pow, one_mul, ← hEqZero3, Matrix.mulVec_mulVec, castMatrix_mul_inv, Matrix.one_mulVec]) hCMulBPowLeSuccPow)⟩)
    hG.2.2.2.2.2.2.2.1 (fun T hT => ((ad T hT.1).1 hT).1) (z0 t₀ ht₀) (hm _ hT₀) (up _ v1)
    (fun ω => (pc ω).tau2 routing_lower_bound rho_inv_mul_rho base_ad_cube_mul_vec v1.1) (fun ω ⟨L, a1, a2⟩ => (hActionBound ω ⟨L, a1.trans (Nat.le_succ _), a2⟩).2)
    (by positivity) (hQuarterPowMulPowLeOne _ (Nat.le_add_right _ _))
  intro ω hω
  have a1 := h₂ _ _ N' q v₀ s₀ 𝔥 U L _ _ _ (hScaledNLeKTwoPowT.trans x1) (hFirstCostLeSize.trans x1) hG (z0 t₀ ht₀) (pc ω).1 (hActionBound ω (wd ω hω)).2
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
