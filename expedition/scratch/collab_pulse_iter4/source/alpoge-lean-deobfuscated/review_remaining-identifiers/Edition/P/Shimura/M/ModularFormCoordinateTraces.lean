/- Reading edition
Encodes symmetric weight matrices as rational coordinate vectors through traces against
the lower-right symmetric block. It proves these coordinates are injective on symmetric
matrices and that symmetric nilpotent shifts translate parametrized points.
-/

import P.Shimura.H.HermitianDomainModelStatements
import P.Shimura.F.FrameActionAndModularFormSpaces
import P.Shimura.P.PolynomialGrowthAndArithmeticSubgroups
import P.MixedShimura.T.ThetaCoordinateTransport
import P.MixedShimura.P.PolydiscCauchyFormulaAndAnalyticity
import P.Siegel.S.SymmetricCoordinatesAndMatrixCalculus

set_option autoImplicit false
noncomputable section
namespace MixedShimura3.FinalAssembly.GateVarIndex
open Matrix Complex PureShimura2 MixedShimura3.productCoeff
open Siegel2 (MatrixFamily CoordinateFamily IsInfinitesimallySymplectic hcLe2 thetaConstantAtLevel)
open Siegel2.AnalyticUniformization (sym upperTriangularCoords)
open MixedShimura2 (siegelBlockMatrices toSubmodule2 IsPowerProductForm ReducedFourVertexData e3 local_rules tau2 lowerUnit hSignSq idempotent_combination_mul PreservesUpper pairIndicator)
open MixedShimura2.ProjectiveTransfer (IsBoundedFourierJacobiFunction uniformAuxiliaryCoordinateData respectsWeights segmentProfile traceCharacter)
variable {n g r M k : ℕ} {𝔲 : MixedShimura2.Sub r} {D : ActionCompatibilityData n} {ρ : Vec2 n ℚ →ₗ[ℚ] MatrixFamily (g + r) ℚ} {T : CoordinateFamily (g + r)} {μ₀ μ s : Vec2 n ℂ}
  {m m' : ReducedFourVertexData r ℚ} {f : CoordinateFamily (g + r) → ℂ}

def scaledTraceFiber (𝔲 : MixedShimura2.Sub r) (m₀ : ReducedFourVertexData r ℚ) (d : ℕ) : Set (ReducedFourVertexData r ℚ) := {m | m.IsSymm ∧ ∀ S ∈ 𝔲, (m * S).trace = d * (m₀ * S).trace}
theorem trace_constraint_set_closed : respectsWeights (scaledTraceFiber 𝔲 m) := ⟨⟨isSymm_zero, fun S _ => by simp⟩, fun i j a h b h' => ⟨h.1.add h'.1, fun S s => by
  rw [Matrix.add_mul, trace_add, h.2 S s, h'.2 S s, Nat.cast_add, add_mul]⟩⟩
def finiteIndex (β : PreservesUpper g r M →₀ ℕ) : ReducedFourVertexData r ℚ := ∑ k ∈ β.support, β k • segmentProfile k.1
theorem weighted_sum_trace (β : PreservesUpper g r M →₀ ℕ) (S : ReducedFourVertexData r ℚ) :
    (finiteIndex β * S).trace = (β.sum fun k e => (e : ℚ) * (pairIndicator k.1 ⬝ᵥ S *ᵥ pairIndicator k.1)) / 2 := by
  rw [finiteIndex, Matrix.sum_mul, trace_sum, Finsupp.sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.smul_mul, trace_smul, nsmul_eq_mul, mul_div_assoc]
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_div, segmentProfile, Matrix.of_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
theorem scheme_bound_of_auxiliary_inputs (a : OptimalSubvarietyInputs) {c 𝒯} (G : MixedShimura2.Good g M c 𝒯) (𝒟 : MixedShimura2.AsympMonotone g r M 𝔲) (h : f ∈ 𝒟.coordForm) : ∃ k m d, f ∈ uniformAuxiliaryCoordinateData g M k (scaledTraceFiber 𝔲 m d) := by
  obtain ⟨d, P, hP, -, rfl⟩ := h
  obtain ⟨β, hβ⟩ : ∃ β, ∀ i, MixedShimura2.IsWeightCompatible 𝔲 (𝒟.α i) β :=
    (isEmpty_or_nonempty (Fin 𝒟.n)).elim (fun _ => ⟨0, isEmptyElim⟩) fun ⟨j⟩ => ⟨_, fun i => 𝒟.hom i j⟩
  refine ⟨_, finiteIndex β, _, MixedShimura2.ProjectiveTransfer.homogeneous_eval_mem_jacobiSpan trace_constraint_set_closed (d := 1) (k := β.degree) (x := 𝒟.θ) (fun i => IsBoundedFourierJacobiFunction.scheme_bound_of_auxiliary_inputs (μ := finiteIndex (𝒟.α i)) ?_
    ⟨Finset.sum_induction _ Matrix.IsSymm (fun _ _ a b => a.add b) isSymm_zero fun k _ =>
      (Matrix.IsSymm.ext fun i j => by simp [segmentProfile, mul_comm] : (segmentProfile k.1).IsSymm).smul _,
      fun S s => by rw [weighted_sum_trace, weighted_sum_trace, (hβ i).2 S s, Nat.cast_one, one_mul]⟩) hP⟩
  have := IsBoundedFourierJacobiFunction.abelianProd (𝒟.α i).support fun k => (MixedShimura2.ProjectiveTransfer.hasThetaTransport_coord ⟨a.G.f.hLTwo, a.G.f.hSecondAux2, a.l.hML2, a.l.hOptimalInput, a.l.hSymmetricInput, a.l.hMFourth⟩ a.b.hB1 G
    (a.b.hMLeB2 g r M c 𝒯 G) k).pow (𝒟.α i k)
  simp only [mul_one] at this
  rw [← (hβ i).1, show (fun T => 𝒟.θ T i) = ∏ k ∈ (𝒟.α i).support, (fun T => MixedShimura2.co M T k) ^ 𝒟.α i k from
    funext fun T => by rw [Finset.prod_apply]; rfl]
  exact this

def centralBlock {R : Type} (X : MatrixFamily (g + r) R) : ReducedFourVertexData r R := X.submatrix (fun i => e3 g r (.inr (.inl i))) fun j => e3 g r (.inr (.inr j))
theorem lower_block_of_blockMatrix {R : Type} [Field R] {c : R} {a : MatrixFamily g R} {v : IsPowerProductForm g r R} {S : ReducedFourVertexData r R} : centralBlock (toSubmodule2 c a v S) = S := by
  ext; simp [centralBlock, toSubmodule2, MixedShimura2.matrixBlock]
def negativeTraceCharacter (ρ : Vec2 n ℚ →ₗ[ℚ] MatrixFamily (g + r) ℚ) (m : ReducedFourVertexData r ℚ) : Vec2 n ℚ := fun i => -(m * centralBlock (ρ (Pi.single i 1))).trace
theorem character_dot_eq_neg_trace (K : Type) [Field K] [CharZero K] (s : Vec2 n K) :
    splitting_map K (negativeTraceCharacter ρ m) ⬝ᵥ s = -(m.map (Rat.cast : ℚ → K) * centralBlock (growthRate ρ K s)).trace := by
  rw [growthRate, Fintype.linearCombination_apply, show centralBlock (∑ i, s i • (ρ (Pi.single i 1)).map (Rat.cast : ℚ → K)) =
    ∑ i, s i • centralBlock ((ρ (Pi.single i 1)).map (Rat.cast : ℚ → K)) by ext; simp [centralBlock, Matrix.sum_apply], Matrix.mul_sum, trace_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_smul, trace_smul, smul_eq_mul, ← mul_neg, mul_comm]
  congr 1
  simp [splitting_map, negativeTraceCharacter, Matrix.trace, Matrix.mul_apply, centralBlock]
theorem coordinate_dot_eq_neg_trace (x : Vec2 n ℚ) : negativeTraceCharacter ρ m ⬝ᵥ x = -(m * centralBlock (ρ x)).trace := by
  rw [show ρ x = growthRate ρ ℚ x from ((congrArg ρ (pi_eq_sum_univ' x)).trans (by simp only [map_sum, map_smul]; rfl)).trans
    (Fintype.linearCombination_apply _ _ _).symm]
  exact character_dot_eq_neg_trace ℚ x
section
variable (a : OptimalSubvarietyInputs) (fiberPoint : ScalarExtendedLieEmbedding) (pb : RepresentationData 𝔲 D ρ)
include fiberPoint pb
theorem coordinates_injective_on_symm (h : m.IsSymm) (h' : m'.IsSymm) (e : negativeTraceCharacter ρ m = negativeTraceCharacter ρ m') : m = m' :=
  MixedShimura2.ProjectiveTransfer.symm_eq_of_ratIndicator_eq h h' (MonoidHom.ext fun S => by
    obtain ⟨s, u⟩ := ((fiberPoint n g r 𝔲 D ρ pb ℂ).2.1 _).2 ⟨0, 0, 0, _, by simp [IsInfinitesimallySymplectic], isSymm_add_transpose_self S.toAdd, rfl⟩
    have := (character_dot_eq_neg_trace ℂ s).symm.trans ((congrArg (splitting_map ℂ · ⬝ᵥ s) e).trans (character_dot_eq_neg_trace ℂ s))
    rw [u, lower_block_of_blockMatrix, neg_inj] at this
    exact congrArg MixedShimura2.hIdem4 this)
include a
theorem symmetric_translate_param (h : IsSiegelLift ρ T μ) (u : s ∈ inducedMap D.L D.w ℂ 2) :
    (centralBlock (growthRate ρ ℂ s)).IsSymm ∧ IsSiegelLift ρ (T + idempotent_combination_mul g (centralBlock (growthRate ρ ℂ s))) (nu2 D s *ᵥ μ) := by
  obtain ⟨-, hQuarterBound, hMinBound, -, -, hQuarterMinSpec⟩ := fiberPoint n g r 𝔲 D ρ pb ℂ
  have m1 := (a.l.hML2 g r).1 ℂ
  obtain ⟨S, e⟩ := (hQuarterMinSpec s).1 u
  obtain ⟨c, x, v, S', -, hyPolar, e'⟩ := (hQuarterBound _).1 ⟨s, e⟩
  obtain rfl : S = S' := ((m1 _ _ 0 _ _ _ _ _ _).2.1.1 e').2.2.2
  have hMappedSmulEq := (a.l.hMFourth g r T h.1).2.2.1
  obtain ⟨c', x', v', S'', sp, -, e''⟩ := (hQuarterBound _).1 ⟨(2 * I) • μ, (map_smul _ _ _).trans (h.2.symm.trans hMappedSmulEq)⟩
  rw [← ((m1 _ _ 0 _ _ _ _ _ _).2.1.1 e'').2.1] at sp
  obtain ⟨-, s1, -, s2⟩ := (a.l.hSymmetricInput g r).1 T h.1
  obtain ⟨p1, p2, hPeriodLeft, hPeriodRight, -⟩ := (a.l.hSymmetricInput g r).2.1 (tau2 T) h.1.2 (lowerUnit T) _ (s1.add hyPolar)
  have q : (2 * I) • growthRate ρ ℂ (nu2 D s *ᵥ μ) = MixedShimura2.inducedMap T + (toSubmodule2 0 0 0 S * MixedShimura2.inducedMap T - MixedShimura2.inducedMap T * toSubmodule2 0 0 0 S) := by
    rw [nu2, add_mulVec, one_mulVec, map_add, hMinBound, e, h.2, Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_sub]
  rw [e, lower_block_of_blockMatrix, s2]
  refine ⟨hyPolar, p1, ?_⟩
  rw [q, (a.l.hMFourth g r _ p1).2.2.1, p2, hPeriodLeft, hPeriodRight, hMappedSmulEq, (m1 _ _ 0 _ _ _ _ _ _).2.2.2.2 (by simp [IsInfinitesimallySymplectic]) sp, ← one_smul ℂ (toSubmodule2 0 _ _ _),
    (m1 _ _ _ _ _ _ _ _ _).1, show ∀ w : IsPowerProductForm g r ℂ, MixedShimura2.scaledBoxBudget 0 w = 0 from fun w => by simp [MixedShimura2.scaledBoxBudget]]
  congr 1
  · simp
  · simp
  · simp
  · module
theorem weighted_frame_form_of_theta_transport (symmInput : PolynomialGrowthBound2) {t : Frame2 D μ₀ → Fin (g + r) → Fin (g + r) → ℂ} (hyPolar : ∀ F, (Matrix.of (t F)).IsSymm)
    (pt : ∀ μ, μ ∈ hermitianDomain2 D μ₀ ↔ ∃ T, IsSiegelLift ρ T μ) (ht : ∀ T μ, IsSiegelLift ρ T μ → ∀ F, IsAdaptedFrame2 D μ₀ μ F → Matrix.of (t F) = T ∧ AnalyticAt ℂ t F)
    (tr : ∀ a, IsAut2 D μ₀ a → ∀ T μ T', IsSiegelLift ρ T μ → IsSiegelLift ρ T' (a.map ofReal *ᵥ μ) → (hSignSq T').map im = (hSignSq T).map im)
    (idealUnit : ∀ μ ∈ hermitianDomain2 D μ₀, ∃ (C : ℝ) (N : ℕ), ∀ a, IsAut2 D μ₀ a → ∀ i j, |a i j| + |a⁻¹ i j| ≤ C * (1 + ‖a.map ofReal *ᵥ μ‖) ^ N)
    (w : IsBoundedFourierJacobiFunction M k m f) : IsWeightedFrameForm D μ₀ 0 (negativeTraceCharacter ρ m) fun F => f (Matrix.of (t F)) := by
  refine ⟨fun F ⟨μ, h⟩ => ?_, fun μ F h b d => ?_, fun s u μ F h => ?_, fun μ F h => ?_⟩ <;> obtain ⟨T, hT⟩ := (pt μ).1 h.1 <;>
    obtain ⟨e, hESpec⟩ := ht T μ hT F h
  · have A : AnalyticAt ℂ (fun v => f (sym v)) (upperTriangularCoords T) := MixedShimura2.AnalyticUniformization.Q.analyticOnNhd_of_differentiableOn3 _ _ (a.hMax2 g r).1 (w.holomorphic.comp (f := fun v i j => sym v i j)
      (fun v _ => (AnalyticAt.pi fun i => AnalyticAt.pi fun j => Siegel2.AnalyticUniformization.analyticAt_sym_apply analyticAt_id i j).differentiableAt.differentiableWithinAt)
      fun v h => h) _ (show sym (upperTriangularCoords T) ∈ siegelBlockMatrices g r by rw [Siegel2.AnalyticUniformization.sym_unsym_of_transpose_eq hT.1.1]; exact hT.1)
    have := A.comp_of_eq' (f := fun F => upperTriangularCoords (Matrix.of (t F)))
      (AnalyticAt.pi fun p => analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hESpec p.1.1) p.1.2) (congrArg upperTriangularCoords e)
    simp only [fun F => Siegel2.AnalyticUniformization.sym_unsym_of_transpose_eq (hyPolar F)] at this
    exact this.analyticWithinAt
  · rw [pow_zero, mul_one, e]
    exact congrArg f (ht T μ hT _ (isFrame_rightMul d h)).1
  · obtain ⟨s1, v⟩ := symmetric_translate_param a fiberPoint pb hT (neg_mem (show s ∈ S.G D ℂ 2 from u))
    refine (congrArg f (ht _ _ v _ (isFrame_modularAction (unipotent_preserves_lie u) (unipotent_det_ne_zero u) ((pt _).2 ⟨_, v⟩)
      (by rwa [mulVec_mulVec, unipotent_mul_neg u, one_mulVec]))).1).trans ?_
    rw [e, w.idx T hT.1 _ s1, traceCharacter, ← neg_neg (Matrix.trace _), ← character_dot_eq_neg_trace, dotProduct_neg, neg_neg]
  choose μ' e1 f1 using fun b : {b // IsAut2 D μ₀ b} => exists_preimage_isFrame_aut b.2 h
  choose T' h' using fun b => (pt _).1 (f1 b).1
  let z := fun b : {b // IsAut2 D μ₀ b} => b.1.map ofReal *ᵥ μ
  have hInvEntriesMem : ∀ i j, (fun b => b.1⁻¹ i j) ∈ S.RepresentationData z := fun i j => (idealUnit μ h.1).imp fun _ q => q.imp fun _ q b =>
    (le_add_of_nonneg_left (abs_nonneg _)).trans (q b.1 b.2 i j)
  have hAbsTauEntriesMem : ∀ i j, (fun b => |hcLe2 (tau2 (T' b)) i j|) ∈ S.RepresentationData z := fun i j => (S.finset_sum_mem2 z fun p => S.finset_sum_mem2 z fun q => mul_mem (hInvEntriesMem p q)
      (S.const_mem7 z (2 * I * μ q * ρ (Pi.single p 1) (e3 g r (.inl i)) (e3 g r (.inl j))).re)).imp fun _ q => q.imp fun _ q b => by
    have e2 : μ' b = local_rules b.1⁻¹ *ᵥ μ := by
      conv_rhs => rw [e1 b, mulVec_mulVec, ← complexify_mul, nonsing_inv_mul _ b.2.1.isUnit, productCoeff.complexify_one, one_mulVec]
    have hTauEntryEqSum : (hcLe2 (tau2 (T' b)) i j : ℂ) = ∑ p, ∑ q, (b.1⁻¹ p q : ℝ) *
        (2 * I * μ q * ρ (Pi.single p 1) (e3 g r (.inl i)) (e3 g r (.inl j))) := by
      have := congrFun (congrFun ((a.l.hMFourth g r _ (h' b).1).2.2.1.symm.trans (h' b).2) (e3 g r (.inl i))) (e3 g r (.inl j))
      rw [e2] at this
      refine Eq.trans (by simp [toSubmodule2, MixedShimura2.matrixBlock, local_rules]) (this.trans ?_)
      simp only [Matrix.smul_apply, growthRate, Fintype.linearCombination_apply, Matrix.sum_apply, mulVec, dotProduct, smul_eq_mul,
        Finset.sum_mul, Finset.mul_sum, local_rules, Matrix.map_apply]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    replace hTauEntryEqSum := congrArg re hTauEntryEqSum
    simp only [ofReal_re, re_sum, re_ofReal_mul] at hTauEntryEqSum
    rw [abs_abs, hTauEntryEqSum]
    exact q b
  obtain ⟨C₁, N₁, n1⟩ := symmInput g M
  obtain ⟨C₂, -, hConstBound⟩ := w.rowSchedule
  obtain ⟨C, N, q⟩ := mul_mem (mul_mem (S.const_mem7 z C₂) (pow_mem (S.mem_of_abs_le_mem z (f := fun b => ‖thetaConstantAtLevel M (tau2 (T' b))‖) (mul_mem (S.const_mem7 z C₁)
    (pow_mem (add_mem (one_mem _) (S.finset_sum_mem2 z fun i => S.finset_sum_mem2 z (hAbsTauEntriesMem i))) N₁)) fun b => (abs_norm _).trans_le (n1 _ (h' b).1.2)) k))
    (S.const_mem7 z ‖traceCharacter m (hSignSq T)‖)
  refine ⟨|C| * (1 + ‖μ‖) ^ N, N, fun b hb => ?_⟩
  have := hConstBound _ (h' ⟨b, hb⟩).1
  rw [MixedShimura2.ProjectiveTransfer.norm_tailWitt, ← tr b hb _ _ T (h' ⟨b, hb⟩) (by have := e1 ⟨b, hb⟩; rw [this] at hT; exact hT), ← MixedShimura2.ProjectiveTransfer.norm_tailWitt] at this
  refine (congrArg (‖f ·‖) (ht _ _ (h' ⟨b, hb⟩) _ (f1 _)).1).trans_le (this.trans ((le_abs_self _).trans ((q ⟨b, hb⟩).trans ?_)))
  rw [mul_assoc, ← mul_pow]
  have hEntrySumNonneg : 0 ≤ ∑ i, ∑ j, |b i j| := by positivity
  have hNormZLe : ‖z ⟨b, hb⟩‖ ≤ (∑ i, ∑ j, |b i j|) * ‖μ‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
    (norm_sum_le_of_le _ fun j _ => (norm_mul _ _).trans_le (mul_le_mul (Complex.norm_real _).le (norm_le_pi_norm μ j)
      (norm_nonneg _) (abs_nonneg (b i j)))).trans ((Finset.sum_mul _ _ _).ge.trans (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := fun i => ∑ j, |b i j|) (fun _ _ => by positivity) (Finset.mem_univ i)) (norm_nonneg _)))
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg μ]) N) (by positivity) (abs_nonneg C)
end

theorem finiteness_statement_holds (a : OptimalSubvarietyInputs) (fiberPoint : ScalarExtendedLieEmbedding) (periodPoints2 : DomainPointsHaveHermitianLifts) (transfer_of_domain_lifts : AutomorphismOrbitCompatibility) (periodBasisMatrix : AnalyticFrameCoordinates) (symmInput : PolynomialGrowthBound2) (aut : domainAutomorphismProperties) : hTwoLeC := by
  intro n g r 𝔲 D ρ T₀ μ₀ pb h₀ M c 𝒯 Γ G _ 𝒟 f hf
  classical
  obtain ⟨p0, pt⟩ := periodPoints2 n g r 𝔲 D ρ T₀ μ₀ pb h₀
  obtain ⟨-, B, t, -, hyPolar, ht⟩ := periodBasisMatrix n g r 𝔲 D ρ T₀ μ₀ pb h₀
  obtain ⟨k, m, d, w⟩ := scheme_bound_of_auxiliary_inputs a G 𝒟 hf
  obtain ⟨u, hUSpec, q, rfl⟩ := MixedShimura2.ProjectiveTransfer.exists_finsupp_decomposition w
  have inj : Set.InjOn (negativeTraceCharacter ρ) u.support := fun x b y b' => coordinates_injective_on_symm fiberPoint pb (q x b).1 (q y b').1
  have li := inj.leftInvOn_invFunOn
  choose! P hP using fun μ => (pt μ).1
  have un : ∀ T μ, IsSiegelLift ρ T μ → P μ = T := fun T μ h =>
    ((ht _ μ (hP μ ((pt μ).2 ⟨T, h⟩))).2.1 _ (ht T μ h).1).1.symm.trans ((ht T μ h).2.1 _ (ht T μ h).1).1
  refine ⟨fun μ => (∑ x ∈ u.support, u x) (P μ), ⟨0, u.support.image (negativeTraceCharacter ρ),
    fun χ F => u (Function.invFunOn (negativeTraceCharacter ρ) u.support χ) (Matrix.of (t F)), Finset.forall_mem_image.2 fun x b => ⟨?_,
      Finset.forall_mem_image.2 fun y b' v hVMem => ?_⟩, fun μ F h => ?_⟩, fun T μ h => congrArg _ (un T μ h)⟩
  · beta_reduce
    rw [li b]
    exact weighted_frame_form_of_theta_transport a fiberPoint pb symmInput hyPolar pt (fun T μ h => (ht T μ h).2.1) (transfer_of_domain_lifts n g r 𝔲 D ρ T₀ μ₀ pb h₀).2.2
      (fun μ h => ((aut n D μ₀ p0).2.1 μ h).2.2) (hUSpec x)
  · obtain ⟨S, hS, e⟩ := ((a.l.hML2 g r).2.2.1 𝔲 _).1 ((pb.u.2 v).1 hVMem)
    rw [coordinate_dot_eq_neg_trace, coordinate_dot_eq_neg_trace, e, lower_block_of_blockMatrix, (q x b).2 S hS, (q y b').2 S hS]
  · beta_reduce
    rw [Finset.sum_image inj, Finset.sum_apply, ((ht _ μ (hP μ h.1)).2.1 F h).1]
    exact Eq.congr_left (Finset.sum_congr rfl fun x b => by rw [li b])

end MixedShimura3.FinalAssembly.GateVarIndex
