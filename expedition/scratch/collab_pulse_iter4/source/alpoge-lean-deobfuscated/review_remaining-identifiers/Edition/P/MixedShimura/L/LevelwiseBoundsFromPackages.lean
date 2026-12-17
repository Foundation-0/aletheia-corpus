/- Reading edition
Derives levelwise statements from the input bundles, transfers bounds to large indices,
and shows a descended bound holds eventually along an increasing parameter.
-/

import P.Shimura.H.HeightBoundAssemblyStatements
import P.MixedShimura.F.FiniteThetaChartCoversAndMainImplications
import P.SpecialSubvarieties.O.OptimalBoundsFromPointAndSpecialBounds
import P.MixedShimura.B.BoundedIntegralBasesAndEquations

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.AnalyticUniformization
open Siegel2 Siegel2.AnalyticUniformization
theorem _root_.MixedCoordinateModels.exists_cover2 {level8 : ℕ} (r : JetIndex) (e : Ext) (go : growthFunctionExists level8) : finiteThetaChartCover level8 :=
  have hCMStatement : ThetaRatioClosureStatement := r.hCMStatement
  have hLink2 : CompatibilityData := r.hLink2 e.hJLeCube e.hOptimal
  have hPFirst : NonvanishingLocusConnected := r.hPFirst
  have hDerived8 : ThetaChartExistence := r.hDerived8 e.hL2 e.hOptimalInput e.hSymmetricInput e.hMFourth e.hMatrixInput e.hDim3 e.hMLeB2 e.hDepth8 hPFirst hCMStatement hLink2
  have hRootOfPow : TranscendenceStatement := r.hRootOfPow
  have hPAux4 : FiniteLiftFamily := r.hPAux4 e.hDim3 e.hDimAux2
  have hProjEmbed : RationalImageAndCanonicalHeightBound := r.hProjEmbed e.hEmbedInput
  have hPEmbedStep : InvariantFunctionDescends := r.hPEmbedStep e.hDim3 e.hEmbedInput hPAux4 hProjEmbed
  have hPHeight : AlgebraicDependenceStatement2 := r.hPHeight e.hPartitionAux4 e.exists_polynomial_family e.exists_analytic_local_inverse e.hStepInput3 e.hInput28 e.binaryField e.hPart6 hRootOfPow hPEmbedStep
  have hPReduction : LocalizedChartExtension := r.hPReduction
  have hPCount : DefiningPrimeExistence := r.hPCount e.hMonomialLiftAux e.exists_analytic_local_inverse e.binaryField
  have hRJoint : ThetaInverseGrowth := r.hRJoint e.hJointInput3 e.hJ2 e.hDim3
  have hJoinStep : LiftGrowthBound := r.hJoinStep e.hJ1 e.hJ2 e.hJLeCube e.hBlockInput
  have hRSymm : BoundedGrowthProperty := r.hRSymm e.hSymmetricInput hJoinStep
  have hCombined4 : AdmissibleAlgebraExistence := r.hCombined4 e.hOptimal hPFirst hLink2 hRJoint hRSymm hPHeight
  have hFinalStep : ThetaTransformation := r.hFinalStep e.hScaledBasis e.hStepOne e.hStepTwo e.hStepThree
  have hStage7 : DetNonvanishing := r.hStage7 e.hL2 e.hOptimalInput e.hSymmetricInput e.hDim3 e.hCountInput e.hOptimal e.hMLeB2 hLink2 hFinalStep
  have hAux : InvariantDiscriminantExistence := frame_existence_consequence e.hDim3 e.hCountInput e.hNPos7
  have hPDisc : ChartReindexing := r.hPDisc e.hNPos7 hPReduction
  finite_chart_cover_of_inputs go e.hOptimal e.hMLeB2 e.hAnalyticInput7 hLink2 hDerived8 hCombined4 hFinalStep hStage7 hAux hPDisc hPCount
end MixedShimura2.AnalyticUniformization
namespace MixedCoordinateModels
open MvPolynomial ZilberPink3 Filter
open Siegel2.FrobeniusProjectiveFiltration (HasPermutationExpansion)
variable {k : ℕ}
theorem level_statement_of_holds (l : MixedShimura2.auxiliaryForms) (h : ∀ g, holdsAtLevel k g (MixedShimura2.Special2.LieSizeBound g)) : lieSizeHeightBound k := fun g => holdsAtLevel.mono (h g) fun _ _ h r => (h r).imp fun _ h T k _ y p =>
  (h T k y p).elim fun N u => ⟨_, N, (MixedShimura2.Special2.normalizer_admissible_and_hull_le l MixedShimura2.Special2.isSymmSub_bot p.1).1, le_rfl, u⟩
theorem statement_of_large_index (h : HeightGapAlternative) (hk : 8 ≤ k) : UniformLevelExistenceCondition k := fun g M l r => by
  obtain ⟨c, -, h⟩ := h g M (l.mono hk le_rfl) r (GrowthBounds.E 95 M + (g + r)) ⟨Nat.le_add_right _ _, Nat.le_add_left _ _⟩
  refine ⟨c, fun A a => ⟨_, fun 𝔲 T T' k _ y y' s p p' => by
    simpa only [and_true, true_and] using h A a (_ + ⌈A⌉₊) (Nat.le_add_right _ _)
      ((Nat.le_ceil A).trans (Nat.cast_le.2 (Nat.le_add_left _ _))) 𝔲 T T' k y y' s p p'⟩⟩
theorem eventually_hasPermutationExpansion {σ : Type} (f : MvPolynomial σ ℤ) : ∀ᶠ b in atTop, HasPermutationExpansion f b (2 ^ b) := by
  have up : ∀ {P : ℕ → Prop}, (∀ᶠ b in atTop, P (b + 1)) → ∀ᶠ b in atTop, P b := fun h => by
    rwa [← map_add_atTop_eq_nat 1, eventually_map]
  induction f using MvPolynomial.induction_on with
  | C a =>
    filter_upwards [eventually_ge_atTop a.natAbs] with b hb t ρ h _
    have : |(a : ℝ)| ≤ 2 ^ b := by
      rw [← Int.cast_abs, ← Nat.cast_natAbs]; exact_mod_cast hb.trans Nat.lt_two_pow_self.le
    simpa using this.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h))
  | add p q hp hq =>
    refine up ?_
    filter_upwards [hp, hq] with b hp hq t ρ h u
    have : 0 ≤ (2 : ℝ) ^ b * ρ ^ b := by positivity
    rw [map_add, pow_succ, pow_succ]
    nlinarith [norm_add_le (aeval t p) (aeval t q), hp t ρ h u, hq t ρ h u]
  | mul_X p i hp =>
    refine up ?_
    filter_upwards [hp] with b hp t ρ h u
    have : 0 ≤ (2 : ℝ) ^ b * ρ ^ b := by positivity
    rw [map_mul, aeval_X, norm_mul, pow_succ, pow_succ]
    nlinarith [mul_le_mul (hp t ρ h u) (u i) (norm_nonneg _) this]
theorem eventually_descended_bound {g r M : ℕ} {𝔲 : MixedShimura2.Sub r} (D : MixedShimura2.AsympMonotone g r M 𝔲) : ∀ᶠ R in atTop, HasBoundedPresentation D R := by
  obtain ⟨N, h⟩ := MixedShimura2.ParabolicLieAlgebraBounds.exists_bounded_basis3 𝔲
  filter_upwards [eventually_ge_atTop (GrowthBounds.E 95 M), eventually_ge_atTop (g + r), eventually_ge_atTop D.n,
    eventually_all.2 fun i => eventually_ge_atTop (D.α i).degree, eventually_ge_atTop N] with R a b c d e
  exact ⟨⟨a, b⟩, c, d, h.trans (Submodule.span_mono fun _ ⟨a, B, b, c⟩ => ⟨a, B, fun i j => (b i j).trans (Nat.cast_le.2 e), c⟩)⟩
theorem hDistSwap (h : FiniteDegreeReductionBound) (hk : 7 ≤ k) : UniformFiberHeightBound k := fun g M l r 𝔲 D μ _ 𝒢 hG => by
  let e := Fintype.equivFin μ
  obtain ⟨R, hRSpec, le, hRFinal⟩ := ((eventually_descended_bound D).and ((eventually_ge_atTop (Fintype.card μ)).and
    ((eventually_all_finset 𝒢).2 fun F _ => eventually_hasPermutationExpansion (rename (Sum.map e id) F)))).exists
  refine ⟨GrowthBounds.E 30 R, fun k k₁ _ _ a V hV T hT y t a1 a2 a3 hIterTwoPow hIterAckFive hIterAckFour => ?_⟩
  have hVEq : V = StepFiber (MixedShimura2.siegelBlockMatrices g r) D.θ (rename (Sum.map e id) '' 𝒢) fun i => (a (e.symm i) : ℂ) := by
    refine hV.trans (Set.ext fun p => and_congr_right fun _ => ?_)
    have : Sum.elim (fun i => (a (e.symm i) : ℂ)) (D.θ p) ∘ Sum.map e id = Sum.elim (fun i => (a i : ℂ)) (D.θ p) :=
      funext fun i => by cases i <;> simp
    exact (Set.forall_mem_image.trans (forall₂_congr fun F _ => by rw [aeval_rename, this])).symm
  have hHeightEq : MixedShimura2.Special2.ht (a ∘ e.symm) = MixedShimura2.Special2.ht a := congrArg (· / _) (e.symm.sum_comp fun i => Height.logHeight₁ (a i))
  refine hHeightEq ▸ h g M (l.mono hk le_rfl) r 𝔲 D R hRSpec _ le _ ?_ k k₁ (a ∘ e.symm) T (hVEq ▸ hT) y t a1 a2 a3 hIterTwoPow (hVEq ▸ hIterAckFive) hIterAckFour
  rintro _ ⟨F, u, rfl⟩
  refine ⟨hRFinal F u, (hG F u).imp fun n w d hd => ?_⟩
  obtain ⟨v, rfl, hvNe⟩ := coeff_rename_ne_zero _ _ _ hd
  rw [← w hvNe, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
  exact Finsupp.sum_congr fun i _ => by cases i <;> rfl
end MixedCoordinateModels
