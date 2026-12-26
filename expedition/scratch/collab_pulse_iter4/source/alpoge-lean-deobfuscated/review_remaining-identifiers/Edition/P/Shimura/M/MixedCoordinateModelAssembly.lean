/- Reading edition
Proves the mixed coordinate model statement for a given parameter. It combines a lower
bound hypothesis with bundled Lie, analytic, theta-comparison and frame-coordinate inputs.
-/

import P.Shimura.M.MixedDomainCoordinateModelObligations
import P.PureShimura.T.ThetaProductModelAssembly

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace MixedShimura3.keyEstimate
open PureShimura2 MvPolynomial Finset
theorem _root_.MixedCoordinateModels.mixed_coordinate_statement_holds {level8 : ℕ} (lb : MixedCoordinateModels.OptimalSubvarietyHypotheses2 level8) (a : OptimalSubvarietyInputs) (x : LieAndAnalyticInputs) (wp : LinearGroup.thetaBaseProductProperty) (wz : LinearGroup.thetaClosedSetsProperty) (st : Siegel2.ModularAndThetaFormPowerComparison) (hSum8 : Siegel2.AnalyticUniformization.hLambdaBounds) (hMem8 : Siegel2.AnalyticUniformization.ThetaModerateGrowth) (coordForm : HermitianTransfer.AnalyticFrameCoordinates) :
    MixedCoordinateModels.ClosedPullbackFromCombinedDomain level8 := fun g M ⟨m0, l⟩ r 𝔲 𝒟 hData B κ _ θ 𝒯 b W c => by
  classical
  obtain ⟨_, _, G⟩ := lb.good g M ⟨m0, l⟩
  obtain ⟨Λ, k, n, H, t, ht, H0, w⟩ := LinearGroup.ResidueSubspaceFamily.exists_theta_product a.G.f.hSecondAux2 st a.G.f.hLocalLogApprox hSum8 hMem8 coordForm x.height_condition_of_subgroup_vanishing x.lv B.sum_single_mul_eq hData G.grading_rep
  obtain ⟨k', w'⟩ := LinearGroup.ThetaProductConstruction.exists_theta_base_of_base x.loc b m0 hData
  obtain ⟨_, w⟩ := wp _ _ _ _ B.levelPowerOperator_prod _ _ _ _ _ _ _ _ _ w w'
  obtain ⟨T, s, e⟩ := wz _ _ _ _ _ _ w W ⟨c.1, Set.Subset.antisymm (fun _ ⟨γ, u, v⟩ => c.2.le ⟨γ, ((x.lv _ 3).1 γ).2 ((((x.lv _ M).1 γ).1 u).imp_right
    fun o i j => (Int.natCast_dvd_natCast.2 hData).trans (o i j)), v⟩)
    fun z u => ⟨1, one_mem _, z, u, by simp [act2]⟩⟩
  have X : ∀ q ∈ B.X r, B.π (MixedShimura2.tau2 q.1) ∈ B.IsDirectSumDecomposition.X := fun q u => B.sum_single_mul_eq.2.2.2.2.1.1 u.1.2
  refine ⟨{f ∈ _ | ∀ q ∈ B.X r, B.flipFirstBlock q ∈ W → f q = 0}, Set.sep_subset _ _, Set.ext fun p => and_congr_right fun u =>
    ⟨fun v f o => o.2 p u v, fun v => e.ge ⟨(B.levelPowerOperator_prod.2.1 _ _).2 ⟨X p u, u.2⟩, fun f o => ?_⟩⟩⟩
  obtain ⟨d, P, hP, -, rfl⟩ := s o
  obtain ⟨γ, m, hGeneratorCondition, g1⟩ := 𝒟.gen p.1 u.1 (univ.image fun c => Finsupp.single (none, c) 1) (by
    simp [MixedShimura2.IsWeightCompatible, MixedShimura2.pairIndicator])
  choose j hj using fun c => g1 _ (mem_image_of_mem _ (mem_univ c))
  obtain ⟨i₀, i0⟩ := Function.ne_iff.1 (b.model.ne _ u.2)
  obtain ⟨a₀, a0⟩ := Function.ne_iff.1 (𝒟.model.ne _ u.1)
  have hThetaProdEq : ∀ q ∈ B.X r, ∀ c, ∏ l, 𝒟.θ q.1 (j c l) = Siegel2.thetaConstantAtLevel M (MixedShimura2.tau2 q.1) c * γ.prod fun k e => MixedShimura2.co M q.1 k ^ e := fun q u c => by
    rw [← (((a.b.hB1 g r).1 _ u.1).2.2.2 M (none, c)).2]
    exact (Finsupp.prod_finsetSum_index (fun _ => pow_zero _) fun _ => pow_add _).trans (by
      rw [← hj, Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ => pow_add _]; simp)
  have hScaledEval : ∀ q ∈ B.X r, (H (B.π (MixedShimura2.tau2 q.1)) ^ k') ^ d * eval (MixedDatum.stateAt 𝒟.θ θ q) (aeval (fun I : (Fin k' → Fin n → _) × (Fin k → κ) =>
      ((∏ i, ∏ l, ∏ o, .X (j (I.1 i l) o, i₀)) * ∏ i, .X (a₀, I.2 i) : MvPolynomial _ ℂ)) P) =
      ((((γ.prod fun k e => MixedShimura2.co M q.1 k ^ e) * θ q.2 i₀ ^ m) ^ n) ^ k' * 𝒟.θ q.1 a₀ ^ k) ^ d * eval (LinearGroup.stateAt B.e (fun x (I : Fin k' → Fin n → _) =>
        ∏ i, H x * ∏ l : Fin n, Siegel2.thetaConstantAtLevel M (t x) (I i l)) (fun x (I : Fin k → κ) => ∏ i, θ x (I i)) (B.flipFirstBlock q)) P := fun q u => by
    rw [show ∀ x G, eval x (aeval G P) = eval (fun I => eval x (G I)) P from fun _ _ => eval₂Hom_bind₁ _ _ _ _, ← eval_smul_of_is_homogeneous hP, ← eval_smul_of_is_homogeneous hP]
    refine congrArg (eval · P) (funext fun I => ?_)
    simp [MixedDatum.stateAt, LinearGroup.stateAt, MixedDatum.flipFirstBlock, LinearGroup.prob, prod_mul_distrib, hThetaProdEq q u, show (t fun i => B.π (MixedShimura2.tau2 q.1) i) = MixedShimura2.tau2 q.1 from ht _ u.1.2]
    ring
  generalize hQ : (aeval _ P : MvPolynomial (Fin 𝒟.n × κ) ℂ) = Q at hScaledEval
  have q0 : eval (MixedDatum.stateAt 𝒟.θ θ p) Q = 0 := v (fun q => eval (MixedDatum.stateAt 𝒟.θ θ q) Q) ⟨⟨_, Q, hQ ▸ hP.aeval _ fun I => (is_homogeneous_fin_prod fun _ => is_homogeneous_fin_prod fun _ =>
    is_homogeneous_fin_prod fun _ => isHomogeneous_X _ _).mul (is_homogeneous_fin_prod fun _ => isHomogeneous_X _ _), fun _ => trivial, rfl⟩, fun q u z => (mul_eq_zero.1
      ((hScaledEval q u).trans (mul_eq_zero_of_right _ ((e.le z).2 _ o)))).resolve_left (pow_ne_zero _ (pow_ne_zero _ (H0 _ (X q u))))⟩
  exact (mul_eq_zero.1 ((hScaledEval p u).symm.trans (mul_eq_zero_of_right _ q0))).resolve_left (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _
    (pow_ne_zero _ (mul_ne_zero (prod_ne_zero_iff.2 fun k v => pow_ne_zero _ (hGeneratorCondition k v)) (pow_ne_zero _ i0)))) (pow_ne_zero _ a0)))
end MixedShimura3.keyEstimate
end
