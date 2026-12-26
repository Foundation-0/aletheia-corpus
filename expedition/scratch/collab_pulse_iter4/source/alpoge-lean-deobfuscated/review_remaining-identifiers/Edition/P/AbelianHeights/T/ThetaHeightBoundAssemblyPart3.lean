/- Reading edition
Combines the auxiliary parameter estimates with input hypotheses holding above a growth
function to prove a theta height discriminant bound, using a depth index and six iterated
growth applications.
-/

module
public import P.AbelianHeights.T.ThetaConeIngredientInterfaces
public import P.AbelianHeights.A.ArchimedeanBoundInterfaces
public import P.AbelianHeights.A.AtlasRelationAssembly

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
open ArithmeticCore.V.Vojta CyclotomicSpecialization

structure Inputs (M₁ : ℕ → ℕ) (M₂ M₃ : ℕ → ℕ → ℕ) (G : ℕ → ℕ) : Prop where
  jump_iterate_property : QuantitativeInputs G
  evalZero4 : CechVanishingBound G
  sections : growthCompatible G
  auxiliaryValue2 : V.Main7.ShiftedDimensionBounds G
  cones : AdmissibleConesExist G M₁
  frames : diagonalLogSumBoundWith M₂ fun g n M d => G (g + n + M) * d
  separates : HarmonicSeparation M₃
  harmonic : HarmonicHeightBound M₃ G
  hHeightIneq : DeterminantHeightCondition M₃ G

structure ThetaHeightReductionSteps : Prop where
  additionLawsExistIff : GrowthClosureProperties
  diagonal : diagonalThetaFactorization
  invertible : symmetricPencilNondegenerate
  volume : liftMetricVolumeBound
  form : FormPolynomialLift
  pointData4 : FormToPointReduction
  point : ConeMetricHeightReduction
  chain : pDerivationChainRule
  minor : primeAvoidsJacobianMinor
  jets : chainRuleImpliesExtension
  generators8 : discriminantDividesNumerator
  forms2 : extensionImpliesReduction
  projection : primalityImpliesLift
  levelZero : GradedHeightReduction
  sections : SectionsReduction
  kernel : ConeHeightReduction
  auxiliaryValue2 : liftRelativeHeightBound
  generic2 : liftGenericSequence
  step : ForwardStepReduction3
  all : chartsReduction
  evaluation : wittMorphismTransfer
  cechWittCarry_holds : cechWittCarry
  sectionFamily_exists : transferImpliesExistence
  shape : transferImpliesGrading
  change : atlasRelationsCompatible
  flat : carryImpliesConstantJet
  rank : atlasLinearIndependence
  rootData : atlasDataExists
  roots : columnExchangeOfGoodReduction
  positivity : SubstitutionHeightReduction
  sizeCheck : GradientRelationsLift
  sized : ConeDataSizedLift
  boxEstimatesHold_proof : BoxEstimatesHold
  stageBound2 : ModelFrameLift
  auxiliary : ColumnExchangeLift
  complex : ThetaConeTangentParametrization
  points : LeftBaseConditionReduction
  top : discriminantHeightBound3

def depthIndex (M₁ : ℕ → ℕ) (M₂ M₃ : ℕ → ℕ → ℕ) (g n : ℕ) : ℕ :=
  let N := goodConditionParameter (max g 2) n
  M₁ (max g 2) * (M₂ (max g 2) N * M₃ (max g 2) N * M₃ (max g 2) (auxDegree2 (max g 2) N))

theorem theta_height_bound_of_inputs (S : ThetaHeightReductionSteps) {M₁ : ℕ → ℕ} {M₂ M₃ : ℕ → ℕ → ℕ} {G : ℕ → ℕ} (hG : Good G)
    (h : HoldsAbove G (Inputs M₁ M₂ M₃)) :
    thetaHeightDiscriminantBound2 (depthIndex M₁ M₂ M₃) fun g n M d => jump2^[6] G (g + n + M + d) := by
  have good : ∀ i, Good (jump2^[i] G) := fun i => by
    induction i with
    | zero => exact hG
    | succ i ih => rw [Function.iterate_succ_apply']; exact (S.additionLawsExistIff _ ih).2.2.1
  have J : ∀ i j, IteratedLift 1 (jump2^[i] G) (jump2^[1 + j + i] G) := fun i j => by
    rw [Function.iterate_add_apply]; exact (S.additionLawsExistIff _ (good i)).2.2.2.2.2.2.2.2.2.1 1 j
  have L : ∀ i j, Lift (jump2^[i] G) (jump2^[1 + j + i] G) := fun i j =>
    ((S.additionLawsExistIff _ (good i)).2.2.2.2.2.2.2.2.2.2 0 _ (J i j)).1
  have I : ∀ i, Inputs M₁ M₂ M₃ (jump2^[i] G) := fun i =>
    h _ (by simpa using ((S.additionLawsExistIff _ hG).2.2.2.2.2.2.2.2.2.1 0 i).2)
  have A : ∀ i, IsAdmissibleGrowth (jump2^[i] G) := fun i => ⟨(I i).jump_iterate_property.1, (I i).jump_iterate_property.2.1, (I i).jump_iterate_property.2.2.1⟩
  have zero := S.levelZero (S.forms2 (S.jets S.chain) S.generators8) _ _ (L 1 0) (I 1).jump_iterate_property (I 1).sections
    (S.projection S.minor _ _ (J 0 0) (I 0).jump_iterate_property)
  have point := S.point _ _ (L 2 0) (S.volume _ _ (L 0 1)) (S.pointData4 _ _ (L 1 0) (S.form S.invertible _ _ (L 0 0)))
  have step := S.step _ _ (L 3 0) (I 3).jump_iterate_property point (S.kernel (S.sections S.chain) _ _ (L 2 0) (I 2).jump_iterate_property zero)
    (S.auxiliaryValue2 _ _ (L 0 2) (I 0).jump_iterate_property (I 0).auxiliaryValue2) (S.generic2 _ _ (L 0 2) (I 0).jump_iterate_property)
  have auxiliary := S.auxiliary S.rootData (existsAdmissibleRelations_of_parts (S.sectionFamily_exists S.evaluation) (S.shape S.evaluation) S.change
    (S.flat S.cechWittCarry_holds) S.rank) S.roots _ _ (L 1 3) (A 1) (S.stageBound2 _ _ (L 0 0) (A 0) (I 0).evalZero4)
  have points := S.points S.complex _ _ _ _ _ (L 1 3) (I 1).frames (I 1).hHeightIneq
    (S.positivity _ _ _ (L 0 0) (I 0).separates (I 0).harmonic (I 0).hHeightIneq)
  exact S.top S.diagonal S.boxEstimatesHold_proof _ _ _ _ (L 5 0) (fun g n hg => Nat.mul_pos (Nat.mul_pos ((I 0).frames g hg n).1
    ((I 0).separates g n hg).1) ((I 0).separates g _ hg).1) (I 5).cones (S.sizeCheck _ _ (L 0 4)) (S.sized _ _ (L 0 4))
    auxiliary points (S.all _ _ (J 4 0) step)

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
