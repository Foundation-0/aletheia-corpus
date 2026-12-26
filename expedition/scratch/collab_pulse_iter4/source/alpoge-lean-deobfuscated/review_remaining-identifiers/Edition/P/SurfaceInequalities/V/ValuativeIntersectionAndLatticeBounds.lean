/- Reading edition
Defines a symmetric intersection pairing with positivity and degree conditions, local
leading coefficient data for lattices, and a quadratic inequality for their associated
divisors.
-/

import P.Arithmetic.S.SemistableReductionStepStatements
import P.Arithmetic.N.NodalReductionStatementCatalog
import P.Arithmetic.H.HeightInequalityFramework
import P.Arithmetic.V.VariantStatementsForWeightedFamilies
import P.SurfaceInequalities.A.AbstractSubmoduleIntersectionInequality

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory

open Module ValuedFunctionFields IntermediateField
open scoped NNReal Classical

structure GaloisBasis : Prop where
  saturated_of_lift_base : FunctionFieldInputs
  degreeSub : NormMeanDegreeAxioms
  model : ModelProperties
  form : MainInputs2
  taylorGaussNorm : GaussPointProperties
  treeData : GluingAndGenusBound.ScaledPointsAreResidueSettings
  tree : GluingAndGenusBound.GaussianRayModelExists
  conn : TransitivityStatement
  nodal : ImportedModelsCofinite
  stability_of_bounds : SplitModelsExist
  insert : SemistableReduction2.MidpointInsertionExists
  refined : SemistableReduction2.InsertionDegreeBookkeeping
  family : ExistsWeightedCopyFamily
  elimination4 : MainResults
  pairing : DerivationLiftProperty
  translate4 : DerivationNormBound
  logDeriv3 : DerivationValuationProperty
  extension10 : DeltaQuadraticGrowth
  positivity : HeightGrowthBounds
  height : Height.LocalHeightsExist
  sign : Height.HeightNonnegativity
  loc : LocalModelInputs
  connect : GluingAndGenusBound.GaussianModelTransitive
  approx : GluingAndGenusBound.SimultaneousValuationApproximation
  compat11 : GluingAndGenusBound.FrameDifferentOrder
  unitData2 : GluingAndGenusBound.CofinitePairGaussAgreement
  nodalData : GluingAndGenusBound.CofiniteGaussIntegrality
  nodalAux : GluingAndGenusBound.ClosureToolkitHolds
  baseCase2 : GluingAndGenusBound.GaussPointCriterion
  gaussPointsFinite : GluingAndGenusBound.GaussPointsFinite
  reduction15 : GluingAndGenusBound.SingleGaussOrthonormal
  reduction12 : GluingAndGenusBound.GaussNormProperties2
  wronskian_criterion_of_curve_laws : Statements3.WronskianCondition
  heightLower : Statements3.EventuallyOrthonormal
  heightUpper : Statements3.GenericUnitOnGauss
  heightSum4 : Height.LinearFormDegreeBounds
  heights2 : Height.SlopeBoundAxioms
  heightData3 : Height.LocalUnitSectionExists
  concentrationData : Conjugation.LaurentExpansionAxioms
  localData21 : Conjugation.ResidueAndSpecializationProperties
  finiteOrder : BooleanVertexApprox
  headStep : GluingAndGenusBound.PoleDegreeAdditive
  tail4 : GluingAndGenusBound.AlgebraicValuationExtension

def Scheme2 (K : Type) [Field K] : Type := {S : Finset K // ∃ s ∈ S, s ≠ 0}

abbrev RationalDivisor (K : Type) [Field K] : Type := Scheme2 K →₀ ℚ

variable {L Ω K F : Type} [Field L] [Field Ω] [Field K] [Field F] [Algebra L Ω] [Algebra Ω K] [Algebra Ω F]

def localSelection {ι : Type} [Fintype ι] (s : ι → K) : RationalDivisor K :=
  if h : ∃ a ∈ Finset.univ.image s, a ≠ 0 then Finsupp.single ⟨_, h⟩ 1 else 0

def RepresentsDivisorValuation (D : RationalDivisor K) (V : ValuationSubring K) (u : K) : Prop := ∃ (n : ℕ) (m : Scheme2 K →₀ ℤ), 0 < n ∧
  (∀ S, (m S : ℚ) = n * D S) ∧ V.valuation u ^ n = m.prod fun S k => S.1.sup V.valuation ^ k

variable (L Ω) in
def Over (V : ValuationSubring K) : Prop := ∀ c : L, mapConstant Ω c ∈ V

variable (L Ω) in
def Vojta (D : RationalDivisor K) : Prop := ∃ s : K, s ≠ 0 ∧ ∀ V, Over L Ω V → ∀ u, RepresentsDivisorValuation D V u → s / u ∈ V

variable (K) in
def eval2 (t : Ω) : RationalDivisor K := localSelection ![1, algebraMap Ω K t]

section PlaneCurveData

variable {ι : Type} [Fintype ι] (s : ι → F)

def low (P : Place5 Ω F) : ℤ := sInf {n | ∃ i, s i ≠ 0 ∧ P.order3 (s i) = n}

variable (Ω) in
def poleDivisor : Divisor2 Ω F := .ofFunctionOrZero fun P => -low s P

def localizationAt (P : Place5 Ω F) (b : Valuation Ω ℝ≥0) : ℝ≥0 := Finset.univ.sup fun i => b (P.val (s i / P.uniformizer5 ^ low s P))

variable (L) in
def negativeFirstMoment (t : Ω) (P : Place5 Ω F) : ℝ := -mean2 fun b : NormalizedPlace L t => size2 (localizationAt s P b.1)

def sectionGauge (n : ℕ) (b : Valuation Ω ℝ≥0) (φ : F) : ℝ≥0 := sInf {r | ∃ c : Ω, c ≠ 0 ∧ b c = r ∧
  ∀ V : ValuationSubring F, (∀ a, b a ≤ 1 → algebraMap Ω F a ∈ V) → ∃ i, ∃ a ∈ V, φ = c • (a * s i ^ n)}

end PlaneCurveData

variable (L) (t : Ω) (x : K) (B : RationalDivisor K →ₗ[ℚ] RationalDivisor K →ₗ[ℚ] ℝ)

structure FiberAndSectionEstimates [Algebra F K] (y : F) {ι : Type} [Fintype ι] (s : ι → F) : Prop where
  fibre : finrank Ω⟮y⟯ F * B (eval2 K t) (localSelection (algebraMap F K ∘ s)) = (poleDivisor Ω s).indexWeight
  final_consequence : ∀ (κ : Type) [Fintype κ] (s' : κ → F), s' ≠ 0 → ∃ Z : Finset (ι → L), 0 ∉ Z ∧ ∀ l : ι → L,
    (∀ z ∈ Z, l ⬝ᵥ z ≠ 0) → ∀ σ, σ = ∑ i, mapConstant Ω (l i) * s i → σ ≠ 0 ∧
      IsAdmissiblePlaceFunction (fun b : NormalizedPlace L t => size2 (sectionGauge s 1 b.1 σ)) ∧
      finrank Ω⟮y⟯ F * B (localSelection (algebraMap F K ∘ s')) (localSelection (algebraMap F K ∘ s)) =
        (principalDivisor Ω σ + poleDivisor Ω s).sum (fun P k => k * negativeFirstMoment L s' t P) +
          vectorDegree (fun b : NormalizedPlace L t => sectionGauge s 1 b.1) σ * (poleDivisor Ω s').indexWeight
  mul_le_of_pointwise_le : ∀ a : ℝ, (∀ P, a ≤ negativeFirstMoment L s t P) → ∀ D, Vojta L Ω D → a * B (eval2 K t) D ≤ B (localSelection (algebraMap F K ∘ s)) D
  volume : 0 < (poleDivisor Ω s).indexWeight → ∃ c : ℝ, ∀ n : ℕ, HasGaloisOrthonormalBasis (fun b : NormalizedPlace L t => sectionGauge s n b.1) (riemannRochSpace2 Ω (n • poleDivisor Ω s)) ∧
    avgLogCovolume (fun b : NormalizedPlace L t => sectionGauge s n b.1) (riemannRochSpace2 Ω (n • poleDivisor Ω s)) ≤
      n ^ 2 / 2 * (finrank Ω⟮y⟯ F * B (localSelection (algebraMap F K ∘ s)) (localSelection (algebraMap F K ∘ s))) + c * (n + 1)

structure IsIntersectionPairing : Prop where
  symm : ∀ D D', B D D' = B D' D
  hNonneg61 : ∀ (S : Scheme2 K) D, Vojta L Ω D → 0 ≤ B (Finsupp.single S 1) D
  saturated_of_lift_base : ∀ (F : Type) [Field F] [Algebra Ω F] [Algebra F K] [IsScalarTower Ω F K] [IsCurveFunctionField Ω F] (y : F),
    algebraMap F K y = x → ∀ (ι : Type) [Fintype ι] (s : ι → F), s ≠ 0 → FiberAndSectionEstimates L t B y s

section Bundle

variable {W : Type} [AddCommGroup W] [Module K W] {ρ : ℕ} (G : Finset W) (e : Basis (Fin ρ) K W)

def unitSubmodule (V : ValuationSubring K) : Submodule V W := Submodule.span V (G : Set W)

def IsLeadingCoordinate (V : ValuationSubring K) (i : Fin ρ) (u : K) : Prop :=
  ∃ w ∈ unitSubmodule G V, (∀ j, i < j → e.repr w j = 0) ∧ e.repr w i = u

variable (Ω)

def IsCompatible6 (M : Fin ρ → RationalDivisor K) : Prop := ∀ V, Over L Ω V → ∀ i u, RepresentsDivisorValuation (M i) V u → IsLeadingCoordinate G e V i u

def IsDominatingDivisorFamily (M : Fin ρ → RationalDivisor K) : Prop :=
  IsCompatible6 L Ω G e M ∧ ∀ V, Over L Ω V → ∀ i u u', RepresentsDivisorValuation (M i) V u → IsLeadingCoordinate G e V i u' → u' / u ∈ V

variable {Ω}

def HasUniformBoxBound (D : RationalDivisor K) : Prop := ∀ w : W, w ≠ 0 → ∀ m : ℕ, 0 < m → ∀ s : K, s ≠ 0 → ¬∀ V, Over L Ω V → ∃ c u : K,
  c ≠ 0 ∧ RepresentsDivisorValuation D V u ∧ (u / c) • w ∈ unitSubmodule G V ∧ s * c ^ m ∈ V ∧ s * c ^ m * algebraMap Ω K t ∈ V ∧ s * c ^ m * x ∈ V

end Bundle

def ForAllFieldTowers (p : ∀ (L Ω K : Type) [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K], Ω → K → Prop) :
    Prop := ∀ (L Ω K : Type) [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] (t : Ω) (x : K),
  FunctionFieldBase L t → FunctionFieldBase Ω x → p L Ω K t x

def IntersectionPairingExistence : Prop := ForAllFieldTowers fun L _ K _ _ _ _ _ t x => ∃ B : RationalDivisor K →ₗ[ℚ] RationalDivisor K →ₗ[ℚ] ℝ, IsIntersectionPairing L t x B

def LeadingDivisorExistence : Prop := ForAllFieldTowers fun L Ω K _ _ _ _ _ _ _ => ∀ (W : Type) [AddCommGroup W] [Module K W] (ρ : ℕ)
  (G : Finset W) (e : Basis (Fin ρ) K W), Submodule.span K (G : Set W) = ⊤ → ∃ M, IsDominatingDivisorFamily L Ω G e M

def LeadingDivisorQuadraticBound : Prop := ForAllFieldTowers fun L Ω K _ _ _ _ _ t x => ∀ B, IsIntersectionPairing L t x B → ∀ (W : Type) [AddCommGroup W]
  [Module K W] (ρ : ℕ) (G : Finset W) (e e' : Basis (Fin ρ) K W) (M M' : Fin ρ → RationalDivisor K) (D H : RationalDivisor K),
  IsDominatingDivisorFamily L Ω G e M → IsCompatible6 L Ω G e' M' → (∀ i, 0 ≤ B H (M' i - D)) → (∀ E, Vojta L Ω E → 0 ≤ B H E) → 0 < B H H →
  HasUniformBoxBound L t x G D → 3 * (∑ i, B (M i - D) (M i - D)) * B H H ≤ B H (∑ i, (M i - D)) ^ 2

end ArithmeticCore.BogomolovMiyaokaYauTheory
