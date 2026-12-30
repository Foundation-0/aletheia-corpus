import ZilberPink.Siegel.HeightBound.GeometricStatements
set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.SiegelHeightBound
open Matrix Complex Filter Topology Metric
open SiegelZilberPink.AxSchanuelOnArc (NN SymmetricCoordinateSpace sym upperTriangleCoords HS actV SiegelComplexStructureOfCoords spR AdR Fib Tot actF IsCov UpperHalfPlaneSet₃ kap Normal)
open MvPolynomial (eval)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def MaximumPrincipleEstimate : Prop := ∀ (F : ℂ → ℂ) (c : ℂ) (R M : ℝ), 0 < R → DifferentiableOn ℂ F (ball c R) →
  (∀ t ∈ closedBall c (R / 2), ‖F t‖ ≤ M) →
  (∀ m, (∀ t ∈ closedBall c (R / 18), ‖F t‖ ≤ m) → ∀ t ∈ closedBall c (R / 6), ‖F t‖ ^ 2 ≤ m * M) ∧
  ∀ Z : Finset ℂ, (∀ z ∈ Z, z ∈ closedBall c (R / 18) ∧ F z = 0) →
    ∀ t ∈ closedBall c (R / 18), ‖F t‖ ≤ M * (1 / 4) ^ Z.card
def VanishingPropagationAlongChain : Prop := ∀ (g k n : ℕ) (a b : El g) (f : SymmetricCoordinateSpace g → ℂ) (M : ℝ) (Z : Finset ℂ), a.ok → Differentiable ℂ f →
  Steps Adj k a b → (∀ w ∈ HS g, Eqv (3 * 2 ^ k) (sym (a.β a.c)) (sym w) → ‖f w‖ ≤ M) →
  (∀ z ∈ Z, z ∈ closedBall a.c (a.R / 18) ∧ f (a.β z) = 0) → n * 2 ^ k ≤ Z.card →
    ∀ t ∈ closedBall b.c (b.R / 18), ‖f (b.β t)‖ ≤ M * (1 / 4) ^ n ∧ Eqv (3 * 2 ^ k) (sym (a.β a.c)) (sym (b.β t))
def PropagationOfParts : Prop := HarnackDiscSiegel → HodgeFormComparison → ChainLengthBound → MaximumPrincipleEstimate → VanishingPropagationAlongChain
def pl3 {A : Type} [Ring A] [Algebra ℂ A] (a : A) : A := a * (a - (2 * I) • 1) * (a - (4 * I) • 1)
def OperatorEigenFiltration : Prop := ∃ r₀ r₁ : ℂ, ∀ (A : Type) [Ring A] [Algebra ℂ A] (a b : A), b * (b ^ 2 + 4) * (b ^ 2 + 16) = 0 →
  b * (a - b) - (a - b) * b = (2 * I) • (a - b) → pl3 a = pl3 a * (r₀ • 1 + r₁ • b) * pl3 b
def HolomorphicHodgeEquation : Prop := ∀ g, ∃ c : ℕ, ∀ y : MatrixTensorSquare₂ g ℝ, ∃ F : SymmetricCoordinateSpace g → MatrixTensorSquare₂ g ℂ, (∀ p q, Differentiable ℂ fun w => F w p q) ∧
  ∀ w ∈ HS g, (AdTensorDifference (SiegelComplexStructureOfCoords w) (SiegelComplexStructureOfCoords w) y = 0 → F w = 0) ∧ ∀ B μ : ℝ, 2 ≤ B → Bd B (SiegelComplexStructureOfCoords w) →
    (Bd μ y → Bd (B ^ c * μ) (F w)) ∧ (Bd μ (F w) → Bd (B ^ c * μ) ((AdTensorDifference (SiegelComplexStructureOfCoords w) (SiegelComplexStructureOfCoords w) ^ 2) y))
def HolomorphicHodgeEquationOfParts : Prop := L1 → HodgeFormComparison → AdjointTensorIdentities → OperatorEigenFiltration → HolomorphicHodgeEquation
def PigeonholeProjectorStep : Prop := ∀ g c₀, ∃ c : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* Sp g) 𝒯 A a τ₀ (Y Z : ℝ),
  Gd c₀ ρ 𝒯 A a τ₀ Y → Bd (Real.exp Y) (cx (τ₀ false)) → Y ≤ Z → ∃ (v : MatrixTensorSquare₂ g ℤ) (P : Finset ℂ),
    Real.exp Z ≤ P.card ∧ Bd (Real.exp (Z ^ c)) v ∧ ∀ t ∈ P, t ∈ closedBall a.c (a.R / 18) ∧
      ∃ τ ∈ 𝒯, τ false = sym (a.β t) ∧ ∃ 𝔥 N, Adm' 𝔥 (τ false) ∧ IsProj 𝔥 N v ∧ (N : ℝ) ≤ Z ^ c
def PigeonholeProjectorOfParts : Prop := L5 → SpecialDomainsAdmissible → HarnackDiscSiegel → HodgeFormComparison → TensorProjectorBound → PigeonholeProjectorStep
def OrbitSpanProjectorStep : Prop := ∀ g, ∃ c : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* Sp g) 𝒯 (A : Set G) (B η : ℝ) (v : MatrixTensorSquare₂ g ℤ),
  Fam ρ 𝒯 → Submonoid.closure A = ⊤ → 2 ≤ B → GeneratorsBounded (ρ false) A B → Bd B v → ∀ τ ∈ 𝒯, Bd B (cx (τ false)) →
  AdTensorDifference (cx (τ false)) (cx (τ false)) (tR v) = 0 → η * B ^ c ≤ 1 → (∀ γ, Word A c γ →
    Bd η ((AdTensorDifference (cx (act (ρ false γ).1 (τ false))) (cx (act (ρ false γ).1 (τ false))) ^ 2) (tR v))) →
  ∀ τ' ∈ 𝒯, AdTensorDifference (cx (τ' false)) (cx (τ' false)) (tR v) = 0
def OrbitSpanProjectorOfParts : Prop := L1 → L2 → GramLeftInverseBound → AdjointTensorIdentities → OrbitSpanShortBasis → CommutingComplexStructuresLimit → OrbitSpanProjectorStep
def AdmissibleAlgebraBound : Prop := ∀ g c₀, ∃ c : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* Sp g) 𝒯 A a τ₀ (Y : ℝ),
  Gd c₀ ρ 𝒯 A a τ₀ Y → Bd (Real.exp Y) (cx (τ₀ false)) → ∃ τ ∈ 𝒯, ∃ (𝔥 : Lie g) (N : ℕ), Adm' 𝔥 (τ false) ∧
    Den (𝔥 : Set (Mat g ℚ)) N ∧ (N : ℝ) ≤ Y ^ c ∧ ∀ τ' ∈ 𝒯, Nor 𝔥 (τ' false)
def AdmissibleAlgebraOfParts : Prop := AxSchanuelOnArc.J2 → L4 → SpecialDomainsAdmissible → HodgeFormComparison → ChainLengthBound → TensorProjectorBound → VanishingPropagationAlongChain → HolomorphicHodgeEquation → PigeonholeProjectorStep → OrbitSpanProjectorStep → AdmissibleAlgebraBound
def mv (α : Bool → Sp g) (τ : Bool → Pt g) : Bool → Pt g := fun j => act (α j).1 (τ j)
def ChangeOfFrame : Prop := ∀ g, (∀ c₀ (G : Type) [Group G] (ρ : Bool → G →* Sp g) 𝒯 A a τ₀ (Y : ℝ) (α : Bool → Sp g),
    Gd c₀ ρ 𝒯 A a τ₀ Y → Gd c₀ (fun j => conjugateHom₂ (α j) (ρ j)) (mv α '' 𝒯) A (a.map (actV (α false))) (mv α τ₀) (Y + 1)) ∧
  ∀ (α : Sp g), ∀ τ ∈ siegel g, (∀ Y, Small (act α.1 τ) Y → Small τ Y) ∧
    ∀ 𝔥, Adm' 𝔥 τ → ∃ 𝔥', IsConjugateLieAlgebra (toQ α.1) 𝔥 𝔥' ∧ Adm' 𝔥' (act α.1 τ)
def ChangeOfFrameOfParts : Prop := AxSchanuelOnArc.J2 → AxSchanuelOnArc.J3 → L2 → LieTransportOfStructure → ChainOperations → HodgeFormComparison → ChainLengthBound → AdjointTensorIdentities → ChangeOfFrame
def OneBranchFirstType : Prop := ∀ g c₀, ∃ c : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* Sp g) 𝒯 A a τ₀ (Y : ℝ) (α κ : Sp g) b 𝔥 N v
  (K : ℕ), Gd c₀ ρ 𝒯 A a τ₀ Y → Bd (Real.exp Y) (cx (act α.1 (τ₀ false))) → ∀ s ∈ 𝒯, Adm' 𝔥 (s false) →
  IsProj 𝔥 N v → (N : ℝ) ≤ Real.exp Y → b ∈ siegel g → (fun j => cond j (act κ.1 b) b) ∈ closure 𝒯 →
  Eqv (Real.exp Y) (τ₀ false) b → Eqv (Real.exp Y) (τ₀ true) (act κ.1 b) → s true ≠ act κ.1 (s false) →
  Small (s false) (Y ^ c) ∨ ∃ Nb : ℕ, 0 < Nb ∧ (Nb : ℝ) ≤ Real.exp ((Y + K) ^ c) ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ Nb →
    ∀ v' : MatrixTensorSquare₂ g ℤ, Frac K c fun γ =>
      DvdEntries l (AdjointTensor (ρ true γ * κ * (ρ false γ)⁻¹) * v - v' * AdjointTensor (ρ true γ * κ * (ρ false γ)⁻¹))
def OneBranchFirstTypeOfParts : Prop := L2 → SpecialDomainsAdmissible → HodgeFormComparison → AdjointTensorIdentities → OrbitSpanShortBasis → TensorProjectorBound → GeneralPositionModPrime → CommutingComplexStructuresLimit → R1 → NormaliserIdealBound → AdmissibleAlgebraBound → ChangeOfFrame → OneBranchFirstType
def OneBranchSecondType : Prop := ∀ g c₀, ∃ c : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* Sp g) 𝒯 A a τ₀ (Y : ℝ) (α : Sp g) (T : G) 𝔥 N v
  (K : ℕ), Gd c₀ ρ 𝒯 A a τ₀ Y → Bd (Real.exp Y) (cx (act α.1 (τ₀ false))) → ∀ s ∈ 𝒯, Adm' 𝔥 (s false) →
  IsProj 𝔥 N v → (N : ℝ) ≤ Real.exp Y → Eqv (Real.exp Y) (τ₀ false) (act (ρ false T).1 (τ₀ false)) → ρ false T ≠ 1 →
  ((ρ false T).1 - 1) * ((ρ false T).1 - 1) = 0 → IsSymplecticLie ((ρ false T).1 - 1) →
  Small (s false) (Y ^ c) ∨ ∃ Nb : ℕ, 0 < Nb ∧ (Nb : ℝ) ≤ Real.exp ((Y + K) ^ c) ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ Nb →
    Frac K c fun γ => DvdEntries l (adT ((ρ false (γ * T * γ⁻¹)).1 - 1) * v - v * adT ((ρ false (γ * T * γ⁻¹)).1 - 1))
def OneBranchSecondTypeOfParts : Prop := L2 → SpecialDomainsAdmissible → HodgeFormComparison → AdjointTensorIdentities → OrbitSpanShortBasis → TensorProjectorBound → GeneralPositionModPrime → R2 → NormaliserIdealBound → AdmissibleAlgebraBound → ChangeOfFrame → OneBranchSecondType
def GeometricBoundOfParts : Prop := AxSchanuelOnArc.J2 → DoublingSiegelSpace → ShortMonodromy → OneBranchFirstType → OneBranchSecondType → SmallIdealOrFewTranslates

theorem shortMonodromy_of_parts (j1 : AxSchanuelOnArc.J1) (j2 : AxSchanuelOnArc.J2) (j3 : AxSchanuelOnArc.J3) (c2o : AxSchanuelOnArc.C2o) (c2b : AxSchanuelOnArc.C2b) (c2d : AxSchanuelOnArc.C2d) (c2e : AxSchanuelOnArc.C2e)
    (db2 : DoublingSiegelSpace) (fam : FamilyOfPairsTensor) (stp : ChainOperations) (ha2 : HarnackDiscSiegel) (eq1 : HodgeFormComparison) (ch : ChainLengthBound)
    (uniq : LiftUniqueness) (lift : LiftExistenceOfParts) (hl : CoveringHomotopyLifting) (push : RetractionOffPunctures) (move : MoveOfParts) (disc : DiscriminantOnLine) (root : RootsInDiscs)
    (zla : ZLa_of) (zlb : ZLb) (zlc : ZLc_of) (zl : ZariskiLefschetzLineOfParts) (seg : SegmentChainBound) (two : TwoSegmentChainOfParts) (sm : SvarcMilnorGeneratorsOfParts) (sh1 : LocalLiftsOnDiscsOfParts)
    (short : ShortGeneratorsOfParts) (ha3 : HarnackHalfPlaneSiegelOfParts) (uni : UnipotentOfLinearGrowth) (per : PeriodicCuspGrowthOfParts) (mon1 : LocalMonodromyOfParts) (br : BranchPeriodicityOfParts) (near : NearbyOfParts)
    (sep : IntegerRootSeparation) (res : LineRestrictionSize) (bp1 : NonvanishingNearHyperplane) (ind : ExistsAlgIndependentPointNear) (bp : BasePointChoiceOfParts) (tpm : ShortMonodromyOfParts) : ShortMonodromy :=
  have _ := j1
  have mo := move hl push
  tpm j2 j3 c2b stp (zl j3 c2d (zla c2o disc root mo) zlb (zlc hl disc))
    (short j2 c2d stp mo (two stp seg) (sm stp) (sh1 j2 j3 uniq (lift c2e))) eq1 ch
    (mon1 j2 j3 eq1 (ha3 ha2 eq1) uni (per ha2 eq1)) (br j2 j3 c2e uniq) (near j2 j3 ha2 eq1) ind
    (bp disc sep res bp1) db2 fam

theorem geometricBound_of_parts (l1 : L1) (l2 : L2) (l3 : L3) (l4 : L4) (l5 : L5) (l9 : L9) (l10 : TightHullExists) (l11 : SpecialDomainsAdmissible) (l12 : LieTransportOfStructure) (idl : IdealDenominatorBound)
    (j2 : AxSchanuelOnArc.J2) (j3 : AxSchanuelOnArc.J3) (db2 : DoublingSiegelSpace) (tpm : ShortMonodromy) (stp : ChainOperations) (ha2 : HarnackDiscSiegel) (eq1 : HodgeFormComparison) (ch : ChainLengthBound)
    (esc : EscapeFromSubvariety) (irr : OrbitIrreducibility) (pos : OrbitGeneralPositionOfParts) (gram : GramLeftInverseBound) (gp : GeneralPositionModPrimeOfParts) (t1 : AdjointTensorIdentities) (spn : WordSpanOfParts) (cong : CongruentFormsTraceBound)
    (t2 : TensorPosDefFormOfParts) (t3 : TensorProjectorBoundOfParts) (tensorCommutatorBoundOfParts_holds : TensorCommutatorBoundOfParts) (fcl : CommutingStructuresOfParts) (r1 : R1_of) (r2 : R2_of) (en : NormaliserIdealBoundOfParts) (tc : MaximumPrincipleEstimate)
    (prop : PropagationOfParts) (ops : OperatorEigenFiltration) (fh : HolomorphicHodgeEquationOfParts) (gn1 : PigeonholeProjectorOfParts) (gn2 : OrbitSpanProjectorOfParts) (gn : AdmissibleAlgebraOfParts) (gmv : ChangeOfFrameOfParts)
    (one1 : OneBranchFirstTypeOfParts) (one2 : OneBranchSecondTypeOfParts) (geo : GeometricBoundOfParts) : SmallIdealOrFewTranslates :=
  have s := spn t1
  have t2' := t2 l1 t1
  have t3' := t3 l1 l3 l4 l5 t1 t2'
  have cg := tensorCommutatorBoundOfParts_holds cong t2' t3'
  have fc := fcl l1 l2 t1
  have gp' := gp (pos esc irr) gram
  have e := en l1 l2 l3 l4 l5 l9 l10 l11 l12 idl
  have n := gn j2 l4 l11 eq1 ch t3' (prop ha2 eq1 ch tc) (fh l1 eq1 t1 ops) (gn1 l5 l11 ha2 eq1 t3')
    (gn2 l1 l2 gram t1 s fc)
  have m := gmv j2 j3 l2 l12 stp eq1 ch t1
  geo j2 db2 tpm (one1 l2 l11 eq1 t1 s t3' gp' fc (r1 l1 t1 s t3' cg fc) e n m)
    (one2 l2 l11 eq1 t1 s t3' gp' (r2 l1 t1 s t3' cg) e n m)
end SiegelZilberPink.SiegelHeightBound
