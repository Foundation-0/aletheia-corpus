/- Reading edition
States the intermediate hypotheses for bounding arithmetic monodromy, including finite
index preimages of l-adic subgroups, congruence images modulo M³, trace and valuation
bounds, and a final assembly into a uniform level bound.
-/

import P.PureShimura.A.ArithmeticGroupCellStatements

set_option autoImplicit false
noncomputable section
namespace PureShimura2.PadicLevelBounds
open Matrix NumberField
open L (harm twistMatrix)
open Transfer4 (Lower2)
open E (ComplexSubfield)
open GeometricPointStabilizers (hScaledBound DegreeCompatible IsTrivialModOnSubspace GradingRep absoluteConstsBounded DerivationTools CommensuratesWithLevel IsAdmissibleIsogenyFamily IsSeparatedSet uniformLevelBound)
open SubdataAndModularForms (hMem8 hPolar)
open W (reindexRat realSquareMatrix)

def IsCompatibleLadic {D : Datum2} {Γ : Type} [Group Γ] (ρ : Γ → ℕ → SquareMatrix D.n ℤ) {l : ℕ} [Fact l.Prime] (ϱ : Γ →* padicGL D.n l) : Prop :=
  ∀ g, ϱ g ∈ ProductExpansionNormBounds D.L l ∧ ∀ N : ℕ, 0 < N → RationalPeriodMap (padicVal l) ‖(N : ℚ_[l])‖ ((ϱ g).1 - height_mul2 _ (ρ g N))
def TaggedLimitProperty : Prop := ∀ (D : Datum2) (Γ : Type) [Group Γ] ρ (l : ℕ) [Fact l.Prime] (v : Place2 l), DegreeCompatible D ρ → ∃ ϱ : Γ →* padicGL D.n l, IsCompatibleLadic ρ ϱ ∧
  ∀ g, padicGLToComplex v (ϱ g) ∈ congruenceSubgroup3 D.L v.toVal 1 ∧ ∀ U, (IsTrivialModOnSubspace U (ρ g) → ∀ a ∈ degreeBlock U, padicGLToComplex v (ϱ g) ∈ vecStabilizer a) ∧
    (IsModularlyIntertwined (ρ g) U U → ∀ a ∈ degreeBlock U, (padicGLToComplex v (ϱ g)).1 *ᵥ a ∈ degreeBlock U) ∧ ∀ (D' : Datum2) ρ' (rhoPrime : Γ →* padicGL D'.n l) β, IsCompatibleLadic ρ' rhoPrime →
      LinearGroup.congruentIntertwinerOn (ρ g) (ρ' g) U β β → ∀ a ∈ degreeBlock U, (padicGLToComplex v (rhoPrime g)).1 *ᵥ hMem8 β *ᵥ a = hMem8 β *ᵥ (padicGLToComplex v (ϱ g)).1 *ᵥ a
def absoluteGaloisGroup {D D' : Datum2} (i : Support2 D D') {Γ : Type} [Group Γ] (ρ : Γ → ℕ → SquareMatrix D.n ℤ) (ρ' : Γ → ℕ → SquareMatrix D'.n ℤ) : Prop := DegreeCompatible D ρ ∧
  ((∀ g, IsTrivialModOnSubspace i.𝔱 (ρ g)) ∨ (∀ g, IsTrivialModOnSubspace i.tPrime (ρ g)) ∨ (DegreeCompatible D' ρ' ∧
    ∀ g, IsModularlyIntertwined (ρ g) i.U i.U ∧ IsTrivialModOnSubspace (hScaledBound D i.U i.t) (ρ g) ∧ LinearGroup.congruentIntertwinerOn (ρ g) (ρ' g) i.U i.β i.β))
def galoisStabilizer {D D' : Datum2} {i : Support2 D D'} {c q : ℕ} {s : BoundedReductionData i c q} (τ : SeparationBoundData s) (l : pairConsistencyIndicator) : Subgroup (GL (Fin D.n) ℂ) :=
  G D.L ℂ ⊓ genericFiberMap (Set.range fun σ : ℂ ≃+* ℂ => i.e.map σ) ⊓ (⨅ a ∈ degreeBlock (hScaledBound D i.U i.t), vecStabilizer a) ⊓ filtrationApproxSubgroup D.L (τ.v l).toVal τ.h (τ.r l)
def BoundedIndexPreimageSubgroup : Prop := ForAllPeriodSetups fun C D _ i _ _ s => ∀ τ : SeparationBoundData s, ∀ l ∈ τ.𝓛, ∀ (Γ : Type) [Group Γ] ρ ρ' (ϱ : Γ →* padicGL D.n l), absoluteGaloisGroup i ρ ρ' →
  IsCompatibleLadic ρ ϱ → let Γ₁ := (galoisStabilizer τ l).comap ((padicGLToComplex (τ.v l)).comp ϱ); Γ₁.index ≠ 0 ∧ Γ₁.index ≤ C
def DeepCongruenceInPGroup : Prop := forAllGenerators fun _ D _ _ _ _ _ τ _ C _ q₁ κ => ∀ l ∈ τ.𝓛, ∀ k ∈ congruenceSubgroup3 D.L (padicVal l) (l.1 ^ (C * q₁.factorization l))⁻¹,
  padicGLToComplex (τ.v l) k ∈ galoisStabilizer τ l → ∀ k₁ ∈ G κ.D₁.L ℚ_[l], k₁.1 = κ.b.ext _ k.1 → k₁ ∈ κ.g.P l
def ModularImageFiniteIndex : Prop := ∀ C₃ : ℕ, forAllGenerators fun k D _ i _ _ _ τ _ _ _ q₁ κ => ∃ 𝒢, (∀ R : Finset _, ↑R ⊆ κ.g.CellAssignment →
    (∀ q ∈ κ.g.CellAssignment, ∃ q' ∈ R, q'⁻¹ * q ∈ κ.g.Γ.map std_properties) → CommensuratesWithLevel κ.g.Γ κ.M (κ.b.translateWitt R) 𝒢) ∧
  ∀ (Γ : Type) [Group Γ] ρ, DegreeCompatible D ρ → (∀ l ∈ τ.𝓛, ∀ ϱ : Γ →* padicGL D.n l, IsCompatibleLadic ρ ϱ →
      let Γ₁ := (galoisStabilizer τ l).comap ((padicGLToComplex (τ.v l)).comp ϱ); Γ₁.index ≠ 0 ∧ Γ₁.index ≤ C₃) → ∃ Γ₁ : Subgroup Γ, Γ₁.index ≠ 0 ∧
    Γ₁.index ≤ (q₁ * i.N.divisors.card) ^ k ∧ ∀ g ∈ Γ₁, (ρ g (κ.M ^ 3)).map (Int.cast : ℤ → ZMod (κ.M ^ 3)) ∈ 𝒢
def AdmissibleFamilyFromBasis : Prop := ForAllLatticeBases fun {_ D₁ _ _ q} b => ∀ Γ (M n : ℕ) (R : Finset (FiniteGrowthAlgebra D₁.n)) (X : ℝ), D₁.n ≤ n → GradingRep D₁ Γ M →
  (∀ a ∈ R, a ∈ Q D₁ ∧ Lower2 M a.1) → 2 ≤ X → q ≤ X → Real.log M ≤ X → Real.log R.card ≤ X → IsAdmissibleIsogenyFamily Γ M (b.translateWitt R) n X

def weightedProductSum (D : Datum2) (x : Vec2 D.n ℝ) (g : FiniteGrowthAlgebra D.n) : ℝ := (twistMatrix D.L x * realSquareMatrix g⁻¹.1 * twistMatrix D.L x * realSquareMatrix g.1).trace
def transcendentalRatioDiscVariation : Prop := ∀ (D : Datum2) (g : FiniteGrowthAlgebra D.n) (π π₀ θ : SquareMatrix D.n ℂ), ∀ x ∈ D.X, harm D.L g.1 → θ = (twistMatrix D.L x).map (↑) →
  (∀ a ∈ [π, π₀], a * a = a ∧ aᴴ * killingMatrix2 D.L ℂ = killingMatrix2 D.L ℂ * a ∧ (θ * a = a ∨ θ * a = -a)) →
  let ξ := (π * hMem8 g.1 * π₀ * hMem8 g⁻¹.1).trace; ‖ξ‖ ≤ weightedProductSum D x g ∧ (ξ = 0 → π * hMem8 g.1 * π₀ = 0)
def ThetaAnalyticContinuation : Prop := ∀ n, ∃ c : ℕ, ∀ D : Datum2, D.n ≤ n → ∀ y ∈ D.X, ∀ g : FiniteGrowthAlgebra D.n, D.Hom D g.1 →
  (hPolar D y (reindexRat g.1 y - y) ≤ 1 → ∀ j ≤ n, weightedProductSum D y (g ^ j) ≤ c) ∧ ∀ Z : ℕ, g ∈ (D.level2 3).map std_properties →
    (Z + (killingMatrix2 D.L ℤ).det.natAbs + 2) ^ c * hPolar D y (reindexRat g.1 y - y) < 1 → ∃ a, IsNilpotent (ad D.L ℚ (matrixCentralizer a)) ∧
      ad D.L ℚ (matrixCentralizer a) ∈ Submodule.span ℚ {A | ∃ j ≤ n, A = (g ^ j).1} ∧ Z * hPolar D y (countable_algebraicClosure_rat (matrixCentralizer a)) < 1 ∧ (a = 0 → g = 1)
section
variable {D D' : Datum2} {i : Support2 D D'} {c q c₁ C C' q₁ : ℕ} {s : BoundedReductionData i c q} {τ : SeparationBoundData s} (κ : LiftedCellData τ c₁ C C' q₁)
def LiftedCellData.x' : Vec2 κ.D₁.n ℝ := reindexRat (height_mul2 ℚ κ.b.ι) i.x'
def LiftedCellData.HasLocalCellControl (q₂ : ℕ) (a : FiniteGrowthAlgebra κ.D₁.n) : Prop := a ∈ Q κ.D₁ ∧ 0 < q₂ ∧ ∀ l : pairConsistencyIndicator, (l ∉ τ.𝓛 → Control (padicVal l) ‖(q₂ : ℚ_[l])‖⁻¹ (shiftedCoordEval l a)) ∧
  (l ∈ τ.𝓛 → ∃ k ∈ κ.g.P l, (k * κ.g.t l)⁻¹ * shiftedCoordEval l a ∈ κ.g.K' l)
def LiftedCellData.AnnihilatesBlocks (A : SquareMatrix κ.D₁.n ℚ) : Prop := ∀ j, ad D.L ℂ (s.R'.z j) * i.e ≠ 0 → ∀ a ∈ degreeBlock i.tPrime,
  (s.R'.π j * κ.b.J' * hMem8 A * κ.b.J) *ᵥ a = 0
end
def TraceProjectionValuationBound : Prop := forAllGenerators fun k D _ i _ _ s τ _ _ _ q₁ κ => ∀ q₂ a a', κ.HasLocalCellControl q₂ a → κ.HasLocalCellControl q₂ a' → ∀ j, s.R'.z j ∈ lo D.L (-τ.hw) (-1) →
  ∀ l ∈ τ.𝓛, ∀ σ : ℂ ≃+* ℂ, let ξ := (τ.v l).ν (σ (s.R'.π j * κ.b.J' * hMem8 (a * a'⁻¹).1 * κ.b.J * (1 - ∑ j, s.R'.π j) * κ.b.J' *
      hMem8 (a * a'⁻¹)⁻¹.1 * κ.b.J).trace * q₁ ^ k)
    ξ ≤ l.1 ^ (8 * τ.a l) ∧ ((¬ ∃ ρ, (τ.v l).IsProductDecomp ρ ∧ IsRelated2 i.F σ ρ) → ξ ≤ 1 ∧
      (IsRelated2 (s.L ⊔ s.L') σ (.refl ℂ) → ξ ≤ max (τ.r l) (l.1 ^ τ.a l)⁻¹))
def BlockAnnihilationCriterion : Prop := forAllGenerators fun k _ _ i c _ _ τ _ _ _ q₁ κ => 20 * c ^ 6 ≤ Module.finrank ℚ i.F → ∀ (q₂ H : ℕ) a a', κ.HasLocalCellControl q₂ a → κ.HasLocalCellControl q₂ a' →
  weightedProductSum κ.D₁ κ.x' (a * a'⁻¹) ≤ H → (q₁ + q₂ + H) ^ k < τ.N → κ.AnnihilatesBlocks (a * a'⁻¹).1
def BoundedSubdatumReduction : Prop := forAllGenerators fun k _ _ i _ _ _ _ _ _ _ _ κ => ∀ N : ℕ, 0 < N →
  {A | ∃ d ∈ Q κ.D₁, Lower2 N d.1 ∧ κ.AnnihilatesBlocks d.1 ∧ A = hMem8 d⁻¹.1 * κ.b.J * i.e}.encard ≤ ((2 * N.divisors.card) ^ k : ℕ)
def FrobeniusProjectiveFiltration : Prop := forAllGenerators fun k _ _ _ _ _ _ _ _ _ _ q₁ κ => ∀ (q₂ : ℕ) a y y', κ.HasLocalCellControl q₂ a → y' = a.1 *ᵥ matrixCentralizer y →
  IsNilpotent (ad κ.D₁.L ℚ y') → κ.AnnihilatesBlocks (ad κ.D₁.L ℚ y') → (q₁ + q₂) ^ k * hPolar κ.D₁ κ.x' (countable_algebraicClosure_rat y') < 1 → y = 0
def ModelTransitionBounds : Prop := forAllGenerators fun k _ _ i c _ _ τ _ _ _ q₁ κ => 20 * c ^ 6 ≤ Module.finrank ℚ i.F → ∀ (E Z r : ℕ) (R R' : Finset _), R' ⊆ R →
  κ.g.SeparatedByPoints R' → (q₁ + E) ^ k < τ.N → (q₁ + E) ^ k ≤ Z → r * ((q₁ + E) * i.N.divisors.card) ^ k ≤ R'.card →
  DerivationTools κ.g.Γ κ.M (κ.b.translateWitt R) i.p i.p' E Z r i.x'
def levelBoundFromInputs : Prop := ∀ S, SubdataAndModularForms.ModelProjectiveEmbeddingBounds S → boundedAbelianFrameLift → conductorBoundStatement → liftedCellExistsStatement → cellCountingStatement → cellOrbitBoundStatement → AdmissibleFamilyFromBasis → BoundedIndexPreimageSubgroup → ModularImageFiniteIndex → ModelTransitionBounds → divisorCountBounds → uniformLevelBound
end PureShimura2.PadicLevelBounds
