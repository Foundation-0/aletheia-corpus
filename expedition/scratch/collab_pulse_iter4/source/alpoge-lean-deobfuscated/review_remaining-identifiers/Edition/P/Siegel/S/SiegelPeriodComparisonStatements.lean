/- Reading edition
States, as propositions, the comparison and reduction steps for analytic maps into Siegel
space. These include a Harnack inequality, disc distortion bounds, cusp limits of periodic
maps, block-diagonal embeddings and lattice stabilization, with a final assembly.
-/

import P.Siegel.M.MonodromyConnectivityStatements
set_option autoImplicit false
noncomputable section
namespace Siegel2.uniformHeightOrSubspace
open Matrix Complex Filter Topology Metric
open Siegel2.AnalyticUniformization (hNLeMul3 Point3 sym upperTriangularCoords heightSubmodule act5 imagPartMatrix repMatrix conjAction3 StepFiber ParameterFiberPair actFiber IsEquivariantSheetCover upperHalf ackermannBound2 IsCommutatorStable)
open MvPolynomial (eval)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
def quadraticForm3 (τ : CoordinateFamily g) (x : SymplecticIndex g → ℝ) : ℝ := x ⬝ᵥ extendModuli τ *ᵥ x

def HarnackUpperHalfPlane : Prop := ∀ (f : ℂ → ℂ) (c : ℂ) (R : ℝ), DifferentiableOn ℂ f (ball c R) → Set.MapsTo f (ball c R) upperHalf →
  ∀ t ∈ ball c R, (f c).im * (R - ‖t - c‖) ≤ (f t).im * (R + ‖t - c‖) ∧ (f t).im * (R - ‖t - c‖) ≤ (f c).im * (R + ‖t - c‖)
def AnalyticDiscDistortion : Prop := ∀ (g : ℕ) (a : SubmoduleReindexing g), a.IsAnalyticDisc → ∀ t ∈ ball a.c a.R,
  Eqv ((a.R + ‖t - a.c‖) / (a.R - ‖t - a.c‖)) (sym (a.β a.c)) (sym (a.β t))
def DiscDistortionReduction : Prop := AnalyticUniformization.hOneLeJ → AnalyticUniformization.hLambdaBounds → AnalyticUniformization.hJCube → HarnackUpperHalfPlane → AnalyticDiscDistortion
def heightComparison3 : Prop := ∀ g, ∃ C : ℝ, 1 ≤ C ∧ ∀ τ ∈ siegelProof g, (∀ (γ : SubFamily g) x, quadraticForm3 (act2 γ.1 τ) (repMatrix ℝ γ *ᵥ x) = quadraticForm3 τ x) ∧
  (∀ B, 1 ≤ B → Control B (hcLe2 τ) → Control (C * B ^ 2) τ) ∧ Eqv 1 τ τ ∧ ∀ τ' ∈ siegelProof g,
    (∀ (B μ : ℝ) (A : MatrixFamily g ℝ), 0 ≤ μ → Control B (hcLe2 τ) → Control B (hcLe2 τ') → (∀ x, quadraticForm3 τ' (A *ᵥ x) ≤ μ ^ 2 * quadraticForm3 τ x) →
      Control (C * B * μ) A) ∧ ∀ κ, 1 ≤ κ → Eqv κ τ τ' → Eqv κ τ' τ ∧ (∀ κ', κ ≤ κ' → Eqv κ' τ τ') ∧
      (∀ κ' τ'', 0 ≤ κ' → Eqv κ' τ' τ'' → Eqv (κ * κ') τ τ'') ∧ (∀ γ : SubFamily g, Eqv κ (act2 γ.1 τ) (act2 γ.1 τ')) ∧
      (∀ B, Control B (hcLe2 τ) → Control (κ * B) (hcLe2 τ')) ∧
      ∀ (B : ℝ) (γ : SubFamily g), τ' = act2 γ.1 τ → Control B (hcLe2 τ) → Control (C * B * κ) γ.1 ∧ Control (C * B * κ) (γ⁻¹).1
def SiegelEstimatesReduction : Prop := coefficientNorm2 → GramDeterminantBounds → heightComparison3
def UpperHalfPlaneMapComparison : Prop := ∀ (g : ℕ) (β : ℂ → Point3 g), AnalyticOnNhd ℂ β upperHalf → Set.MapsTo β upperHalf (heightSubmodule g) → ∀ u₀ ∈ upperHalf, ∀ u ∈ upperHalf,
  Eqv (‖u - (starRingEnd ℂ) u₀‖ ^ 2 / (u.im * u₀.im)) (sym (β u₀)) (sym (β u))
def UpperHalfPlaneComparisonReduction : Prop := AnalyticDiscDistortion → heightComparison3 → UpperHalfPlaneMapComparison
def BoundedFrobeniusPrime : Prop := ∀ (g k : ℕ) (a : SubmoduleReindexing g), a.IsAnalyticDisc → (∀ b, RelChain IntegralAdjoints k a b → b.IsAnalyticDisc ∧ Eqv (2 ^ k) (sym (a.β a.c)) (sym (b.β b.c)) ∧
    ∀ (g' : ℕ) (f : Point3 g → Point3 g'), AnalyticOnNhd ℂ f (heightSubmodule g) → Set.MapsTo f (heightSubmodule g) (heightSubmodule g') →
      (a.map f).IsAnalyticDisc ∧ RelChain IntegralAdjoints k (a.map f) (b.map f)) ∧
  (∀ b : SubmoduleReindexing g, b.c = a.c → b.R = a.R → Set.EqOn a.β b.β (ball a.c a.R) → IntegralAdjoints a b) ∧
  ∀ (G : Type) [Group G] (ρ : G →* SubFamily g) (A : Set G) (m : ℕ) (γ : G),
    (∀ δ ∈ A, RelChain IntegralAdjoints k a (a.map (act5 (ρ δ)))) → IsShortProduct A m γ → RelChain IntegralAdjoints (m * (k + 1) + 1) a (a.map (act5 (ρ γ)))
def boundedPrimeChain : Prop := AnalyticUniformization.hLambdaBounds → AnalyticUniformization.hJCube → ZeroEstimates → AnalyticDiscDistortion → heightComparison3 → BoundedFrobeniusPrime
def HyperbolicityFromHeightBounds : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (T : Matrix κ κ ℤ) (C : ℝ), placeDividesInt 4 (T - 1) →
  (∀ n : ℕ, Control (C * (n + 1)) (T ^ n)) → (T - 1) * (T - 1) = 0
def PeriodicMapCuspLimit : Prop := ∀ (g m : ℕ) (β : ℂ → Point3 g), AnalyticOnNhd ℂ β upperHalf → Set.MapsTo β upperHalf (heightSubmodule g) → 0 < m →
  (∀ u ∈ upperHalf, β (u + m) = β u) → ∃ b, HasTaggedMatrixLimit β b ∧ Eqv (4 * m) (sym (β I)) (sym b)
def CuspLimitReduction : Prop := AnalyticDiscDistortion → heightComparison3 → PeriodicMapCuspLimit
def periodicCurveStatement : Prop := ∀ (g m : ℕ) (β : ℂ → Point3 g) (T : SubFamily g), AnalyticOnNhd ℂ β upperHalf → Set.MapsTo β upperHalf (heightSubmodule g) → 0 < m →
  CongruentMod 4 T.1 1 → (∀ u ∈ upperHalf, β (u + m) = act5 T (β u)) → (T.1 - 1) * (T.1 - 1) = 0 ∧ IsInfinitesimallySymplectic (T.1 - 1) ∧
    (T = 1 → ∃ b, HasTaggedMatrixLimit β b) ∧ (SourceCodeIndex β → T = 1) ∧ Eqv (m ^ 2 + 4) (sym (β I)) (act2 T.1 (sym (β I))) ∧
    ∀ b, HasTaggedMatrixLimit β b → Eqv (4 * m) (sym (β I)) (sym b)
def periodicCurveChain : Prop := AnalyticUniformization.hLambdaBounds → AnalyticUniformization.hJCube → heightComparison3 → UpperHalfPlaneMapComparison → HyperbolicityFromHeightBounds → PeriodicMapCuspLimit → periodicCurveStatement
def algebraicPeriodicity : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial (Option d) ℂ)
  (S : Set (ParameterFiberPair g (Option d) e)) (Γ : Subgroup (SubFamily g)) (X r : ℝ) (y : d → ℂ), IsEquivariantSheetCover h S Γ → IsBasedInDomain S → IsFiniteUpToGroup X S Γ →
  (∀ u ∈ upperHalf, eval (upperRay r y u) h ≠ 0) → (∀ u ∈ upperHalf, ∀ q, (upperRay r y u, q) ∈ S → ∃ β, IsUpperRayLift S r y β ∧ β u = q) ∧
    ∀ β, IsUpperRayLift S r y β → (∀ β', IsUpperRayLift S r y β' → ∀ γ ∈ Γ, β' I = actFiber γ (β I) → ∀ u ∈ upperHalf, β' u = actFiber γ (β u)) ∧
      ∃ m : ℕ, ∃ T ∈ Γ, 0 < m ∧ (m : ℝ) ≤ X ∧ ∀ u ∈ upperHalf, β (u + m) = actFiber T (β u)
def HeightReductionImplication : Prop := AnalyticUniformization.hLambdaBounds → AnalyticUniformization.hJCube → AnalyticUniformization.AnalyticLiftingUpperHalfPlane → LiftUniqueness → algebraicPeriodicity
def ApproximatingTranslateExists : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (ParameterFiberPair g d e))
  (Γ : Subgroup (SubFamily g)) (b : d → ℂ), IsEquivariantSheetCover h S Γ → IsBasedInDomain S → eval b h ≠ 0 → ∃ ε > 0, ∀ w ∈ ball b ε, ∀ q, (w, q) ∈ S →
    ∃ q', (b, q') ∈ S ∧ Eqv 3 (sym q'.1) (sym q.1)
def LocalFibreComparisonReduction : Prop := AnalyticUniformization.hLambdaBounds → AnalyticUniformization.hJCube → AnalyticDiscDistortion → heightComparison3 → ApproximatingTranslateExists
def TorsionReductionRigidity : Prop := ∀ (f : Polynomial ℤ) (n : ℕ) (H : ℝ), f ≠ 0 → f.natDegree ≤ n → (∀ i, |(f.coeff i : ℝ)| ≤ H) →
  ∀ α : ℂ, Polynomial.aeval α f = 0 → ‖α‖ ≤ 1 + H ∧
    ∀ β : ℂ, Polynomial.aeval β f = 0 → α ≠ β → 1 ≤ ‖α - β‖ * (4 * H) ^ (2 * n ^ 2)
def uniformDimensionWitnessBound : Prop := ∀ (d : Type) [Fintype d] (h : MvPolynomial d ℤ) (X Z : ℝ) (q : ℕ) (a o : d → ℤ), IsHeightBounded3 X h → 0 < q →
  (q : ℝ) ≤ Real.exp Z → (∀ i, |(a i : ℝ)| ≤ Real.exp Z ∧ |(o i : ℝ)| ≤ Real.exp Z) → ∃ f : Polynomial ℤ,
    (f.natDegree : ℝ) ≤ X ∧ (∀ i, |(f.coeff i : ℝ)| ≤ Real.exp (X * (2 * Z + 2))) ∧ ∀ t : ℂ, Polynomial.aeval t f =
      (q : ℂ) ^ h.totalDegree * eval ((fun i => (a i : ℂ) / q) + t • fun i => (o i : ℂ)) (complexify2 h)
def SmallParameterNonvanishing : Prop := ∀ (d : Type) [Fintype d] (h : MvPolynomial (Option d) ℤ) (X : ℝ), 2 ≤ X → IsHeightBounded3 X h → h ≠ 0 →
  ∃ (a : d → ℤ) (ε : ℝ), 0 < ε ∧ (∀ i, |(a i : ℝ)| ≤ X) ∧ ∀ y ∈ ball (fun i => (a i : ℂ)) ε, ∀ z : ℂ, z ≠ 0 →
    ‖z‖ ≤ Real.exp (-X ^ 3) → eval (fun i => Option.elim i z y) (complexify2 h) ≠ 0
def InducedHomFamilyExists : Prop := ∀ (d : Type) [Fintype d] (a : d → ℂ) (ε : ℝ), 0 < ε → ∃ y ∈ ball a ε, AlgebraicIndependent ℚ y
def UniformStatement : Prop := ∃ c : ℕ, ∀ (d : Type) [Fintype d] (h : MvPolynomial (Option d) ℤ) (X : ℝ), 2 ≤ X → IsHeightBounded3 X h →
  h ≠ 0 → MvPolynomial.X none ∣ h → ∃ (r ε : ℝ) (a : d → ℂ) (o : Option d → ℂ) (D : MvPolynomial (Option d) ℂ),
    let b := upperRay r a I
    0 < r ∧ 0 < ε ∧ (∀ y ∈ ball a ε, ∀ u ∈ upperHalf, eval (upperRay r y u) (complexify2 h) ≠ 0) ∧
    (∀ o', eval o' D ≠ 0 → IsMaximalFiber (complexify2 h) b o') ∧ eval o D ≠ 0 ∧ (hPrimeCase (complexify2 h) b o).Finite ∧
    (hPrimeCase (complexify2 h) b o).Nonempty ∧ ((hPrimeCase (complexify2 h) b o).ncard : ℝ) ≤ X ∧ IsWellSeparated (hPrimeCase (complexify2 h) b o) (Real.exp (-X ^ c)) ∧
    ∀ m Q : ℕ, 0 < Q → m ≤ Q → IsSmallRationalPoint (X ^ c + Real.log Q) (b + ((m : ℂ) / Q) • o)
def ParameterSelectionReduction : Prop := OrderDiscriminantBound → TorsionReductionRigidity → uniformDimensionWitnessBound → SmallParameterNonvanishing → UniformStatement

def BlockDiagonalSymplecticEmbedding : Prop := ∀ g, (∀ (R : Type) [CommRing R], ∃ φ : (Bool → MatrixFamily g R) →ₐ[R] MatrixFamily (g + g) R, (∀ a, φ a = blockDiagPair a) ∧
    (∀ a : Bool → MatrixFamily g R, (blockDiagPair a)ᵀ = blockDiagPair fun j => (a j)ᵀ) ∧ blockDiagPair (fun _ => J (Fin g) R) = J (Fin (g + g)) R ∧
    ∀ (a : Bool → MatrixFamily g R) i j p q, blockDiagPair a (Sum.map (copyIndex i) (copyIndex i) p) (Sum.map (copyIndex j) (copyIndex j) q) =
      if i = j then a j p q else 0) ∧
  (∀ x : hNLeMul3 (g + g), ∃ j p, x = Sum.map (copyIndex j) (copyIndex j) p) ∧
  ∃ φ : (Bool → SubFamily g) →* SubFamily (g + g), ∀ γ, (φ γ).1 = blockDiagPair fun j => (γ j).1
def SiegelProductProjections : Prop := ∀ g, (∀ j, ∃ π : Point3 (g + g) →L[ℂ] Point3 g, ∀ v, π v = blockComponent3 j v) ∧
  (∃ ι : (Bool → Point3 g) →L[ℂ] Point3 (g + g), ∀ v, ι v = blockDiagPoint v) ∧ (∀ j, Set.MapsTo (blockComponent3 j) (heightSubmodule (g + g)) (heightSubmodule g)) ∧
  ∀ v : Bool → Point3 g, (∀ j, blockComponent3 j (blockDiagPoint v) = v j) ∧ ((∀ j, v j ∈ heightSubmodule g) → blockDiagPoint v ∈ heightSubmodule (g + g) ∧
    imagPartMatrix (blockDiagPoint v) = blockDiagPair (fun j => imagPartMatrix (v j)) ∧
    (∀ (γ : SubFamily (g + g)) (δ : Bool → SubFamily g), γ.1 = blockDiagPair (fun j => (δ j).1) →
      act5 γ (blockDiagPoint v) = blockDiagPoint fun j => act5 (δ j) (v j)) ∧
    ∀ κ (v' : Bool → Point3 g), (∀ j, v' j ∈ heightSubmodule g) → Eqv κ (sym (blockDiagPoint v)) (sym (blockDiagPoint v')) → ∀ j, Eqv κ (sym (v j)) (sym (v' j)))
def SiegelProductReduction : Prop := coefficientNorm2 → AnalyticUniformization.hLambdaBounds → AnalyticUniformization.hJCube → BlockDiagonalSymplecticEmbedding → SiegelProductProjections
def BoundedModelPairsExist : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Bool → Set (ParameterFiberPair g d e))
  (Γ : Bool → Subgroup (SubFamily g)), (∀ j, IsEquivariantSheetCover h (S j) (Γ j) ∧ IsBasedInDomain (S j)) →
  (∀ x : (d → ℂ) × (e → ℂ), eval x.1 h ≠ 0 → ∃ W ∈ 𝓝 x, Set.InjOn Prod.fst (W ∩ {y | ∃ j v, (y.1, (v, y.2)) ∈ S j})) →
  ∃ (Γ' : Subgroup (SubFamily (g + g))) (ρ : Bool → Γ' →* SubFamily g),
    IsEquivariantSheetCover h {p | ∃ v, p.2.1 = blockDiagPoint v ∧ ∀ j, (p.1, (v j, p.2.2)) ∈ S j} Γ' ∧
    (∀ γ : Γ', γ.1.1 = blockDiagPair fun j => (ρ j γ).1) ∧ (∀ j γ, ρ j γ ∈ Γ j) ∧
    ∀ δ : Bool → SubFamily g, (∀ j, δ j ∈ Γ j) → ∃ γ, ∀ j, ρ j γ = δ j
def ModelPairConstruction : Prop := AnalyticUniformization.hLambdaBounds → BlockDiagonalSymplecticEmbedding → SiegelProductProjections → BoundedModelPairsExist
def IndexBoundStatement : Prop := ∀ (G Q : Type) [Group G] [Group Q] [Fintype Q] (π : G →* Q) (B : Finset Q) (K c : ℕ) (lam : G → Prop),
  Function.Surjective π → IsSpanQuotient K c lam → (∀ γ, π γ ∈ B → lam γ) → B.card * K ≤ c * Fintype.card Q
def TensorSquareRepresentation : Prop := ∀ (g : ℕ) (p : Type) [Fintype p] [DecidableEq p] (R : AnalyticUniformization.EquivariantPositiveMetric g p), ∃ R' : AnalyticUniformization.EquivariantPositiveMetric g (p × p),
  (∀ γ, R'.ρ γ = kroneckerMap (· * ·) (R.ρ γ) (R.ρ γ)) ∧
    ∀ a, R'.rep2 a = kroneckerMap (· * ·) (R.rep2 a) 1 + kroneckerMap (· * ·) 1 (R.rep2 a)
def TensorSquareReduction : Prop := AnalyticUniformization.hNeg → AnalyticUniformization.hJCube → TensorSquareRepresentation
def LatticeStabilizerOfDifferences : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (ParameterFiberPair g d e))
  (Γ : Subgroup (SubFamily g)), IsEquivariantSheetCover h S Γ → IsBasedInDomain S → IsConnected S → ∀ Λ : Set (TensorMatrix g ℤ),
  (∀ γ ∈ Γ, ∀ y ∈ Λ, adjointKron γ * y * adjointKron γ⁻¹ ∈ Λ) →
    ∀ p ∈ S, ∀ q ∈ S, Stab (DomainSizeBound (imagPartMatrix p.2.1 - imagPartMatrix q.2.1) (imagPartMatrix p.2.1 - imagPartMatrix q.2.1)) Λ
def LatticeStabilizerReduction : Prop := AnalyticUniformization.AdjointRepresentationExists → TensorSquareRepresentation → AnalyticUniformization.LatticeSpanProperty → LatticeStabilizerOfDifferences
def BoundedSymplecticDiagonalization : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (ParameterFiberPair g d e))
  (Γ : Subgroup (SubFamily g)), IsEquivariantSheetCover h S Γ → IsBasedInDomain S → IsConnected S → ∃ Z : MatrixFamily g ℝ, (∀ γ ∈ Γ, conjAction3 ℝ γ Z = Z) ∧
    ∀ p ∈ S, AnalyticUniformization.IsAdjointCombination Γ (imagPartMatrix p.2.1 - Z)
def InvariantCenterReduction : Prop := AnalyticUniformization.hJCube → AnalyticUniformization.CanonicalHeightBoundForInducedHom → AnalyticUniformization.RationalLieSubalgebraExists → SpecialLieStructure → BoundedSymplecticDiagonalization
def weightPairs {d e : Type} (S : Set (ParameterFiberPair (g + g) d e)) : Set (Bool → CoordinateFamily g) := (fun p j => sym (blockComponent3 j p.2.1)) '' S
def GradedFamilyAuxiliaryData : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (ParameterFiberPair (g + g) d e))
  (Γ : Subgroup (SubFamily (g + g))) (ρ : Bool → Γ →* SubFamily g), IsEquivariantSheetCover h S Γ → IsBasedInDomain S → IsConnected S → IsBlockDiagonalFamily S Γ ρ →
  (∀ γ ∈ Γ, CongruentMod 4 γ.1 1) → StructuralData ρ (weightPairs S)
def mainChain : Prop := AnalyticUniformization.hLambdaBounds → BlockDiagonalSymplecticEmbedding → SiegelProductProjections → LatticeStabilizerOfDifferences → BoundedSymplecticDiagonalization → GradedFamilyAuxiliaryData

structure TaggedIndex {G : Type} [Group G] (c₀ : ℕ) (ρ : Bool → G →* SubFamily g) (𝒯 : Set (Bool → CoordinateFamily g)) (A : Set G) (a : SubmoduleReindexing g)
    (τ₀ : Bool → CoordinateFamily g) (Y : ℝ) : Prop where
  two : 2 ≤ Y
  weightedColumnBlocks : StructuralData ρ 𝒯
  gen : Submonoid.closure A = ⊤
  base : a.IsAnalyticDisc ∧ a.c = 0 ∧ Real.exp (-Y) ≤ a.R ∧ τ₀ ∈ 𝒯 ∧ τ₀ false = sym (a.β 0)
  ch : ∃ k : ℕ, (k : ℝ) ≤ Y ∧ ∀ γ ∈ A, RelChain IntegralAdjoints k a (a.map (act5 (ρ false γ)))
  eq : ∀ γ ∈ A, ∀ j, Eqv (Real.exp Y) (τ₀ j) (act2 (ρ j γ).1 (τ₀ j))
  exists_scheme_bound_of_orthogonality : ∀ m Q : ℕ, 0 < Q → m ≤ Q → (m : ℝ) / Q < a.R → ∃ τ ∈ 𝒯, τ false = sym (a.β (m / Q)) ∧
    ∃ (𝔥 : Lie g) (N : ℕ), IsSubalgebraAdmissible 𝔥 (τ false) ∧ PrimePowerOrbitLocalSpec (𝔥 : Set (MatrixFamily g ℚ)) N ∧ (N : ℝ) ≤ (Y + Real.log Q) ^ c₀
def uniformHeightBound : Prop := ∀ (g c₀ : ℕ), ∃ c : ℕ, ∀ (d e : Type) [Fintype d] [Fintype e] (X : ℝ)
  (h : MvPolynomial (Option d) ℤ) (S : Set (ParameterFiberPair (g + g) (Option d) e)) (Γ : Subgroup (SubFamily (g + g)))
  (ρ : Bool → Γ →* SubFamily g), 2 ≤ X → IsHeightBounded3 X h → MvPolynomial.X none ∣ h → IsEquivariantSheetCover (complexify2 h) S Γ → IsBasedInDomain S → IsConnected S →
  IsBlockDiagonalFamily S Γ ρ → (∀ γ ∈ Γ, CongruentMod 4 γ.1 1) → IsFiniteUpToGroup X S Γ → HasSubalgebraBound c₀ X S →
  ∃ r y n β remaining_condition T A a τ₀, ParabolicData (complexify2 h) S Γ ρ X r y n β remaining_condition T ∧ TaggedIndex c₀ ρ (weightPairs S) A a τ₀ (X ^ c) ∧ X ≤ X ^ c ∧
    (∃ α : SubFamily g, Control (Real.exp (X ^ c)) (hcLe2 (act2 α.1 (τ₀ false)))) ∧
    ∀ i j, Eqv (Real.exp (X ^ c)) (τ₀ j) (act2 (ρ j (T i)).1 (τ₀ j)) ∧
      ∀ b, HasTaggedMatrixLimit (fun u => blockComponent3 j (β i u).1) b → Eqv (Real.exp (X ^ c)) (τ₀ j) (sym b)
def TaggedIndexAssembly : Prop := AnalyticUniformization.hLambdaBounds → AnalyticUniformization.hJCube → AnalyticUniformization.recursive_bound_spec → ZeroEstimates → preservesIntegerVectors → BoundedChartGeneration → heightComparison3 → BoundedFrobeniusPrime → periodicCurveStatement → algebraicPeriodicity → ApproximatingTranslateExists → InducedHomFamilyExists → UniformStatement →
  SiegelProductProjections → GradedFamilyAuxiliaryData → uniformHeightBound
end Siegel2.uniformHeightOrSubspace
