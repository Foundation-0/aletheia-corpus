/- Reading edition
Defines auxiliary geometric and arithmetic estimates and combines them to bound integer
points on varieties of dimension at most one outside nonconstant polynomial curves.
-/

module
public import P.Consequences.U.UniformPowerValueCountingPipeline
public import P.Consequences.U.UniformCurvePointCountSpecifications
public import P.Consequences.C.CurveDifferentialsAndTaylorDeterminants
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section
namespace ArithmeticResults.IntegralPointCounting
open NumberField Height Real Module Polynomial IsDedekindDomain IntermediateField ArithmeticCore.V.Vojta ArithmeticCore.ReciprocalDifferenceHeights
  ArithmeticCore.ProjectiveVanishingOrders ArithmeticResults.RelativeHeightBounds ArithmeticResults.Curves2 ArithmeticResults.UniformPowerValues

def OnPolynomialCurve {m : ℕ} (I : Set (MvPolynomial (Fin m) ℚ)) (x : Fin m → ℤ) : Prop :=
  ∃ p : Fin m → ℚ[X], (∃ i, 0 < (p i).natDegree) ∧ (∀ i, (p i).eval 0 = x i) ∧ ∀ F ∈ I, MvPolynomial.aeval p F = 0

def IntegralPointBound (K : ℕ → ℕ) : Prop := ∀ n m : ℕ, m ≤ n → ∀ X ≥ (1 : ℝ), ∀ (I : Set (MvPolynomial (Fin m) ℚ))
  (T : Finset (Fin m → ℤ)), (∀ F ∈ I, F.totalDegree ≤ n) →
    ringKrullDim (MvPolynomial (Fin m) ℚ ⧸ Ideal.span I) ≤ 1 →
    (∀ x ∈ T, (∀ i, |(x i : ℝ)| ≤ X) ∧ (∀ F ∈ I, MvPolynomial.aeval (fun i => (x i : ℚ)) F = 0) ∧
      ¬ OnPolynomialCurve I x) → (T.card : ℝ) ≤ K n * X ^ (1 / (n + 1) : ℝ)

def Sized2 (g : ℕ) (h : ℝ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ g ∧ (∑ a ∈ P.support, |(P.coeff a : ℝ)|) ≤ exp h

def IsCommonZero {σ Ω : Type} [CommRing Ω] (I : Set (MvPolynomial σ ℤ)) (u : σ → Ω) : Prop :=
  ∀ f ∈ I, MvPolynomial.aeval u f = 0

def TranscendenceDegreeLeOne {σ : Type} (I : Set (MvPolynomial σ ℤ)) : Prop := ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
  (u : σ → Ω), IsCommonZero I u → ∀ a ∈ Algebra.adjoin ℚ (Set.range u), ∀ b ∈ Algebra.adjoin ℚ (Set.range u),
    ¬ AlgebraicIndependent ℚ ![a, b]

def BoundedIntegralReduction : Prop := ∀ (n m : ℕ) (I : Set (MvPolynomial (Fin m) ℚ)), (∀ F ∈ I, F.totalDegree ≤ n) →
  ringKrullDim (MvPolynomial (Fin m) ℚ ⧸ Ideal.span I) ≤ 1 → ∃ (I' : Set (MvPolynomial (Fin m) ℤ)) (h : ℝ),
    0 ≤ h ∧ (∀ f ∈ I', Sized2 n h f) ∧ TranscendenceDegreeLeOne I' ∧
      ∀ x : Fin m → ℤ, (∀ F ∈ I, MvPolynomial.aeval (fun i => (x i : ℚ)) F = 0) → IsCommonZero I' x

variable (G : ℕ → ℕ)

def BoundedShearElimination : Prop := ∀ (g m : ℕ) (h : ℝ) (I : Set (MvPolynomial (Fin (m + 1)) ℤ)), m ≤ g → 0 ≤ h →
  (∀ f ∈ I, Sized2 g h f) → (∃ f ∈ I, f ≠ 0) → ∃ (c : Fin m → ℕ) (F : (MvPolynomial (Fin m) ℤ)[X]) (a : ℤ)
    (I' : Set (MvPolynomial (Fin m) ℤ)), (∀ i, c i ≤ g) ∧ a ≠ 0 ∧ F.leadingCoeff = MvPolynomial.C a ∧ F.natDegree ≤ g ∧
      (∀ j, Sized2 g (h + G g) (F.coeff j)) ∧ (∀ f ∈ I', Sized2 (G g) (G g * (1 + h)) f) ∧
      ∀ (Ω : Type) [Field Ω] [CharZero Ω] (u : Fin m → Ω),
        (∀ t, IsCommonZero I (Fin.cons t fun i => u i + c i * t : Fin (m + 1) → Ω) →
          IsCommonZero I' u ∧ F.eval₂ (MvPolynomial.aeval u).toRingHom t = 0) ∧
        (IsAlgClosed Ω → IsCommonZero I' u → ∃ t, IsCommonZero I (Fin.cons t fun i => u i + c i * t : Fin (m + 1) → Ω))

def NumberFieldBounds2 (n : ℕ) (J : ℝ) (F : Type) [Field F] [NumberField F] : Prop :=
  finrank ℚ F ≤ n ∧ log |(discr F : ℝ)| ≤ J

def BoundedNumberFieldZero : Prop := ∀ (g : ℕ) (h : ℝ) (σ : Type) [Fintype σ] (I : Set (MvPolynomial σ ℤ)), Fintype.card σ ≤ g →
  0 ≤ h → (∀ f ∈ I, Sized2 g h f) → (∃ u : σ → AlgebraicClosure ℚ, IsCommonZero I u) →
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (u : σ → F), NumberFieldBounds2 (G g) (G g * (1 + h)) F ∧ IsCommonZero I u ∧
      ∀ i, logHeight₁ (u i) ≤ G g * (1 + h)

def SmallOrParametrized (n : ℕ) (J : ℝ) {ι : Type} (T : Finset (ι → ℤ)) : Prop := (T.card : ℝ) ≤ G n * exp (J / (n + 1)) ∨
  ∃ (p : ι → ℚ[X]) (T' : Finset (ι → ℤ)), T' ⊆ T ∧ T.card ≤ G n * T'.card ∧ (∀ i, (p i).natDegree ≤ G n) ∧
    ∀ x ∈ T', ∃ s : ℤ, |(s : ℝ)| ≤ exp (G n * J) ∧ ∀ i, (p i).eval (s : ℚ) = x i

def PlanePointsInBox (P : ℚ[X][X]) (J : ℝ) (T : Finset (Fin 2 → ℤ)) : Prop :=
  ∀ z ∈ T, (∀ i, |(z i : ℝ)| ≤ exp J) ∧ P.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0

def PlanePointDichotomy : Prop := ∀ (n : ℕ) (J : ℝ) (P : ℚ[X][X]) (T : Finset (Fin 2 → ℤ)), 1 ≤ J → P.Monic → DegreeLe2 P n →
  PlanePointsInBox P J T → SmallOrParametrized G n J T

def AffinePointDichotomy : Prop := ∀ (n m : ℕ) (J h : ℝ) (I : Set (MvPolynomial (Fin (m + 1)) ℤ)) (T : Finset (Fin (m + 1) → ℤ)),
  m ≤ n → 1 ≤ J → 0 ≤ h → (∀ f ∈ I, Sized2 n h f) → TranscendenceDegreeLeOne I → (∀ x ∈ T, (∀ i, |(x i : ℝ)| ≤ exp J) ∧ IsCommonZero I x) →
    SmallOrParametrized G n J T

section Data
variable {k : Type} [Field k] (S : k → Prop) (d n : ℕ)

def FractionBounds (A : k[X][X]) (B : k[X]) : Prop := A.natDegree < d ∧ (∀ i, (A.coeff i).natDegree ≤ n) ∧ B ≠ 0 ∧
  B.natDegree ≤ n ∧ (∀ i j, S ((A.coeff i).coeff j)) ∧ ∀ j, S (B.coeff j)

def evalFraction (A : k[X][X]) (B : k[X]) (z : Fin 2 → ℤ) : k := A.evalEval (z 0 : k) (z 1 : k) / B.eval (z 0 : k)

def TwoPoleData (T : Finset (Fin 2 → ℤ)) : Prop := ∃ (A : k[X][X]) (B p r : k[X]) (α β : k) (E : Finset ℤ),
  FractionBounds S d n A B ∧ (∀ c, A ≠ C (C c * B)) ∧ α ≠ β ∧ p.eval α ≠ 0 ∧ p.eval β ≠ 0 ∧ p.natDegree ≤ n ∧
    r.natDegree ≤ n ∧ S α ∧ S β ∧ (∀ j, S (p.coeff j) ∧ S (r.coeff j)) ∧ E.card ≤ n ∧ ∀ z ∈ T, z 0 ∉ E →
      B.eval (z 0 : k) ≠ 0 ∧ z 0 * (evalFraction A B z - α) * (evalFraction A B z - β) * r.eval (evalFraction A B z) = p.eval (evalFraction A B z)

def SplitCubicData (T : Finset (Fin 2 → ℤ)) : Prop := ∃ (A A' : k[X][X]) (B : k[X]) (e : Fin 3 → k) (E : Finset ℤ),
  FractionBounds S d n A B ∧ FractionBounds S d n A' B ∧ (∀ c, A ≠ C (C c * B)) ∧ Function.Injective e ∧ (∀ a, S (e a)) ∧
    E.card ≤ n ∧ ∀ z ∈ T, z 0 ∉ E → B.eval (z 0 : k) ≠ 0 ∧ evalFraction A' B z ^ 2 = ∏ a, (evalFraction A B z - e a)
end Data

def PolynomialParametrization (P : ℚ[X][X]) (n : ℕ) : Prop := ∃ (A : ℚ[X][X]) (B p q : ℚ[X]), B ≠ 0 ∧ B.natDegree ≤ n ∧
  0 < p.natDegree ∧ p.natDegree ≤ n ∧ q.natDegree ≤ n ∧ ∀ (Ω : Type) [Field Ω] [CharZero Ω] (x y : Ω),
    aevalAeval x y P = 0 → aeval x B ≠ 0 →
      aeval (aevalAeval x y A / aeval x B) p = x ∧ aeval (aevalAeval x y A / aeval x B) q = y

section Functions
variable {K : Type} [Field K] [Algebra ℚ K]

def HasBoundedSinglePole (ι : K →ₐ[ℚ] LaurentSeries ℚ) (j : ℕ) (f : K) : Prop := -(j : ℤ) ≤ (ι f).order ∧
  ∀ O : ValuationSubring K, (∀ c : ℚ, algebraMap ℚ K c ∈ O) → f ∈ O ∨ ∀ u, u ∈ O ↔ 0 ≤ (ι u).order

def IsLaurentBranch (ι : K →ₐ[ℚ] LaurentSeries ℚ) (x y : K) (x₀ y₀ : ℚ) : Prop :=
  ι (x - algebraMap ℚ K x₀) = HahnSeries.single 1 1 ∧ 0 < (ι (y - algebraMap ℚ K y₀)).orderTop ∧
    ∀ O : ValuationSubring K, (∀ c : ℚ, algebraMap ℚ K c ∈ O) → O.valuation (x - algebraMap ℚ K x₀) < 1 →
      O.valuation (y - algebraMap ℚ K y₀) < 1 → ∀ u, u ∈ O ↔ 0 ≤ (ι u).order
end Functions

def LaurentBranchExistence : Prop := ∀ (K : Type) [Field K] [Algebra ℚ K] (P : ℚ[X][X]) (x y : K) (x₀ y₀ : ℚ), P.Monic →
  importedIsModel P x y → P.evalEval x₀ y₀ = 0 → (derivative P).evalEval x₀ y₀ ≠ 0 →
    IsCurveFunctionField ℚ K ∧ ∃ ι : K →ₐ[ℚ] LaurentSeries ℚ, IsLaurentBranch ι x y x₀ y₀

def SinglePoleDimensionBound : Prop := ∀ (K : Type) [Field K] [Algebra ℚ K] (P : ℚ[X][X]) (x y : K) (x₀ y₀ : ℚ)
  (ι : K →ₐ[ℚ] LaurentSeries ℚ), P.Monic → importedIsModel P x y → P.evalEval x₀ y₀ = 0 → (derivative P).evalEval x₀ y₀ ≠ 0 →
    IsCurveFunctionField ℚ K → IsLaurentBranch ι x y x₀ y₀ → ∀ j : ℕ, ∃ V : Submodule ℚ K, j + 1 ≤ finrank ℚ V + genus2 ℚ K ∧
      ∀ f ∈ V, HasBoundedSinglePole ι j f

def RationalOrCubicModel : Prop := ∀ (K : Type) [Field K] [Algebra ℚ K] (ι : K →ₐ[ℚ] LaurentSeries ℚ), IsCurveFunctionField ℚ K →
  (∀ j : ℕ, ∃ V : Submodule ℚ K, j ≤ finrank ℚ V ∧ ∀ f ∈ V, HasBoundedSinglePole ι j f) →
    (∃ s, HasBoundedSinglePole ι 1 s ∧ (ι s).order = -1 ∧ ℚ⟮s⟯ = ⊤) ∨ ∃ (u v : K) (c : ℚ[X]), HasBoundedSinglePole ι 2 u ∧ HasBoundedSinglePole ι 3 v ∧
      (ι u).order = -2 ∧ c.Monic ∧ c.natDegree = 3 ∧ c.Separable ∧ v ^ 2 = aeval u c

def BoundedFractionRepresentation : Prop := ∀ (K : Type) [Field K] [Algebra ℚ K] (P : ℚ[X][X]) (x y f : K) (n : ℕ), P.Monic →
  importedIsModel P x y → IsCurveFunctionField ℚ K → DegreeLe2 P n → (∀ O : ValuationSubring K, (∀ c : ℚ, algebraMap ℚ K c ∈ O) →
    f ∈ O ∨ (x ∉ O ∧ f / x ^ 3 ∈ O)) → ∃ (A : ℚ[X][X]) (B : ℚ[X]),
      FractionBounds (fun _ => True) P.natDegree ((n + 2) ^ 3) A B ∧ aeval x B * f = aevalAeval x y A

def PlaneModelReduction (Q : ∀ (K : Type) [Field K] [Algebra ℚ K], (K →ₐ[ℚ] LaurentSeries ℚ) → Prop) : Prop :=
  ∀ (K : Type) [Field K] [Algebra ℚ K] (P : ℚ[X][X]) (x y : K) (x₀ y₀ : ℚ) (ι : K →ₐ[ℚ] LaurentSeries ℚ) (n : ℕ)
    (J : ℝ) (T : Finset (Fin 2 → ℤ)), P.Monic → importedIsModel P x y → IsCurveFunctionField ℚ K → DegreeLe2 P n → IsLaurentBranch ι x y x₀ y₀ →
      PlanePointsInBox P J T → Q K ι → PolynomialParametrization P ((n + 2) ^ 4) ∨
        TwoPoleData (k := AlgebraicClosure ℚ) (fun _ => True) P.natDegree ((n + 2) ^ 4) T ∨
          SplitCubicData (k := AlgebraicClosure ℚ) (fun _ => True) P.natDegree ((n + 2) ^ 4) T

def RationalModelReduction : Prop := BoundedFractionRepresentation → PlaneModelReduction fun _ _ _ ι => ∃ s, HasBoundedSinglePole ι 1 s ∧ (ι s).order = -1 ∧ ℚ⟮s⟯ = ⊤

def CubicModelReduction : Prop := BoundedFractionRepresentation → PlaneModelReduction fun K _ _ ι => ∃ (u v : K) (c : ℚ[X]), HasBoundedSinglePole ι 2 u ∧
  HasBoundedSinglePole ι 3 v ∧ (ι u).order = -2 ∧ c.Monic ∧ c.natDegree = 3 ∧ c.Separable ∧ v ^ 2 = aeval u c

def NumberFieldDescendable (D : ∀ {k : Type} [Field k], (k → Prop) → ℕ → ℕ → Finset (Fin 2 → ℤ) → Prop) : Prop :=
  ∀ (d n : ℕ) (J : ℝ) (T : Finset (Fin 2 → ℤ)), d ≤ n → 1 ≤ J → (∀ z ∈ T, ∀ i, |(z i : ℝ)| ≤ exp J) →
    D (k := AlgebraicClosure ℚ) (fun _ => True) d n T → ∃ (F : Type) (_ : Field F) (_ : NumberField F),
      NumberFieldBounds2 (G n) (G n * J) F ∧ D (k := F) (fun c => logHeight₁ c ≤ G n * J) d (2 * n) T

def ParametrizedPlaneDichotomy : Prop := ∀ (n : ℕ) (J : ℝ) (P : ℚ[X][X]) (T : Finset (Fin 2 → ℤ)), 1 ≤ J → P.Monic →
  DegreeLe2 P n → PlanePointsInBox P J T → PolynomialParametrization P n → SmallOrParametrized G n J T

def CommonZeroBound : Prop := ∀ (k : Type) [Field k] [CharZero k] (n : ℕ) (P : ℚ[X][X]) (H : k[X][X]), P.Monic →
  Irreducible P → DegreeLe2 P n → H ≠ 0 → H.natDegree < P.natDegree → (∀ i, (H.coeff i).natDegree ≤ n) →
    {z : Fin 2 → ℤ | P.evalEval (z 0 : ℚ) (z 1 : ℚ) = 0 ∧ H.evalEval (z 0 : k) (z 1 : k) = 0}.encard ≤
      (16 * n ^ 3 : ℕ)

def coordinatePrimeSupport {L : Type} [Field L] [NumberField L] {n : ℕ} (z : Fin n → L) : Set (HeightOneSpectrum (𝓞 L)) :=
  {v | ∃ j, projectiveVanishingOrder v (z j) ≠ 0}

def LocalClusterHeightEstimate : Prop := ∀ (k n g : ℕ) (J θ : ℝ) (L : Type) [Field L] [NumberField L] (ρ : Fin (k + 1) → L)
  (z : Fin n → L) (w : InfinitePlace L) (x₀ : L) (X : Finset L), k ≤ n → NumberFieldBounds2 n J L → (n + 4) ^ 2 ≤ g → 1 ≤ J →
    0 < θ → θ ≤ 1 → IsNormalizedRootConfiguration ρ → (∀ j, logHeight₁ (ρ j) ≤ J) → (∀ j, logHeight₁ (z j) ≤ J) → logHeight₁ x₀ ≤ J →
    rootDifferenceProduct4 ρ x₀ ≠ 0 → (∀ x ∈ X, rootDifferenceProduct4 ρ x ≠ 0 ∧ x ≠ x₀ ∧ logHeight₁ x ≤ J ∧
      ∀ a, w (x - x₀) ≤ θ * w (x - prependZero ρ a)) → G g < X.card → ∃ x ∈ X, reciprocalDifferenceHeight ρ x - log θ ≤
        placeLogNormSum (pointDifferencePlaces ρ x \ (badRootPlaces ρ ∪ pointDifferencePlaces ρ x₀ ∪ coordinatePrimeSupport z)) + (n + 4) ^ 3 * J / g + G g

def CellDecomposition : Prop := ∀ (α : Type) (T : Finset α) (f : α → ℂ) (R θ : ℝ) (M : ℕ), 1 ≤ R → 0 < θ → θ ≤ 1 →
  (∀ a ∈ T, f a ≠ 0 ∧ |log ‖f a‖| ≤ R) → (∀ T' ⊆ T, (∀ a ∈ T', ∀ b ∈ T', ‖f a - f b‖ ≤ θ * ‖f a‖) → T'.card ≤ M) →
    (T.card : ℝ) ≤ 10 ^ 4 * R / θ ^ 2 * M

def PrimeSupportCountingBound : Prop := ∀ (k n : ℕ) (J : ℝ) (L : Type) [Field L] [NumberField L] (ρ : Fin (k + 1) → L)
  (z : Fin n → L) (X : Finset L), k ≤ n → NumberFieldBounds2 n J L → 1 ≤ J → IsNormalizedRootConfiguration ρ → (∀ j, logHeight₁ (ρ j) ≤ J) →
    (∀ j, logHeight₁ (z j) ≤ J) → (∀ x ∈ X, rootDifferenceProduct4 ρ x ≠ 0 ∧ logHeight₁ x ≤ J ∧ ∀ x₀ ∈ X,
      placeLogNormSum (pointDifferencePlaces ρ x \ (badRootPlaces ρ ∪ pointDifferencePlaces ρ x₀ ∪ coordinatePrimeSupport z)) ≤ reciprocalDifferenceHeight ρ x + n) →
        (X.card : ℝ) ≤ G n * exp (J / (n + 1))

def PlaneDataCountingBound (D : ∀ {k : Type} [Field k], (k → Prop) → ℕ → ℕ → Finset (Fin 2 → ℤ) → Prop) : Prop :=
  ∀ (n : ℕ) (J : ℝ) (P : ℚ[X][X]) (T : Finset (Fin 2 → ℤ)) (F : Type) [Field F] [NumberField F], 1 ≤ J → P.Monic →
    Irreducible P → DegreeLe2 P n → PlanePointsInBox P J T → NumberFieldBounds2 n J F →
      D (k := F) (fun c => logHeight₁ c ≤ J) P.natDegree n T → (T.card : ℝ) ≤ G n * exp (J / (n + 1))

structure PointCountingReductionSteps : Prop where
  thin : BoundedIntegralReduction
  elimination_bounds_of_lift : ∀ G G', Lift G G' → BoundedShearElimination G'
  small_solution_of_lift : ∀ G G', IteratedLift 1 G G' → DiscriminantAndHeightCountBound G → BoundedShearElimination G → BoundedNumberFieldZero G'
  branch : LaurentBranchExistence
  poleSubmodule : TwoChartIntegralBasisExistence → PoleSpaceDimensionFormula → SinglePoleDimensionBound
  genus_le_one_dichotomy : RationalOrCubicModel
  fraction : TwoChartIntegralBasisExistence → BoundedFractionRepresentation
  rationalReduction : RationalModelReduction
  cubicReduction : CubicModelReduction
  bounded_descent_two_pole_data : ∀ G G', Lift G G' → BoundedNumberFieldZero G → NumberFieldDescendable G' TwoPoleData
  bounded_descent_split_cubic_data : ∀ G G', Lift G G' → BoundedNumberFieldZero G → NumberFieldDescendable G' SplitCubicData
  polynomial : ∀ G G', Lift G G' → BoundedNumberFieldZero G → ParametrizedPlaneDichotomy G'
  common : CommonZeroBound
  cell : HeightPlaceRealization → ∀ G, BoundedDegreeDenseHeightBound G → LocalClusterHeightEstimate G
  cells : CellDecomposition
  lineCount : CellDecomposition → ∀ G G', Lift G G' → DiscriminantAndHeightCountBound G → LocalClusterHeightEstimate G → PrimeSupportCountingBound G'
  hTwoPoleCount : CommonZeroBound → ∀ G G', Lift G G' → PrimeSupportCountingBound G → PlaneDataCountingBound G' TwoPoleData
  splitCubicCount : CommonZeroBound → NewPrimeLogBound → ∀ G G', Lift G G' → PrimeSupportCountingBound G → PlaneDataCountingBound G' SplitCubicData
  planeDichotomyOfInputs : LaurentBranchExistence → SinglePoleDimensionBound → RationalOrCubicModel → BoundedFractionRepresentation → RationalModelReduction → CubicModelReduction → CommonZeroBound →
    ∀ G G', Lift G G' → UniformAffineZeroCountBound G → NumberFieldDescendable G TwoPoleData → NumberFieldDescendable G SplitCubicData → ParametrizedPlaneDichotomy G →
      PlaneDataCountingBound G TwoPoleData → PlaneDataCountingBound G SplitCubicData → PlanePointDichotomy G'
  space : ∀ G G', IteratedLift 1 G G' → BoundedShearElimination G → PlanePointDichotomy G → AffinePointDichotomy G'
  top : BoundedIntegralReduction → ∀ G G', Lift G G' → AffinePointDichotomy G → IntegralPointBound G'

theorem PointCountingReductionSteps.auxiliary_arithmetic_input (s : PointCountingReductionSteps) (reduced : TwoChartIntegralBasisExistence) (hPoleDim : PoleSpaceDimensionFormula) (hHeightPlace : HeightPlaceRealization)
    (meet : NewPrimeLogBound) (facts : DiscriminantNorthcottStatement) {G : ℕ → ℕ} (h : Good G) (fibre : HoldsAbove G BoundedDegreeDenseHeightBound)
    (high : HoldsAbove G UniformAffineZeroCountBound) : HoldsAbove (jump2^[6] G) IntegralPointBound := by
  have up : ∀ i {G'}, (∀ b, jump2^[i + 1] G b ≤ G' b) → IteratedLift 1 (jump2^[i] G) G' := fun i _ hG =>
    ⟨h.jump_iterate_step_bounded i, fun b => by rw [Function.iterate_one, ← Function.iterate_succ_apply' jump2]; exact hG b⟩
  have le : ∀ i j b, jump2^[i] G b ≤ jump2^[i + j] G b := h.jump_iterate_mono
  have f₁ : HoldsAbove (jump2^[1] G) DiscriminantAndHeightCountBound := fun _ hG => facts _ _ (up 0 hG).lift
  have e₁ : HoldsAbove (jump2^[1] G) BoundedShearElimination := fun _ hG => s.elimination_bounds_of_lift _ _ (up 0 hG).lift
  have z₂ : BoundedNumberFieldZero (jump2^[2] G) := s.small_solution_of_lift _ _ (up 1 (le 2 0)) (f₁ _ (le 1 0)) (e₁ _ (le 1 0))
  have l₂ : PrimeSupportCountingBound (jump2^[2] G) := s.lineCount s.cells _ _ (up 1 (le 2 0)).lift (f₁ _ (le 1 0))
    (s.cell hHeightPlace _ (fibre _ (le 0 1)))
  have u₃ := (up 2 (le 3 0)).lift
  have p₄ : PlanePointDichotomy (jump2^[4] G) := s.planeDichotomyOfInputs s.branch (s.poleSubmodule reduced hPoleDim) s.genus_le_one_dichotomy (s.fraction reduced)
    s.rationalReduction s.cubicReduction s.common _ _ (up 3 (le 4 0)).lift (high _ (le 0 3)) (s.bounded_descent_two_pole_data _ _ u₃ z₂)
    (s.bounded_descent_split_cubic_data _ _ u₃ z₂) (s.polynomial _ _ u₃ z₂) (s.hTwoPoleCount s.common _ _ u₃ l₂)
    (s.splitCubicCount s.common meet _ _ u₃ l₂)
  exact fun _ hG => s.top s.thin _ _ (up 5 hG).lift (s.space _ _ (up 4 (le 5 0)) (e₁ _ (le 1 3)) p₄)

end ArithmeticResults.IntegralPointCounting
