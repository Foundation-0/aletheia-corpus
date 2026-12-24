/- Reading edition
Defines explicit bounds for primitive quadruples and odd coefficient power sums, together
with reductions through polynomial frames, function fields, weighted place counts and
number field heights.
-/

import P.Arithmetic.C.CubicParityFinitenessReductions

noncomputable section
namespace ArithmeticCore.DiophantineExamples.ExplicitInequalities2
open Classical MvPolynomial ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth IntermediateField NumberField Height Module

section Auxiliary69
def Bounded2 (g : ℕ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ g ∧ ∑ a ∈ P.support, (P.coeff a).natAbs ≤ 2 ^ g
def HomogeneousRelationOrBound (e K : ℕ → ℕ) : Prop :=
  ∀ g n : ℕ, n ≤ g → ∀ a : Fin (n + 1) → ℤ, ∑ i, a i = 0 → Finset.univ.gcd a = 1 →
    (∃ (H : MvPolynomial (Fin n) ℤ) (k : ℕ), H ≠ 0 ∧ H.IsHomogeneous k ∧ Bounded2 (e g) H ∧ eval (Fin.init a) H = 0) ∨
      ∀ i, |(a i : ℝ)| ≤ K g * (radical2 (∏ j, a j).natAbs : ℝ) ^ (1 + 1 / (g + 1) : ℝ)
def BinaryFormRadicalBound (K : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : Polynomial ℤ, (f.map (Int.castRingHom ℚ)).Separable → ∀ H n : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ a b : ℤ, IsCoprime a b → b * homogeneousEval3 f a b ≠ 0 →
      max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1)) ≤
        (K f.natDegree H n : ℝ) * (radical2 (b * homogeneousEval3 f a b).natAbs : ℝ)
def DegreeHeightBounded (g : ℕ) (h : ℝ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ g ∧ (∑ a ∈ P.support, |(P.coeff a : ℝ)|) ≤ Real.exp h
def VanishesOnSet {σ Ω : Type} [CommRing Ω] (I : Set (MvPolynomial σ ℤ)) (u : σ → Ω) : Prop :=
  ∀ f ∈ I, MvPolynomial.aeval u f = 0
def DegreeDiscriminantBounded (n : ℕ) (J : ℝ) (F : Type) [Field F] [NumberField F] : Prop :=
  finrank ℚ F ≤ n ∧ Real.log |(discr F : ℝ)| ≤ J
def BoundedNumberFieldZero (G : ℕ → ℕ) : Prop := ∀ (g : ℕ) (h : ℝ) (σ : Type) [Fintype σ] (I : Set (MvPolynomial σ ℤ)),
  Fintype.card σ ≤ g → 0 ≤ h → (∀ f ∈ I, DegreeHeightBounded g h f) → (∃ u : σ → AlgebraicClosure ℚ, VanishesOnSet I u) →
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (u : σ → F), DegreeDiscriminantBounded (G g) (G g * (1 + h)) F ∧ VanishesOnSet I u ∧
      ∀ i, logHeight₁ (u i) ≤ G g * (1 + h)
end Auxiliary69

def radicalOfValuationsBelowSeven (s : Fin 4 → ℤ) : ℕ :=
  ((∏ i, s i).natAbs.primeFactors.filter fun l : ℕ => ∃ i, (l : ℤ) ∣ s i ∧ ¬ (l : ℤ) ^ 7 ∣ s i).prod id
def quadraticDegreeBound (n : ℕ) : ℕ := 84 * (n ^ 2 + n + 1)
def auxDegreeBound3 (n : ℕ) : ℕ := (9 * n) ^ 7
def coeffHeightBound2 (n : ℕ) : ℕ := 2 ^ (5 * n + 5) ^ 2
def scaledGrowthBound (G : ℕ → ℕ) (n : ℕ) : ℕ := G (auxDegreeBound3 n ^ 4) * (1 + auxDegreeBound3 n ^ 4)
def bound (k n : ℕ) (G : ℕ → ℕ) (ρ : ℕ → ℕ → ℕ → ℕ) : ℕ :=
  (k + 2 + (Finset.range (6 * n ^ 2 + 1)).sup fun d => ρ d (coeffHeightBound2 n) (2 * quadraticDegreeBound n)) ^ (4 * quadraticDegreeBound n) * 2 ^ (scaledGrowthBound G n + auxDegreeBound3 n) ^ 7
def HeightBoundStatement2 (e K G : ℕ → ℕ) (ρ : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ s : Fin 4 → ℤ, NondegenerateZeroSum s → Finset.univ.gcd s = 1 →
  Odd (radicalOfValuationsBelowSeven s) → ∀ i, (s i).natAbs ≤ bound (K 3) ((e 3 + 3) ^ 3) G ρ * radicalOfValuationsBelowSeven s ^ (2 * quadraticDegreeBound ((e 3 + 3) ^ 3))

def OddCoefficientPowerBound (e K G : ℕ → ℕ) (ρ : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ (c x : Fin 4 → ℤ) (k : Fin 4 → ℕ), (∀ i, Odd (c i)) →
  (∀ i, 7 ≤ k i) → NondegenerateZeroSum (fun i => c i * x i ^ k i) → Finset.univ.gcd x = 1 → ∀ i, (x i ^ k i).natAbs ≤
    bound (K 3) ((e 3 + 3) ^ 3) G ρ * (∏ i, c i).natAbs ^ (2 * quadraticDegreeBound ((e 3 + 3) ^ 3) + 1)
def OddPowerBoundOfOddRadicalBound : Prop := ∀ e K G ρ, HeightBoundStatement2 e K G ρ → OddCoefficientPowerBound e K G ρ

variable (n : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ)
def fourLinearForms {R : Type} [CommRing R] (z x y : R) (i : Fin 4) : R := c i 0 * z + c i 1 * x + c i 2 * y
def top : Polynomial ℚ := aeval ![1, Polynomial.X] (homogeneousComponent Ψ.totalDegree Ψ)
structure Frame (s : Fin 4 → ℤ) (a b d : ℤ) : Prop where
  size : Bounded2 n Ψ ∧ ∀ i j, (c i j).natAbs ≤ 2 ^ n
  irred2 : Irreducible (map (Int.castRingHom ℚ) Ψ)
  inf : (top Ψ).natDegree = Ψ.totalDegree ∧ (top Ψ).Separable ∧ ∀ i, IsCoprime (top Ψ) (fourLinearForms c 0 1 Polynomial.X i)
  sum : ∀ j, ∑ i, c i j = 0
  compat17 : ∀ v : Fin 4 → ℤ, ∑ i, v i = 0 → ∃ z x y, v = fourLinearForms c z x y
  point : NondegenerateZeroSum s ∧ Finset.univ.gcd s = 1 ∧ s = fourLinearForms c b a d ∧ b ≠ 0 ∧ aeval ![(a / b : ℚ), d / b] Ψ = 0
def SingularRootsCondition : Prop := (f.map (Int.castRingHom ℚ)).Separable ∧ f.natDegree ≤ 6 * n ^ 2 ∧ (∀ i, |f.coeff i| ≤ coeffHeightBound2 n) ∧
  ∀ x y : AlgebraicClosure ℚ, aeval ![x, y] Ψ = 0 → (aeval ![x, y] (pderiv 1 Ψ) = 0 ∨ ∃ i, fourLinearForms c 1 x y i = 0) →
    Polynomial.aeval x f = 0
def ChartModel (a b d : ℤ) (L : Type) [Field L] [Algebra ℚ L] (x y : L) : Prop := IsCurveFunctionField ℚ L ∧ Transcendental ℚ x ∧
  ℚ⟮x, y⟯ = ⊤ ∧ aeval ![x, y] Ψ = 0 ∧ ∃ O ∈ points2 ℚ L, ∃ E : Derivation ℚ L L, E x = 1 ∧ (∀ g ∈ O, E g ∈ O) ∧
    O.valuation (x - algebraMap ℚ L (a / b)) < 1 ∧ O.valuation (y - algebraMap ℚ L (d / b)) < 1
def branchExponent (a : Fin 7) : ℕ := if a = 0 then 1 else (6 + (a : ℕ)) / a
def PlaceCountInequality {L : Type} [Field L] [Algebra ℚ L] (x y : L) : Prop := ∃ (T : Finset (Valuation L Γ)) (dg : _ → ℕ)
  (cl : _ → Fin 4 × Fin 7), (∀ v, v ∈ T ↔ IsGeometricValuation ℚ v ∧ (∃ t, secondaryOrder (v t) = 1) ∧ v (Polynomial.aeval x f) < 1) ∧
  (∀ v ∈ T, ((cl v).2 = 0 ∨ secondaryOrder (v (fourLinearForms c 1 x y (cl v).1)) = (cl v).2) ∧ ∀ g : Fin (dg v + 1) → L, (∀ j, v (g j) ≤ 1) →
    ∃ q : Fin (dg v + 1) → ℚ, q ≠ 0 ∧ v (∑ j, q j • g j) < 1) ∧
  ∑ v ∈ T, dg v * (84 / branchExponent (cl v).2) + 168 * Ψ.totalDegree < 84 * Ψ.totalDegree * f.natDegree

section
variable (k : Type) [Field k] (Q : k → Prop)
def up : MvPolynomial (Fin 2) k := Polynomial.aeval (X 0) f
def withinBounds (P : MvPolynomial (Fin 2) k) : Prop := P.totalDegree ≤ auxDegreeBound3 n ∧ ∀ m, Q (P.coeff m)
def IntegralWithBoundedCoeffs (P : MvPolynomial (Fin 2) k) : Prop := withinBounds n k Q P ∧ ∃ r : Fin n → Polynomial k,
  (∀ j, withinBounds n k Q (Polynomial.aeval (X 0) (r j))) ∧ map (Int.castRingHom k) Ψ ∣
    P ^ n + ∑ j, Polynomial.aeval (X 0) (r j) * P ^ (j : ℕ) * (up f k ^ (2 * n ^ 2)) ^ (n - j)
def ExistsIntegralCertificate : Prop := ∃ (π g h A U : MvPolynomial (Fin 2) k) (r : Polynomial k)
    (E : Fin 4 → Fin 7 → Fin 7 → MvPolynomial (Fin 2) k),
  let F := up f k; let φ := F ^ (2 * n ^ 2); let Z := fun P => map (Int.castRingHom k) Ψ ∣ P
  (∀ P ∈ [π, g, h], IntegralWithBoundedCoeffs n Ψ f k Q P) ∧ (∀ i a j, IntegralWithBoundedCoeffs n Ψ f k Q (E i a j)) ∧ withinBounds n k Q A ∧ withinBounds n k Q U ∧
  A.totalDegree + 2 * quadraticDegreeBound n < quadraticDegreeBound n * f.natDegree ∧ r.Monic ∧ withinBounds n k Q (Polynomial.aeval (X 0) r) ∧
  Z (U * A - Polynomial.aeval (X 0) r) ∧ Z (π ^ n - F * g * φ ^ (n - 1)) ∧ Z (∑ i, ∑ a, E i a 0 - φ - F * h) ∧
  ∀ i a, (a ≠ 0 → Z (E i a 0 * fourLinearForms c 1 (X 0) (X 1) i * φ - π * E i a 1 - F * E i a 2 * φ) ∧
      Z (E i a 0 * π ^ (a : ℕ) - (fourLinearForms c 1 (X 0) (X 1) i * E i a 3 + F ^ 7 * E i a 4) * φ ^ (a : ℕ))) ∧
    Z ((E i a 0 * A - F ^ quadraticDegreeBound n * E i a 6) * φ ^ (quadraticDegreeBound n / branchExponent a) - π ^ (quadraticDegreeBound n / branchExponent a) * E i a 5)
end

def FrameExistence3 : Prop := ∀ m k (H : MvPolynomial (Fin 3) ℤ) (s : Fin 4 → ℤ), H ≠ 0 → H.IsHomogeneous k → Bounded2 m H →
  eval (Fin.init s) H = 0 → NondegenerateZeroSum s → Finset.univ.gcd s = 1 →
  ∃ Ψ c a b d, Frame ((m + 3) ^ 3) Ψ c s a b d
def ExistsSmallCoverPolynomial : Prop := ∀ n Ψ c s a b d, Frame n Ψ c s a b d → ∃ f, SingularRootsCondition n Ψ c f
def ChartModelExists : Prop := ∀ n Ψ c f s a b d, Frame n Ψ c s a b d → SingularRootsCondition n Ψ c f → homogeneousEval3 f a b ≠ 0 →
  ∃ (L : Type) (_ : Field L) (_ : Algebra ℚ L) (x y : L), ChartModel Ψ a b d L x y
def OddRadicalCubicSupportExclusion : Prop := ∀ n Ψ c s a b d (L : Type) [Field L] [Algebra ℚ L] (x y t z : L) (p : Polynomial ℚ),
  Frame n Ψ c s a b d → Odd (radicalOfValuationsBelowSeven s) → ChartModel Ψ a b d L x y → Squarefree p → p.natDegree = 3 → QuadraticPolynomialModel p t z →
  ¬ NormalizedOrdersIn (fourLinearForms c 1 x y) fun _ => {e | e = 0 ∨ 7 ≤ e}
def ApproximationDichotomy : Prop := ∀ n Ψ c f s a b d (L : Type) [Field L] [Algebra ℚ L] (x y : L), Frame n Ψ c s a b d →
  Odd (radicalOfValuationsBelowSeven s) → SingularRootsCondition n Ψ c f → ChartModel Ψ a b d L x y → PlaceCountInequality Ψ c f x y
def GrowthParametersOfFewOptimal : Prop := ∀ n Ψ c f s a b d (L : Type) [Field L] [Algebra ℚ L] (x y : L), Frame n Ψ c s a b d →
  SingularRootsCondition n Ψ c f → ChartModel Ψ a b d L x y → PlaceCountInequality Ψ c f x y → ExistsIntegralCertificate n Ψ c f ℚ fun _ => True
def BoundedGrowthParameterDescent : Prop := ∀ G n Ψ c f s a b d, BoundedNumberFieldZero G → Frame n Ψ c s a b d → SingularRootsCondition n Ψ c f →
  (ExistsIntegralCertificate n Ψ c f ℚ fun _ => True) → ∃ (F : Type) (_ : Field F) (_ : NumberField F),
    DegreeDiscriminantBounded (scaledGrowthBound G n) (scaledGrowthBound G n) F ∧ ExistsIntegralCertificate n Ψ c f F fun q => logHeight₁ q ≤ scaledGrowthBound G n
def FrameCountHeightInequality : Prop := ∀ n (J : ℕ) Ψ c f s a b d (F : Type) [Field F] [NumberField F] (g a' b' : ℤ),
  Frame n Ψ c s a b d → SingularRootsCondition n Ψ c f → DegreeDiscriminantBounded J J F → (ExistsIntegralCertificate n Ψ c f F fun q => logHeight₁ q ≤ J) →
  a = g * a' → b = g * b' → IsCoprime a' b' → homogeneousEval3 f a' b' ≠ 0 →
  max a'.natAbs b'.natAbs ≤ 2 ^ (J + auxDegreeBound3 n) ^ 3 ∨
    radical2 (homogeneousEval3 f a' b').natAbs ^ quadraticDegreeBound n * max a'.natAbs b'.natAbs ^ (2 * quadraticDegreeBound n + 1) ≤
      radicalOfValuationsBelowSeven s ^ quadraticDegreeBound n * 2 ^ (J + auxDegreeBound3 n) ^ 6 * max a'.natAbs b'.natAbs ^ (quadraticDegreeBound n * f.natDegree)
def FrameHeightBounds : Prop := ∀ n Ψ c s a b d (g a' b' : ℤ), Frame n Ψ c s a b d → a = g * a' → b = g * b' →
  ∀ i, (s i).natAbs ≤ 2 ^ (3 * n + 2) * max a'.natAbs b'.natAbs

def OddCubicSupportExclusionReduction : Prop := DyadicFlowAndComplexTransfer → NoOcticSpecialPlace → NoDyadicResidueGapSeven → OddRadicalCubicSupportExclusion
def ReductionImplication : Prop := CharZeroFourPolynomialDegreeBound → LowGenusModelExistence → OddRadicalCubicSupportExclusion → ApproximationDichotomy
def UniformCountReduction : Prop := ∀ e K G ρ, HomogeneousRelationOrBound e K → BinaryFormRadicalBound ρ → BoundedNumberFieldZero G → FrameExistence3 → ExistsSmallCoverPolynomial → ChartModelExists →
  ApproximationDichotomy → GrowthParametersOfFewOptimal → BoundedGrowthParameterDescent → FrameCountHeightInequality → FrameHeightBounds → HeightBoundStatement2 e K G ρ

end ArithmeticCore.DiophantineExamples.ExplicitInequalities2
