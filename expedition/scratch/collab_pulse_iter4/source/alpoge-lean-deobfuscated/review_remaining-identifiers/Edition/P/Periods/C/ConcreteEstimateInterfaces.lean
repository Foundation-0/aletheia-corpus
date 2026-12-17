/- Reading edition
Defines the propositional interfaces used by the concrete estimates, covering theta span
embeddings, Galois mask compatibility, height rules, projection restrictions, prime
bounds, reduction conditions, and monotonicity of bound classes.
-/

import P.Periods.A.ArithmeticThetaSystemsAndHeightGrowth
import P.AdditionalResults.A.AbelianHeightAndPeriodStatements
import P.Periods.D.DoubleJumpBoundSpecification

namespace PeriodLatticeRealization.ConcreteEstimates

open Transcendence.K Torsion5 Matrix AbelianVarietyGalois NumberField Height Module CategoryTheory AlgebraicGeometry ArithmeticThetaSystem IsDedekindDomain

abbrev forallSystems (p : ∀ {g k : ℕ} {Γ : Subgroup (RingAut ℂ)}, ArithmeticThetaSystem g k Γ → Prop) : Prop :=
  ∀ g k Γ (X : ArithmeticThetaSystem g k Γ), p X

def ThetaSpanEmbedding : Prop := forallSystems fun {g _ _} X => ∃ (m : ℕ) (ψ : Fin m → V (Fin g) → ℂ) (f : _ → Fin m → ℂ) (Λ : _),
  Submodule.span ℂ (Set.range ψ) = latticeSectionSpace X.Ω X.lattice (16 ^ 2) ∧ IsProjectiveLatticeEmbedding f Λ ∧
    (∀ a, remaining_condition X.Ω a ∈ Λ ↔ a ∈ X.periodLattice3) ∧ ∀ a, ∃ κ : ℂ, κ ≠ 0 ∧ (ψ · a) = κ • f (remaining_condition X.Ω a)

def ExistsPackedMaskImage : Prop := forallSystems fun X => ∀ σ a, ∃ a', X.ValuesConjugate σ a a'

def PackedMaskCompatible : Prop := forallSystems fun {g _ _} X => ∀ σ,
  (∀ a a' b b', X.ValuesConjugate σ a a' → b - a ∈ X.periodLattice3 → (X.ValuesConjugate σ b b' ↔ b' - a' ∈ X.periodLattice3)) ∧
    (∀ a a' : RatCharSpace (Fin g), X.action σ a = a' → X.ValuesConjugate σ (withTensor a) (withTensor a')) ∧ ∀ a a', X.ValuesConjugate σ a a' → X.ValuesConjugate σ⁻¹ a' a

def PackedMaskSubtractive : Prop := forallSystems fun X => ∀ σ a a' b b', X.ValuesConjugate σ a a' → X.ValuesConjugate σ b b' → X.ValuesConjugate σ (a - b) (a' - b')

def NormalTorsionKernel : Prop := forallSystems fun {g k Γ} X => ∀ N ≠ 0, Even N → X.IsVirtuallyStableFamily N (scaledThetaCoordinate N X.Ω) ∧
  (∀ a, ∃ b, scaledThetaCoordinate N X.Ω b a ≠ 0) ∧ ∀ d, Γ.index ≠ 0 → Γ.index ≤ d →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (i : L →+* ℂ), finrank ℚ L ≤ (d * fixedClassDegreeFactorial g k N).factorial ∧
      ∀ a, X.IsGaloisFixed a → ∃ y, LatticeDescription i y (scaledThetaCoordinate N X.Ω · a)

def NormalizedHeightIndependent : Prop := ∀ (ι L L' : Type) [Fintype ι] [Field L] [NumberField L] [Field L'] [NumberField L']
  (i : L →+* ℂ) (i' : L' →+* ℂ) (v : ι → ℂ) y y', LatticeDescription i y v → LatticeDescription i' y' v →
    logHeight y / finrank ℚ L = logHeight y' / finrank ℚ L'

def HeightComparison3 : Prop := forallSystems fun {g _ Γ} X => ∀ (r s : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ]
  (F : ι → V (Fin g) → ℂ) (G : κ → V (Fin g) → ℂ), Γ.index ≠ 0 → X.IsVirtuallyStableFamily r F → X.IsVirtuallyStableFamily s G →
    (∀ a, ∃ l, F l a ≠ 0) → ∃ (L : Type) (_ : Field L) (_ : NumberField L) (i : L →+* ℂ) (c : ℝ), ∀ a, X.IsGaloisFixed a →
      ∃ x y, LatticeDescription i x (F · a) ∧ LatticeDescription i y (G · a) ∧ r ^ 2 * logHeight y ≤ s ^ 2 * logHeight x + c

def FixedHeightRules : Prop := forallSystems fun {g _ Γ} X => ∀ a (η : ℝ), X.IsGaloisFixed a →
  (∀ (r : ℕ) (ι : Type) [Fintype ι] (F : ι → V (Fin g) → ℂ), Γ.index ≠ 0 → X.IsVirtuallyStableFamily r F → (∀ x, ∃ l, F l x ≠ 0) →
    HasQuadraticHeightGrowth2 F a (r ^ 2 * η) → X.HasThetaHeightBound a η) ∧ ∀ (ν : ℕ) a', ν ≠ 0 → ν • a - a' ∈ X.periodLattice3 →
      X.IsGaloisFixed a' ∧ (X.HasThetaHeightBound a η → X.HasThetaHeightBound a' (ν ^ 2 * η))

def EffectiveEnlargedHeightTransfer : Prop := forallSystems fun {_ _ Γ} X => ∀ g' k' (Y : ArithmeticThetaSystem g' k' Γ) (φ : Hom Y X) b, φ.IsIsometricEmbedding →
  (X.IsGaloisFixed (φ.real b) ↔ Y.IsGaloisFixed b) ∧ (Γ.index ≠ 0 → Y.IsGaloisFixed b → ∀ η, X.HasThetaHeightBound (φ.real b) η ↔ Y.HasThetaHeightBound b η)

def EightfoldRetraction2 : Prop := forallSystems fun {g _ Γ} X => ∃ (W : ArithmeticThetaSystem (8 * g) 1 Γ) (ψ : Hom X W) (χ : Hom W X),
  ψ.IsIsometricEmbedding ∧ ∀ a, χ.real (ψ.real a) = a

def DeterminingProjectionExists : Prop := forallSystems fun {g k _} X => ∀ r t a, g + k + r ≤ t → r ≠ 0 → Even r → X.IsGaloisFixed a →
  ¬ X.IsDeterminingOrbit r a → ∃ (p : _) (q : V (Fin g) →ₗ[ℝ] V (Fin g)), X.CompatibleProjection p (relationSquareBound t).factorial ∧
    (∀ x, withTensor (p x) = q (withTensor x)) ∧ ∃ x, (relationSquareBound t).factorial • a - q x ∈ X.periodLattice3

def ProjectionRestriction : Prop := forallSystems fun {g k Γ} X => ∀ c p (q : V (Fin g) →ₗ[ℝ] V (Fin g)), c ≠ 0 →
  X.CompatibleProjection p c → (∀ x, withTensor (p x) = q (withTensor x)) →
    ∃ g' < g, ∃ (Y : ArithmeticThetaSystem g' (k * k * c) Γ) (φ : Hom Y X), φ.IsIsometricEmbedding ∧ ∀ x, ∃ b, φ.real b = q x

abbrev AdmissibleConstants (e C : ℕ → ℕ → ℕ) : Prop := ∀ t, HeightFunctions.MatrixHeightBound t (e t) (C t)

def ShiftHeightGrowth : Prop := ∀ e C (g N d : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (a : V (Fin g)) (L : Type) [Field L]
  [NumberField L] (i : L →+* ℂ) (y : ℕ → LayeredIndex (Fin g) N → L) (η : ℝ), AdmissibleConstants e C → g ≠ 0 → 2 * reductionConstant g ≤ N →
  4 ∣ N → CellAssignment Ω → finrank ℚ L ≤ d → (∀ j, LatticeDescription i (y j) (trivialAbelianVariety N Ω (j • a))) → HasQuadraticHeightGrowth y η →
  IsZariskiDenseOrbit N (auxiliaryHeightSum e C g N d) Ω (fun j : ℕ => j • a) → 1 + logHeight (y 0) ≤ thetaLowerLengthBound e C g N d * η ∧
    ∀ j : ℕ, logHeight (y j) ≤ η * j ^ 2 + logHeight (y 0) + 4 ^ g * d

def DeterminingOrbitConsequences : Prop := forallSystems fun {g k _} X => ∀ r N n a, N ≠ 0 → Even N → r ≠ 0 →
  ((n + 2) * N ^ 2).factorial ∣ r → X.IsDeterminingOrbit r a → IsZariskiDenseOrbit N n X.Ω (fun j : ℕ => j • (N : ℝ) • a) ∧ ∀ σ, X.IsGaloisFixed a →
    (∀ j < (16 * (N * k) ^ 2) ^ g, ∃ κ : ℂ, σ.1 ∘ (scaledThetaCoordinate N X.Ω · (j • a)) = κ • (scaledThetaCoordinate N X.Ω · (j • a))) →
      X.CancelsOnSteps σ (scaledThetaCoordinate N X.Ω)

def HasEqualNonzeroNorms {L ι : Type} [Field L] {p : ℕ} [Fact p.Prime] (f : L →+* PadicAlgCl p) (y : ι → L) : Prop :=
  ∀ b b', y b ≠ 0 → y b' ≠ 0 → ‖f (y b)‖ = ‖f (y b')‖

def ResidueCongruenceRigidity : Prop := ∀ (g p : ℕ) [Fact p.Prime] (Ω : Matrix (Fin g) (Fin g) ℂ) (e : AlgNumbers →+* ℂ)
  (ι : AlgNumbers →+* PadicAlgCl p) (y : LayeredIndex (Fin g) 8 → AlgNumbers) (σ : RingAut ℂ) (γ : RingAut AlgNumbers) (a a' : RatCharSpace (Fin g)) (n : ℕ) (κ : ℂ),
  CellAssignment Ω → p ≠ 2 → LatticeDescription e y (thetaNullValue 8 Ω) → HasEqualNonzeroNorms ι y → (∀ z, σ (e z) = e (γ z)) → ActsByResiduePower ι 1 γ → ¬ p ∣ n →
  n • (a - a') ∈ intLattice _ → σ ∘ (scaledThetaCoordinate 4 Ω · (withTensor a)) = κ • (scaledThetaCoordinate 4 Ω · (withTensor a')) → a - a' ∈ intLattice _

def BadPrimesBounded : Prop := ∀ (L : Type) [Field L] [NumberField L],
  (∀ (ι : Type) [Fintype ι] (y : ι → L), ∃ S : Finset ℕ, ∑ p ∈ S, Real.log p ≤ 2 * Fintype.card ι * logHeight y ∧
    ∀ (p : ℕ) [Fact p.Prime] (f : L →+* PadicAlgCl p), p ∉ S → HasEqualNonzeroNorms f y) ∧
  (∃ S : Finset ℕ, ∑ p ∈ S, Real.log p ≤ Real.log |(discr L : ℝ)| ∧ ∀ (p : ℕ) [Fact p.Prime] (f : L →+* AlgNumbers)
    (ι : AlgNumbers →+* PadicAlgCl p) (γ : RingAut AlgNumbers), p ∉ S → ActsByResiduePower ι 1 γ → ∀ z, γ (f z) = f z) ∧
  ∀ S : Finset ℕ, ∃ T : Finset (HeightOneSpectrum (𝓞 L)), ∑ w ∈ T, Real.log (Ideal.absNorm w.asIdeal) ≤
    finrank ℚ L * ∑ p ∈ S, Real.log p ∧ ∀ w ∉ T, ∀ p ∈ S, p.Prime → (p : 𝓞 L) ∉ w.asIdeal

def LevelScaling : Prop := ∀ e C, AdmissibleConstants e C → forallSystems fun {g k Γ} X => ∀ d t a (η : ℝ), g ≠ 0 → g + k ≤ t →
  Γ.index ≠ 0 → Γ.index ≤ d → X.IsGaloisFixed a → X.HasThetaHeightBound a η → X.IsDeterminingOrbit (evenFactorialBound e C d t) a →
    X.LowHeight (heightIncrementBound e C d t) (heightIncrementBound e C d t * η)

def FinalHeightBound : Prop := ∀ e C, AdmissibleConstants e C → ∀ G Γ (X : ArithmeticThetaSystem G 1 Γ) d a (η : ℝ), Γ.index ≠ 0 → Γ.index ≤ d →
  X.IsGaloisFixed a → X.HasThetaHeightBound a η → X.IsNearTorsion a (iteratedHeightBound e C G d) η

def IsComplexStableSpan {g : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ) (U : Submodule ℚ (RatCharSpace (Fin g))) : Prop :=
  ∀ v ∈ Submodule.span ℝ (withTensor '' U), ∀ w, remaining_condition Ω w = Complex.I • remaining_condition Ω v → w ∈ Submodule.span ℝ (withTensor '' U)

def VanishingSectionExists : Prop := forallSystems fun {g _ _} X => ∀ (U : Submodule ℚ (RatCharSpace (Fin g))) (ν : ℕ), U ≠ ⊤ → ν ≠ 0 →
  IsComplexStableSpan X.Ω U → ∃ r ≠ 0, Even r ∧ ∃ F ≠ 0, IsLatticeSection X.Ω X.lattice (r ^ 2) F ∧
    ∀ x, ∀ v ∈ Submodule.span ℝ (withTensor '' U), ν • x - v ∈ X.periodLattice3 → F x = 0

def IsDeterminingSet {g k Γ} (X : ArithmeticThetaSystem g k Γ) (S : Set (V (Fin g))) : Prop :=
  ∀ r ≠ 0, Even r → ∀ F, IsLatticeSection X.Ω X.lattice (r ^ 2) F → (∀ x ∈ S, F x = 0) → F = 0

def DenseOrbitUnramified : Prop := forallSystems fun {g _ Γ} X => ∀ a (ν : ℕ), g ≠ 0 → ν ≠ 0 →
  IsDeterminingSet X (.range fun ρ : Hom X X => ρ.real a) → ν • a ∉ X.periodLattice3 ∧ ∀ g' k' (Y : ArithmeticThetaSystem g' k' Γ)
    (φ : Hom Y X) b, ν • a - φ.real b ∈ X.periodLattice3 → ∀ S, Y.HasTrivialInertiaOutside S → X.HasTrivialInertiaOutside S

def SubsystemIsogenyLift : Prop := forallSystems fun {g _ Γ} X => ∀ G (W : ArithmeticThetaSystem G 1 Γ) (ψ : Hom X W) (χ : Hom W X) g' k'
  (Y : ArithmeticThetaSystem g' k' Γ) (φ : Hom Y W) a b (ν : ℕ), ψ.IsIsometricEmbedding → (∀ x, χ.real (ψ.real x) = x) → φ.IsIsometricEmbedding →
  ν ≠ 0 → IsDeterminingSet X (.range fun j : ℤ => j • a) → ν • ψ.real a - φ.real b ∈ W.periodLattice3 →
    ∃ (N : Matrix (Fin g') (Fin g) ℂ) (Q : Matrix (Fin g) (Fin g') ℂ), Q * N = k' • 1 ∧
      (∀ x ∈ X.periodLattice3, ∃ l, N *ᵥ remaining_condition X.Ω x = remaining_condition Y.Ω (localShiftPoint l)) ∧
        ∀ l, ∃ x ∈ X.periodLattice3, Q *ᵥ remaining_condition Y.Ω (localShiftPoint l) = remaining_condition X.Ω x

abbrev forallChartData (p : ∀ {K : ComplexSubfield} [NumberField K] {A : AbelianVariety3 K} {e : AlgNumbers →+* ℂ} {m : ℕ}, importedCharts A.X (Fin m) →
    ((Fin (dim A) → ℂ) →+ CoordinateFamily A (e.comp (algebraMap K AlgNumbers))) → Prop) : Prop :=
  ∀ (K : ComplexSubfield) [NumberField K] (A : AbelianVariety3 K) (e : AlgNumbers →+* ℂ) m (c : importedCharts A.X (Fin m)) U (t : Fin (dim A) → _) u,
    IsNormalizedExponential (U := U) t u → p (e := e) c u

def ThetaUniformizationExists : Prop := forallChartData fun c u => ∃ k, Nonempty (ThetaCoordinateUniformization c u k)

def LawExists : Prop := forallChartData fun c u => ∀ k (Z : ThetaCoordinateUniformization c u k), ∃ X, Z.IsLaw2 X

def QuarticFormLawMatch : Prop := forallChartData fun c u => ∀ k (Z : ThetaCoordinateUniformization c u k) X, Z.IsLaw2 X →
  X.IsVirtuallyStableFamily 2 Z.fourFormProduct ∧ (∀ a, ∃ i, Z.fourFormProduct i a ≠ 0) ∧ ∀ σ a a', X.ValuesConjugate σ a a' ↔ Z.HasLabelSymmetry σ.1 a a'

def PointThetaCorrespondence : Prop := forallChartData fun {K _ A e m} c u => ∀ k (Z : ThetaCoordinateUniformization c u k) X (P : CoordinateFamily A (RingHom.id K)),
  Z.IsLaw2 X → ∃ a, X.IsGaloisFixed a ∧ ∀ j : ℤ, Z.CoversPoint (j • P) (j • a) ∧ (j • a ∈ X.periodLattice3 ↔ j • P = 0) ∧
    ∀ y y' : Fin m → K, c.IsChartCoordinates (j • P).schemeHom y → c.IsChartCoordinates (-(j • P)).schemeHom y' → ∃ w,
      LatticeDescription (e.comp (algebraMap K AlgNumbers)) w (Z.fourFormProduct · (j • a)) ∧ logHeight w = 2 * (logHeight y + logHeight y')

def DenseOrbitDetermines : Prop := forallChartData fun {K _ A _ _} c u => ∀ k (Z : ThetaCoordinateUniformization c u k) X (α : Type)
  (P : α → CoordinateFamily A (RingHom.id K)) (a : α → _), Z.IsLaw2 X → (∀ j, Z.CoversPoint (P j) (a j)) →
    (∀ O : A.X.left.Opens, (O : Set A.X.left).Nonempty → ∃ j, ⊤ ≤ (P j).schemeHom ⁻¹ᵁ O) → IsDeterminingSet X (.range a)

def EndomorphismLifts : Prop := forallChartData fun {_ _ A _ _} c u => ∀ k (Z : ThetaCoordinateUniformization c u k) X
  (f : Grp.mk A.X ⟶ Grp.mk A.X), Z.IsLaw2 X →
    ∃ ρ : Hom X X, ∀ a, (Z.cover (ρ.real a)).hom = (Z.cover a).hom ≫ f.hom.hom

def GoodReductionAwayFrom2 : Prop := forallChartData fun {K _ A _ _} c u => ∀ k (Z : ThetaCoordinateUniformization c u k) X S (w : FinitePlace6 K), Z.IsLaw2 X →
  X.HasTrivialInertiaOutside S → (∀ p ∈ S, p.Prime → (p : 𝓞 K) ∉ w.asIdeal) → GoodReduction3 A w

def ClassicalThetaNullHeight : Prop := ∀ g (Ω : NumberFieldHeights4.sourceSiegel g) (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) y,
  LatticeDescription i y (thetaNullValue 8 Ω.1) → NumberFieldHeights4.ThetaHeightBounded Ω (128 * finrank ℚ L) (128 * logHeight y)

def CanonicalHeightLimitExists : Prop := ∀ (g N : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (a : V (Fin g)) (L : Type) [Field L] [NumberField L]
  (i : L →+* ℂ) (y : ℕ → LayeredIndex (Fin g) N → L), CellAssignment Ω → N ≠ 0 → 4 ∣ N → (∀ j, LatticeDescription i (y j) (trivialAbelianVariety N Ω (j • a))) →
    ∃ η : ℝ, Filter.Tendsto (fun j : ℕ => logHeight (y j) / j ^ 2) Filter.atTop (nhds η)

open NumberFieldHeights4 in
def FinalBoundProperties : Prop := ∀ e C, AdmissibleConstants e C → TorsionOrHeightLowerBound (scaledFinalBound e C) ∧ BadReductionHeightBound (scaledFinalBound e C) ∧
  CyclicOrbitPeriodBound (scaledFinalBound e C) ∧
    ∀ c, NumberFieldHeights4.IsWeightedPerturbation c → EndomorphismOrbitPeriodBound fun g d => scaledFinalBound e C g d * (c (g, d, 1) + 1)

def TranscendenceBasisAlgSize : Prop := ∀ e C : ℕ → ℕ → ℕ, (Computable₂ e → Computable₂ C → Computable₂ (scaledFinalBound e C)) ∧
  ∀ G, Closed2.Good G → (∀ t n, e t n ≤ G (t + n)) → (∀ t n, C t n ≤ G (t + n)) →
    ∀ g d, scaledFinalBound e C g d ≤ Closed2.jump2^[3] G (g + d)

open NumberFieldHeights4 in
def MonotoneBoundClasses : Prop := ∀ c c' : ℕ → ℕ → ℕ, (∀ g d, c g d ≤ c' g d) → (TorsionOrHeightLowerBound c → TorsionOrHeightLowerBound c') ∧
  (BadReductionHeightBound c → BadReductionHeightBound c') ∧ (CyclicOrbitPeriodBound c → CyclicOrbitPeriodBound c') ∧
    (EndomorphismOrbitPeriodBound c → EndomorphismOrbitPeriodBound c')

def IntegralAndThueCorollaries : Prop := NumberFieldHeights4.CanonicalHeightExists ∧ FinalBoundProperties ∧ TranscendenceBasisAlgSize ∧ MonotoneBoundClasses

end PeriodLatticeRealization.ConcreteEstimates
