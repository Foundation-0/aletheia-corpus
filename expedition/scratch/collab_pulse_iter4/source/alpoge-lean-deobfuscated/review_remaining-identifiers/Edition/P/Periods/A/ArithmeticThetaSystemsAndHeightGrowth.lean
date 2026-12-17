/- Reading edition
Defines arithmetic theta systems, compatible morphisms and uniformizations, quadratic
height growth along point multiples, prime-to-p torsion invariance, and explicit recursive
bounds.
-/

import P.Periods.R.RationalizationSubgroupsOfThetaSections
import P.Periods.C.ComputableThetaLengthBoundFormulas
import P.Periods.T.ThetaUniformizationHeightCriteria

namespace PeriodLatticeRealization

open Transcendence.K Torsion5 Matrix AbelianVarietyGalois NumberField Height Module CategoryTheory

def HasQuadraticHeightGrowth2 {g : ℕ} {ι : Type} (F : ι → V (Fin g) → ℂ) (a : V (Fin g)) (η : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ j : ℕ in Filter.atTop, ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : ι → L),
    LatticeDescription i y (F · (j • a)) → logHeight y ≤ finrank ℚ L * ((η + ε) * j ^ 2)

noncomputable def scaledThetaCoordinate {g : ℕ} (N : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (b : LayeredIndex (Fin g) N) (a : V (Fin g)) : ℂ :=
  trivialAbelianVariety N Ω ((N : ℝ) • a) b

namespace ArithmeticThetaSystem

variable {g k g' k' : ℕ} {Γ : Subgroup (RingAut ℂ)} (X : ArithmeticThetaSystem g k Γ)

noncomputable def periodLattice3 : AddSubgroup (V (Fin g)) := X.lattice.map ratToRealLinear.toAddMonoidHom

def ValuesConjugate (σ : Γ) (a a' : V (Fin g)) : Prop := ∀ r ≠ 0, Even r → ∃ κ : ℂ, κ ≠ 0 ∧ ∀ F F',
  IsLatticeSection X.Ω X.lattice (r ^ 2) F → IsLatticeSection X.Ω X.lattice (r ^ 2) F' →
    ConjugateOnRationalClasses σ.1 (X.action σ) F F' → σ.1 (F a) = κ * F' a'

def IsGaloisFixed (a : V (Fin g)) : Prop := ∀ σ, X.ValuesConjugate σ a a

def CancelsOnSteps (σ : Γ) {ι : Type} (F : ι → V (Fin g) → ℂ) : Prop :=
  ∃ d : ℂ, d ≠ 0 ∧ ∀ l, ConjugateOnRationalClasses σ.1 (X.action σ) (F l) (d • F l)

structure IsVirtuallyStableFamily (r : ℕ) {ι : Type} (F : ι → V (Fin g) → ℂ) : Prop where
  ne_zero : r ≠ 0
  even : Even r
  form : ∀ l, IsLatticeSection X.Ω X.lattice (r ^ 2) (F l)
  exists_conj_scalar : ∃ H : Subgroup Γ, H.index ≠ 0 ∧ ∀ σ ∈ H, X.CancelsOnSteps σ F

def HasThetaHeightBound (a : V (Fin g)) (η : ℝ) : Prop := 0 ≤ η ∧ ∀ (r : ℕ) (ι : Type) [Fintype ι] (F : ι → V (Fin g) → ℂ),
  X.IsVirtuallyStableFamily r F → HasQuadraticHeightGrowth2 F a (r ^ 2 * η)

structure Hom (Y : ArithmeticThetaSystem g' k' Γ) (X : ArithmeticThetaSystem g k Γ) where
  hLattice10 : RatCharSpace (Fin g') →ₗ[ℚ] RatCharSpace (Fin g)
  real : V (Fin g') →ₗ[ℝ] V (Fin g)
  realTensor : ∀ a, real (withTensor a) = withTensor (hLattice10 a)
  linear : ∃ N : Matrix (Fin g) (Fin g') ℂ, ∀ a, remaining_condition X.Ω (real a) = N *ᵥ remaining_condition Y.Ω a
  lattice : ∀ a ∈ Y.lattice, hLattice10 a ∈ X.lattice
  action : ∀ σ (a a' : RatCharSpace (Fin g')), Y.action σ a = a' → X.action σ (hLattice10 a) = hLattice10 a'

variable {X} in
structure Hom.IsIsometricEmbedding {Y : ArithmeticThetaSystem g' k' Γ} (φ : Hom Y X) : Prop where
  isometry : ∀ a b, sym (φ.real a) (φ.real b) = sym a b
  reflects : ∀ a, φ.hLattice10 a ∈ X.lattice → a ∈ Y.lattice

def IsDeterminingOrbit (r : ℕ) (a : V (Fin g)) : Prop :=
  ∀ F, IsLatticeSection X.Ω X.lattice (r ^ 2) F → (∀ j : ℕ, F (j • a) = 0) → F = 0

def FixesPrimeToPTorsion (σ : Γ) (p : ℕ) : Prop := ∀ (n : ℕ) y, ¬ p ∣ n → n • y = 0 → X.action σ y = y

def HasTrivialInertiaOutside (S : Finset ℕ) : Prop := ∀ (e : AlgNumbers →+* ℂ) (p : ℕ) [Fact p.Prime] (ι : AlgNumbers →+* PadicAlgCl p) (σ : Γ)
  (γ : RingAut AlgNumbers), p ∉ S → (∀ z, σ.1 (e z) = e (γ z)) → ActsByResiduePower ι 1 γ → X.FixesPrimeToPTorsion σ p

structure LowHeight (D : ℕ) (H : ℝ) : Prop where
  thetaNullValue : ∃ (L : Type) (_ : Field L) (_ : NumberField L) (i : L →+* ℂ) (y : _ → L),
    LatticeDescription i y (thetaNullValue 8 X.Ω) ∧ finrank ℚ L ≤ D ∧ logHeight y ≤ H
  smallPrimeSet : ∃ S, X.HasTrivialInertiaOutside S ∧ 1 + ∑ p ∈ S, Real.log p ≤ H

def IsNearTorsion (a : V (Fin g)) (B : ℕ) (η : ℝ) : Prop := ∃ ν, 0 < ν ∧ ν ≤ B ∧ (ν • a ∈ X.periodLattice3 ∨ ∃ g' ≤ g, ∃ k' ≤ B,
  ∃ (Y : ArithmeticThetaSystem g' k' Γ) (φ : Hom Y X) (b : _), φ.IsIsometricEmbedding ∧ ν • a - φ.real b ∈ X.periodLattice3 ∧ Y.LowHeight B (B * η))

end ArithmeticThetaSystem

structure ThetaCoordinateUniformization {K : ComplexSubfield} {A : AbelianVariety3 K} {σ : K →+* ℂ} {m g : ℕ} (c : importedCharts A.X (Fin m))
    (u : (Fin g → ℂ) →+ CoordinateFamily A σ) (k : ℕ) where
  Ω : Matrix (Fin g) (Fin g) ℂ
  linear : Matrix (Fin g) (Fin g) ℂ
  cover : V (Fin g) →+ CoordinateFamily A σ
  form : Fin m → V (Fin g) → ℂ
  siegelProof : CellAssignment Ω
  det_ne_zero : linear.det ≠ 0
  ne_zero : k ≠ 0
  coverEq : ∀ a, cover a = u (linear *ᵥ remaining_condition Ω a)
  kernel : ∀ a, cover a = 0 → ∃ l, a = localShiftPoint l
  exponent : ∀ l, cover (k • localShiftPoint l) = 0
  unitFactor2 : ∀ a, c.IsChartCoordinates (cover a).schemeHom (form · a)
  isSection4 : ∀ i, IsHolomorphicAtIdentity Ω 1 (form i)
  periodic : ∀ l, cover l = 0 → ∃ χ : ℂ, ∀ i, translateWitt 1 l (form i) = χ • form i

namespace ThetaCoordinateUniformization

variable {K : ComplexSubfield} {A : AbelianVariety3 K} {e : AlgNumbers →+* ℂ} {m g k : ℕ} {c : importedCharts A.X (Fin m)}
  {u : (Fin g → ℂ) →+ CoordinateFamily A (e.comp (algebraMap K AlgNumbers))} (Z : ThetaCoordinateUniformization c u k)

def fourFormProduct (i : Fin 4 → Fin m) (a : V (Fin g)) : ℂ :=
  Z.form (i 0) a * Z.form (i 1) (-a) * (Z.form (i 2) a * Z.form (i 3) (-a))

def HasLabelSymmetry (σ : RingAut ℂ) (a a' : V (Fin g)) : Prop := (Z.cover a').schemeHom = specMap2 (σ : ℂ →+* ℂ) ≫ (Z.cover a).schemeHom

structure IsLaw2 (X : ArithmeticThetaSystem g k (Invariant2 (e '' K))) : Prop where
  period : X.Ω = Z.Ω
  periods : ∀ a, a ∈ X.periodLattice3 ↔ Z.cover a = 0
  action : ∀ σ (a a' : RatCharSpace (Fin g)), X.action σ a = a' ↔ Z.HasLabelSymmetry σ.1 (withTensor a) (withTensor a')

def CoversPoint (P : CoordinateFamily A (RingHom.id K)) (a : V (Fin g)) : Prop :=
  (Z.cover a).schemeHom = specMap2 (e.comp (algebraMap K AlgNumbers)) ≫ P.schemeHom

end ThetaCoordinateUniformization

section Bounds

open Finset

def factorialDegreeBound3 (g k d : ℕ) : ℕ := (d * fixedClassDegreeFactorial g k (2 * reductionConstant g)).factorial

variable (e C : ℕ → ℕ → ℕ)

def auxiliaryHeightSum (g N d : ℕ) : ℕ := ((List.range (d + 1)).map fun t => thetaSamplingDegree (e t) g N (thetaSamplingHeightFactor g N d)).sum +
  (1 + boundedListsTotalLength (3 ^ (1 + thetaSamplingSumBound e C g N d * 2 + 4 ^ g * d + d)))

def evenFactorialBound (d t : ℕ) : ℕ := 2 * (∑ g ∈ range (t + 1), ∑ k ∈ range (t + 1),
  (auxiliaryHeightSum e C g (2 * reductionConstant g) (factorialDegreeBound3 g k d) + 2) * (2 * reductionConstant g) ^ 2).factorial

def heightIncrementBound (d t : ℕ) : ℕ := ∑ g ∈ range (t + 1), ∑ k ∈ range (t + 1),
  let N := 2 * reductionConstant g
  let D := factorialDegreeBound3 g k d
  (fieldDegreeHeightOverhead D + 2 * 64 ^ g + 2) * (((16 * (N * k) ^ 2) ^ g) ^ 2 + (4 ^ g * D + 2) * thetaLowerLengthBound e C g N D) *
    (D * N ^ 2) + D

def heightRecursionStep (d G : ℕ) (x : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let δ := (relationSquareBound (G + x.1 + evenFactorialBound e C d (G + x.1))).factorial
  (x.1 * x.1 * δ, x.2.1 * δ, x.2.2 + x.1 + x.2.1 + x.2.1 ^ 2 * heightIncrementBound e C d (G + x.1))

def iteratedHeightBound (G d : ℕ) : ℕ := ((heightRecursionStep e C d G)^[G + 1] (1, 1, 1)).2.2

def scaledFinalBound (g d : ℕ) : ℕ := 128 * (d + 1) * iteratedHeightBound e C (8 * g) d

end Bounds

end PeriodLatticeRealization
