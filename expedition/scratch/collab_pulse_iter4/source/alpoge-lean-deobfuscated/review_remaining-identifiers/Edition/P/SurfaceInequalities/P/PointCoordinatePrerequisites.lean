/- Reading edition
Defines unit separation of points, admissible Galois-equivariant coordinates with
archimedean and prime bounds, and statements on splitting fields, coordinate selection,
pole orders, bad places and heights, bundled as point prerequisites.
-/

import P.SurfaceInequalities.N.NumberFieldPlacePrerequisites

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame

open Module NumberField Coordinates4 MvPolynomial
open scoped Classical

section

variable {k : Type} [Field k] (v : k → ℝ) {s r : ℕ} (b : Fin s → k)

def UnitSeparated : Prop := (∀ i, v (b i) = 1) ∧ ∀ i j, i ≠ j → v (b i - b j) = 1

def evalPartialDeriv2 (p : MvPolynomial (Fin s) ℤ) (i : Fin s) : k := aeval b (pderiv i p)

variable (u : Fin r → Fin s → k)

structure AuxiliaryParameters2 (p : ℕ) : Prop where
  rank : ∃ (ρ : Fin r → k) (c : Fin s × Fin s → k), (∀ a, v (p * ρ a) ≤ 1) ∧ (∀ π, v (c π) ≤ 1) ∧
    ∀ a π, v (dividedDifference4 b (u a) π - c π * ρ a) ≤ 1
  coord : ∀ a i, v (p * u a i) ≤ v (b i)
  unit : ∀ a i, v (b i) = 1 → v (p * u a i) < 1
  ratio : ∀ a i j l, j ≠ i → l ≠ i → v (b i - b j) = v (b i - b l) →
    v (p * (dividedDifference4 b (u a) (i, j) - dividedDifference4 b (u a) (i, l))) < 1

def HasBoundedRatiosAndSlopes (η : ℝ) : Prop := ∀ a, (∀ i, v (u a i / b i) ≤ Real.exp η) ∧ ∀ π, v (dividedDifference4 b (u a) π) ≤ Real.exp η

end

section

variable (F : Type) [Field F] [Algebra F Qbar] {s r : ℕ} (b : Fin s → Qbar)

structure PointBounds2 : Prop where
  inj : Function.Injective b
  ne : ∀ i, b i ≠ 0
  stability_of_bounds : ∀ (γ : Qbar ≃ₐ[F] Qbar) i, ∃ j, γ (b i) = b j

structure AdmissibleCoords (u : Fin r → Fin s → Qbar) (η : ℝ) : Prop where
  hEquivariant : ∀ (γ : Qbar ≃ₐ[F] Qbar) i j, γ (b i) = b j → ∀ a, γ (u a i) = u a j
  inf : ∀ σ : Qbar →+* ℂ, HasBoundedRatiosAndSlopes (fun a => ‖σ a‖) b u η
  fin : ∀ v : AbsoluteValue Qbar ℝ, IsNonarchimedean v → ∀ p : ℕ, p.Prime → v p < 1 → AuxiliaryParameters2 v b u p

end

def UniformRepresentability : Prop := ∀ d s : ℕ, ∃ D : ℕ, ForallNumberField fun F _ _ _ => finrank ℚ F ≤ d → ∀ b : Fin s → Qbar, PointBounds2 F b →
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra E Qbar), finrank ℚ E ≤ D ∧ IsInBaseField F ≤ IsInBaseField E ∧
    (∀ i, IsInBaseField E (b i)) ∧ ∀ γ : Qbar ≃ₐ[F] Qbar, ∃ φ : E →+* E, ∀ a, up (φ a) = γ (up a)
def SplitStatement : Prop := PlaceProperties → UniformRepresentability

def LocalCharacterization : Prop := ∀ (n : ℕ) (q : MvPolynomial (Fin n) ℤ), q ≠ 0 → ∃ Y : Finset (MvPolynomial (Fin n) ℤ),
  ∀ b : Fin n → Qbar, aeval b q = 0 → ∃ q' ∈ Y, aeval b q' = 0 ∧ evalPartialDeriv2 b q' ≠ 0
def ResidueDegreesOfPrerequisites : Prop := LocalCharacterization

def CoordinateConditions : Prop := ∀ (k : Type) [Field k] (s : ℕ),
  (∀ (n : ℕ) (g : Fin n → Fin s → k), LinearIndependent k g → ∃ (r : ℕ) (T : Fin r → Fin s), Function.Injective T ∧
    n + r = s ∧ ∀ y : Fin s → k, y ≠ 0 → (∀ i ∉ Set.range T, y i = 0) →
      LinearIndependent k (Fin.cons y g : Fin (n + 1) → Fin s → k)) ∧
  ∀ (r r' : ℕ) (u : Fin r' → Fin s → k) (T : Fin r → Fin s), (LinearIndependent k fun t a => u a (T t)) →
    ∃ σ : Fin r → Fin r', LinearIndependent k fun a => u (σ a)
def CoordinateSelection : Prop := CoordinateConditions

def LogMinorBounds : Prop := ∀ (v : AbsoluteValue Qbar ℝ) (s r : ℕ) (b : Fin s → Qbar) (u : Fin r → Fin s → Qbar),
  (∀ η, 0 ≤ η → HasBoundedRatiosAndSlopes v b u η → logSupDividedDifferenceDet v b u r ≤ r * (r + η)) ∧
  (∀ η, 0 ≤ η → (∀ a π, v (dividedDifference4 b (u a) π) ≤ Real.exp η) → logSupDividedDifferenceDet v b u 1 ≤ η) ∧
  (IsNonarchimedean v → ∀ p : ℕ, p ≠ 0 → AuxiliaryParameters2 v b u p →
    logSupDividedDifferenceDet v b u r ≤ logSupDividedDifferenceDet v b u 1 ∧ ∀ a π, v (p * dividedDifference4 b (u a) π) ≤ 1)
def PoleOrderBound : Prop := LogMinorBounds

def UnitCoordinateBound : Prop := ForallNumberField fun F _ _ _ => ∀ (P : PrimeUniformizerData F) (s r : ℕ) (b : Fin s → Qbar)
  (u : Fin r → Fin s → Qbar) (η : ℝ) (v : AbsoluteValue Qbar ℝ) (l : FinitePlace F), PointBounds2 F b → AdmissibleCoords F b u η →
    IsCompatible6 v l → UnitSeparated v b → ∀ a i, v (u a i) ≤ v (up (P.π l / P.p l))
def UnitCoordinateReduction : Prop := PlaceProperties → UnitCoordinateBound

def BadPlaceBound : Prop := ∀ d s : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ForallNumberField fun F _ _ _ => finrank ℚ F ≤ d → ∀ b : Fin s → Qbar,
  PointBounds2 F b → ∃ S : Finset (FinitePlace F), ∑ l ∈ S, logAbsNorm l ≤ C * (ht b + 1) ∧
    ∀ l ∉ S, ∀ v, IsCompatible6 v l → UnitSeparated v b
def SpreadPlaceBound : Prop := PlaceProperties → UniformRepresentability → BadPlaceBound

def CoordinateHeightBound2 : Prop := ∀ d s : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ForallNumberField fun F _ _ _ => finrank ℚ F ≤ d →
  ∀ (b : Fin s → Qbar) (r : ℕ) (u : Fin r → Fin s → Qbar) (η : ℝ), 0 ≤ η → PointBounds2 F b → AdmissibleCoords F b u η →
    ∀ a, ht (u a) ≤ η + C * (ht b + logAbsDiscriminant2 F + 1)
def CoordinateHeightReduction3 : Prop := PlaceProperties → UnitCoordinateBound → BadPlaceBound → CoordinateHeightBound2

structure PointPrerequisites : Prop where
  split : UniformRepresentability
  vanishing_of_vanishing_on_generators : LocalCharacterization
  coords : CoordinateConditions
  pole : LogMinorBounds
  unit : UnitCoordinateBound
  seriesBound2 : BadPlaceBound
  height : CoordinateHeightBound2

end ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame
