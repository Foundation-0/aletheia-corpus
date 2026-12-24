/- Reading edition
Defines seven auxiliary polynomial relations, vanishing orders, Witt coordinate
submodules, and factorization hypotheses for a conditional height–conductor bound over
number fields.
-/

import P.Arithmetic.W.WittRuleSystemDimensionGains
import P.AdditionalResults.A.AbcAndEffectiveNumberFieldVariantsPart2
import P.CoordinateModels.H.HomogeneousFrobeniusLiftInSpan
import P.CoordinateModels.B.BoundedExponentPrimeFactorGroups

section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.HeightElimination
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField
open AuxiliaryTheory.CoordinateModels.PrimeFactorGroups (ex)

abbrev AuxVar2 (r : ℕ) : Type := Fin 11 ⊕ Fin 3 ⊕ Fin 3 × Fin (r ^ 2 + 1)
namespace AuxVar2
variable {r : ℕ}
abbrev unitA : AuxVar2 r := .inl 0
abbrev unitB : AuxVar2 r := .inl 1
abbrev initialWeight2 : AuxVar2 r := .inl 2
abbrev prodB : AuxVar2 r := .inl 3
abbrev a : AuxVar2 r := .inl 4
abbrev b : AuxVar2 r := .inl 5
abbrev c : AuxVar2 r := .inl 6
abbrev m : AuxVar2 r := .inl 7
abbrev s : AuxVar2 r := .inl 8
abbrev t : AuxVar2 r := .inl 9
abbrev energy : AuxVar2 r := .inl 10
abbrev q (i : Fin 3) : AuxVar2 r := .inr (.inl i)
abbrev u (v : Fin 3) (j : Fin (r ^ 2 + 1)) : AuxVar2 r := .inr (.inr (v, j))
end AuxVar2

def scale2 (r : ℕ) (v : Fin 3) : MvPolynomial (AuxVar2 r) ℤ := ∏ j, X (AuxVar2.u v j) ^ ex r j
def uReducedPowerProduct (r : ℕ) : MvPolynomial (AuxVar2 r) ℤ := ∏ v, ∏ j, X (AuxVar2.u v j) ^ (ex r j - 1)
def rel (r : ℕ) : Fin 7 → MvPolynomial (AuxVar2 r) ℤ :=
  ![X AuxVar2.initialWeight2 - scale2 r 0 * (scale2 r 2 * X (AuxVar2.q 1) + X AuxVar2.unitB ^ r * scale2 r 1 * X (AuxVar2.q 2)),
    X AuxVar2.prodB - scale2 r 1 * (scale2 r 2 * X (AuxVar2.q 0) - X AuxVar2.unitA ^ r * scale2 r 0 * X (AuxVar2.q 2)),
    X AuxVar2.a - X AuxVar2.unitA ^ r * X AuxVar2.initialWeight2,
    X AuxVar2.b - X AuxVar2.unitB ^ r * X AuxVar2.prodB,
    X AuxVar2.c - (X AuxVar2.a + X AuxVar2.b),
    X AuxVar2.m - (X AuxVar2.s * X AuxVar2.b + X AuxVar2.t * X AuxVar2.a),
    X AuxVar2.energy - uReducedPowerProduct r]
def auxVarOfIndex (r : ℕ) : ℕ → AuxVar2 r
  | 0 => AuxVar2.energy
  | _ + 1 => AuxVar2.c

def baseMultiplicity (m : ℕ) : ℕ := 8 * (m + 1) ^ 2
def degreeStepFactor (d κ j : ℕ) : ℕ := (8 * d) ^ j * (κ + 1)
def vanishingOrders (d s l m κ : ℕ) : ℕ → ℕ
  | 0 => baseMultiplicity m * (l - (2 * s + 1))
  | j + 1 => degreeStepFactor d κ (j + 1)
def indicatorWeight (d r s l m κ : ℕ) (τ : AuxVar2 r → ℝ) : ℕ → ℝ
  | 0 => d * baseMultiplicity m * ((τ AuxVar2.initialWeight2 + τ AuxVar2.prodB) * (l + s) + (τ AuxVar2.unitA + τ AuxVar2.unitB) * (l + 2 * s * r))
  | j + 1 => d * κ * max (τ AuxVar2.a) (max (τ AuxVar2.b) (τ AuxVar2.c)) +
      ((d - 1) * τ AuxVar2.c + τ AuxVar2.m) * ∑ i ∈ Finset.range (j + 1), (degreeStepFactor d κ (i + 1) : ℝ)
def requiredDegree (d r s l m κ : ℕ) : ℕ := 100 * d * r ^ 4 * (baseMultiplicity m * (l + s + 1) + degreeStepFactor d κ (d + 1))

def auxiliaryPolynomialExists (s l m κ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] [CharP K p] (r : ℕ), r < p → κ < p →
    ∃ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧
      wittFrobeniusSubstitution p _ K h ∈ auxiliaryProductSpace p K m r l (8 * (m + 1) ^ 2 : ℕ) s δ

def relationNullSubmodule (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m k : ℕ) (τ : AuxVar2 r → ℝ) (γ : ℕ → ℝ)
    (g : ℕ → ℕ) :
    ℕ → Submodule K (CoordPolynomial K fun _ : AuxVar2 r × Fin d => m + 1) :=
  null (κ := Fin 7 × Fin d) (φ := Unit) p K (m + 1) k
    (fun x => aeval (fun y => wittVariables p (fun _ : AuxVar2 r × Fin d => m + 1) K (y, x.2)) (rel r x.1))
        (fun x => τ x.1) γ
    fun j _ => (∏ i, wittFrobeniusSubstitution p _ K (X (auxVarOfIndex r j, i))) ^ g j

def WittPolynomialSubmoduleMembership : Prop :=
  ∀ s l m κ d r k : ℕ, auxiliaryPolynomialExists s l m κ → 1 ≤ d → 2 ≤ r → 2 * s + 1 ≤ l → requiredDegree d r s l m κ ≤ k →
    ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ τ : AuxVar2 r → ℝ, (∀ x, 0 ≤ τ x) → ∃ e e' : Fin d → ℕ,
      wittFrobeniusSubstitution p _ (PrimeCoordinates.PrimeFieldClosure p) (∏ i, X (AuxVar2.c, i) ^ e i * X (AuxVar2.m, i) ^ e' i) ∈
        relationNullSubmodule p (PrimeCoordinates.PrimeFieldClosure p) d r m k τ (indicatorWeight d r s l m κ τ) (vanishingOrders d s l m κ) (d + 1)

section Field
variable {F : Type} [Field F] [NumberField F]
def logHouse (x : 𝓞 F) : ℝ := Real.log (max 1 (house (x : F)))
def onePlusLogAbsDiscriminant (F : Type) [Field F] [NumberField F] : ℝ := 1 + Real.log |(discr F : ℝ)|

structure FactorizationData (d r : ℕ) (δ h o : ℝ) (z : AuxVar2 r → 𝓞 F) : Prop where
  rel : ∀ i, aeval z (rel r i) = 0
  ne : z AuxVar2.c ≠ 0 ∧ z AuxVar2.m ≠ 0
  all : ∀ x, logHouse (z x) ≤ 10 * d * h
  hundred_le_lam : ∀ x ∈ ({AuxVar2.initialWeight2, AuxVar2.prodB, AuxVar2.a, AuxVar2.b, AuxVar2.c} : Set (AuxVar2 r)), logHouse (z x) ≤ h + o
  unit : logHouse (z AuxVar2.unitA) ≤ h / r + o ∧ logHouse (z AuxVar2.unitB) ≤ h / r + o
  small : logHouse (z AuxVar2.m) ≤ o
  hNormLower8 : d * (h - o) ≤ integerLogHeight (Algebra.norm ℤ (z AuxVar2.c))
  lo : d * (logHouse (z AuxVar2.initialWeight2) + logHouse (z AuxVar2.prodB) + h * (δ - 6 / r) - o) ≤ integerLogHeight (Algebra.norm ℤ (z AuxVar2.energy))
  hi : integerLogHeight (Algebra.norm ℤ (z AuxVar2.energy)) ≤ 10 * d * h
end Field

def factorizationStatement (cF : ℕ → ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d r : ℕ), Module.finrank ℚ F = d → 2 ≤ r →
    ∀ (δ : ℝ) (x : F), 0 < δ → δ ≤ 1 → x ≠ 0 → x ≠ 1 → StatementData.logarithmicRadical2 x ≤ (1 - δ) * StatementData.ht x →
      cF d r * onePlusLogAbsDiscriminant F ≤ StatementData.ht x →
      ∃ (h : ℝ) (z : AuxVar2 r → 𝓞 F), StatementData.ht x ≤ h ∧ FactorizationData d r (δ / 2 ^ (d + 2)) h (cF d r * onePlusLogAbsDiscriminant F) z

def exponentR (d t : ℕ) : ℕ := 22 * (t + 2) * 2 ^ (d + 2)
def certificateScaleIndex (s d t : ℕ) : ℕ := 40 * (s + 1) * (t + 2) * 2 ^ (d + 2)
def auxiliaryBound4 (cF : ℕ → ℕ → ℕ) (d t J₀ Q : ℕ) : ℕ := exponentR d t * cF d (exponentR d t) + J₀ + Q + 1

def mainHeightStatement : Prop :=
  ∀ (cF : ℕ → ℕ → ℕ), factorizationStatement cF → WittPolynomialSubmoduleMembership → ∀ s m κ d t J₀ Q : ℕ, 1 ≤ d →
      auxiliaryPolynomialExists s (certificateScaleIndex s d t) m κ →
    NumberFieldPrimeSelectionBound d (AuxVar2 (exponentR d t)) (Fin 7) (m + 1) (d + 1) (requiredDegree d (exponentR d t) s (certificateScaleIndex s d t) m κ) J₀ Q →
    StatementData.FieldInequalityAt d (1 / (t + 1)) (auxiliaryBound4 cF d t J₀ Q)

end ArithmeticCore.HeightElimination
