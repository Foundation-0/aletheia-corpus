/- Reading edition
Defines plane curve function fields over ℂ with two generators, functions given by ratios
of bivariate coefficient polynomials, and definability of families of such functions and
places, stable under pullback.
-/

import P.Vojta.C.ComplexDefinabilityInterfaceStatements
import P.Arithmetic.C.CurveFunctionFieldStatementCatalog

noncomputable section

namespace ArithmeticCore.Vojta

open MvPolynomial ValuedFunctionFields

structure PlaneCurveField : Type 1 where
  K : Type
  [field : Field K]
  [alg : Algebra ℂ K]
  [saturated_of_lift_base : IsCurveFunctionField ℂ K]
  z : Fin 2 → K
  top : IntermediateField.adjoin ℂ (Set.range z) = ⊤

attribute [instance] PlaneCurveField.field PlaneCurveField.alg PlaneCurveField.saturated_of_lift_base

def functionDegree (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (f : K) : ℕ := (principalDivisor k f).poleDegree.toNat

def coordinateForm (D : ℕ) (y : ℕ × ℕ → ℂ) : MvPolynomial (Fin 2) ℂ :=
  ∑ m ∈ Finset.range (D + 1) ×ˢ Finset.range (D + 1), C (y m) * X 0 ^ m.1 * X 1 ^ m.2

namespace PlaneCurveField
variable (C : PlaneCurveField)

def HasBoundedRelation3 (n : ℕ) : Prop := ∃ G : MvPolynomial (Fin 2) ℂ, G ≠ 0 ∧ G.totalDegree ≤ n ∧ aeval C.z G = 0

def IsCompatible5 (a : Fin 2 → ℂ) : Prop := ∀ p : MvPolynomial (Fin 2) ℂ, aeval C.z p = 0 → eval a p = 0

def rationalEval (D : ℕ) (y : Bool × ℕ × ℕ → ℂ) : C.K := aeval C.z (coordinateForm D fun m => y (true, m)) / aeval C.z (coordinateForm D fun m => y (false, m))

end PlaneCurveField

variable (Γ : GaussianRayAgreement) (C : ∀ π, Γ.X π → PlaneCurveField)

def UniformlyFilteredDefinable : Prop := (∃ n : Γ.P → ℕ, ShiftChainCondition n ∧ ∀ π x, (C π x).HasBoundedRelation3 (n π)) ∧
  UniformlyDefinable (Γ.adjoinCoordinates fun _ => Fin 2) fun π x => (C π x.1).IsCompatible5 x.2

def definableFunctionFamily (φ : ∀ π x, (C π x).K) : Prop := (∃ e : Γ.P → ℕ, ShiftChainCondition e ∧ ∀ π x, functionDegree ℂ (φ π x) ≤ e π) ∧
  UniformlyDefinable (Γ.withNat.adjoinCoordinates fun _ => Bool × ℕ × ℕ) fun p x => φ p.1 x.1 = (C p.1 x.1).rationalEval p.2 x.2

def definablePlaceFamily (Q : ∀ π x, Place5 ℂ (C π x).K) : Prop :=
  UniformlyDefinable (Γ.withNat.adjoinCoordinates fun _ => Bool × ℕ × ℕ) fun p x => (Q p.1 x.1).OrderAtLeast3 1 ((C p.1 x.1).rationalEval p.2 x.2)

def uniformlyDefinableFunctions (W : Γ.P → Type) (φ : ∀ π x, W π → (C π x).K) : Prop :=
  definableFunctionFamily (Γ.parameterExtension W) (fun p x => C p.1 x) fun p x => φ p.1 x p.2

def uniformlyDefinablePlaces (W : Γ.P → Type) (Q : ∀ π x, W π → Place5 ℂ (C π x).K) : Prop :=
  definablePlaceFamily (Γ.parameterExtension W) (fun p x => C p.1 x) fun p x => Q p.1 x p.2

variable {Γ} {Γ' : GaussianRayAgreement}

abbrev Hom.pullback5 (ρ : Hom Γ' Γ) (C : ∀ π, Γ.X π → PlaneCurveField) : ∀ π, Γ'.X π → PlaneCurveField := fun π x => C (ρ.par π) (ρ.pt x)

variable {C}

theorem UniformlyFilteredDefinable.pull (h : UniformlyFilteredDefinable Γ C) (ρ : Hom Γ' Γ) : UniformlyFilteredDefinable Γ' (ρ.pullback5 C) :=
  let ⟨⟨_, t, d⟩, h⟩ := h; ⟨⟨_, t.comp ρ.components2, fun _ _ => d _ _⟩, h.pull (ρ.adjoinCoordinates _)⟩

theorem definableFunctionFamily.pull {φ} (h : definableFunctionFamily Γ C φ) (ρ : Hom Γ' Γ) : definableFunctionFamily Γ' (ρ.pullback5 C) fun π x => φ (ρ.par π) (ρ.pt x) :=
  let ⟨⟨_, t, d⟩, h⟩ := h; ⟨⟨_, t.comp ρ.components2, fun _ _ => d _ _⟩, h.pull (ρ.withNat.adjoinCoordinates _)⟩

theorem definablePlaceFamily.pull {Q} (h : definablePlaceFamily Γ C Q) (ρ : Hom Γ' Γ) : definablePlaceFamily Γ' (ρ.pullback5 C) fun π x => Q (ρ.par π) (ρ.pt x) :=
  UniformlyDefinable.pull h (ρ.withNat.adjoinCoordinates _)

theorem definableFunctionFamily.congr {φ ψ} (h : definableFunctionFamily Γ C φ) (e : ∀ π x, ψ π x = φ π x) : definableFunctionFamily Γ C ψ := by
  rwa [show ψ = φ from funext fun π => funext fun x => e π x]

theorem uniformlyDefinableFunctions.pull {W φ} (h : uniformlyDefinableFunctions Γ C W φ) (ρ : Hom Γ' Γ) :
    uniformlyDefinableFunctions Γ' (ρ.pullback5 C) (fun π => W (ρ.par π)) fun π x => φ (ρ.par π) (ρ.pt x) := definableFunctionFamily.pull h (ρ.parameterExtension W)

theorem uniformlyDefinablePlaces.pull {W Q} (h : uniformlyDefinablePlaces Γ C W Q) (ρ : Hom Γ' Γ) :
    uniformlyDefinablePlaces Γ' (ρ.pullback5 C) (fun π => W (ρ.par π)) fun π x => Q (ρ.par π) (ρ.pt x) := definablePlaceFamily.pull h (ρ.parameterExtension W)

theorem uniformlyDefinableFunctions.pullback4 {W φ} (h : uniformlyDefinableFunctions Γ C W φ) (ρ : Hom Γ' Γ) (j : ∀ π, W (ρ.par π)) :
    definableFunctionFamily Γ' (ρ.pullback5 C) fun π x => φ (ρ.par π) (ρ.pt x) (j π) := definableFunctionFamily.pull h (ρ.toSigma2 j)

theorem uniformlyDefinablePlaces.pullback4 {W Q} (h : uniformlyDefinablePlaces Γ C W Q) (ρ : Hom Γ' Γ) (j : ∀ π, W (ρ.par π)) :
    definablePlaceFamily Γ' (ρ.pullback5 C) fun π x => Q (ρ.par π) (ρ.pt x) (j π) := definablePlaceFamily.pull h (ρ.toSigma2 j)

theorem uniformlyDefinableFunctions.intro {W : Γ.P → Type} {φ : ∀ π x, W π → (C π x).K} (h : ∀ (Γ' : GaussianRayAgreement) (ρ : Hom Γ' Γ)
    (j : ∀ π, W (ρ.par π)), definableFunctionFamily Γ' (ρ.pullback5 C) fun π x => φ (ρ.par π) (ρ.pt x) (j π)) : uniformlyDefinableFunctions Γ C W φ :=
  h _ (.sigmaProj Γ W) fun p => p.2

theorem uniformlyDefinablePlaces.intro {W : Γ.P → Type} {Q : ∀ π x, W π → Place5 ℂ (C π x).K} (h : ∀ (Γ' : GaussianRayAgreement) (ρ : Hom Γ' Γ)
    (j : ∀ π, W (ρ.par π)), definablePlaceFamily Γ' (ρ.pullback5 C) fun π x => Q (ρ.par π) (ρ.pt x) (j π)) : uniformlyDefinablePlaces Γ C W Q :=
  h _ (.sigmaProj Γ W) fun p => p.2

end ArithmeticCore.Vojta
