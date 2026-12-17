/- Reading edition
Defines charts with generator sets, polynomial-in-generators functions, zero-counting
bounds, nice frames, and structural axioms, together with normalized modular functions
built from η⁴ and their differential identities.
-/

import Mathlib
import P.AdditionalResults.T.TowerExponentialGrowthLemmas

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EffectiveZilberPink.K

open Metric Set Module

noncomputable section

structure LocalAlgebraicChart (X : Type) where
  U : Set X
  G : Set (X → ℝ)

inductive ArithmeticCompatibleForms {X : Type} (C : LocalAlgebraicChart X) : ℕ → (X → ℝ) → Prop
  | const (c : ℝ) : ArithmeticCompatibleForms C 0 (fun _ => c)
  | gen {g : X → ℝ} : g ∈ C.G → ArithmeticCompatibleForms C 1 g
  | add {d : ℕ} {f g : X → ℝ} : ArithmeticCompatibleForms C d f → ArithmeticCompatibleForms C d g → ArithmeticCompatibleForms C d (fun x => f x + g x)
  | mul {d e : ℕ} {f g : X → ℝ} : ArithmeticCompatibleForms C d f → ArithmeticCompatibleForms C e g → ArithmeticCompatibleForms C (d + e) (fun x => f x * g x)
  | mono {d e : ℕ} {f : X → ℝ} : d ≤ e → ArithmeticCompatibleForms C d f → ArithmeticCompatibleForms C e f
  | congr {d : ℕ} {f g : X → ℝ} : (∀ x ∈ C.U, g x = f x) → ArithmeticCompatibleForms C d f → ArithmeticCompatibleForms C d g

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

def IsPolyMap {X V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (C : LocalAlgebraicChart X) (d : ℕ) (F : X → V) : Prop :=
  ∀ l : V →L[ℝ] ℝ, ArithmeticCompatibleForms C d (fun x => l (F x))
def commonModelFieldGenerator {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (U : Set X) (F : X → V) (x : X) : Prop :=
  x ∈ U ∧ F x = 0 ∧ Function.Bijective (fderiv ℝ F x)
def UniformQuantitativeBounds (C : LocalAlgebraicChart X) (d b : ℕ) : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (F : X → V),
    IsPolyMap C d F → ∀ Z : Finset X, (∀ x ∈ Z, commonModelFieldGenerator C.U F x) → Z.card ≤ b
def LocalAlgebraicChart.ext {X : Type} (C : LocalAlgebraicChart X) (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] : LocalAlgebraicChart (X × W) :=
  ⟨C.U ×ˢ univ, {h | (∃ g ∈ C.G, h = fun p => g p.1) ∨ ∃ l : W →L[ℝ] ℝ, h = fun p => l p.2}⟩
def HasZeroCountBound (C : LocalAlgebraicChart X) (b : ℕ → ℕ) : Prop :=
  ∀ (M : ℕ) (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W],
    finrank ℝ X + finrank ℝ W ≤ M → UniformQuantitativeBounds (C.ext W) M (b M)
def LocalAlgebraicChart.localize {X : Type} (C : LocalAlgebraicChart X) (g : X → ℝ) : LocalAlgebraicChart X :=
  ⟨{x | x ∈ C.U ∧ g x ≠ 0}, insert (fun x => (g x)⁻¹) C.G⟩
def LocalAlgebraicChart.adjoinComplex {X : Type} (C : LocalAlgebraicChart X) (r : X → ℂ) : LocalAlgebraicChart X :=
  ⟨C.U, insert (fun x => (r x).re) (insert (fun x => (r x).im) C.G)⟩
def LocalAlgebraicChart.abelianProd {X Y : Type} (C : LocalAlgebraicChart X) (D : LocalAlgebraicChart Y) : LocalAlgebraicChart (X × Y) :=
  ⟨C.U ×ˢ D.U, {h | (∃ g ∈ C.G, h = fun p => g p.1) ∨ ∃ g ∈ D.G, h = fun p => g p.2}⟩
def IsCOneChart (C : LocalAlgebraicChart X) : Prop := IsOpen C.U ∧ ∀ g ∈ C.G, ContDiffOn ℝ 1 g C.U
structure AdmissibleFrame (C : LocalAlgebraicChart X) (α : ℕ) (ξ : X → X →L[ℝ] X) : Prop where
  smooth : IsCOneChart C
  bij : ∀ x ∈ C.U, Function.Bijective (ξ x)
  frame : ∀ g ∈ C.G, ∀ e : X, ArithmeticCompatibleForms C α (fun x => fderiv ℝ g x (ξ x e))
  boundedCoannihilator : ∃ ρ, ArithmeticCompatibleForms C α ρ ∧ (∀ x ∈ C.U, 0 ≤ ρ x) ∧ ∀ R : ℝ, IsCompact {x | x ∈ C.U ∧ ρ x ≤ R}
  sep : ∀ x ∈ C.U, ∀ ζ : X, ζ ≠ 0 → ∃ g ∈ C.G, fderiv ℝ g x ζ ≠ 0
structure FiniteIndexZilberPink (C : LocalAlgebraicChart X) (α : ℕ) (ξ : X → X →L[ℝ] X) (K : ℕ) (c : X → ℂ) : Prop where
  diff : ContDiffOn ℝ 1 c C.U
  ex : ∃ (μ : X → ℂ) (A : X → X →L[ℝ] ℂ) (k : ℕ) (g : Fin k → X → ℝ), k ≤ α ∧
    DifferentiableOn ℝ μ C.U ∧ (∀ x ∈ C.U, μ x ≠ 0 ∧ ∀ ζ, fderiv ℝ c x ζ = μ x * A x ζ) ∧
    (∀ e : X, IsPolyMap C α (fun x => A x (ξ x e))) ∧ (∀ i, ArithmeticCompatibleForms C α (g i) ∧ ∀ x ∈ C.U, |g i x| ≤ K) ∧
    ∀ x ∈ C.U, ∀ ζ, |(fderiv ℝ μ x ζ / μ x).im| ≤ ∑ i, |fderiv ℝ (g i) x ζ|
end

def AdjointPairs : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] (C : LocalAlgebraicChart X),
    (IsCOneChart C → ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (d : ℕ)
      (F : X → V), IsPolyMap C d F → ContDiffOn ℝ 1 F C.U) ∧
    (∀ α ξ d f, AdmissibleFrame C α ξ → ArithmeticCompatibleForms C d f → ∀ e, ArithmeticCompatibleForms C (d + α) (fun x => fderiv ℝ f x (ξ x e))) ∧
    (∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (d : ℕ)
      (L : X → X →L[ℝ] V), (∀ e, IsPolyMap C d (fun x => L x e)) →
      (finrank ℝ V = finrank ℝ X → ∃ J, ArithmeticCompatibleForms C (finrank ℝ X * d) J ∧
        ∀ x, J x ≠ 0 ↔ Function.Bijective (L x)) ∧
      (finrank ℝ V + 1 = finrank ℝ X → ∃ t : X → X, IsPolyMap C (finrank ℝ X * d) t ∧
        ∀ x, L x (t x) = 0 ∧ (Function.Surjective (L x) ↔ t x ≠ 0))) ∧
    (∀ d (f : X → ℂ), IsPolyMap C d f ↔ ArithmeticCompatibleForms C d (fun x => (f x).re) ∧ ArithmeticCompatibleForms C d (fun x => (f x).im)) ∧
    (∀ d (f : X → ℝ), IsPolyMap C d f ↔ ArithmeticCompatibleForms C d f) ∧
    (∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (d e : ℕ) (L : X → X →L[ℝ] V) (t : X → X),
      (∀ v, IsPolyMap C d (fun x => L x v)) → IsPolyMap C e t → IsPolyMap C (d + e) (fun x => L x (t x))) ∧
    ∀ d e (f g : X → ℂ), IsPolyMap C d f → IsPolyMap C e g → IsPolyMap C (d + e) (fun x => f x * g x)
def ChartCountingTransferProperties : Prop :=
  ∀ (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] (C : LocalAlgebraicChart X) (D : LocalAlgebraicChart Y) (b : ℕ → ℕ),
    (∀ (φ : Y → X) (e : ℕ), 1 ≤ e → IsCOneChart C → IsOpen D.U → MapsTo φ D.U C.U → InjOn φ D.U →
      (∀ y ∈ D.U, DifferentiableAt ℝ φ y ∧ Function.Bijective (fderiv ℝ φ y)) →
      (∀ h ∈ D.G, ∃ f, ArithmeticCompatibleForms C e f ∧ ∀ y ∈ D.U, h y = f (φ y)) → HasZeroCountBound C b → HasZeroCountBound D (fun M => b (e * M))) ∧
    (IsCOneChart C → HasZeroCountBound C b → HasZeroCountBound (C.ext Y) b) ∧
    (IsCOneChart C → HasZeroCountBound C b → ∀ M, finrank ℝ X ≤ M → UniformQuantitativeBounds C M (b M)) ∧
    ∀ (n : ℕ) (O : Fin n → Set X), C.U ⊆ ⋃ i, O i → (∀ i, HasZeroCountBound ⟨C.U ∩ O i, C.G⟩ b) →
      HasZeroCountBound C (fun M => n * b M)
def AlgebraicAdjoinRules : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] (C : LocalAlgebraicChart X)
    (b : ℕ → ℕ) (e : ℕ), IsCOneChart C →
    (∀ (r : X → ℂ) (p : X × ℂ → ℂ), ContDiffOn ℝ 1 r C.U → IsPolyMap (C.ext ℂ) e p →
      (∀ x ∈ C.U, p (x, r x) = 0 ∧ Function.Bijective (fderiv ℝ (fun y => p (x, y)) (r x))) →
      HasZeroCountBound C b → HasZeroCountBound (C.adjoinComplex r) (fun M => b (M + e + 2))) ∧
    (∀ g, ArithmeticCompatibleForms C e g → HasZeroCountBound C b → HasZeroCountBound (C.localize g) (fun M => b (M + e + 3))) ∧
    ∀ (r : X → ℂ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      (F : X → V), IsPolyMap (C.adjoinComplex r) e F →
      ∃ F' : X × ℂ → V, IsPolyMap (C.ext ℂ) e F' ∧ ∀ x ∈ C.U, F x = F' (x, r x)
def FrameStabilityRules : Prop :=
  ∀ (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] (C : LocalAlgebraicChart X) (α : ℕ)
    (ξ : X → X →L[ℝ] X), 2 ≤ α → AdmissibleFrame C α ξ →
    (∀ e g, ArithmeticCompatibleForms C e g → AdmissibleFrame (C.localize g) (α + e + 2) ξ ∧
      ∀ K c, FiniteIndexZilberPink C α ξ K c → FiniteIndexZilberPink (C.localize g) (α + e + 2) ξ K c) ∧
    AdmissibleFrame (C.ext Y) α (fun p => (ξ p.1).prodMap (ContinuousLinearMap.id ℝ Y)) ∧
    ∀ (D : LocalAlgebraicChart Y) (η : Y → Y →L[ℝ] Y), AdmissibleFrame D α η →
      AdmissibleFrame (C.abelianProd D) α (fun p => (ξ p.1).prodMap (η p.2)) ∧
      ∀ K c, FiniteIndexZilberPink D α η K c → FiniteIndexZilberPink (C.abelianProd D) α (fun p => (ξ p.1).prodMap (η p.2)) K (fun p => c p.2)
def ProductExpansionNormBounds : Prop := HasZeroCountBound (⟨univ, ∅⟩ : LocalAlgebraicChart (Fin 0 → ℂ)) (fun M => (M + 2) ^ (4 * (M + 1) ^ 2))
def Lift {X V : Type} [NormedAddCommGroup X] [NormedAddCommGroup V] [NormedSpace ℝ V] (U : Set X)
    (H : X → V) (v d : V) (a b : ℝ) (σ : ℝ → X) : Prop :=
  ContinuousOn σ (Icc a b) ∧ ∀ t ∈ Icc a b, σ t ∈ U ∧ H (σ t) = v + t • d
def IsLocalDiffeo {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V]
    [NormedSpace ℝ V] (U : Set X) (H : X → V) : Prop :=
  IsOpen U ∧ ContDiffOn ℝ 1 H U ∧ ∀ x ∈ U, Function.Bijective (fderiv ℝ H x)
def LocalSectionProperty : Prop :=
  ∀ (X V : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (U : Set X) (H : X → V),
    IsLocalDiffeo U H →
    (∀ (a b : ℝ) (σ σ' : ℝ → X), ContinuousOn σ (Icc a b) → ContinuousOn σ' (Icc a b) →
      (∀ t ∈ Icc a b, σ t ∈ U ∧ σ' t ∈ U ∧ H (σ t) = H (σ' t)) → (∃ t ∈ Icc a b, σ t = σ' t) →
        ∀ t ∈ Icc a b, σ t = σ' t) ∧
    (∀ v d a b σ, Lift U H v d a b σ → ∀ t ∈ Ioo a b, ∃ ζ, HasDerivAt σ ζ t ∧ fderiv ℝ H (σ t) ζ = d) ∧
    ∀ stripRegion : Set X, IsCompact stripRegion → stripRegion ⊆ U → ∃ ε > 0, ∀ x ∈ stripRegion, ∃ s : V → X,
      ContinuousOn s (ball (H x) ε) ∧ s (H x) = x ∧ ∀ v ∈ ball (H x) ε, s v ∈ U ∧ H (s v) = v
def SimultaneousTransverseLift : Prop :=
  ∀ (X V : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (U : Set X) (H : X → V)
    (ρ : X → ℝ) (R₀ : ℝ) (ι : Type) [Fintype ι] (p : ι → X) (d : ι → V), IsLocalDiffeo U H →
    ContDiffOn ℝ 1 ρ U → (∀ R : ℝ, IsCompact {x | x ∈ U ∧ ρ x ≤ R}) →
    (∀ i, p i ∈ U ∧ ρ (p i) ≤ R₀ ∧ d i ≠ 0) →
      ∃ R, R₀ < R ∧ R < R₀ + 1 ∧ ∀ i, ∃ (τ : ℝ) (σ : ℝ → X), 0 < τ ∧ Lift U H (H (p i)) (d i) 0 τ σ ∧
        σ 0 = p i ∧ ρ (σ τ) = R ∧ ∃ ζ, fderiv ℝ H (σ τ) ζ = d i ∧ fderiv ℝ ρ (σ τ) ζ ≠ 0
def BoundedLiftCover : Prop :=
  ∀ (X V : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (C : LocalAlgebraicChart X) (M b : ℕ)
    (ξ : X → X →L[ℝ] X) (F : X → V) (u : X → ℝ) (E : Finset X), AdmissibleFrame C M ξ → UniformQuantitativeBounds C M b →
    IsPolyMap C M F → IsLocalDiffeo C.U (fun x => (F x, u x)) → (∀ x ∈ E, x ∈ C.U ∧ F x = 0) →
      ∃ (n : ℕ) (a a' : Fin n → ℝ) (σ : Fin n → ℝ → X), n ≤ b ∧
        (∀ j, Lift C.U (fun x => (F x, u x)) (0, 0) (0, 1) (a j) (a' j) (σ j)) ∧
        ∀ x ∈ E, ∃ j, ∃ t ∈ Ioo (a j) (a' j), σ j t = x
def separated_point_count_bound : Prop :=
  ∀ (a b V B ε : ℝ) (G : ℕ) (κ κ' derivFun : ℝ → ℂ) (Φ Φ' : ℝ → ℝ) (E : Fin G → Finset ℝ), 0 < ε → 0 ≤ V →
    0 ≤ B → (∀ t ∈ Ioo a b, HasDerivAt κ (κ' t) t ∧ HasDerivAt κ' (derivFun t) t ∧ κ' t ≠ 0 ∧
      HasDerivAt Φ (Φ' t) t ∧ |(derivFun t / κ' t).im| ≤ Φ' t ∧ |Φ t| ≤ V ∧ ‖κ t‖ ≤ B) →
    (∀ g, ∀ t ∈ E g, t ∈ Ioo a b ∧ (κ t * Complex.exp (-((g : ℝ) / G : ℝ) * Complex.I)).im = 0) →
    (∀ g, ∀ t ∈ E g, ∀ t' ∈ E g, t < t' → ∃ s ∈ Icc t t', ε ≤ ‖κ s - κ t‖) →
      (∑ g, ((E g).card : ℝ)) ≤ (16 * V + 4) * (2 * G + 16 * B / ε + 8)
def ComplexEquationZeroCount : Prop :=
  ∀ (X V : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (C : LocalAlgebraicChart X) (M K : ℕ) (b : ℕ → ℕ)
    (ξ : X → X →L[ℝ] X) (c : X → ℂ) (F : X → V) (Z : Finset X), 10 ≤ M → 1 ≤ K → finrank ℝ X ≤ M →
    Monotone b → HasZeroCountBound C b → AdmissibleFrame C M ξ → FiniteIndexZilberPink C M ξ K c → IsPolyMap C M F →
    (∀ x ∈ Z, commonModelFieldGenerator C.U (fun y => (F y, c y)) x) → Z.card ≤ K * M ^ 4 * b (M ^ 10)
def DominatesAckEight : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] (C : LocalAlgebraicChart X) (D : LocalAlgebraicChart ℂ)
    (K : ℕ) (b : ℕ → ℕ) (ξ : X → X →L[ℝ] X) (η : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) (r : ℂ → ℂ)
    (g : ℂ × ℂ → ℝ) (c : ℂ × ℂ → ℂ), 1 ≤ K → Monotone b → AdmissibleFrame C 30 ξ → IsCOneChart D →
    ContDiffOn ℝ 1 r D.U → ArithmeticCompatibleForms (D.ext ℂ) 2 g →
    AdmissibleFrame ⟨{p | p.1 ∈ D.U ∧ 0 < g p}, ((D.ext ℂ).localize g).G⟩ 30 η →
    FiniteIndexZilberPink ⟨{p | p.1 ∈ D.U ∧ 0 < g p}, ((D.ext ℂ).localize g).G⟩ 30 η K c →
    (∀ z ∈ D.U, 0 < g (z, r z) ∧ c (z, r z) = 0 ∧
      Function.Bijective (fderiv ℝ (fun y => c (z, y)) (r z))) →
    HasZeroCountBound (C.abelianProd D) b → HasZeroCountBound (C.abelianProd (D.adjoinComplex r)) (fun M => K * (M + 30) ^ 4 * b ((M + 30) ^ 11))
def Base (D : LocalAlgebraicChart ℂ) (n : ℕ) : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] (C : LocalAlgebraicChart X) (b : ℕ → ℕ),
    IsCOneChart C → Monotone b → HasZeroCountBound C b → HasZeroCountBound (C.abelianProd D) (fun M => b (M + n))
def ChartClosureRules : Prop :=
  (∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] (C : LocalAlgebraicChart X) (α : ℕ)
    (ξ : X → X →L[ℝ] X),
    (∀ α', α ≤ α' → AdmissibleFrame C α ξ → AdmissibleFrame C α' ξ) ∧
    (∀ r : X → ℂ, AdmissibleFrame C α ξ → ContDiffOn ℝ 1 r C.U →
      (∀ e, IsPolyMap (C.adjoinComplex r) α (fun x => fderiv ℝ r x (ξ x e))) → AdmissibleFrame (C.adjoinComplex r) α ξ) ∧
    ∀ e g, IsCOneChart C → ArithmeticCompatibleForms C e g → AdmissibleFrame (C.localize g) α ξ → AdmissibleFrame ⟨{x | x ∈ C.U ∧ 0 < g x}, (C.localize g).G⟩ α ξ) ∧
  (∀ (U : Set ℂ) (x : ℂ → ℂ), IsOpen U → DifferentiableOn ℂ x U → InjOn x U → (∀ z ∈ U, deriv x z ≠ 0) →
    Base ⟨U, {fun z => (x z).re, fun z => (x z).im}⟩ 0) ∧
  ∀ (D : LocalAlgebraicChart ℂ) (n e : ℕ), IsCOneChart D → Base D n →
    (∀ n', n ≤ n' → Base D n') ∧
    (∀ (r : ℂ → ℂ) (p : ℂ × ℂ → ℂ), ContDiffOn ℝ 1 r D.U → IsPolyMap (D.ext ℂ) e p →
      (∀ z ∈ D.U, p (z, r z) = 0 ∧ ∃ w ≠ 0, HasDerivAt (fun y => p (z, y)) w (r z)) →
      Base (D.adjoinComplex r) (n + e + 2)) ∧
    ∀ g, ArithmeticCompatibleForms D e g → (∀ z ∈ D.U, g z ≠ 0) → Base ⟨D.U, insert (fun z => (g z)⁻¹) D.G⟩ (n + e + 3)

def hParam3 (z : ℂ) : ℂ := EisensteinSeries.E2 (UpperHalfPlane.ofComplex z)
def eisensteinFour (z : ℂ) : ℂ := ModularForm.E₄ (UpperHalfPlane.ofComplex z)
def eisensteinSix (z : ℂ) : ℂ := ModularForm.E₆ (UpperHalfPlane.ofComplex z)
def widthBound (z : ℂ) : ℂ := ModularForm.eta z ^ 4
def complex_rho_grade_two_blocks (z : ℂ) : ℂ := eisensteinFour z / widthBound z ^ 2
def hComp10 (z : ℂ) : ℂ := eisensteinSix z / widthBound z ^ 3
def taggedConsistencyRows (z : ℂ) : ℂ := hParam3 z / widthBound z
def twoPiI : ℂ := 2 * Real.pi * Complex.I
def etaFrame (z : ℂ) : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ (twoPiI * widthBound z)⁻¹
def ModularDifferentialIdentities : Prop :=
  (∀ z ∈ ModularUnlikelyIntersections.upperHalf, widthBound z ≠ 0 ∧ widthBound z ^ 6 = hBSize z ∧ complex_rho_grade_two_blocks z ^ 3 - hComp10 z ^ 2 = 1728 ∧ ModularUnlikelyIntersections.jComplex z = complex_rho_grade_two_blocks z ^ 3 ∧
    HasDerivAt widthBound (twoPiI * widthBound z * (widthBound z * taggedConsistencyRows z / 6)) z ∧ HasDerivAt complex_rho_grade_two_blocks (twoPiI * widthBound z * (-hComp10 z / 3)) z ∧
    HasDerivAt hComp10 (twoPiI * widthBound z * (-complex_rho_grade_two_blocks z ^ 2 / 2)) z ∧
    HasDerivAt taggedConsistencyRows (twoPiI * widthBound z * (-(taggedConsistencyRows z ^ 2 + complex_rho_grade_two_blocks z) / 12)) z ∧
    HasDerivAt hParam3 (twoPiI * (hParam3 z ^ 2 - eisensteinFour z) / 12) z ∧ HasDerivAt eisensteinFour (twoPiI * (hParam3 z * eisensteinFour z - eisensteinSix z) / 3) z ∧
    HasDerivAt eisensteinSix (twoPiI * (hParam3 z * eisensteinSix z - eisensteinFour z ^ 2) / 2) z) ∧
  ∀ z : ℂ, 7 / 10 ≤ z.im → ‖hParam3 z - 1‖ ≤ 120 * ‖ModularUnlikelyIntersections.expTwoPiI z‖ ∧ ‖eisensteinFour z - 1‖ ≤ 1200 * ‖ModularUnlikelyIntersections.expTwoPiI z‖ ∧
    ‖eisensteinSix z - 1‖ ≤ 2520 * ‖ModularUnlikelyIntersections.expTwoPiI z‖ ∧ ‖widthBound z / ModularUnlikelyIntersections.expTwoPiI (z / 6) - 1‖ ≤ 10 * ‖ModularUnlikelyIntersections.expTwoPiI z‖
structure unitMonomialSupport (D : LocalAlgebraicChart ℂ) : Prop where
  sub : D.U ⊆ ModularUnlikelyIntersections.upperHalf
  base : Base D 100
  nice : AdmissibleFrame D 10 etaFrame
  p2 : IsPolyMap D 1 complex_rho_grade_two_blocks
  hStep16 : IsPolyMap D 1 hComp10
  ex : ∃ (hyPos lam hLamBound8 : ℂ → ℂ) (a : ℂ) (g : Fin 3 → ℂ → ℝ), IsPolyMap D 2 hyPos ∧ IsPolyMap D 2 lam ∧ IsPolyMap D 2 hLamBound8 ∧
    DifferentiableOn ℂ hyPos D.U ∧ DifferentiableOn ℂ lam D.U ∧ (∀ i, ArithmeticCompatibleForms D 2 (g i)) ∧
    ∀ z ∈ D.U, lam z * hLamBound8 z = 1 ∧ ‖(taggedConsistencyRows z - hyPos z) * hLamBound8 z‖ < 1 ∧ (∀ i, |g i z| ≤ 1) ∧
      ‖(z - a) * widthBound z * lam z‖ ≤ 1 / 4 ∧ ∀ e : ℂ, |(twoPiI * hParam3 z / 6 * e).im| +
        4 * (‖deriv (fun w => (w - a) * widthBound w * lam w) z‖ +
          ‖deriv (fun w => (w - a) * widthBound w * (taggedConsistencyRows w - hyPos w)) z‖) * ‖e‖ ≤ ∑ i, |fderiv ℝ (g i) z e|
def JInvariantProperties : Prop :=
  ∀ D : LocalAlgebraicChart ℂ, unitMonomialSupport D → ∃ D' : LocalAlgebraicChart ℂ, D'.U = D.U ∧ AdmissibleFrame D' 30 etaFrame ∧ IsPolyMap D' 6 id ∧ IsPolyMap D' 6 hParam3 ∧
    IsPolyMap D' 6 eisensteinFour ∧ IsPolyMap D' 6 eisensteinSix ∧ IsPolyMap D' 6 (fun z => (hBSize z)⁻¹) ∧
    ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] (C : LocalAlgebraicChart X)
      (ξ : X → X →L[ℝ] X) (b : ℕ → ℕ), Monotone b → AdmissibleFrame C 30 ξ → HasZeroCountBound C b →
        HasZeroCountBound (C.abelianProd D') (fun M => (M + 100) ^ 2000 * b ((M + 100) ^ 2000))
def CompactStripChartCover : Prop :=
  ∀ z₀ : ℂ, 3 / 4 ≤ z₀.im → z₀.im ≤ 20 → ∃ D, unitMonomialSupport D ∧ ball z₀ (1 / 10 ^ 224) ⊆ D.U
def CuspStripChartCover : Prop := ∀ a : ℝ, ∃ D, unitMonomialSupport D ∧ {z : ℂ | |z.re - a| ≤ 1 / 8 ∧ 20 ≤ z.im} ⊆ D.U
def modularStripChart (N : ℕ) : LocalAlgebraicChart (Fin N → ℂ) :=
  ⟨{z | ∀ i, |(z i).re| < 1 ∧ 3 / 4 < (z i).im},
    {h | ∃ i, ∃ f ∈ ({id, hParam3, eisensteinFour, eisensteinSix, fun z => (hBSize z)⁻¹} : Set (ℂ → ℂ)),
      (h = fun z => (f (z i)).re) ∨ h = fun z => (f (z i)).im}⟩
def ModularStripCountingBound : Prop := ∀ N, HasZeroCountBound (modularStripChart N) (fun M => slotDegree 6 (M + 16))

end

end EffectiveZilberPink.K
