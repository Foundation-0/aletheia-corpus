/- Reading edition
Defines Ackermann-iterate growth functions, algebraic numbers of bounded height, finite
coordinate systems over a field, and invariance of sets under bounded polynomial types for
complex, real, and valued structures.
-/

import Mathlib

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2
open MvPolynomial

def ScaleAtLeast65536 (R : ℕ) : Prop := 65536 ≤ R
def A (k R : ℕ) : ℕ := (ack 6)^[k] R
structure MonotoneWithAckermannLowerBound (F : ℕ → ℕ) : Prop where
  mono : Monotone F
  le : ∀ R, A 9 R ≤ F R
def hxPolar (F : ℕ → ℕ) : ℕ → ℕ := F^[99]
def integerLogHeight (F : ℕ → ℕ) (R : ℕ) : ℕ := F^[F R] R

def flagWeightsSatisfy {K : Type} [CommRing K] (R : ℕ) (z : K) : Prop :=
  ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ R ∧ (∀ i, |P.coeff i| ≤ R) ∧ Polynomial.aeval z P = 0
def productCoeff {σ K : Type} [CommRing K] (R : ℕ) (P : MvPolynomial σ K) : Prop := P.totalDegree ≤ R ∧ ∀ m, flagWeightsSatisfy R (P.coeff m)

class FiniteCoords (K α : Type) where
  ι : Type
  [fin : Fintype ι]
  e : α ≃ (ι → K)
attribute [instance] FiniteCoords.fin
instance (K : Type) : FiniteCoords K K := ⟨Unit, (Equiv.funUnique Unit K).symm⟩
instance : FiniteCoords ℝ ℂ := ⟨Fin 2, Complex.equivRealProd.trans (finTwoArrowEquiv ℝ).symm⟩
instance (K : Type) : FiniteCoords K Unit := ⟨Empty, Equiv.ofUnique _ _⟩
instance (K α β : Type) [a : FiniteCoords K α] [b : FiniteCoords K β] : FiniteCoords K (α × β) :=
  ⟨a.ι ⊕ b.ι, (a.e.prodCongr b.e).trans (Equiv.sumArrowEquivProdArrow _ _ _).symm⟩
instance (K σ α : Type) [Fintype σ] [a : FiniteCoords K α] : FiniteCoords K (σ → α) :=
  ⟨σ × a.ι, (Equiv.arrowCongr (.refl σ) a.e).trans (Equiv.curry _ _ _).symm⟩
instance (K σ τ α : Type) [Fintype σ] [Fintype τ] [FiniteCoords K α] : FiniteCoords K (Matrix σ τ α) := inferInstanceAs (FiniteCoords K (σ → τ → α))
def lexKey (K α : Type) [FiniteCoords K α] : ℕ := Fintype.card (FiniteCoords.ι K α)

structure thetaChar (K : Type) where
  W : Type
  r : W → K → K → Prop
def complexEquality : thetaChar ℂ := ⟨Unit, fun _ x y => x = y⟩
def realOrder : thetaChar ℝ := ⟨Unit, fun _ x y => x ≤ y⟩
def valuationOrder : thetaChar ℂ := ⟨{O : ValuationSubring ℂ // O ≠ ⊤}, fun O x y => O.1.valuation x ≤ O.1.valuation y⟩

section
variable {K : Type} [Field K] (T : thetaChar K) {α β : Type} [FiniteCoords K α] [FiniteCoords K β] (R : ℕ)
def ev (a : α) (P : MvPolynomial (FiniteCoords.ι K α) K) : K := eval (FiniteCoords.e a) P
def Eqv (w : T.W) (a : α) (w' : T.W) (a' : α) : Prop :=
  ∀ P Q, productCoeff R P → productCoeff R Q → (T.r w (ev a P) (ev a Q) ↔ T.r w' (ev a' P) (ev a' Q))
def isTypeInvariant (S : T.W → α → Prop) : Prop := ∀ w a w' a', Eqv T R w a w' a' → S w a → S w' a'
variable (K)
def ArithmeticCompatibleForms (f : α → β) : Prop := ∀ j, ∃ P, productCoeff R P ∧ ∀ a, FiniteCoords.e (K := K) (f a) j = ev a P
def hasBoundedCoords (b : β) : Prop := ∀ j, flagWeightsSatisfy R (FiniteCoords.e (K := K) b j)
def firstRadius (a : α) (b : β) : Prop := ∀ j, ∃ P : MvPolynomial (FiniteCoords.ι K (α × K)) K, productCoeff R P ∧
  ev (a, FiniteCoords.e (K := K) b j) P = 0 ∧ ∃ t : K, ev (a, t) P ≠ 0
end
abbrev coeffBound2 {α : Type} [FiniteCoords ℂ α] (R : ℕ) (S : α → Prop) : Prop := isTypeInvariant complexEquality R fun _ => S
abbrev PointedDifferentialAlgebra {α : Type} [FiniteCoords ℝ α] (R : ℕ) (S : α → Prop) : Prop := isTypeInvariant realOrder R fun _ => S
abbrev valuedInvariant {α : Type} [FiniteCoords ℂ α] (R : ℕ) (S : ValuationSubring ℂ → α → Prop) : Prop := isTypeInvariant valuationOrder R fun O => S O.1
def Ab (b : ℕ) (P : ℕ → ValuationSubring ℂ → Prop) : Prop :=
  ∀ p : ℕ, p.Prime → b < p → ∀ V : ValuationSubring ℂ, V.valuation p < 1 → P p V
def diagonalEqualizer {σ : Type} (k : IntermediateField ℚ ℂ) (η : ℝ) (x : σ → ℂ) : Prop := FiniteDimensional ℚ k ∧ 0 ≤ η ∧ ∃ s : ℂ, s ≠ 0 ∧
  ∀ i : Option σ, s * i.elim 1 x ∈ k ∧ IsIntegral ℤ (s * i.elim 1 x) ∧ ∀ τ : ℂ ≃+* ℂ, ‖τ (s * i.elim 1 x)‖ ≤ Real.exp η

end PureShimuraBounds2
