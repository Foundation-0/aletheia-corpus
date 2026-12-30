module
public import AbcConjecture.NumberFields.Vojta.WeakDiscriminant.Statement
public import AbcConjecture.NumberFields.Vojta.Bertini.Statement

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Extend
open Polynomial Bertini

section Defs
variable {M : Type} [Field M] [CharZero M] (O : ValuationSubring M)

def LogBound (strict : Prop) (D : Derivation ℚ M M) (g : M) : Prop :=
  O.valuation (D g / g) ≤ 1 ∧ (strict → O.valuation g = 1 → O.valuation (D g / g) < 1)

def Extends (K₀ K₁ : IntermediateField ℚ M) : Prop := ∀ Ξ : Finset M, (∀ g ∈ Ξ, g ∈ K₁) →
  ∃ Ξ₀ : Finset M, (∀ g ∈ Ξ₀, g ∈ K₀) ∧ ∀ strict D, (∀ g ∈ Ξ₀, LogBound O strict D g) →
    ∃ D' : Derivation ℚ M M, (∀ x ∈ K₀, D' x = D x) ∧ ∀ g ∈ Ξ, LogBound O strict D' g
end Defs

def SimpleRoot : Prop := ∀ (M : Type) [Field M] [CharZero M] (O : ValuationSubring M) (strict : Prop)
  (D : Derivation ℚ M M) (f : M[X]) (x : M), f.eval x = 0 → x * f.derivative.eval x ≠ 0 →
  (∀ j, O.valuation (f.coeff j * x ^ j) ≤ O.valuation (x * f.derivative.eval x)) →
  (∀ i j, LogBound O strict D (f.coeff i / f.coeff j)) → LogBound O strict D x

def RootsApart : Prop := ∀ (M : Type) [Field M] (O : ValuationSubring M) (x : M) (R : Multiset M),
  (∀ y ∈ R, O.valuation x ≤ O.valuation (x - y)) → ∀ j,
    O.valuation (((X - C x) * (R.map fun y => X - C y).prod).coeff j * x ^ j) ≤
      O.valuation (x * (R.map fun y => x - y).prod)

def NearRoot : Prop := ∀ (M : Type) [Field M] [CharZero M] [IsAlgClosed M] (O : ValuationSubring M),
  (∀ q : ℚ, (q : M) ∈ O) → ∀ (x y₀ : M) (R : Multiset M), y₀ ∈ R → y₀ ≠ x →
  (∀ y ∈ R, O.valuation (x - y₀) ≤ O.valuation (x - y)) →
  ∃ a, (derivative ((X - C x) * (R.map fun y => X - C y).prod)).eval a = 0 ∧ O.valuation (x - a) = O.valuation (x - y₀)

def AlgebraicBound : Prop := ∀ (M : Type) [Field M] [CharZero M] [IsAlgClosed M] (O : ValuationSubring M),
  (∀ q : ℚ, (q : M) ∈ O) → ∀ (K₀ : IntermediateField ℚ M) (x : M), IsAlgebraic K₀ x →
  ∃ Ξ₀ : Finset M, (∀ g ∈ Ξ₀, g ∈ K₀) ∧ ∀ strict D, (∀ g ∈ Ξ₀, LogBound O strict D g) →
    LogBound O strict D x

def SimpleExtends : Prop := ∀ (M : Type) [Field M] [CharZero M] (O : ValuationSubring M) (K₀ : IntermediateField ℚ M),
  IsAlgClosed K₀ → ∀ x : M, Extends O K₀ (K₀ ⊔ IntermediateField.adjoin ℚ {x})

def ExtendsTop : Prop := ∀ (M : Type) [Field M] [CharZero M] [IsAlgClosed M] (O : ValuationSubring M),
  (∀ q : ℚ, (q : M) ∈ O) → ∀ K₀ : IntermediateField ℚ M, Extends O K₀ ⊤

structure Spot (K : Type) [Field K] : Type 1 where
  F : Type
  [field : Field F]
  z : Point K F
  w : AbsoluteValue F ℝ
  μ : ℝ
  one_le : 1 ≤ μ
  add_le : ∀ a b, w (a + b) ≤ μ * max (w a) (w b)

attribute [instance] Spot.field

def Spot.size {K : Type} [Field K] (σ : Spot K) (g : K) : ℝ := σ.w (σ.z.val g)

def Spot.Fits {K : Type} [Field K] (σ : Spot K) (G S : Finset K) : Prop :=
  (∀ g ∈ G, g ∈ σ.z.A) ∧ ∀ c ∈ S, σ.size c ≤ σ.μ

def LimitValuation : Prop := ∀ (K : Type) [Field K] (ι : Type) (U : Ultrafilter ι) (σ : ι → Spot K),
  (∀ g, ∀ᶠ i in U, g ∈ (σ i).z.A) → ∃ O : ValuationSubring (AlgebraicClosure K), ∀ g : K,
    (algebraMap K _ g ∈ O ↔ ∃ n : ℕ, ∀ᶠ i in U, (σ i).size g ≤ (σ i).μ ^ n) ∧
    (O.valuation (algebraMap K _ g) < 1 ↔ ∀ n : ℕ, ∀ᶠ i in U, (σ i).μ ^ n * (σ i).size g < 1)

def IsLogDual {K ι : Type} [Field K] [CharZero K] [DecidableEq ι] (κ : IntermediateField ℚ K)
    (D : ι → Derivation ℚ K K) (ξ : ι → K) : Prop :=
  (∀ i, Annihilates κ (D i)) ∧ ∀ i j, D i (ξ j) / ξ j = if i = j then 1 else 0

def adjoinOver {K ι : Type} [Field K] [CharZero K] (κ : IntermediateField ℚ K) (T : ι → K) : IntermediateField ℚ K :=
  κ ⊔ IntermediateField.adjoin ℚ (Set.range T)

def BestFrame : Prop := ∀ (M : Type) [Field M] [CharZero M] (O : ValuationSubring M) (t : ℕ)
  (D : Fin t → Derivation ℚ M M) (Ξ : Finset M) (τ₀ : Fin t → M), (∀ a, τ₀ a ∈ Ξ) → logJac D τ₀ ≠ 0 →
  ∃ (τ : Fin t → M) (D' : Fin t → Derivation ℚ M M), (∀ a, τ a ∈ Ξ) ∧ logJac D τ ≠ 0 ∧
    (∀ a g, D' a g / g = logJac D (Function.update τ a g) / logJac D τ) ∧
    ∀ a, ∀ g ∈ Ξ, LogBound O (O.valuation (τ a) ≠ 1) (D' a) g

def LogPrimitive : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (s t : ℕ) (ξ : Fin s → K)
  (E : Fin s → Derivation ℚ K K) (T : Fin t → K), IsTranscendenceBasis κ ξ → IsLogDual κ E ξ → AlgebraicIndependent κ T →
  ∃ (𝒯 : Finset (Fin t → K)) (S G : Finset K) (n : ℕ), (∀ τ ∈ 𝒯, ∀ a, τ a ∈ adjoinOver κ T) ∧
    (∀ c ∈ S, c ∈ (⊥ : IntermediateField ℚ K)) ∧ ∀ σ : Spot K, σ.Fits G S → ∃ τ ∈ 𝒯, ∃ B : Fin t → Fin s,
      1 ≤ σ.μ ^ n * σ.size (logJac (E ∘ B) τ) ∧
      (σ.μ = 1 → (∀ j, σ.size (ξ j) = 1) → 1 < σ.size (logJac (E ∘ B) τ) ∨ ∀ a, σ.size (τ a) = 1)

def LogAlgebraic : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (s : ℕ) (T : Fin s → K)
  (D : Fin s → Derivation ℚ K K), IsTranscendenceBasis κ T → IsDual κ D T → ∀ U : Finset K,
  ∃ (𝒯 : Finset (Fin s → K)) (G : Finset K) (n : ℕ), (∀ τ ∈ 𝒯, logJac D τ ≠ 0 ∧ ∀ a, τ a ∈ adjoinOver κ T) ∧
    ∃ S : Finset K, (∀ c ∈ S, c ∈ (⊥ : IntermediateField ℚ K)) ∧ ∀ σ : Spot K, σ.Fits G S → ∃ τ ∈ 𝒯, ∀ u ∈ U, ∀ a,
      σ.size (logJac D (Function.update τ a u) / logJac D τ) ≤ σ.μ ^ n ∧ (σ.μ = 1 → σ.size u = 1 → σ.size (τ a) ≠ 1 →
        σ.size (logJac D (Function.update τ a u) / logJac D τ) < 1)

def ClosureLift : Prop := ∀ (K : Type) [Field K] [CharZero K] (D : Derivation ℚ K K),
  ∃ D' : Derivation ℚ (AlgebraicClosure K) (AlgebraicClosure K), ∀ g : K, D' (algebraMap K _ g) = algebraMap K _ (D g)

def AlgebraicBoundOf : Prop := SimpleRoot → RootsApart → NearRoot → AlgebraicBound
def SimpleExtendsOf : Prop := DualDerivations → SimpleExtends
def ExtendsTopOf : Prop := AlgebraicBound → SimpleExtends → ExtendsTop
def LogPrimitiveOf : Prop :=
  DualDerivations → DerivationExt → ClosureLift → LimitValuation → BestFrame → ExtendsTop → LogPrimitive
def LogAlgebraicOf : Prop := ClosureLift → LimitValuation → BestFrame → AlgebraicBound → LogAlgebraic

theorem logPrimitive_and_logAlgebraic_of (dual : DualDerivations) (ext : DerivationExt) (simple : SimpleRoot)
    (apart : RootsApart) (near : NearRoot) (limit : LimitValuation) (lift : ClosureLift) (best : BestFrame)
    (algebraic : AlgebraicBoundOf) (step : SimpleExtendsOf) (top : ExtendsTopOf) (primitive : LogPrimitiveOf)
    (bound : LogAlgebraicOf) : LogPrimitive ∧ LogAlgebraic :=
  ⟨primitive dual ext lift limit best (top (algebraic simple apart near) (step dual)),
    bound lift limit best (algebraic simple apart near)⟩

end AbcNumberFields.V.Extend
