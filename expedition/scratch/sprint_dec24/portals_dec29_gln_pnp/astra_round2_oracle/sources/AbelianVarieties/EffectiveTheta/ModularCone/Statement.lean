import Mathlib

namespace ModularCone

open Complex MvPolynomial Height Module

variable {σ : Type} [Fintype σ]

noncomputable def expMonomial (d : σ →₀ ℕ) (ξ : σ → ℂ) : ℂ := exp (Real.pi * I * ∑ j, d j * ξ j)

def HasExpansion (H : Set (σ → ℂ)) (a : MvPowerSeries σ ℂ) (F : (σ → ℂ) → ℂ) : Prop :=
  ∀ ξ ∈ H, HasSum (fun d => MvPowerSeries.coeff d a * expMonomial d ξ) (F ξ)

def IsRootSum {K : Type} [CommRing K] (n : ℕ) (z : K) : Prop :=
  ∃ l : Multiset K, l.card ≤ n ∧ (∀ ζ ∈ l, IsOfFinOrder ζ) ∧ l.sum = z

def HasCyclotomicFourierSeries (H : Set (σ → ℂ)) (B : ℕ) (F : (σ → ℂ) → ℂ) : Prop :=
  ∃ a, HasExpansion H a F ∧ ∀ d, IsRootSum ((d.degree + 2) ^ B) (MvPowerSeries.coeff d a)

structure System (σ ι S : Type) [Fintype σ] [Fintype ι] [Fintype S] (B : ℕ) where
  domain : Set (σ → ℂ)
  reduced : Set (σ → ℂ)
  value : S → (σ → ℂ) → ι → ℂ
  pos : 0 < B
  card_variables : Fintype.card σ ≤ B
  card_conjugates : Fintype.card S ≤ B
  isOpen : IsOpen domain
  isPreconnected : IsPreconnected domain
  reduced_subset : reduced ⊆ domain
  shift_mem : ∀ ξ ∈ domain, ∀ t : ℂ, 0 ≤ t.im → (fun j => ξ j + t) ∈ domain
  cyclotomicFourierSeries : ∀ s i, HasCyclotomicFourierSeries domain B fun ξ => value s ξ i
  conjugate : ∀ s s', ∀ ξ ∈ domain, ∃ ξ' ∈ domain, ∃ c : ℂ, c ≠ 0 ∧ value s ξ = c • value s' ξ'
  reduce : ∀ s, ∀ ξ ∈ domain, ∃ s', ∃ ξ' ∈ reduced, ∃ c : ℂ, c ≠ 0 ∧ value s ξ = c • value s' ξ'
  lower : ∀ ξ ∈ reduced, ∀ t : ℂ, t.im = -1 / B →
    (fun j => ξ j + t) ∈ domain ∧ ∀ s, ‖value s fun j => ξ j + t‖ ≤ B * ‖value s ξ‖

namespace System

variable {ι S κ : Type} [Fintype ι] [Fintype S] [Fintype κ] {B : ℕ} (X : System σ ι S B)

def cone : Set (ι → ℂ) := {p | ∃ s, ∃ ξ ∈ X.domain, ∃ c : ℂ, c ≠ 0 ∧ p = c • X.value s ξ}

def Dominates (y : κ → ι) (f : ι) : Prop := ∀ s, ∀ δ > (0 : ℝ), ∃ K, IsCompact K ∧ K ⊆ X.domain ∧
  (∀ ξ ∈ K, X.value s ξ ∘ y ≠ 0) ∧ ∀ ξ ∈ X.reduced, δ * ‖X.value s ξ ∘ y‖ ≤ ‖X.value s ξ f‖ → ξ ∈ K

def Immersive (y : κ → ι) : Prop := ∀ s, ∀ ξ ∈ X.reduced, ∀ (c : ℂ) (v : σ → ℂ),
  (∀ l, HasDerivAt (fun t : ℂ => X.value s (ξ + t • v) (y l)) (c * X.value s ξ (y l)) 0) → v = 0

end System

def relationDegree (B : ℕ) : ℕ := (B + 1) * (B * (B ^ 2 * (B + 1) + 1) ^ B + 1)

def relationLength (B : ℕ) : ℕ := (relationDegree B + 1) ^ (B + 1)

def relationSize (B : ℕ) : ℕ :=
  (2 * (B ^ 2 * relationDegree B + 2) ^ (2 * B * relationDegree B) * (relationLength B + 1)) ^ 3 ^ relationLength B

def heightLoss (B : ℕ) : ℕ := relationLength B + relationSize B * B

def Dependence : Prop := ∀ (σ ι S : Type) [Fintype σ] [Fintype ι] [Fintype S] (B : ℕ) (X : System σ ι S B)
  (L : (ι → ℂ) →ₗ[ℂ] (Option (Option σ) → ℂ)), ∃ P : MvPolynomial (Option (Option σ)) ℂ, P ≠ 0 ∧
    P.IsHomogeneous (relationDegree B) ∧ ∀ p ∈ X.cone, eval (L p) P = 0

def Integrality : Prop := ∀ (σ ι S κ : Type) [Fintype σ] [Fintype ι] [Fintype S] [Fintype κ] (B : ℕ)
  (X : System σ ι S B) (y : κ → ι) (f : ι), X.Immersive y → X.Dominates y f →
    ∃ G : MvPolynomial (Option κ) ℂ, G.IsHomogeneous (relationDegree B) ∧
      G.coeff (Finsupp.single none (relationDegree B)) ≠ 0 ∧ ∀ p ∈ X.cone, eval (fun o => p (o.elim f y)) G = 0

def HeightTransfer : Prop := ∀ (σ ι S κ J : Type) [Fintype σ] [Fintype ι] [Fintype S] [Fintype κ] [Fintype J] (B : ℕ)
  (X : System σ ι S B) (y : κ → ι) (f : J → ι), Fintype.card κ ≤ B → Fintype.card J ≤ B → X.Immersive y →
  (∀ j, X.Dominates y (f j)) → ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (u : J → L) (w : κ → L),
    ∀ p ∈ X.cone, ∀ α β : ℂ, α ≠ 0 → p ∘ f = α • (i ∘ u) → p ∘ y = β • (i ∘ w) →
      logHeight u ≤ logHeight w + heightLoss B * finrank ℚ L

end ModularCone
