module
public import AbcConjecture.NumberFields.SharpDiscriminant.Statements.ProductFormulas

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.SharpDiscriminant.Loc
open Polynomial NumberField IsDedekindDomain AbcNumberFields.SharpDiscriminant.Core

structure Fib (L : Type) [Field L] [NumberField L] (ι : Type) where
  ρ : ι → L
  inj : Function.Injective ρ
  stab : ∀ (γ : L ≃ₐ[ℚ] L) (i : ι), ∃ j, γ (ρ i) = ρ j
  i₀ : ι

section
variable {L : Type} [Field L] [NumberField L]

def HasOrderAtLeast₂ (w : FinitePrime₂ L) (q : ℕ) (N : ℤ) (y : L) : Prop := w.valuation L y ≤ w.valuation L ((q : L) ^ N)

def Keeps (w : FinitePrime₂ L) (γ : L ≃ₐ[ℚ] L) : Prop := ∀ y : L, w.valuation L (γ y) = w.valuation L y

def Fib.Near {ι : Type} (Φ : Fib L ι) (w : FinitePrime₂ L) (i : ι) : Prop :=
  ∃ γ : L ≃ₐ[ℚ] L, Keeps w γ ∧ γ (Φ.ρ Φ.i₀) = Φ.ρ i

def Bounded {ι : Type} (ρ : ι → L) (w : FinitePrime₂ L) (q B : ℕ) : Prop :=
  (∀ i, HasOrderAtLeast₂ w q (-B) (ρ i)) ∧ ∀ i j, i ≠ j → w.valuation L ((q : L) ^ B) ≤ w.valuation L (ρ i - ρ j)

def Fib.Bd {ι : Type} (Φ : Fib L ι) (w : FinitePrime₂ L) (q B : ℕ) : Prop := Bounded Φ.ρ w q B
end

def HasPolynomialHeightLe (a : ℚ[X]) (h : ℝ) : Prop :=
  ∃ M : ℕ, 0 < M ∧ Real.log M ≤ h ∧ ∀ k, ∃ z : ℤ, a.coeff k = z / M ∧ lp z ≤ h

def RatOrder : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : FinitePrime₂ L) (q : ℕ) (N : ℤ) (r : ℚ), Over w q → r ≠ 0 →
    (HasOrderAtLeast₂ w q N (r : L) ↔ N ≤ padicValRat q r)

def Interpolation : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ι : Type) [Fintype ι] (Φ : Fib L ι) (y : ι → L),
    (∀ (γ : L ≃ₐ[ℚ] L) i j, γ (Φ.ρ i) = Φ.ρ j → γ (y i) = y j) →
    ∃ a : ℚ[X], a.degree < Fintype.card ι ∧ ∀ i, aeval (Φ.ρ i) a = y i

def CoeffLower : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (ι : Type) [Fintype ι] (Φ : Fib L ι) (w : FinitePrime₂ L) (q B : ℕ) (a : ℚ[X]),
    Over w q → Φ.Bd w q B → a.degree < Fintype.card ι → (∀ i, HasOrderAtLeast₂ w q 0 (aeval (Φ.ρ i) a)) →
    ∀ k, a.coeff k ≠ 0 → -(2 * Fintype.card ι * B : ℤ) ≤ padicValRat q (a.coeff k)

def CoeffUpper : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (ι : Type) [Fintype ι] (Φ : Fib L ι) (w : FinitePrime₂ L) (q B : ℕ) (N : ℤ) (a : ℚ[X]),
    Over w q → Φ.Bd w q B → a.degree < Fintype.card ι →
    (∀ k, a.coeff k ≠ 0 → N + Fintype.card ι * B ≤ padicValRat q (a.coeff k)) →
    ∀ i, HasOrderAtLeast₂ w q N (aeval (Φ.ρ i) a)

def Avoid : Prop :=
  ∀ (G : Type) [AddCommGroup G] (q : ℕ) (H : Finset (AddSubgroup G)), q.Prime → H.card < q →
    (∀ h ∈ H, h ≠ ⊤ ∧ ∀ g : G, q • g ∈ h) → ∃ g : G, ∀ h ∈ H, g ∉ h

def MovesMod : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (w : FinitePrime₂ L) (q : ℕ) (γ : L ≃ₐ[ℚ] L), Over w q → γ ≠ 1 →
    ∃ y : L, IsIntegral ℤ y ∧ ¬ HasOrderAtLeast₂ w q (padicValNat q (Nat.card (L ≃ₐ[ℚ] L)) + 1) (γ y - y)

def Ladder : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (G : Type) [AddCommGroup G] (w : FinitePrime₂ L) (q C r : ℕ) (f : Fin r → G →+ L)
    (g₀ : G) (C₀ : ℕ), Over w q → (∀ j g, HasOrderAtLeast₂ w q 0 (f j g)) → (∀ j, ∃ g, ¬ HasOrderAtLeast₂ w q C (f j g)) →
    ∃ g, ∀ j, ¬ HasOrderAtLeast₂ w q (C₀ + r * C) (f j (g₀ + (q ^ C₀) • g))

open Classical in
def Descend : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : FinitePrime₂ L) (q C : ℕ) (S H : Subgroup (L ≃ₐ[ℚ] L)) (θ : L),
    Over w q → S ≤ H → (∀ g : L ≃ₐ[ℚ] L, w.valuation L (g θ) ≤ 1) → (∀ g ∉ S, ¬ HasOrderAtLeast₂ w q C (g θ - θ)) →
    ∀ γ ∉ H, ∃ k, ¬ HasOrderAtLeast₂ w q (Nat.card H * C)
      (γ ((∏ h : H, (X - Polynomial.C ((h : L ≃ₐ[ℚ] L) θ))).coeff k) -
        (∏ h : H, (X - Polynomial.C ((h : L ≃ₐ[ℚ] L) θ))).coeff k)

open Classical in
def DescendUnit : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : FinitePrime₂ L) (S H : Subgroup (L ≃ₐ[ℚ] L)) (θ : L),
    S ≤ H → (∀ g : L ≃ₐ[ℚ] L, w.valuation L (g θ) ≤ 1) → (∀ g ∉ S, w.valuation L (g θ - θ) = 1) →
    ∀ γ ∉ H, ∃ k, w.valuation L
      (γ ((∏ h : H, (X - Polynomial.C ((h : L ≃ₐ[ℚ] L) θ))).coeff k) -
        (∏ h : H, (X - Polynomial.C ((h : L ≃ₐ[ℚ] L) θ))).coeff k) = 1

def SepLoc : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ι : Type) [Fintype ι] (Φ : Fib L ι) (w : FinitePrime₂ L) (q C : ℕ),
    Over w q → (C = (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 4 ∨
      C = 0 ∧ Nat.card (L ≃ₐ[ℚ] L) < q ∧ ∀ h, Inert w h → h (Φ.ρ Φ.i₀) = Φ.ρ Φ.i₀) →
    ∃ a : ℚ[X], a.degree < Fintype.card ι ∧ (∀ i, HasOrderAtLeast₂ w q 0 (aeval (Φ.ρ i) a)) ∧
      ∀ i ≠ Φ.i₀, w.valuation L ((q : L) ^ C) ≤ w.valuation L (aeval (Φ.ρ i) a - aeval (Φ.ρ Φ.i₀) a)

def IdemLoc : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ι : Type) [Fintype ι] (Φ : Fib L ι) (w : FinitePrime₂ L) (q N : ℕ),
    Over w q → ∃ a : ℚ[X], a.degree < Fintype.card ι ∧
      ∀ i, (Φ.Near w i → HasOrderAtLeast₂ w q N (aeval (Φ.ρ i) a - 1)) ∧ (¬ Φ.Near w i → HasOrderAtLeast₂ w q N (aeval (Φ.ρ i) a))

def ApproxPrimes : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (ι : Type) [Fintype ι] (Φ : Fib L ι) (S : Finset ℕ) (w : ℕ → FinitePrime₂ L)
    (B N : ℕ → ℕ) (a : ℕ → ℚ[X]),
    (∀ q ∈ S, Over (w q) q ∧ Φ.Bd (w q) q (B q) ∧ (a q).degree < Fintype.card ι ∧
      ∀ i, HasOrderAtLeast₂ (w q) q 0 (aeval (Φ.ρ i) (a q))) →
    ∃ b : ℚ[X], b.degree < Fintype.card ι ∧
      HasPolynomialHeightLe b (∑ q ∈ S, (N q + 4 * Fintype.card ι * B q) * Real.log q + 2 * Fintype.card ι + 2) ∧
      (∀ q ∈ S, ∀ i, HasOrderAtLeast₂ (w q) q (N q) (aeval (Φ.ρ i) (b - a q))) ∧ (∀ i, aeval (Φ.ρ i) b ≠ 0) ∧
      Function.Injective fun i => aeval (Φ.ρ i) b

def ApproxReal : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (ι : Type) [Fintype ι] (Φ : Fib L ι) (τ : L →+* ℂ) (B N : ℝ) (y : ι → ℂ),
    0 ≤ B → 0 ≤ N →
    (∀ i, ∃ j, τ (Φ.ρ j) = starRingEnd ℂ (τ (Φ.ρ i)) ∧ y j = starRingEnd ℂ (y i)) →
    (∀ i, ‖τ (Φ.ρ i)‖ ≤ Real.exp B ∧ ‖y i‖ ≤ 2 * Fintype.card ι) →
    (∀ i j, i ≠ j → Real.exp (-B) ≤ ‖τ (Φ.ρ i - Φ.ρ j)‖) →
    ∃ b : ℚ[X], b.degree < Fintype.card ι ∧ HasPolynomialHeightLe b (N + 6 * Fintype.card ι * (B + 2)) ∧
      ∀ i, ‖τ (aeval (Φ.ρ i) b) - y i‖ ≤ Real.exp (-N)

end AbcNumberFields.SharpDiscriminant.Loc
