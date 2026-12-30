module
public import AbcConjecture.NumberFields.SharpDiscriminant.StateDescent.Defs
public import AbcConjecture.NumberFields.SharpDiscriminant.LocalForms.InertiaInvariants

@[expose] public section

noncomputable section
namespace AbcNumberFields.SharpDiscriminant.StateDescentLemmas
open AbcNumberFields.SharpDiscriminant.Core NumberField IsDedekindDomain

def TameInertia : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (w : FinitePrime₂ L) (q : ℕ), Over w q → Nat.card (L ≃ₐ[ℚ] L) < q →
    ∃ γ, GenInertia w γ

def InertiaPowFix : Prop :=
  ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F] (σ : F →ₐ[ℚ] L) (w : FinitePrime₂ L)
    (P : FinitePrime₂ F) (q : ℕ) (γ : L ≃ₐ[ℚ] L), Over w q → GenInertia w γ →
    (∀ y : F, P.valuation F y < 1 ↔ w.valuation L (σ y) < 1) → ∀ y : F, (γ ^ (ord P (q : F)).toNat) (σ y) = σ y

def LocalTame : Prop :=
  Forms.FixInt → ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] {d s : ℕ} (ζ : L) (x : Fin d → L)
    (g : Fin d → Fin s → L) (A : Fin s → Fin d) (w : FinitePrime₂ L) (q : ℕ) (γ : L ≃ₐ[ℚ] L) (π : Equiv.Perm (Fin d))
    (e : Fin d → ℕ), Generic ζ x g → Over w q → d < q → GenInertia w γ → Acts ζ x γ π →
    (∀ i, 0 < e i ∧ (γ ^ e i) (x i) = x i) → (Matrix.of fun a => g (A a)).det ≠ 0 →
    ∃ H : Fin s → Symbol d, (∀ a, (H a).perm = π ∧ (H a).Legal) ∧ jacobian ζ x g H ≠ 0 ∧
      ∑ a, (cuspWeight (normalisedOrderAt w q) (x (A a)) -
          if w.valuation L (x (A a)) = 1 ∧ w.valuation L (1 - x (A a)) = 1 then 1 - 1 / (e (A a) : ℝ) else 1)
        ≤ normalisedOrderAt w q (Matrix.of fun a => g (A a)).det - normalisedOrderAt w q (jacobian ζ x g H) - symbolEps ζ x w H

def LocalCoarseJacobianBound : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] {d s : ℕ} (ζ : L) (x : Fin d → L) (g : Fin d → Fin s → L)
    (A : Fin s → Fin d) (ab : AbsoluteValue L ℝ), (∀ i, x i ≠ 0 ∧ x i ≠ 1) → (Matrix.of fun a => g (A a)).det ≠ 0 →
    ∃ H : Fin s → Symbol d, (∀ a, (H a).perm = 1 ∧ (H a).Legal) ∧ jacobian ζ x g H ≠ 0 ∧
      ∑ a, cuspWeight (fun y => -Real.log (ab y)) (x (A a)) - s * (Real.log 2 - Real.log (ab ((d.factorial : ℕ) : L)))
        ≤ -Real.log (ab (Matrix.of fun a => g (A a)).det) + Real.log (ab (jacobian ζ x g H))

def galoisAvg {L : Type} [Field L] [NumberField L] (w : Nat.Primes → FinitePrime₂ L) (τ : L →+* ℂ) (φ : ℝ → ℝ) (y : L) : ℝ :=
  ((∑ᶠ q : Nat.Primes, ∑ᶠ g : L ≃ₐ[ℚ] L, φ (normalisedOrderAt (w q) q (g y)) * Real.log q) +
    ∑ᶠ g : L ≃ₐ[ℚ] L, φ (-Real.log ‖τ (g y)‖)) / Nat.card (L ≃ₐ[ℚ] L)

def AvgProduct : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (w : Nat.Primes → FinitePrime₂ L) (τ : L →+* ℂ) (y : L),
    (∀ q : Nat.Primes, Over (w q) q) → y ≠ 0 → galoisAvg w τ id y = 0

def PrimeCount : Prop :=
  ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F] (σ : F →ₐ[ℚ] L) (w : FinitePrime₂ L)
    (q : ℕ) (P : FinitePrime₂ F), Over w q → ((q : 𝓞 F) ∈ P.asIdeal) →
    (Nat.card {g : L ≃ₐ[ℚ] L // ∀ y : F, P.valuation F y < 1 ↔ w.valuation L (g (σ y)) < 1} : ℝ) *
        Module.finrank ℚ F * Real.log q =
      Nat.card (L ≃ₐ[ℚ] L) * (ord P (q : F) : ℝ) * Real.log (Ideal.absNorm P.asIdeal)

def AvgHeight : Prop :=
  PrimeCount → ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F] (σ : F →ₐ[ℚ] L)
    (w : Nat.Primes → FinitePrime₂ L) (τ : L →+* ℂ) (x : F),
    (∀ q : Nat.Primes, Over (w q) q) → x ≠ 0 → AbcVojtaHyperbolicity.ht x ≤ galoisAvg w τ (fun v => max v 0) (σ x)

def AvgRamification : Prop :=
  PrimeCount → ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F] (σ : F →ₐ[ℚ] L)
    (w : Nat.Primes → FinitePrime₂ L) (x : F) (P : Nat.Primes → (L ≃ₐ[ℚ] L) → FinitePrime₂ F) (S : Finset Nat.Primes),
    (∀ q : Nat.Primes, Over (w q) q) → x ≠ 0 → x ≠ 1 →
    (∀ q g y, (P q g).valuation F y < 1 ↔ (w q).valuation L (g (σ y)) < 1) →
    (∑ q ∈ S, ∑ᶠ g : L ≃ₐ[ℚ] L, (if (P q g).valuation F x = 1 ∧ (P q g).valuation F (x - 1) = 1 then 1 - 1 / (ord (P q g) ((q : ℕ) : F) : ℝ)
        else 1) * Real.log q) / Nat.card (L ≃ₐ[ℚ] L) ≤
      AbcVojtaHyperbolicity.normalizedLogRadical x + Real.log |(discr F : ℝ)| / Module.finrank ℚ F

def PlaceSumOf : Prop :=
  TameInertia → Forms.FixInt → InertiaPowFix → LocalTame → LocalCoarseJacobianBound → AvgProduct → PrimeCount → AvgHeight →
    AvgRamification → PlaceSum

def InertKeeps : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : FinitePrime₂ L) (γ : L ≃ₐ[ℚ] L), Inert w γ → ∀ y, w.valuation L (γ y) = w.valuation L y

def plainSymbol {d : ℕ} (π : Equiv.Perm (Fin d)) (u : Fin 3) (i : Fin d) (k : Fin d.factorial) : Symbol d :=
  ⟨π, u, i, k, false⟩

def SymbolFourier : Prop :=
  ∀ (L : Type) [Field L] {d s : ℕ} (ζ : L) (x : Fin d → L) (g : Fin d → Fin s → L) (π : Equiv.Perm (Fin d))
    (u : Fin 3) (i : Fin d), IsPrimitiveRoot ζ d.factorial →
    ∑ k, (plainSymbol π u i k).base ζ x = (d.factorial : L) * cuspCoord u (x i) ∧
    ∑ k, (plainSymbol π u i k).grad ζ x g = (d.factorial : L) • (cuspDeriv u (x i) • g i)

def SymbolEigen : Prop :=
  Forms.FixInt → ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] {d : ℕ} (ζ : L) (x : Fin d → L)
    (w : FinitePrime₂ L) (q : ℕ) (γ : L ≃ₐ[ℚ] L) (π : Equiv.Perm (Fin d)) (u : Fin 3) (i : Fin d) (k : Fin d.factorial) (e : ℕ),
    IsPrimitiveRoot ζ d.factorial → Acts ζ x γ π →
    ζ ^ (k : ℕ) * γ ((plainSymbol π u i k).base ζ x) = (plainSymbol π u i k).base ζ x ∧
    (Over w q → d < q → GenInertia w γ → (k : ℕ) ≠ 0 → 0 < e → (∀ j, (γ ^ e) (x ((π ^ j) i)) = x ((π ^ j) i)) →
      (∀ j, w.valuation L (cuspCoord u (x ((π ^ j) i))) ≤ 1) → (plainSymbol π u i k).base ζ x ≠ 0 →
      1 / (e : ℝ) ≤ normalisedOrderAt w q ((plainSymbol π u i k).base ζ x))

def DetPick : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : FinitePrime₂ L) {s : ℕ} {ι : Type} [Fintype ι] (u : Fin s → ι → Fin s → L),
    (Matrix.of fun a => ∑ k, u a k).det ≠ 0 → ∃ κ : Fin s → ι, (Matrix.of fun a => u a (κ a)).det ≠ 0 ∧
      w.valuation L (Matrix.of fun a => ∑ k, u a k).det ≤ w.valuation L (Matrix.of fun a => u a (κ a)).det

def CuspChoice : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : FinitePrime₂ L) (q : ℕ) (y : L), y ≠ 0 → y ≠ 1 → Over w q →
    ∃ u : Fin 3, w.valuation L (cuspCoord u y) ≤ 1 ∧
      cuspWeight (normalisedOrderAt w q) y = normalisedOrderAt w q (cuspCoord u y) - normalisedOrderAt w q (cuspDeriv u y) ∧
      (w.valuation L y = 1 ∧ w.valuation L (1 - y) = 1 → normalisedOrderAt w q (cuspCoord u y) = 0)

def LocalTameOf : Prop := InertKeeps → SymbolFourier → SymbolEigen → DetPick → CuspChoice → LocalTame

end AbcNumberFields.SharpDiscriminant.StateDescentLemmas
