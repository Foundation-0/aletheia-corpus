import AbcConjecture.NumberFields.AllDegrees.WittCalculus.Defs

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Calc
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField BlockC
open AbcFoundations.WittJets (LatticeWord relativeFinrank)
open UniformInequality

def TemplateOnePlace : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (x : Idx ι Unit s k),
  OnePlace (indexedTemplate ι κ Unit n s k x)

def SlowAtGrid : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι : Type) [Fintype ι] (k Q B : ℕ) (J : ℝ)
    (ρ : MvPolynomial ι (𝓞 F)) (x : ι → ℕ), Fintype.card ι ≤ k → 0 < Q → (∀ m, x m ≤ B) → SlowOver k Q J ρ →
  lh (eval (fun m => (x m : 𝓞 F)) ρ) ≤ J / Q + (k + 1) * Real.log ((B + 2) * (k + 1))

def AdicValuesAdmissibleOfFit : Prop := SlowAtGrid → CountExceedsError → ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι]
    [Fintype κ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (Q : ℕ) (J : ℝ) (pl : ℕ → ι) (w : ℕ → 𝓞 F) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F) (q : ℕ)
    (y : ι → 𝓞 F) (e : ι → ℕ) (ρ : κ → MvPolynomial ι (𝓞 F)) (x : Idx ι Unit s k),
    (((Q + 1) * szC k : ℕ) : ℝ) ≤ J → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, g j ≤ k ∧ w j ∣ M ∧ logNorm (w j) ≤ J / 4) →
    (∀ l, e l * Real.log q ≤ τ l * J ∧ (((Q + 1) * szC k : ℕ) : ℝ) * (lh (y l) - e l * Real.log q) ≤ J) →
    (∀ i, SlowOver k ((Q + 1) * szC k) J (ρ i)) → (∀ j < s, y (pl j) = w j) → IndexFitsDatum x (fun j _ => g j) τ γ →
    ValuesAdic (indexedTemplate ι κ Unit n s k x) Q J q M (templateNumerator (s := s) (k := k) n y ρ pl)
      (templateExponent (s := s) (k := k) n e pl)

def RepsOfPoint : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ)
    (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* Witt p) (q : ℕ) (pl : ℕ → ι) (y : ι → 𝓞 F) (e : ι → ℕ)
    (ρ : κ → MvPolynomial ι (𝓞 F)) (z : ι → Witt p),
  q.Prime → p ≠ q → (∀ i, aeval (fun l => (y l : F) / (q : F) ^ e l) (ρ i) = 0) →
  (∀ l, (q : Witt p) ^ e l * z l = σ (y l)) →
  (∀ v l, (q : Witt p) ^ templateExponent (s := s) (k := k) n e pl v l *
      pointVal (s := s) (k := k) n z (fun c => MvPolynomial.map σ (ρ c)) pl v l =
      (⇑(WittVector.frobenius (p := p) (R := JetTheory.Kb p)))^[n - templateDepth ι κ Unit n s l]
        (σ (templateNumerator (s := s) (k := k) n y ρ pl v l))) ∧
  ∀ c, eval z (MvPolynomial.map σ (ρ c)) = 0

end AbcNumberFields.DegreeFree.Calc
