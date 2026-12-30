import AbcConjecture.NumberFields.RelativeDiscriminant.ProductFormula
import AbcConjecture.NumberFields.HeightInequalities.Effective.ProductFormula.WittAssembly

noncomputable section
namespace AbcNumberFields.Relative
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField Module AbcNumberFields.V AbcNumberFields.V.Four AbcNumberFields.SharpDiscriminant.Rat UniformInequality
open AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Vojta
open AbcVojtaHyperbolicity (ht)
open AbcNumberFields.V.Rational (specialize Family HasForm Free Dependent Presents)
open AbcNumberFields.V.EffectiveHeightInequalities (Bounded QuotHeight)
open Fintype (card)

def RationalLevels : Prop := ∀ (a : ℕ) (G G' : ℕ → ℕ), Step a G G' → ∀ s n k c N : ℕ, n ≤ a → k ≤ s → c ≤ s →
  N ≤ G (EffectiveHeightInequalities.Gate.BoundedAssemblyReduction.quotBound G (s + a) + (s + a) + n * k) →
  G (G (G (s + n * k) + (s + a)) + N + (s + a + 1) ^ 4 + G (s + n * k) + 8 * (s + a + 1) ^ 2) +
    (c + 3 + (4 * N + 1) * s + 1) ≤ G' s

def RationalConclusion : Prop := ScaleLossLaws → BalancedDenominator →
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ]
    (𝒜 : Cover γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (n k e k' K B B' N : ℕ)
    (den cof : MvPolynomial (Option γ ⊕ Free (σ ⊕ ν) φ) ℤ)
    (num : Dependent ζ φ → MvPolynomial (Option γ ⊕ Free (σ ⊕ ν) φ) ℤ) (δ C H r ρ ρ' : ℝ),
  Presents 𝒜 (n * k) e den cof num →
  (∀ (p : ℕ) [Fact p.Prime], k < p → ∀ c, Satisfies I c → ImplicitAt 𝒜 p n k e c) →
  (Nonempty φ → ∀ (p : ℕ) [Fact p.Prime] (c' : Option γ → WittVector p (JetTheory.Kb p))
    (c : γ → WittVector p (JetTheory.Kb p)), (∀ g, c' (some g) = c' none * c g) → ImplicitAt 𝒜 p n k e c →
    ∀ (τ : Free (σ ⊕ ν) φ ⊕ Dependent ζ φ → ℝ) (s s' : ℝ), 0 ≤ s → (∀ f, τ (.inl (Free.denominator f true)) ≤ s ∧
      τ (.inl (.inr (.inl (f, 2)))) ≤ s' ∧ ∀ i, τ (.inr (some (f, true, i))) ≤ s) →
    ∀ k'' ≥ K, Family p _ n (specialize c' den) (fun l => specialize c' (num l)) Free.coordinate (.inr (.inr 0)) τ
      (τ (.inl (.inr (.inr 1))) + s' + (n * k : ℕ) * s) e k'') →
  (∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (z : φ → ζ → F) (β : φ → F)
    (a : InfinitePlace F → φ) (b : FinitePlace F → φ), fieldError F ≤ J → (∀ f i, ht (z f i) ≤ H * J) →
    (∀ f, β f ≠ 0 ∧ ht (β f) ≤ H * J) → (∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) →
    (∀ (v : InfinitePlace F) i, v (z (a v) i) ≤ 1) →
    ∃ (n' : φ → Bool → 𝓞 F) (w : φ → Bool → ζ → 𝓞 F) (y g : φ → 𝓞 F) (U M μ : 𝓞 F) (ν₀ ν₁ : ℝ),
      (∀ f s, n' f s ≠ 0 ∧ lh (n' f s) ≤ ν₀ ∧ ∀ i, (w f s i : F) = n' f s * z f i ∧ lh (w f s i) ≤ ν₀) ∧
      (∀ f, lh (y f) ≤ ν₁ ∧ lh (g f) ≤ N * J) ∧ ν₀ ≤ N * J ∧ ν₁ ≤ N * J ∧ U ≠ 0 ∧ lh U ≤ N * J ∧ M ≠ 0 ∧
      lh M ≤ N * fieldError F ∧ lh μ ≤ N * J ∧ ∑ f, (y f : F) * n' f true ^ (n * k) / β f ≠ 0 ∧
      (M : F) * ∑ f, (y f : F) * n' f true ^ (n * k) / β f =
        U * (∑ f, (g f : F) * n' f false ^ (n * k) / β f + μ * ∑ f, (y f : F) * n' f true ^ (n * k) / β f) ∧
      ν₁ + (n * k : ℕ) * ν₀ + orderSum β a b / finrank ℚ F ≤ logNorm U + N * fieldError F) →
  (∀ (F : Type) [Field F] [NumberField F] (J γ' : ℝ) (c : Option γ → 𝓞 F) z τ M,
    SystemPoint den num k' B ρ' J c z τ M → 0 ≤ γ' → (γ' + 1 / k') * J ≤ logNorm (z (.inl (.inr (.inr 0)))) →
    (∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* Witt p), k' < p → IsUnit (s M) →
      Family p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) Free.coordinate (.inr (.inr 0))
        τ γ' e k') →
    HasForm e (r * J) fun i => z (.inl (Free.coordinate i))) →
  (∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (c : γ → F) (t : σ ⊕ ν → F) (ϑ : F), 1 ≤ J →
    (∀ g, ht (c g) ≤ J) → (∀ l, ht (t l) ≤ C * J) → ht ϑ ≤ C * J →
    (∀ f i, ht (evalRoot c t ϑ (𝒜.z f i) / evalAt c t 𝒜.D) ≤ H * J) ∧
      ∀ f, ht (evalRoot c t ϑ (𝒜.β f) / evalAt c t 𝒜.D) ≤ H * J) →
  0 < B' → B ≤ B' → K ≤ k' → k + 1 ≤ k' → N ≤ k' → (card (σ ⊕ ν) : ℝ) * C + 2 ≤ k' → card γ + 2 ≤ k' → 2 ≤ k' * δ →
  0 < ρ → ρ ≤ 1 → (card γ + 2) * ρ ≤ ρ' → 4 * N * ρ ≤ δ →
  VojtaExplicitBounds.ConclusionAt 𝒜 I e B' δ C r ρ

def RationalPowerFromParts : Prop := RationalLevels → RationalConclusion → RationalPowerOf

theorem rationalPowerOf_of_parts (levels : RationalLevels) (conclusion : RationalConclusion)
    (parts : RationalPowerFromParts) : RationalPowerOf :=
  parts levels conclusion

end AbcNumberFields.Relative
