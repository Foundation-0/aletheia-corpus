module
public import AbcConjecture.NumberFields.Vojta.TripleExponential.NormalFields

@[expose] public section

noncomputable section
namespace AbcNumberFields.Extra.Towers.Normal
open MvPolynomial AbcVojtaHyperbolicity AbcNumberFields.V AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.Four
open Fintype (card)

variable (a : ℕ) (G : ℕ → ℕ)

def NormRelation : Prop := ∀ (γ : Type) [Fintype γ] (s g : ℕ) (W f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
  (c : γ → ℚ) (H : ℝ) (K : Type) [Field K] [CharZero K] (T : Fin s → K) (Θ : K) (t : Fin s → ℚ) (ϑ : ℚ),
  card γ ≤ g → W.Monic → BoundedPoly g W → BoundedPoly g f → 1 ≤ H → (∀ k, ht (c k) ≤ H) →
  AlgebraicIndependent ℚ T → evalRoot (algebraMap ℚ K ∘ c) T Θ W = 0 → FrameModel.IsMinimal (algebraMap ℚ K ∘ c) T Θ W →
  evalRoot (algebraMap ℚ K ∘ c) T Θ f ≠ 0 → evalRoot c t ϑ W = 0 →
    HasRelation (G g) (G g * H) t ∨ evalRoot c t ϑ f ≠ 0

def SpanningSpreads : Prop := ∀ (γ σ : Type) [Fintype γ] [Fintype σ] [DecidableEq σ] (s r g : ℕ)
  (𝒮 : Sheet γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → ℚ) (t : Fin s → ℚ) (ϑ : ℚ) (H : ℝ)
  (K : Type) [Field K] [CharZero K] (T : Fin s → K) (Θ : K), card σ + r ≤ a → 𝒮.Size ρ g → 1 ≤ H →
  (∀ k, ht (c k) ≤ H) → 𝒮.Regular c t ϑ → AlgebraicIndependent ℚ T → evalRoot (algebraMap ℚ K ∘ c) T Θ 𝒮.W = 0 →
  FrameModel.IsMinimal (algebraMap ℚ K ∘ c) T Θ 𝒮.W → ∀ (E : Type) [Field E] [CharZero E] (z : Fin (card σ) → γ → ℤ)
    (t₀ : Fin s → E) (ϑ₀ : E) (h : ℝ), (∀ b k, ht (z b k : ℚ) ≤ h) → 𝒮.Regular (algebraMap ℚ E ∘ c) t₀ ϑ₀ →
    𝒮.Spanning (algebraMap ℚ E ∘ c) t₀ ϑ₀ (fun b k => (z b k : E)) →
      HasRelation (G g) (G g * (H + |h|)) t ∨ 𝒮.Spanning c t ϑ fun b k => (z b k : ℚ)

def NormRelationOf : Prop := ∀ a G, IsMonotoneDominating a G → InverseInRoot G → QuotHeight G → NormRelation G^[3]
def SpanningSpreadsOf : Prop := ∀ a G, IsMonotoneDominating a G → NormRelation G^[3] → SpanningSpreads a G^[6]

end AbcNumberFields.Extra.Towers.Normal
