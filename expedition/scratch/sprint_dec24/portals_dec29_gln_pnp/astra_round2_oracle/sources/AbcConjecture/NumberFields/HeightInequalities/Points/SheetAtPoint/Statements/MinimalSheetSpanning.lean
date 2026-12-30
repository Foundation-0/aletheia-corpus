import AbcConjecture.NumberFields.HeightInequalities.Points.SheetAtPoint.Statements.NormsAndSpanning

noncomputable section
namespace AbcNumberFields.Extra.Points.ComponentAtPointOf
open MvPolynomial NumberField AbcVojtaHyperbolicity AbcNumberFields.V AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.Four AbcNumberFields.V.Four.SheetAtPointParts
open AbcNumberFields.V.EffSharp.Adjunction (subst)
open AbcNumberFields.Relative (At height)
open Fintype (card)

def MinimalOver {F K γ : Type} [Field F] [Field K] [Algebra F K] {s : ℕ} (c : γ → F) (T : Fin s → K) (Θ : K)
    (W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : Prop :=
  ∀ (δ : Type) (d : δ → F), FrameModel.IsMinimal (algebraMap F K ∘ Sum.elim c d) T Θ
    (W.map (rename (Sum.map Sum.inl id)).toRingHom)

def SpanningSpreadsOver (a : ℕ) (G : ℕ → ℕ) : Prop := ∀ (F γ σ : Type) [Field F] [NumberField F] [Fintype γ]
  [Fintype σ] [DecidableEq σ] (s r g : ℕ) (𝒮 : Sheet γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ)
  (c : γ → F) (t : Fin s → F) (ϑ : F) (H : ℝ) (K : Type) [Field K] [Algebra F K] (T : Fin s → K) (Θ : K),
  card σ + r ≤ a → 𝒮.Size ρ g → 1 ≤ H → (∀ k, ht (c k) ≤ H) → 𝒮.Regular c t ϑ → AlgebraicIndependent F T →
  evalRoot (algebraMap F K ∘ c) T Θ 𝒮.W = 0 → MinimalOver c T Θ 𝒮.W →
  ∀ (E : Type) [Field E] [Algebra F E] (z : Fin (card σ) → γ → F) (t₀ : Fin s → E) (ϑ₀ : E) (h : ℝ),
    (∀ b k, ht (z b k) ≤ h) → 𝒮.Regular (algebraMap F E ∘ c) t₀ ϑ₀ →
    𝒮.Spanning (algebraMap F E ∘ c) t₀ ϑ₀ (fun b k => algebraMap F E (z b k)) →
      HasRelation (G g) (G g * (H + |h|)) t ∨ 𝒮.Spanning c t ϑ z

def SpanningSpreadsOverOf : Prop := GenericVanishes → ∀ a G, IsMonotoneDominating a G → NormRelation G^[3] →
  SpanningSpreadsOver a G^[4]
end AbcNumberFields.Extra.Points.ComponentAtPointOf
