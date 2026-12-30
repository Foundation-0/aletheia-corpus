import AbcConjecture.NumberFields.AlgebraicPoints.FrameStatements
import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.SheetAtPointStatements

noncomputable section
namespace AbcNumberFields.Extra.Points.ComponentAtPointOf
open MvPolynomial NumberField AbcVojtaHyperbolicity AbcNumberFields.V AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.Four AbcNumberFields.V.Four.SheetAtPointParts
open AbcNumberFields.V.EffSharp.Adjunction (subst)
open AbcNumberFields.Relative (At height)
open Fintype (card)

def GenericVanishes : Prop := ∀ (F γ ι K S : Type) [Field F] [Field K] [Algebra F K] [CommRing S] [Algebra F S]
  (c : γ → F) (T : ι → K) (Θ : K) (W P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)), AlgebraicIndependent F T →
  W.Monic → FrameModel.IsMinimal (algebraMap F K ∘ c) T Θ W → evalRoot (algebraMap F K ∘ c) T Θ W = 0 →
  evalRoot (algebraMap F K ∘ c) T Θ P = 0 → ∀ (t : ι → S) (θ : S), evalRoot (algebraMap F S ∘ c) t θ W = 0 →
    evalRoot (algebraMap F S ∘ c) t θ P = 0

def EtaleSpecialises : Prop := ∀ (F γ ι K : Type) [Field F] [Fintype ι] [DecidableEq ι] [Field K] [Algebra F K]
  (A : Subring K) (φ : A →+* F) (c : γ → F) (cA : γ → A), (∀ k, (cA k : K) = algebraMap F K (c k)) →
  (∀ k, φ (cA k) = c k) → ∀ (T : Finset ι) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (xA : ι → A) (x : ι → F),
  (∀ l, φ (xA l) = x l) → (∀ i ∉ T, aeval (fun l => (xA l : K)) (subst c (ρ i)) = 0) →
  EtaleAt T (fun i => subst c (ρ i)) x → EtaleAt T (fun i => subst c (ρ i)) fun l => (xA l : K)

def RelationOfNonvanishing (G : ℕ → ℕ) : Prop := ∀ (F γ K : Type) [Field F] [NumberField F] [Fintype γ] [Field K]
  [Algebra F K] (s N : ℕ) (c : γ → F) (T : Fin s → K) (q : MvPolynomial (γ ⊕ Fin s) ℤ) (t : Fin s → F),
  Bounded N q → evalAt (algebraMap F K ∘ c) T q ≠ 0 → evalAt c t q = 0 →
    HasRelation N (G N * (1 + ∑ k, ht (c k))) t

def ValidOfGeneric : Prop := ∀ (F γ σ K : Type) [Field F] [Fintype γ] [Fintype σ] [DecidableEq σ] (s r : ℕ)
  [Field K] [Algebra F K] (𝒮 : Sheet γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → F)
  (e : Fin s ↪ σ) (x' : σ ⊕ Fin r → K) (ϑ' : K), AlgebraicIndependent F (fun j => x' (.inl (e j))) →
  FrameModel.IsMinimal (algebraMap F K ∘ c) (fun j => x' (.inl (e j))) ϑ' 𝒮.W →
  evalRoot (algebraMap F K ∘ c) (fun j => x' (.inl (e j))) ϑ' 𝒮.W = 0 →
  evalRoot (algebraMap F K ∘ c) (fun j => x' (.inl (e j))) ϑ' 𝒮.B ≠ 0 →
  (∀ l, evalRoot (algebraMap F K ∘ c) (fun j => x' (.inl (e j))) ϑ' 𝒮.B * x' l =
    evalRoot (algebraMap F K ∘ c) (fun j => x' (.inl (e j))) ϑ' (𝒮.A l)) →
  (∀ i, aeval x' (ρ i) = 0) → 𝒮.Valid ρ c e

end AbcNumberFields.Extra.Points.ComponentAtPointOf
