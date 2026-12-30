module
public import AbcConjecture.NumberFields.Vojta.TripleExponential.Fibre

@[expose] public section

noncomputable section
namespace AbcNumberFields.Extra.Towers.Fibre
open MvPolynomial NumberField AbcVojtaHyperbolicity AbcNumberFields.V AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.Four AbcNumberFields.V.Taylor AbcNumberFields.V.FrameModel
open AbcNumberFields.V.EffSharp.Adjunction (subst RelativeLift)
open AbcNumberFields.V.EffSharp (IsLocal)
open AbcNumberFields.SharpDiscriminant.Core (Model)
open Fintype (card)

def GenericPointOver : Prop := RelativeLift → ∀ (F γ ι : Type) (s : ℕ) [Field F] [NumberField F] [Fintype ι]
  (c : γ → F) (e : Fin s ↪ ι) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → F),
  EtaleAt (Finset.univ.map e) (fun i => subst c (ρ i)) x →
    ∃ (K : Type) (_ : Field K) (_ : Algebra F K) (x' : ι → K) (z : Point K F), IsLocal z ∧
      (∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f) ∧ (∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) ∧
      EtaleAt (Finset.univ.map e) (fun i => subst (algebraMap F K ∘ c) (ρ i)) x' ∧ AlgebraicIndependent F (x' ∘ e)

def RelationOfVanishing : Prop := ∀ (g s : ℕ) (F γ : Type) [Field F] [NumberField F] [Fintype γ] (c : γ → F)
  (q : MvPolynomial (γ ⊕ Fin s) ℤ) (t : Fin s → F), Bounded g q → subst c q ≠ 0 → aeval t (subst c q) = 0 →
    HasRelation g ((g + 1) * (1 + ∑ k, ht (c k))) t

def GenericModel (G : ℕ → ℕ) : Prop := ∀ (g s : ℕ) (F K γ ι Ψ : Type) [Field F] [CharZero F] [Field K] [Algebra F K]
  [Fintype γ] [Fintype ι] [Fintype Ψ] (c : γ → F) (e : Fin s ↪ ι) (x : ι → K) (θ : MvPolynomial (γ ⊕ ι) ℤ)
  (W B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
  (num den : Ψ → MvPolynomial (γ ⊕ ι) ℤ), 0 < s → card γ + card ι + card Ψ ≤ g → Bounded g θ → BoundedPoly g W →
  BoundedPoly g B → (∀ l, BoundedPoly g (A l)) → W.Monic → AlgebraicIndependent F (x ∘ e) → (∀ l, x l ≠ 0) →
  (∀ f, Bounded g (num f) ∧ Bounded g (den f) ∧ evalAt (algebraMap F K ∘ c) x (num f) ≠ 0 ∧
    evalAt (algebraMap F K ∘ c) x (den f) ≠ 0) →
  evalRoot (algebraMap F K ∘ c) (x ∘ e) (evalAt (algebraMap F K ∘ c) x θ) W = 0 →
  IsMinimal (algebraMap F K ∘ c) (x ∘ e) (evalAt (algebraMap F K ∘ c) x θ) W →
  evalRoot (algebraMap F K ∘ c) (x ∘ e) (evalAt (algebraMap F K ∘ c) x θ) B ≠ 0 →
  (∀ l, evalRoot (algebraMap F K ∘ c) (x ∘ e) (evalAt (algebraMap F K ∘ c) x θ) B * x l =
    evalRoot (algebraMap F K ∘ c) (x ∘ e) (evalAt (algebraMap F K ∘ c) x θ) (A l)) →
    ∃ (Φ : Type) (_ : Fintype Φ) (𝓜 : Model γ s Φ Unit) (v : Φ → K) (co : ι → Φ) (sym : Ψ → Φ),
      Valid (G^[4] g) 𝓜 (relations c) ∧ 𝓜.W = W ∧
      IsPoint 𝓜 (algebraMap F K ∘ c) (x ∘ e) (evalAt (algebraMap F K ∘ c) x θ) v ∧ v ∘ co = x ∧
      ∀ (S : Type) [CommRing S] (c'' : γ → S) (T : Fin s → S) (Θ : S) (v' : Φ → S), Satisfies (relations c) c'' →
        IsPoint 𝓜 c'' T Θ v' → v' ∘ co ∘ e = T ∧
          (∀ f, IsUnit (evalAt c'' (v' ∘ co) (den f)) ∧
            v' (sym f) * evalAt c'' (v' ∘ co) (den f) = evalAt c'' (v' ∘ co) (num f)) ∧
          ∀ h, evalAt (algebraMap F K ∘ c) x h = 0 → evalAt c'' (v' ∘ co) h = 0

def GenericModelOf : Prop := FreeCoordinates → CoverSpecialises → ∀ a G, IsMonotoneDominating a G → InverseInRoot G → GenericModel G

end AbcNumberFields.Extra.Towers.Fibre
