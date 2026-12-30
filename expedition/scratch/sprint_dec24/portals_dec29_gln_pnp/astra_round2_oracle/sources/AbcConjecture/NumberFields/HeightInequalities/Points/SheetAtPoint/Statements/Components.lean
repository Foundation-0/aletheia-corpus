import AbcConjecture.NumberFields.AlgebraicPoints.FrameStatements
import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.SheetAtPointStatements
import AbcConjecture.NumberFields.HeightInequalities.Points.SheetAtPoint.Statements.NormsAndSpanning

noncomputable section
namespace AbcNumberFields.Extra.Points.ComponentAtPointOf
open MvPolynomial NumberField AbcVojtaHyperbolicity AbcNumberFields.V AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.Four AbcNumberFields.V.Four.SheetAtPointParts
open AbcNumberFields.V.EffSharp.Adjunction (subst)
open AbcNumberFields.Relative (At height)
open Fintype (card)

def JointEtale : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ] (r : ℕ)
  (𝓛 : Locus σ r) (c₀ : 𝓛.γ → F) (x : σ ⊕ Fin r → F) V A, At 𝓛 c₀ x V A →
    EtaleAt (Finset.univ.map (free 𝓛)) (fun i => subst c₀ (system 𝓛 i)) x

def SlopesAtPoint : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ] (r : ℕ)
  (𝓛 : Locus σ r) (c₀ : 𝓛.γ → F) (x : σ ⊕ Fin r → F) V A (γ : Type) [Fintype γ] (𝒮 : Sheet γ 𝓛.s (σ ⊕ Fin r))
  (c : γ → F) (j : 𝓛.γ → γ) (ϑ : F), c ∘ j = c₀ → At 𝓛 c₀ x V A →
  𝒮.Regular c (fun i => x (.inl (𝓛.e i))) ϑ → 𝒮.coord c (fun i => x (.inl (𝓛.e i))) ϑ = x →
  (∀ (S : Type) [CommRing S] [Algebra F S] (t : Fin 𝓛.s → S) (θ : S), evalRoot (algebraMap F S ∘ c) t θ 𝒮.W = 0 →
    IsUnit (evalRoot (algebraMap F S ∘ c) t θ 𝒮.B) →
    let y := fun l => evalRoot (algebraMap F S ∘ c) t θ (𝒮.A l) * Ring.inverse (evalRoot (algebraMap F S ∘ c) t θ 𝒮.B)
    (∀ i, evalAt (algebraMap F S ∘ c) y (rename (Sum.map j id) (system 𝓛 i)) = 0 ∨ i ∈ Set.range (free 𝓛)) ∧
      ∀ i, y (free 𝓛 i) = t i) →
  ∀ i l, 𝒮.logSlope c (fun i => x (.inl (𝓛.e i))) ϑ (Sum.elim 0 (Pi.single i 1)) l = A i l / x l

def SlopesAtPointOf : Prop := JointEtale → SlopesAtPoint
end AbcNumberFields.Extra.Points.ComponentAtPointOf
