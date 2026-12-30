import AbcConjecture.NumberFields.HeightInequalities.Points.SheetAtPoint.Statements.MinimalSheetSpanning
import AbcConjecture.NumberFields.HeightInequalities.Points.SheetAtPoint.Statements.Components

namespace AbcNumberFields.Points
open AbcNumberFields.V AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.Four

def SheetAtPointFactorOf : Prop := EffSharp.Adjunction.RelativeLift → ∀ a G G', Step a G G' → QuotHeight G →
  EtaleParameters a G → Generator a G → InverseInRoot G → FactorHeight a G → ComponentAtPoint a G'

end AbcNumberFields.Points

noncomputable section
namespace AbcNumberFields.Extra.Points.ComponentAtPointOf
open MvPolynomial NumberField AbcVojtaHyperbolicity AbcNumberFields.V AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.Four AbcNumberFields.V.Four.SheetAtPointParts
open AbcNumberFields.V.EffSharp.Adjunction (subst)
open AbcNumberFields.Relative (At height)
open Fintype (card)

def MinimalFactor (a : ℕ) (G : ℕ → ℕ) : Prop := ∀ (F K γ : Type) [Field F] [NumberField F] [Fintype γ] [Field K]
  [Algebra F K] (s g : ℕ) (c : γ → F) (T : Fin s → K) (Θ : K) (W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (H : ℝ),
  s ≤ a → card γ ≤ g → W.Monic → BoundedPoly g W → 1 ≤ H → (∀ k, ht (c k) ≤ H) → AlgebraicIndependent F T →
  evalRoot (algebraMap F K ∘ c) T Θ W = 0 → FrameModel.IsMinimal (algebraMap F K ∘ c) T Θ W →
    ∃ (δ : Type) (_ : Fintype δ) (d : δ → F) (W₁ : Polynomial (MvPolynomial ((γ ⊕ δ) ⊕ Fin s) ℤ)),
      W₁.Monic ∧ card δ ≤ G g ∧ BoundedPoly (G g) W₁ ∧ (∀ k, ht (d k) ≤ G^[3] g * H) ∧
      evalRoot (algebraMap F K ∘ Sum.elim c d) T Θ W₁ = 0 ∧
      FrameModel.IsMinimal (algebraMap F K ∘ Sum.elim c d) T Θ W₁ ∧ MinimalOver (Sum.elim c d) T Θ W₁

def MinimalFactorOf : Prop := ∀ a G, IsMonotoneDominating a G → QuotHeight G → FactorHeight a G → MinimalFactor a G

def SheetFactorOfParts : Prop := GenericVanishes → EtaleSpecialises → (∀ G, QuotHeight G → RelationOfNonvanishing G) →
  ValidOfGeneric → JointEtale → SlopesAtPoint → MinimalFactorOf → NormRelationOf → SpanningSpreadsOverOf →
  AbcNumberFields.Points.SheetAtPointFactorOf

end AbcNumberFields.Extra.Points.ComponentAtPointOf
