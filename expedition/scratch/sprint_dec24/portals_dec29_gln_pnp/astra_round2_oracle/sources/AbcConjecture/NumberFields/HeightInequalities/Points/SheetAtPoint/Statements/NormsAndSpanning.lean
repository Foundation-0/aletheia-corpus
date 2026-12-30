import AbcConjecture.NumberFields.AlgebraicPoints.FrameStatements
import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.SheetAtPointStatements
import AbcConjecture.NumberFields.HeightInequalities.Points.SheetAtPoint.Statements.Generic

noncomputable section
namespace AbcNumberFields.Extra.Points.ComponentAtPointOf
open MvPolynomial NumberField AbcVojtaHyperbolicity AbcNumberFields.V AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.Four AbcNumberFields.V.Four.SheetAtPointParts
open AbcNumberFields.V.EffSharp.Adjunction (subst)
open AbcNumberFields.Relative (At height)
open Fintype (card)

def NormRelation (G : ℕ → ℕ) : Prop := ∀ (F γ : Type) [Field F] [NumberField F] [Fintype γ] (s g : ℕ)
  (W f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (c : γ → F) (H : ℝ) (K : Type) [Field K] [Algebra F K]
  (T : Fin s → K) (Θ : K) (t : Fin s → F) (ϑ : F), card γ ≤ g → W.Monic → BoundedPoly g W → BoundedPoly g f →
  1 ≤ H → (∀ k, ht (c k) ≤ H) → AlgebraicIndependent F T → evalRoot (algebraMap F K ∘ c) T Θ W = 0 →
  FrameModel.IsMinimal (algebraMap F K ∘ c) T Θ W → evalRoot (algebraMap F K ∘ c) T Θ f ≠ 0 →
  evalRoot c t ϑ W = 0 → HasRelation (G g) (G g * H) t ∨ evalRoot c t ϑ f ≠ 0

def NormRelationOf : Prop := GenericVanishes → ∀ a G, IsMonotoneDominating a G → InverseInRoot G → QuotHeight G → NormRelation G^[3]
end AbcNumberFields.Extra.Points.ComponentAtPointOf
