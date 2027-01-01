import Foundations.RaceWin
import Foundations.CommonHeights

/-! The two projection disjunctions in the worlds used in the proof.
The height itself is collapsed. Unbounded supercompacts for the larger
ranks come from the extendibles already present in the final world. -/
namespace UniversalDet.Foundations.Closed
noncomputable section
open ZFSet Search.Code Search.Code.Small Forcing Limit Construction
variable {M D W E X A P R : Z} {δ K : Ord} {Ω : Cardinal.{0}}
  {g : Ord → Ord} {L : Language}
open Descriptive

theorem oneSide (m : ModelsZFC M) (u : UnboundedSupercompacts M)
    (d : SupercompactIn M δ) : OneSide M δ :=
  fun _ x ne _ y _ t _ e => Race.dichotomy m u d e x ne y t

theorem projection (m : ModelsZFC M) (u : UnboundedSupercompacts M)
    (d : SupercompactIn M δ) : Companion.NeemanAt M δ :=
  reversal m.1 (oneSide m u d)

theorem extendible (m : ModelsZFC W) (u : UnboundedExtendibles W) (d : ExtendibleIn W δ) :
    Companion.NeemanAt W δ :=
  projection m (unbounded_supercompacts m.1 u) (supercompact_of_extendible m.1 d)

theorem disjunctions (m : ModelsZFC M) (u : UnboundedSupercompacts M) :
    Companion.Disjunctions M := by
  intro α a
  obtain ⟨κ,l,h⟩ := u _ a
  exact ⟨κ,l,h.2.1.1,projection m u h⟩

theorem win (m : ModelsZFC W) (u : UnboundedExtendibles W) (d : ExtendibleIn W δ)
    (hx : X ∈ W) (ne : X.Nonempty) (r : X.rank < δ) (he : Collapsed W δ E)
    (p : AbsolutePair W X A (Collapsed W δ)) : WinnerIn W X A := by
  obtain ⟨γ,ν,hγ,hν,t,ht,rep,cover⟩ := p
  have cases' := extendible m u d X (rankIn_iff.mpr ⟨hx,r⟩) ne
  exact world_determined he.1.1 (he.2.1 hx) t (Tracks W _) (Tracks E _)
    (Tracks W _) (Tracks E _) rep (cover E he)
    (cases' γ hγ _ ht.1 E he).2 (cases' ν hν _ ht.2 E he).1

end
end UniversalDet.Foundations.Closed
