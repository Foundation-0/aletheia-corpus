import UniversalDet.FinalModel
import UniversalDet.ExteriorGround

/-!
# A common presentation for both universes

Name the initial rank embeddings in the same elementary hull used to
restore Choice. The three additional conclusions concern the initial
model of the collapsed tower, before any forcing.
-/
namespace UniversalDet.Exterior
noncomputable section
open ZFSet Forcing Limit Construction
variable {Ω : Cardinal.{0}} {E : Ord → Z} {g : Ord → Ord} {K : Ord} {φ : Limit.Rule}

theorem present (v : Vopenka Ω) (r : Ready Ω E K) (hk : K < Ω.ord)
    (b : Build E φ K) (first : E 0 = vonNeumann Ω.ord)
    (f : Limit.Frame Ω.ord E g K) :
    ∃ (P R : Z) (c : PresentedFrame restoration E g Ω.ord K P R) (B : Ord → Prop),
      c.Supported B ∧ Successor.Splices restoration (c.D c.κ) c.carrier c.relation ∧
      ModelsZFC (c.D 0) ∧ OldPlays (c.D c.κ) (c.D 0) ∧ UnboundedExtendibles (c.D 0) := by
  obtain ⟨A,links⟩ := initial v first
  obtain ⟨L,high⟩ := links.ladders f.tower.lim.pos
  obtain ⟨S,w⟩ := Stages.system (r.basis v hk b first)
  obtain ⟨c,B,_,h,names,_⟩ := Stages.complete.present w v r hk b first f rfl w.zero
    (ladderNames_countable L) (fun _ _ => False)
  have sp := Stages.complete.structural Stages.rule_code h.basis c.presented.union
    (laws c.presented.order)
  exact ⟨_,_,c,B,h,sp.2,zfc c.collapse v first,old c.collapse r c.frame.bound c.point,
    unbounded c.frame.tower (descend c.collapse L high names)⟩

end
end UniversalDet.Exterior
