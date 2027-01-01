import Erdos1183.CleanLidAdvance
import Erdos1183.WorldSuperPins
import Erdos1183.PlaneCompare
import Erdos1183.CleanStagePrice

/-! The opening update preserves the frozen slabs, and the other
part of the observation requires exactly the slow keys of its sites. -/
namespace Erdos1183.World.Lid.Setup
open Finset Law Growth Growth.Time Word Near Near.Schedule Near.Remote Near.Remote.Plane
open scoped Classical
noncomputable section

variable {P : World} {S T L : Finset ℕ} {i j k l m n u A B D J x y : ℕ}
    {G Ω Ξ Y ι : Type*} [Fintype G] [DecidableEq G] (v : Setup P S L J n G)

def wanted (P : World) (J : ℕ) (ht : T ⊆ S) :=
  T.attach.image (fun x => keyAt P J (⟨x.val,ht x.property⟩ : S))

theorem wanted_size (P : World) (J : ℕ) (ht : T ⊆ S) : (wanted P J ht).card ≤ T.card :=
  card_image_le.trans (card_attach ..).le

theorem wanted_mem (P : World) (J : ℕ) (ht : T ⊆ S) (hx : x ∈ T) :
    keyAt P J (⟨x,ht hx⟩ : S) ∈ wanted P J ht :=
  mem_image.mpr ⟨⟨x,hx⟩,mem_attach ..,rfl⟩

theorem write_eq {r r' : Record} {b b' : v.Draws} (hx : x ∈ S) (he : r.site x = r'.site x)
    (hh : ∀ j, v.plane.test (keyAt P J ⟨x,hx⟩) j b = v.plane.test (keyAt P J ⟨x,hx⟩) j b') :
    (v.write r b).site x = (v.write r' b').site x := by
  refine Prod.ext (Record.Same.base he) (Prod.ext (funext (Record.Same.sign he))
    (Prod.ext (funext ?_) (funext fun t => funext (Record.Same.trial he t))))
  intro t
  change (v.write r b).super t x = (v.write r' b').super t x
  by_cases ht : t = J
  · subst t
    apply Bool.eq_iff_iff.mpr
    rw [v.at_site _ _ hx,v.at_site _ _ hx]
    exact forall_congr' fun j => iff_of_eq (congrArg (· = true) (hh j))
  rw [v.old _ _ ht,v.old _ _ ht,Record.Same.cover he]

theorem write_peek {r r' : Record} {b b' : v.Draws} (hb : B ≤ J) (ht : T ⊆ S)
    (he : P.peek S A B T r = P.peek S A B T r')
    (hw : ∀ w ∈ wanted P J ht, ∀ j, v.plane.test w j b = v.plane.test w j b') :
    P.peek S A B T (v.write r b) = P.peek S A B T (v.write r' b') := by
  refine Prod.ext (Record.view_iff.mpr ?_) ?_
  · intro x hx
    exact v.write_eq (ht hx) (Record.view_iff.mp (congrArg Prod.fst he) x hx)
      (hw _ (wanted_mem _ _ _ hx))
  simpa only [peek,v.write_before _ _ hb] using congrArg Prod.snd he

theorem observe_draws (hb : B ≤ J) (ht : T ⊆ S) (r : Record) :
    v.plane.Uses (wanted P J ht) (fun b => P.peek S A B T (v.write r b)) :=
  fun _ _ => v.write_peek hb ht rfl

end
end Erdos1183.World.Lid.Setup
