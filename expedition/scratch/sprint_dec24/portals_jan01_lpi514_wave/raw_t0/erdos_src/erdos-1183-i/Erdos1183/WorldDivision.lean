import Erdos1183.WorldFeed
import Erdos1183.WorldOpeningFee

/-! Required locality of the records used by the historical groups.
The comparison on a new group uses the full time-dependent charge. -/
namespace Erdos1183.World.Lid.Setup
open Finset Law Growth Growth.Time Word Near Near.Schedule Near.Remote Near.Remote.Plane
open scoped Classical
noncomputable section

variable {P : World} {S T L : Finset ℕ} {i j k l m n u A B D J x y : ℕ}
    {G Ω Ξ Y ι : Type*} [Fintype G] [DecidableEq G] (v : Setup P S L J n G)
variable [Fintype Ω] {R : Ω → Record} {μ ν : Law Ω} {k : v.First Ω}

structure Division (v : Setup P S L J n G) (k : v.First Ω)
    (R : Ω → Record) (μ : Law Ω) (A B : ℕ) where
  fresh : Finset G
  saved : v.First Record
  clock : ∀ g ∈ fresh, B ≤ horizon (v.groups.band g)
  compatible : ∀ a, 0 < μ.mass a → ∀ w, ∀ g ∉ fresh,
    k.first a (v.plane.loc w g) = saved.first ((R a).before A B) (v.plane.loc w g)
  localize : ∀ (r r' : Record) (x : S), ∀ g ∉ fresh,
    (∀ y ∈ S, P.zone (Growth.Time.slab B) y = P.zone (Growth.Time.slab B) x.val → r.site y = r'.site y) →
      saved.first r (v.plane.loc (keyAt P J x) g) = saved.first r' (v.plane.loc (keyAt P J x) g)

namespace Division
variable {v} (d : v.Division k R μ A B)
    {a b : Ω} {c : ℝ}

def target (a : Ω) := v.refLaw d.fresh d.saved ((R a).before A B)

theorem same (ht : T ⊆ S) (he : P.peek S A B T (R a) = P.peek S A B T (R b)) :
    SameOn d.saved ((R a).before A B) d.saved ((R b).before A B) d.fresh (wanted P J ht) := by
  intro w hw g hg
  obtain ⟨x,_,rfl⟩ := mem_image.mp hw
  apply d.localize _ _ _ _ hg
  intro y hy hh
  exact Record.view_iff.mp (congrArg Prod.snd he) y
    (mem_filter.mpr ⟨hy,x.val,x.property,hh⟩)

theorem stable (ht : T ⊆ S) (hb : B ≤ J)
    (f : Ω × v.Draws → ℝ) (hf : Sees (fun z => P.peek S A B T (v.next R z)) f) :
    Sees (fun a => P.peek S A B T (R a)) (fun a => (d.target a).E (fun y => f (a,y))) := by
  intro a b he
  have hq : v.plane.Uses (wanted P J ht) (fun y => f (a,y)) :=
    fun _ _ h => hf _ _ (v.write_peek hb ht rfl h)
  exact ((d.same ht he).stable hq).trans ((d.target b).E_congr
    fun y => hf _ _ (v.write_peek hb ht he (fun _ _ _ => rfl)))

end Division
end
end Erdos1183.World.Lid.Setup
