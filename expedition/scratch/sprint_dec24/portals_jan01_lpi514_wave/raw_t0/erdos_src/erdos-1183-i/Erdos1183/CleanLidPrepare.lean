import Erdos1183.CleanLidLook
import Erdos1183.CleanLidArea

/-!
A canonical shelf for every physical setup. Each first law is
determined by the old record inside its own earlier area. On
support the margin and the listed counts guarantee inclusion
of every required cap, at its literal observed error count.
-/
namespace Erdos1183.World.Lid.Setup
open Finset Law Near Near.Schedule Growth Growth.Time
open scoped Classical
noncomputable section

variable {P : World} {S L T : Finset ℕ} {J n D B x : ℕ} {G Ω : Type*}
    (v : Setup P S L J n G) (R : Ω → Record) (g : G)
    {a a' : Ω} {r : Ray} {c : Cut}

abbrev priorTime (g : G) := Remote.previous P.B (v.groups.band g)

theorem prior_le (g : G) : v.priorTime g ≤ J :=
  (epoch_mono P.B ((Nat.sub_le _ _).trans (v.groups.ready g).low)).trans_eq v.batch.fixed

theorem broad (g : G) : 2*v.groups.band g ≤ v.priorTime g := by
  have hh := wide P (v.groups.band g)
  unfold priorTime
  omega

def built : v.Shelf Ω where
  time := v.priorTime
  before := v.prior_le
  old a g b := inventory (v.within g b (v.priorTime g)) (v.groups.band g) (v.priorTime g) (R a)

variable [Fintype G]

theorem built_stable (hf : Funded P) (hd : assign (v.priorTime g) ≤ D)
    (hb : nextEpoch (v.priorTime g) ≤ B)
    (hx : x ∈ S) (ht : x ∈ T) (b : v.slab g)
    (hk : v.plane.slab g (P.phase.key S J 0 ⟨x,hx⟩) = b)
    (he : P.peek S D B T (R a) = P.peek S D B T (R a')) :
    ((v.built R).kernel hf).first a ⟨g,b⟩ = ((v.built R).kernel hf).first a' ⟨g,b⟩ := by
  have hu : v.priorTime g ≤ B :=
    (Nat.le_add_right (v.priorTime g) _).trans hb
  have hs := v.seen g b (epoch_gt ..) (wide P _) hu hx ht hk
  exact (v.built R).stable hf (inventory_equal (v.within g b (v.priorTime g)) (v.broad g) hd hb
    (Record.view_subset hs (congrArg Prod.snd he)))

theorem built_covers (hr : r.Full P S) (hl : v.groups.band g ≤ r.i)
    (hu : r.i < 2*v.groups.band g) (hc : c ∈ cuts r.n)
    (hq : budget r.i ≤ 1048576*r.i*(R a).amount P r c (nextEpoch (v.priorTime g)))
    (ht : Counted P S (v.groups.band g) (v.priorTime g) (R a)) :
    (v.built R).Covers a g hr.toFits ((R a).amount P r c (nextEpoch (v.priorTime g))) := by
  intro b hh
  have hs := v.within g b (v.priorTime g)
  have hf := v.full g b hr (hu.le.trans (v.broad g)) hh
  have hw := inventory_rows hs (ht.subset hs)
  change r ∈ (inventory hs (v.groups.band g) (v.priorTime g) (R a) : Recall P S _ _).rows _ _ _
  rw [hw]
  exact mem_stock.mpr ⟨rfl,rfl,hf,hl,hu,hq,c,hc,rfl⟩

end
end Erdos1183.World.Lid.Setup
