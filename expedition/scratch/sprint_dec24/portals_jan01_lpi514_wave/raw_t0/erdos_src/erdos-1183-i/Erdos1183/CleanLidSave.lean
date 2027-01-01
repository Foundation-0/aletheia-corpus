import Erdos1183.CleanLidPrepare

/-!
The old selector is a kernel on truncated records. For any two
records, on or off support, only the old sites in the requested
zone matter.
-/
namespace Erdos1183.World
open Finset Law Near Near.Schedule Growth Growth.Time
open scoped Classical
noncomputable section

variable {P : World} {S L : Finset ℕ} {J n D B x : ℕ} {G Ω : Type*}

theorem Record.before_idem (r : Record) (D B : ℕ) :
    (r.before D B).before D B = r.before D B := by
  simp [before]

theorem Record.Same.restrict_before {r q : Record} (he : r.site x = q.site x)
    (D B : ℕ) : (r.before D B).site x = (q.before D B).site x := by
  simp only [Record.before,Record.site,Same.base he,Same.sign he,Same.cover he,Same.trial he]

namespace Lid.Setup
variable [Fintype G] (v : Setup P S L J n G) (g : G) (hf : Funded P)

theorem built_compatible (R : Ω → Record) (a : Ω)
    (hd : assign (v.priorTime g) ≤ D) (hb : nextEpoch (v.priorTime g) ≤ B)
    (b : v.slab g) :
    ((v.built R).kernel hf).first a ⟨g,b⟩ =
      ((v.built id).kernel hf).first ((R a).before D B) ⟨g,b⟩ := by
  change (v.built id).choose hf g b ((v.built R).old a g b) = _
  refine congrArg ((v.built id).choose hf g b) ?_
  exact inventory_equal (v.within g b (v.priorTime g)) (v.broad g) hd hb
    (congrArg (Record.view _) ((R a).before_idem D B).symm)

theorem built_local (r r' : Record) (x : S)
    (hd : assign (v.priorTime g) ≤ D) (hb : nextEpoch (v.priorTime g) ≤ B)
    (he : ∀ y ∈ S, P.zone (Time.slab B) y = P.zone (Time.slab B) x.val → r.site y = r'.site y) :
    ((v.built id).kernel hf).first r ⟨g,v.plane.slab g (P.phase.key S J 0 x)⟩ =
      ((v.built id).kernel hf).first r' ⟨g,v.plane.slab g (P.phase.key S J 0 x)⟩ := by
  refine v.built_stable id g hf hd hb x.property (mem_singleton_self x.val) _ rfl ?_
  refine Prod.ext (Record.view_iff.mpr ?_) (Record.view_iff.mpr ?_)
  · intro y hy
    rw [mem_singleton.mp hy]
    exact he _ x.property rfl
  intro y hy
  obtain ⟨hy,z,hz,hq⟩ := mem_filter.mp hy
  rw [mem_singleton.mp hz] at hq
  exact Record.Same.restrict_before (he _ hy hq) _ _

end Lid.Setup
end
end Erdos1183.World
