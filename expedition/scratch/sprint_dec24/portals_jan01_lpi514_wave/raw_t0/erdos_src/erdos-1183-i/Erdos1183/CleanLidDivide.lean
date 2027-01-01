import Erdos1183.CleanLidSave
import Erdos1183.WorldDivision

/-!
The physical historical/fresh split. Later groups pay their entire
rate at the cutoff. Earlier groups use only the saved record in
the old zone, including for unsupported values of the selector.
-/
namespace Erdos1183.World.Lid
open Finset Law Near Near.Schedule Growth Growth.Time
open scoped Classical
noncomputable section

variable {P : World} {S L : Finset ℕ} {J n D B : ℕ} {G Ω : Type*}

def OldSigns (P : World) (D B : ℕ) :=
  ∀ U, epoch P.B U = U → nextEpoch U ≤ B → assign U ≤ D

theorem oldSigns_initial (P : World) (D : ℕ) : OldSigns P D (P.B+1) := by
  intro u he hu
  have hp : P.B < u := he ▸ epoch_gt P.B u
  have hh : u < nextEpoch u := by unfold nextEpoch; omega
  omega

theorem oldSigns_succ (P : World) (U : ℕ) : OldSigns P (assign U) (nextEpoch U) := by
  intro u _ hu
  exact assign_mono (by unfold nextEpoch at hu; omega)

namespace Setup
variable [Fintype G] [DecidableEq G] [Fintype Ω]
    (v : Setup P S L J n G) (R : Ω → Record) (μ : Law Ω) (hf : Funded P)

def divide (hd : OldSigns P D B)
    (ht : ∀ g, nextEpoch (v.priorTime g) ≤ horizon (v.groups.band g)) :
    v.Division ((v.built R).kernel hf) R μ D B where
  fresh := univ.filter fun g => B < nextEpoch (v.priorTime g)
  saved := (v.built id).kernel hf
  clock g hg := (mem_filter.mp hg).2.le.trans (ht g)
  compatible a _ w g hg := by
    have hb : nextEpoch (v.priorTime g) ≤ B :=
      le_of_not_gt fun he => hg (mem_filter.mpr ⟨mem_univ _,he⟩)
    exact v.built_compatible g hf R a (hd _ (Remote.previous_epoch ..) hb) hb (v.plane.slab g w)
  localize r r' x g hg he := by
    have hb : nextEpoch (v.priorTime g) ≤ B :=
      le_of_not_gt fun hh => hg (mem_filter.mpr ⟨mem_univ _,hh⟩)
    exact v.built_local g hf r r' x (hd _ (Remote.previous_epoch ..) hb) hb he

end Setup
end
end Erdos1183.World.Lid
