import ExteriorHigh.FlowCache
namespace UniversalDet.ExteriorHigh.Flow
noncomputable section
open Foundations ZFSet Search.Code Search.Code.Small Iteration Order Preserve
open Foundations.Tower Foundations.Stretch Companion Successor Forcing
open Foundations.Program Foundations.Auxiliary Foundations.Band
open Foundations.Race (AtNode Deck Ready Frame Bid Stream Can Landing Landed Answer Answered Past Stored
  State Linked Request Motion FromParent Route Round init Upper Scale Logged Listed Interlace Low)
variable {M P X Y Z' C Q R S T E K U V G F A B I J L H D a w : Z}
variable {α β κ δ η ζ : Ord} {ι : Type} {n : ℕ}
variable {j ρ : Z → Z}


def Chain (M O z P h n a f : Z) :=
  (∃ b ∈ O, Succ n b ∧ IsFunc b P f) ∧ pair z a ∈ f ∧
    ∀ i ∈ n, ∃ k ∈ O, Succ i k ∧ ∃ j ∈ M, Recorded M h i j ∧
      ∃ x ∈ P, ∃ y ∈ P, pair i x ∈ f ∧ pair k y ∈ f ∧ pair x y ∈ j

def Accept (M O z P d a : Z) :=
  ∃ n ∈ O, ∃ h ∈ M, ∃ p ∈ M, Cell M d n h p ∧ ∃ f ∈ M, Chain M O z P h n a f ∧
    ∃ y ∈ P, pair n y ∈ f ∧ p ∈ y

set_option maxHeartbeats 1500000 in
theorem accept_code (o z p d a : ι) :
    Expressible (fun M v => Accept M (v o) (v z) (v p) (v d) (v a)) := by
  unfold Accept Chain Cell Recorded Succ
  firstOrder

namespace Walk
variable {s : Frame} (r : Walk M P X s)

variable {l : List (Letter X)}

theorem packed_graph (i : ℕ) (hi : i < l.length) : ((r.c l).past i).G ∈ M := by
  have m := r.base.outer.1
  have a := (r.sound l).save i (by rw [r.length];exact hi)
  have d := snd_in m.trans (snd_in m.trans (r.packed l))
  exact snd_in m.trans (snd_in m.trans (snd_in m.trans (snd_in m.trans (m.trans _ d a))))

theorem push_mem (l : List (Letter X)) (h : a ∈ s.d.Q) : r.push l a ∈ P :=
  r.base.inner.1.trans _ (r.on l).ready.world.mem ((r.elem l).maps h)

theorem accept (l : List (Letter X)) (h : a ∈ s.d.Q)
    (yes : r.seed l ∈ r.push l a) :
    Accept M omegaZ (natZ 0) P (r.c l).pack a := by
  let m := r.base.outer.1
  let v := fun n => (⟨_,r.push_mem (l.take n) h⟩ : Letter P)
  let f := posZ (prefixAt v (l.length+1))
  have atv (i : ℕ) (hi : i ≤ l.length) : pair (natZ i) (r.push (l.take i) a) ∈ f :=
    (Match.history_mem v _ _).mpr ⟨i,Nat.lt_succ_of_le hi,rfl⟩
  have c := cell m (r.packed l)
  rw [r.length] at c
  refine ⟨_,natZ_in_omega _,_,snd_in m.trans (snd_in m.trans (r.packed l)),_,
    m.trans _ (r.inside l) (r.position l),c,_,posZ_internal m r.base.domain _,
    ⟨⟨_,natZ_in_omega _,(succ_iff _ _).mpr rfl,Match.history v (l.length+1)⟩,
     ?_,?_⟩,_,r.push_mem l h,?_,yes⟩
  · simpa only [List.take_zero,r.empty,id_eq] using atv 0 (Nat.zero_le _)
  · intro i k
    obtain ⟨i,hi,rfl⟩ := natZ_cases k
    refine ⟨_,natZ_in_omega _,(succ_iff _ _).mpr rfl,_,r.packed_graph i hi,
      recorded m (r.sound l) (r.packed l) i (by rw [r.length];exact hi),
      _,r.push_mem _ h,_,r.push_mem _ h,atv i hi.le,atv _ hi,?_⟩
    rw [r.history l i hi,pair_graphOn,List.take_succ_eq_append_getElem hi,append]
    exact ⟨(r.elem _).maps h,rfl⟩
  simpa only [List.take_length] using atv _ le_rfl

theorem accept_iff (l : List (Letter X)) (h : a ∈ s.d.Q) :
    Accept M omegaZ (natZ 0) P (r.c l).pack a ↔ r.seed l ∈ r.push l a := by
  refine ⟨?_,r.accept l h⟩
  rintro ⟨n,_,c,_,p,_,u,f,_,⟨⟨b,_,_,func⟩,z,step⟩,y,_,e,hp⟩
  obtain ⟨rfl,rfl,rfl⟩ := cell_eq u
  rw [r.length] at step e
  have uniq := isFunc_unique func
  have s (i : ℕ) (hi : i ≤ l.length) : ∀ w, pair (natZ i) w ∈ f → w = r.push (l.take i) a := by
    induction i with
    | zero =>
      intro w t
      rw [List.take_zero,r.empty]
      exact uniq t z
    | succ i ih =>
      intro w t
      obtain ⟨_,_,q,j,_,g,x,_,y,_,a',b',l'⟩ := step _ (natZ_lt.mpr hi)
      obtain rfl := (succ_iff _ _).mp q
      rw [recorded_eq (r.sound l) (by rw [r.length];exact hi) g,r.history _ i hi,
        pair_graphOn,ih (Nat.le_of_succ_le hi) _ a'] at l'
      rw [List.take_succ_eq_append_getElem hi,append]
      exact (uniq t b').trans l'.2
  have eq := s _ le_rfl y e
  rw [List.take_length] at eq
  exact eq ▸ hp
end Walk

end
end UniversalDet.ExteriorHigh.Flow
