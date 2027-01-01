import Comparison.Bits

/-! The stopped history determines one bit on every cut in D.
Its opposite gives a named set which agrees with the point. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

open Forcing Companion
namespace Cut
variable {R S P n k j x y p q r l G K W E O : Z} {w : Weak.Program D X}

open Tape
variable {u v : Tape.Stream B C} {cut : Weak.Program D (Sets D I)}


theorem opposite (m : ModelsZF D) (hx : X ∈ D) (hb : B ∈ D)
    (split : ∀ q ∈ B, ∀ y ∈ X, pair q y ∈ H → q ∈ H ∧ y ∈ H)
    (stop : Stuck D I (H ∩ B) (H ∩ X) E a l r)
    (eq : X = Sets D I)
    (hk : pair l r ∈ K) (h : pair l r ∈ H)
    (f : reflectsBit D I X B E K i H)
    (ha : A ∈ H ∩ X) (p : Possible D omegaZ X B E I i (pair l r) A) :
    ¬ (a ∈ A ↔ i = I) := by
  subst X
  obtain ⟨z,zh,_,_,_,_,e,q,b,y,t,rfl,u,v⟩ := f _ hk h _ (mem_inter.mp ha).2 (mem_inter.mp ha).1 p
  obtain ⟨rfl,rfl⟩ := pair_inj.mp e
  obtain ⟨j,k⟩ := split _ b _ t zh
  exact fun bc => stop _ ha ⟨_,mem_inter.mpr ⟨j,b⟩,_,mem_inter.mpr ⟨k,t⟩,
    _,m.ordered (m.trans _ hb b) (m.trans _ hx t),rfl,u,bc.trans v.symm⟩

def Key (D X : Z) (w : Weak.Program D X) := prod (Positions D X) w.state

def Decided (D I : Z) (w : Weak.Program D (Sets D I)) (k : Z) :=
  ∀ A ∈ Sets D I, ¬ Conflict D omegaZ (Sets D I) w.state w.rule I ∅ k A

set_option maxHeartbeats 800000 in
theorem capture_rule (m : ModelsZF D) (dc : DC D) (hi : I ∈ D) (ne : I.Nonempty)
    (win : cut.Wins .second (game D I)) :
    Prepare D (fun _ H => ∀ a ∈ I, ∃ k ∈ H ∩ Key D (Sets D I) cut,
      Decided D I cut k ∧ taken D I (Sets D I) cut.state cut.rule k ∈ H ∧
      Realizes I H (taken D I (Sets D I) cut.state cut.rule k) a) := by
  let X := Sets D I
  have hx : X ∈ D := m.power _ hi
  have b := cut.states
  have e := cut.instructions
  have hk : Key D X cut ∈ D := m.product (positions_in m hx) b
  have p₁ := Prepare.both m dc (Prepare.referee m dc hx cut) (Prepare.named m m.empty)
  have p₂ := Prepare.both m dc (Prepare.lists m dc hx) (Prepare.pairs m (positions_in m hx) b)
  have p₃ := Prepare.both m dc (Prepare.splits m dc b hx) (taken_set m hi hx b e hk)
  have p₄ := Prepare.both m dc (reflect_bit m dc hi hx b e hk m.empty) (reflect_bit m dc hi hx b e hk hi)
  apply (Prepare.both m dc (Prepare.both m dc p₁ p₂) (Prepare.both m dc p₃
    (Prepare.both m dc p₄ (reflect_conflict m hi hx b e hk)))).refine_of
  rintro Y hy _ H hh _ ⟨⟨⟨⟨start,_⟩,zero⟩,lists,pack⟩,⟨split,take⟩,⟨f,g⟩,conf⟩ a ha
  have board : BoardFor D I (H ∩ cut.state) (H ∩ X) cut :=
    ⟨m,dc,hi,(countable_parts (trace_small m b hh)).1,(countable_parts (trace_small m hx hh)).1,
      fun _ k => (mem_inter.mp k).2,fun _ k => (mem_inter.mp k).2,start,
      mem_inter.mpr ⟨zero,(bits m hi).2⟩,win⟩
  obtain ⟨u,_,n,_,_,stop⟩ := stopped board ha
  let l := posZ (prefixAt (visible u) n)
  let r := state cut.start.val u n
  have hl : IsFunc (natZ n) X l := wider board.subC _ _
  have pl := Tuples.as_position m hx hl
  have hr : r ∈ H ∩ cut.state := state_mem start u n
  obtain ⟨rh,rs⟩ := mem_inter.mp hr
  have key : pair l r ∈ Key D X cut := pair_mem_prod.mpr ⟨pl,rs⟩
  have kh : pair l r ∈ H := pack _ pl (lists _) _ rs rh
  have agrees (A : Z) (h : A ∈ H ∩ X) :
      (a ∈ A ↔ Possible D omegaZ X cut.state cut.rule I ∅ (pair l r) A) ∧
      (a ∉ A ↔ Possible D omegaZ X cut.state cut.rule I I (pair l r) A) := by
    have t := opposite m hx b split stop rfl key kh f h
    have j := opposite m hx b split stop rfl key kh g h
    have k := one_bit (w := cut) m hx hl rs (mem_inter.mp h).2 ne
    have em : (∅ : Z) ≠ I := by intro eq; rw [← eq] at ha; exact notMem_empty _ ha
    simp only [em,iff_false,not_not,iff_true] at t j
    tauto
  refine ⟨_,mem_inter.mpr ⟨kh,key⟩,?_,take _ key kh,ha,?_⟩
  · intro A h c
    obtain ⟨A,t,u,v⟩ := conf _ key kh _ h c
    exact (agrees A t).2.mpr v ((agrees A t).1.mpr u)
  · intro A h sub
    have t : A ∈ X := mem_powers.mpr ⟨m.trans _ hy ((countable_parts hh).2 h),sub⟩
    exact (agrees A (mem_inter.mpr ⟨h,t⟩)).1.trans (by rw [taken,mem_sep]; exact (and_iff_right t).symm)

theorem captures (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D) (hi : I ∈ D)
    (ne : I.Nonempty) (o : I.IsOrdinal) :
    Prepare D (fun _ H => Captures D I H) := by
  obtain ⟨w,hw⟩ := choose_wins m dc ta hi ne o
  apply (capture_rule m dc hi ne hw).refine_of
  intro _ _ _ _ _ _ h a ha
  obtain ⟨_,_,_,e,t⟩ := h a ha
  exact ⟨_,e,sep_subset,t⟩
end Cut

end
end UniversalDet.TA
