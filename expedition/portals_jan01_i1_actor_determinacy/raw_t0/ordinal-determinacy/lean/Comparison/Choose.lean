import Comparison.Families
import Comparison.Inject

/-! Relate each surviving point to its real in D itself. No use
of an external determinization or of a well-order of all answers. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s t i z : Z}

open Forcing Companion
namespace Cut
variable {R S P n k j x y p q r l G K W E O : Z} {w : Weak.Program D X}

open Tape
variable {u v : Tape.Stream B C} {cut : Weak.Program D (Sets D I)}

def Records (D ω zero O L P B C q E F I empty Y X a r : Z) :=
  ∃ y ∈ Y, Record D ω zero O L P B C q E F I empty r y ∧
    ∃ x ∈ X, Shows ω B C P y x ∧ Survives ω O C I x a

def paths (D I B C F : Z) (cut : Weak.Program D (Sets D I)) :=
  filterPairs (prod I (Reals D)) (Records D omegaZ (natZ 0) (Weak.Device.rounds .first D)
    (rounds .second) (prod B C) B C cut.start.val cut.rule F I ∅
    (sequences D (prod B C)) (sequences D C))

variable (d : Board D I B C F cut)
include d

set_option maxHeartbeats 1200000 in
theorem paths_mem : paths D I B C F cut ∈ D := by
  have m := d.zf
  have p : Definable (α := Fin 14) (fun W v => Records W (v 0) (v 1) (v 2) (v 3) (v 4)
    (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11) (v 12) (v 13)) := by
    intro β g a r
    unfold Records Record Shows Survives View Tuples.Sub First Plays Succ; firstOrder
  have v : InModel D ![omegaZ,natZ 0,Weak.Device.rounds .first D,rounds .second,
      prod B C,B,C,cut.start.val,cut.rule,F,I,∅,sequences D (prod B C),sequences D C] := by
    intro i; fin_cases i
    exact m.omega_mem
    exact natZ_mem m _
    exact Weak.Device.rounds_mem m _
    exact rounds_mem m _
    exact m.product d.states d.moves
    exact d.states
    exact d.moves
    exact m.trans _ d.states d.start
    exact cut.instructions
    exact d.list
    exact d.dom
    exact m.empty
    exact sequences_in m (m.product d.states d.moves)
    exact sequences_in m d.moves
  exact internal_pairs m (m.product d.dom (reals_mem m)) (@p) v

theorem paths_iff : pair a r ∈ paths D I B C F cut ↔ a ∈ I ∧ r ∈ Reals D ∧
    ∃ u : Tape.Stream B C, playZ u ∈ D ∧ Path D cut.rule F cut.start.val I r u ∧
      Matches a I (visible u) := by
  rw [paths,pair_filterPairs,pair_mem_prod]
  constructor
  · rintro ⟨⟨ha,hr⟩,y,hy,c,x,hx,h,t⟩
    obtain ⟨u,hu,rfl⟩ := as_play hy
    obtain ⟨x,_,rfl⟩ := as_play hx
    obtain rfl := shows_iff.mp h
    exact ⟨ha,hr,u,hu,(record_iff d.zf d.states d.moves d.start).mp c,
      (survives_iff d.zf (fun _ k => k)).mp t⟩
  · rintro ⟨ha,hr,u,hu,p,v⟩
    exact ⟨⟨ha,hr⟩,_,all_sequences u hu,(record_iff d.zf d.states d.moves d.start).mpr p,
      _,all_sequences (visible u) (visible_mem d.zf d.states d.moves u hu),shows_iff.mpr rfl,
      (survives_iff d.zf (fun _ k => k)).mpr v⟩

theorem path_unique : UniqueValues (paths D I B C F cut) := by
  intro a r s h k
  obtain ⟨_,hr,_,_,p,m⟩ := (paths_iff d).mp h
  obtain ⟨_,hs,_,_,t,n⟩ := (paths_iff d).mp k
  exact same_real d.ne (isFunc_iff.mp d.onto.1).2.1 hr hs p t m n

theorem path_onto (win : cut.Wins .first (game D I)) :
    ∀ r ∈ Reals D, ∃ i ∈ I, pair i r ∈ paths D I B C F cut := by
  intro r hr
  obtain ⟨y,hy,p⟩ := d.realize hr
  have m := d.zf
  have h := finish m (m.power _ d.dom) d.states d.moves win d.subB d.subC y hy p.respects
  obtain ⟨i,hi,k⟩ := (game_iff m d.subC (visible_mem m d.states d.moves y hy)).mp h
  exact ⟨_,hi,(paths_iff d).mpr ⟨hi,hr,y,hy,p,k⟩⟩

omit d in
theorem board_exists (m : ModelsZF D) (dc : DC D) (hi : I ∈ D) (ne : I.Nonempty)
    (cut : Weak.Program D (Sets D I)) : ∃ B C F, Board D I B C F cut := by
  have hx := m.power _ hi
  obtain ⟨Y,_,H,hh,⟨q,av⟩,yes,no⟩ := Prepare.some_hull m dc (Prepare.both m dc
    (Prepare.referee m dc hx cut) (Prepare.both m dc (Prepare.named m hi) (Prepare.named m m.empty)))
  let B := H ∩ cut.state
  let C := H ∩ Sets D I
  have hb : B ∈ D := (countable_parts (trace_small m cut.states hh)).1
  have hc : C ∈ D := (countable_parts (trace_small m hx hh)).1
  have s : prod B C ⊆ prod H H := by
    intro z hz
    obtain ⟨_,a,_,b,rfl⟩ := mem_prod.mp hz
    exact pair_mem_prod.mpr ⟨(mem_inter.mp a).1,(mem_inter.mp b).1⟩
  have k := square_small m hh (Y := prod H H) (fun _ h => h)
  have e := subset_count m k (m.product hb hc) s (Y := prod B C) (fun _ h => h)
  have pos : I ∈ C := mem_inter.mpr ⟨yes,(bits m hi).1⟩
  obtain ⟨F,hf,t⟩ := (mem_sep.mp e).2.resolve_left
    (fun u => u ⟨_,pair_mem_prod.mpr ⟨q,pos⟩,rfl⟩)
  exact ⟨B,C,F,m,dc,hi,ne,hb,hc,fun _ h => (mem_inter.mp h).2,fun _ h => (mem_inter.mp h).2,
    q,pos,mem_inter.mpr ⟨no,(bits m hi).2⟩,av,hf,t⟩

omit d in
theorem cut_loses (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (hi : I ∈ D) (ne : I.Nonempty) (o : I.IsOrdinal) :
    ¬ Weak.Can D (Sets D I) (game D I) .first := by
  rintro ⟨w,win⟩
  obtain ⟨B,C,F,h⟩ := board_exists m dc hi ne w
  exact no_enumeration m dc ta hi o (paths_mem h) (path_unique h) (path_onto h win)

omit d in
theorem choose_wins (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (hi : I ∈ D) (ne : I.Nonempty) (o : I.IsOrdinal) :
    ∃ w : Weak.Program D (Sets D I), w.Wins .second (game D I) :=
  (ta _ (m.power _ hi) ⟨_,(bits m hi).1⟩ _ (game_mem m hi)).resolve_left (cut_loses m dc ta hi ne o)
end Cut

end
end UniversalDet.TA
