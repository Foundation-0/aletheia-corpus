import SieveInventory
import TransportOrders

namespace SieveTransport
noncomputable section
open UniversalDet ZFSet
variable {W X Y A B i j x y f : Z}

open Boundary TA Search.Code Search.Code.Small Measure
variable {I J U V Q T H R L G F : Z}

open Forcing
local notation "C" => CountableIn
theorem words_iff (m : ModelsZF W) (hx : X ∈ W) :
    Sieve.words (Sieve.inside W) X Y ↔ Y = sequences W X := by
  have eq (x : Z) : Sieve.isPlay (Sieve.inside W) X x ↔ x ∈ sequences W X := by
    rw [play_iff m,←isFunc_iff_play,sequences,mem_sep,mem_inter,mem_powerset]
    exact ⟨fun h => ⟨⟨h.2.1,h.1⟩,h.2⟩,fun h => ⟨h.1.2,h.2⟩⟩
  exact ⟨fun h => ZFSet.ext fun x => (h.2 x).trans (eq x),by
    rintro rfl; exact ⟨sequences_in m hx,fun x => (eq x).symm⟩⟩

theorem union_iff (hb : B ⊆ C W X) {p : Z} (hw : p ∈ W)
    (fn : IsFunc omegaZ (C W X) p) :
    p ∈ unionGame W X B ↔
      ∃ t ∈ B, Sieve.collect t (fun z => ∃ i a, Sieve.atGraph p i a ∧ z ∈ a) := by
  have mem : p ∈ sequences W (C W X) :=
    mem_sep.mpr ⟨mem_inter.mpr ⟨mem_powerset.mpr fn.1,hw⟩,fn⟩
  rw [unionGame,mem_sep,and_iff_right mem]
  refine exists_congr fun t => and_congr_right fun ht => ?_
  constructor
  · intro k z
    constructor
    · intro hz
      obtain ⟨i,_,a,_,g,u⟩ := (k _ ((countable_parts (hb ht)).2 hz)).mp hz
      exact ⟨i,a,at_iff.mpr g,u⟩
    · rintro ⟨i,a,g,u⟩
      obtain ⟨hi,ha⟩ := pair_mem_prod.mp (fn.1 (at_iff.mp g))
      exact (k _ ((countable_parts ha).2 u)).mpr ⟨i,hi,a,ha,at_iff.mp g,u⟩
  · intro k z _
    rw [k z]
    constructor
    · rintro ⟨i,a,g,u⟩
      obtain ⟨hi,ha⟩ := pair_mem_prod.mp (fn.1 (at_iff.mp g))
      exact ⟨i,hi,a,ha,at_iff.mp g,u⟩
    · rintro ⟨i,_,a,_,g,u⟩
      exact ⟨i,a,at_iff.mpr g,u⟩

def negUnion (W X B : Z) := sequences W (C W X) \ unionGame W X B

theorem negPay (m : ModelsZF W) (hx : X ∈ W) (hb : B ∈ W) :
    IsPayoff W (C W X) (negUnion W X B) :=
  ⟨m.difference (sequences_in m (countable_in m hx)) (union_payoff m hx hb).1,
    fun _ h => isFunc_iff_play.mp (mem_sep.mp (mem_sdiff.mp h).1).2⟩

theorem negPrepare (m : ModelsZF W) (dc : DC W) (hx : X ∈ W) (hb : B ⊆ C W X)
    {b : Seat} {w : Weak.Program W (C W X)} (win : w.Wins b (negUnion W X B)) :
    Prepare W (fun _ H => Weak.Outcome b (H ∩ X) (C W X \ B)) := by
  open Prepare in
    apply (both m dc (referee m dc (countable_in m hx) w)
      (both m dc (named m m.empty) (both m dc (bound m (countable_in m hx))
        (countables m dc hx)))).refine_of
  rintro Y _ tr H hh c ⟨⟨q,av⟩,e,k,t⟩
  have hc := countable_in m hx
  have small := trace_small m hc hh
  have ne : (H ∩ C W X).Nonempty := ⟨_,mem_inter.mpr ⟨e,empty_small m⟩⟩
  obtain ⟨p,hp,onto,res⟩ := Tape.exhaust m dc hc (countable_parts (trace_small m w.states hh)).1
    small ne win (fun _ u => (mem_inter.mp u).2) q av
  have eq := union_test hb hp onto.1 (trace_unites m hx tr c k e t onto)
  have fn : IsFunc omegaZ (C W X) p :=
    Companion.widen (fun _ h => (mem_inter.mp h).2) onto.1
  have mem : p ∈ sequences W (C W X) :=
    mem_sep.mpr ⟨mem_inter.mpr ⟨mem_powerset.mpr fn.1,hp⟩,fn⟩
  have l : p ∈ negUnion W X B ↔ H ∩ X ∈ C W X \ B := by
    rw [negUnion,mem_sdiff,mem_sdiff,eq,and_iff_right mem,and_iff_right (trace_small m hx hh)]
  cases b
  · exact l.mp res
  · exact fun h => res (l.mpr h)

theorem unionLarge (m : ModelsZF W) (dc : DC W) (ta : Weak.Universal W)
    (hx : X ∈ W) (hb : B ∈ powers W (C W X)) :
    Sieve.unionLarge (Sieve.inside W) (C W X) B ↔ B ∈ quasi W X := by
  obtain ⟨hB,sub⟩ := mem_powers.mp hb
  have hc := countable_in m hx
  have ne : (C W X).Nonempty := ⟨_,empty_small m⟩
  have pay := negPay m hx hB
  have ng := (game_iff m).mpr ⟨hc,ne,pay⟩
  have test (p : Z) (h : Sieve.isPlay (Sieve.inside W) (C W X) p) :
      p ∈ negUnion W X B ↔ ¬∃ t ∈ B, Sieve.collect t
        (fun z => ∃ i a, Sieve.atGraph p i a ∧ z ∈ a) := by
    have s := ((words_iff m hc).mpr rfl).2
    obtain ⟨hw,x,rfl⟩ := (play_iff m).mp h
    exact mem_sdiff.trans ((and_iff_right ((s _).mpr h)).trans (not_congr
      (union_iff sub hw (play_isFunc x))))
  constructor
  · rintro ⟨A,g,k,v⟩
    have eq : A = negUnion W X B := by
      ext p
      exact ⟨fun a => (test _ (g.2.2.2 p a)).mpr ((k p (g.2.2.2 p a)).mp a),
        fun a => (k p (ng.2.2.2 p a)).mpr ((test p (ng.2.2.2 p a)).mp a)⟩
    subst A
    obtain ⟨w,h⟩ := (referee_iff m hc ne .second).mp v
    apply Prepare.large m hx hb
    apply (negPrepare m dc hx sub h).refine_of
    exact fun _ _ _ _ hh _ no => by
      by_contra a
      exact no (mem_sdiff.mpr ⟨trace_small m hx hh,a⟩)
  · intro h
    refine ⟨_,ng,test,(referee_iff m hc ne .second).mpr ?_⟩
    rcases ta _ hc ne _ pay with ⟨w,l⟩|k
    · have small : C W X \ B ∈ powers W (C W X) := mem_powers.mpr ⟨m.difference hc hB,
        fun _ e => (mem_sdiff.mp e).1⟩
      exact ((quasi_ultra m dc ta hx).measure.excludes h
        (Prepare.large m hx small (negPrepare m dc hx sub l))).elim
    · exact k

theorem quasi_iff (m : ModelsZF W) (dc : DC W) (ta : Weak.Universal W) (hx : X ∈ W) :
    Sieve.quasi (Sieve.inside W) X I U ↔ I = C W X ∧ U = quasi W X := by
  rw [Sieve.quasi,ct_iff m hx]
  have eq (B : Z) : (Sieve.inside W B ∧ Sieve.sub B (C W X) ∧
      Sieve.unionLarge (Sieve.inside W) (C W X) B) ↔ B ∈ quasi W X := by
    constructor
    · rintro ⟨a,b,c⟩
      exact (unionLarge m dc ta hx (mem_powers.mpr ⟨a,fun _ => b _⟩)).mp c
    · intro h
      have t := (quasi_ultra m dc ta hx).measure.onAlgebra h
      exact ⟨(mem_powers.mp t).1,fun _ z => (mem_powers.mp t).2 z,(unionLarge m dc ta hx t).mpr h⟩
  constructor
  · rintro ⟨rfl,_,k⟩
    exact ⟨rfl,ZFSet.ext fun B => (k B).trans (eq B)⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨rfl,quasi_mem m hx,fun B => (eq B).symm⟩

end
end SieveTransport
