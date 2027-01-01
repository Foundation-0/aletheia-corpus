import Boundary.SumLaw
namespace UniversalDet.Boundary
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA
variable {D I J U V X Y A B R F G s t i j x y z : Z}

open Forcing Companion

def singletonGame (D X A : Z) := (sequences D X).sep fun p =>
  ∃ B ∈ A, Onto omegaZ B p

theorem singleton_payoff (m : ModelsZF D) (hx : X ∈ D) (a : A ∈ D) :
    IsPayoff D X (singletonGame D X A) := by
  have e := m.empty
  have w := m.omega_mem
  refine ⟨Rel.sep m (sequences_in m hx) ?_,fun _ h =>
    isFunc_iff_play.mp (mem_sep.mp (mem_sep.mp h).1).2⟩
  unfold Onto
  uniform

theorem singleton_win (m : ModelsZF D) (dc : DC D) (hx : X ∈ D) (n : X.Nonempty)
    {b : Seat} (win : Weak.Can D X (singletonGame D X A) b) :
    Prepare D (fun _ H => Weak.Outcome b (H ∩ X) A) := by
  obtain ⟨w,t⟩ := win
  obtain ⟨x,k⟩ := n
  apply (Prepare.both m dc (Prepare.named m (m.trans _ hx k)) (Prepare.referee m dc hx w)).refine_of
  rintro Y _ _ H hh _ ⟨h,start,avail⟩
  obtain ⟨p,old,f,q⟩ := Tape.exhaust m dc hx (countable_parts (trace_small m w.states hh)).1
    (trace_small m hx hh) ⟨x,mem_inter.mpr ⟨h,k⟩⟩ t (fun _ a => (mem_inter.mp a).2) start avail
  have eq : p ∈ singletonGame D X A ↔ H ∩ X ∈ A := by
    constructor
    · intro u
      obtain ⟨B,ha,s⟩ := (mem_sep.mp u).2
      have e : B = H ∩ X := by
        ext x
        constructor
        · intro hx
          obtain ⟨i,_,v⟩ := s.2 _ hx
          exact (pair_mem_prod.mp (f.1.1 v)).2
        · intro hx
          obtain ⟨i,_,v⟩ := f.2 _ hx
          exact (pair_mem_prod.mp (s.1.1 v)).2
      exact e ▸ ha
    · intro u
      have a : IsFunc omegaZ X p := by
        refine ⟨?_,f.1.2⟩
        intro z e
        obtain ⟨_,i,_,v,rfl⟩ := mem_prod.mp (f.1.1 e)
        exact pair_mem_prod.mpr ⟨i,(mem_inter.mp v).2⟩
      exact mem_sep.mpr ⟨mem_sep.mpr ⟨mem_inter.mpr ⟨mem_powerset.mpr a.1,old⟩,a⟩,_,u,f⟩
  cases b with
  | first => exact eq.mp q
  | second => exact fun e => q (eq.mpr e)

theorem game_decision (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (hx : X ∈ D) (hy : Y ∈ D) (n : Y.Nonempty)
    (a : A ∈ powers D (CountableIn D X)) (b : IsPayoff D Y B)
    (win : ∀ s, Weak.Can D Y B s → Prepare D (fun _ H => Weak.Outcome s (H ∩ X) A)) :
    A ∈ quasi D X ↔ Weak.Can D Y B .first := by
  refine ⟨?_,fun h => Prepare.large m hx a (win _ h)⟩
  intro h
  refine (ta _ hy n _ b).resolve_right fun v => ?_
  apply (quasi_ultra m dc ta hx).measure.excludes h
  apply Prepare.large m hx (mem_powers.mpr ⟨m.difference (countable_in m hx)
    (mem_powers.mp a).1,fun _ k => (mem_sdiff.mp k).1⟩)
  apply (win _ v).refine_of
  exact fun _ _ _ _ hh _ no => mem_sdiff.mpr ⟨trace_small m hx hh,no⟩

theorem quasi_games (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (hx : X ∈ D) (a : A ∈ powers D (CountableIn D X)) :
    (A ∈ quasi D X ↔ Weak.Can D (CountableIn D X) (unionGame D X A) .first) ∧
    (X.Nonempty → (A ∈ quasi D X ↔ Weak.Can D X (singletonGame D X A) .first)) :=
  ⟨game_decision m dc ta hx (countable_in m hx) ⟨_,empty_small m⟩ a
    (union_payoff m hx (mem_powers.mp a).1) (by
      rintro _ ⟨w,k⟩
      exact union_win m dc hx (mem_powers.mp a).2 k),
   fun n => game_decision m dc ta hx hx n a (singleton_payoff m hx (mem_powers.mp a).1)
     (fun _ => singleton_win m dc hx n)⟩


end
end UniversalDet.Boundary

