import Comparison.Answers
import Comparison.Ordering

/-! The actual union game, including the empty base. The opponent
exhausts all countable moves in H, including each singleton. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

open Forcing Companion
variable {p : Z} {seat : Seat}

def Unites (w X C p s : Z) := ∀ x ∈ X, x ∈ s ↔
  ∃ n ∈ w, ∃ a ∈ C, pair n a ∈ p ∧ x ∈ a

def unionGame (D X A : Z) :=
  (sequences D (CountableIn D X)).sep fun p =>
    ∃ s ∈ A, Unites omegaZ X (CountableIn D X) p s

theorem union_payoff (m : ModelsZF D) (hx : X ∈ D) (ha : A ∈ D) :
    IsPayoff D (CountableIn D X) (unionGame D X A) := by
  have hc := countable_in m hx
  have code : Expressible (fun _ (v : Option (Fin 4) → Z) =>
    ∃ s ∈ v (some 0), Unites (v (some 1)) (v (some 2)) (v (some 3)) (v none) s) := by
    unfold Unites; firstOrder
  exact ⟨code.sep m (sequences_in m hc) ![A,omegaZ,X,CountableIn D X] (by
    intro i; fin_cases i; exact ha; exact m.omega_mem; exact hx; exact hc),
    fun _ h => isFunc_iff_play.mp (mem_sep.mp (mem_sep.mp h).1).2⟩

theorem trace_unites (m : ModelsZF D) (hx : X ∈ D) (tr : Y.IsTransitive)
    (c : Closed Y H) (cy : CountableIn D X ∈ Y) (e : (∅ : Z) ∈ H)
    (all : ∀ a ∈ H, a ∈ CountableIn D X → a ⊆ H)
    (onto : Onto omegaZ (H ∩ CountableIn D X) p) :
    Unites omegaZ X (CountableIn D X) p (H ∩ X) := by
  intro x h
  constructor
  · intro k
    have t := adjoin_countable m hx (empty_small m) h
    have l := c.inserted (mem_inter.mp k).1 e (tr _ cy t)
    obtain ⟨i,hi,v⟩ := onto.2 _ (mem_inter.mpr ⟨l,t⟩)
    exact ⟨_,hi,_,t,v,mem_insert _ _⟩
  · rintro ⟨n,_,a,ha,u,k⟩
    exact mem_inter.mpr ⟨all _ (mem_inter.mp (pair_mem_prod.mp (onto.1.1 u)).2).1 ha k,h⟩

theorem union_test (ha : A ⊆ CountableIn D X)
    (hp : p ∈ D) (fn : IsFunc omegaZ (H ∩ CountableIn D X) p)
    (u : Unites omegaZ X (CountableIn D X) p (H ∩ X)) :
    p ∈ unionGame D X A ↔ H ∩ X ∈ A := by
  constructor
  · intro h
    obtain ⟨s,hs,t⟩ := (mem_sep.mp h).2
    have eq : s = H ∩ X := by
      ext x
      by_cases e : x ∈ X
      · exact (t _ e).trans (u _ e).symm
      exact ⟨fun k => (e ((countable_parts (ha hs)).2 k)).elim,
        fun k => (e (mem_inter.mp k).2).elim⟩
    exact eq ▸ hs
  · intro h
    have f : IsFunc omegaZ (CountableIn D X) p := by
      refine ⟨?_,fn.2⟩
      intro z hz
      obtain ⟨n,a,x,b,rfl⟩ := mem_prod.mp (fn.1 hz)
      exact pair_mem_prod.mpr ⟨a,(mem_inter.mp b).2⟩
    exact mem_sep.mpr ⟨mem_sep.mpr ⟨mem_inter.mpr ⟨mem_powerset.mpr f.1,hp⟩,f⟩,_,h,u⟩

theorem union_win (m : ModelsZF D) (dc : DC D) (hx : X ∈ D)
    (ha : A ⊆ CountableIn D X) {w : Weak.Program D (CountableIn D X)}
    (win : w.Wins seat (unionGame D X A)) :
    Prepare D (fun _ H => Weak.Outcome seat (H ∩ X) A) := by
  open Prepare in
    apply (both m dc (referee m dc (countable_in m hx) w)
      (both m dc (named m m.empty) (both m dc (bound m (countable_in m hx))
        (countables m dc hx)))).refine_of
  rintro Y _ tr H hh c ⟨⟨q,av⟩,e,k,t⟩
  have hc := countable_in m hx
  have small := trace_small m hc hh
  have ne : (H ∩ CountableIn D X).Nonempty := ⟨_,mem_inter.mpr ⟨e,empty_small m⟩⟩
  obtain ⟨p,hp,onto,res⟩ := Tape.exhaust m dc hc (countable_parts (trace_small m w.states hh)).1
    small ne win (fun _ u => (mem_inter.mp u).2) q av
  have u := trace_unites m hx tr c k e t onto
  have eq := union_test ha hp onto.1 u
  cases seat with
  | first => exact eq.mp res
  | second => exact fun h => res (eq.mpr h)

theorem quasi_ultra (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D) (hx : X ∈ D) :
    FineMeasure D X (quasi D X) := by
  apply quasi_of_total m dc hx
  intro A ha
  obtain ⟨old,sub⟩ := mem_powers.mp ha
  have hc := countable_in m hx
  rcases ta _ hc ⟨_,empty_small m⟩ _ (union_payoff m hx old) with ⟨w,h⟩|⟨w,h⟩
  · exact .inl (Prepare.large m hx ha (union_win m dc hx sub h))
  · refine .inr (Prepare.large m hx (mem_powers.mpr ⟨m.difference hc old,
      fun _ e => (mem_sdiff.mp e).1⟩) ?_)
    apply (union_win m dc hx sub h).refine_of
    exact fun _ _ _ _ hh _ no => mem_sdiff.mpr ⟨trace_small m hx hh,no⟩

theorem scale (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D) (hi : I ∈ D)
    (o : I.IsOrdinal) : Scale D I (quasi D (powers D I)) := by
  have q := quasi_ultra m dc ta (m.power _ hi)
  exact ⟨m,hi,o,q.measure,q.fine⟩

theorem measure_index (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (hi : I ∈ D) (o : I.IsOrdinal) :
    ∃ G ∈ D, ∃ d ∈ D, Index (measures D I) G d ∧
      ∀ {U V i j : Z}, pair U i ∈ d → pair V j ∈ d →
        (Before D I (quasi D (powers D I)) U V ↔ i ∈ j) :=
  (scale m dc ta hi o).index dc

end
end UniversalDet.TA
