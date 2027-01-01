import Continuum.InductiveSet
namespace CanonicalContinuum.Intermediate
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix CanonicalContinuum.Geology
noncomputable section
variable {M N W V B P R Q S I K A X Y F G H D E L U J T O C f x y z t p q r s i j k a b : Z}
variable {α β δ : UniversalDet.Ord}

def Lower (P R A : Z) := ∀ p ∈ A, ∀ q ∈ P, pair q p ∈ R → q ∈ A
def events (M P R : Z) := (space M P).sep (Lower P R)
def col (P T i : Z) := P.sep fun p => pair i p ∈ T
def opp (P R A : Z) := P.sep fun p => ¬ ∃ q ∈ A, pair q p ∈ R
def Hit (G A : Z) := ∃ p ∈ G, p ∈ A
local notation "X₀" => events M P R
local notation "L₀" => space M X₀

theorem in_events : A ∈ X₀ ↔ (A ⊆ P ∧ A ∈ M) ∧ Lower P R A := by
  rw [events,mem_sep,in_space]

theorem col_hit (g : Generic M P R G) (u : i ∈ K) :
    Hit G (col P T i) ↔ i ∈ readBits K G T := by
  constructor
  · rintro ⟨p,h,v⟩
    exact mem_sep.mpr ⟨u,p,h,(mem_sep.mp v).2⟩
  rintro v
  obtain ⟨_,p,h,l⟩ := mem_sep.mp v
  exact ⟨p,h,mem_sep.mpr ⟨g.cond _ h,l⟩⟩

namespace BaseFacts
variable (b' : Base M P R)
include b'

theorem event_mem : X₀ ∈ M := by
  have e : Expressible (fun _ (v : Option (Fin 2) → Z) =>
    Lower (v (some 0)) (v (some 1)) (v none)) := by unfold Lower; firstOrder
  exact e.sep b'.model (b'.model.power _ b'.order.conditions) ![P,R]
    (by intro n; fin_cases n; exact b'.order.conditions; exact b'.order.order)

theorem col_mem (k' : K ∈ M) (v : T ∈ M) (d : Down K R T) (u : i ∈ K) :
    col P T i ∈ X₀ := by
  have e : Expressible (fun _ (v : Option (Fin 2) → Z) =>
    pair (v (some 0)) (v none) ∈ v (some 1)) := by firstOrder
  refine in_events.mpr ⟨⟨sep_subset,e.sep b'.model b'.order.conditions ![i,T]
    (by intro n; fin_cases n; exact b'.model.trans _ k' u; exact v)⟩,?_⟩
  exact fun _ a' _ t' h => mem_sep.mpr ⟨t',d u h (mem_sep.mp a').2⟩

theorem opp_mem (a' : A ∈ M) : opp P R A ∈ X₀ := by
  have e : Expressible (fun _ (v : Option (Fin 2) → Z) =>
    ¬ ∃ q ∈ v (some 0), pair q (v none) ∈ v (some 1)) := by firstOrder
  refine in_events.mpr ⟨⟨sep_subset,e.sep b'.model b'.order.conditions ![A,R]
    (by intro n; fin_cases n; exact a'; exact b'.order.order)⟩,?_⟩
  intro p h q l s
  refine mem_sep.mpr ⟨l,?_⟩
  rintro ⟨r,u,w⟩
  exact (mem_sep.mp h).2 ⟨r,u,b'.chain w s⟩

theorem union_mem (h : F ∈ L₀) : ⋃₀ F ∈ X₀ := by
  obtain ⟨s',l⟩ := in_space.mp h
  refine in_events.mpr ⟨⟨?_,b'.model.union _ l⟩,?_⟩
  · intro p hp
    obtain ⟨A,i,v⟩ := mem_sUnion.mp hp
    exact (in_events.mp (s' i)).1.1 v
  intro p hp q u j
  obtain ⟨A,i,v⟩ := mem_sUnion.mp hp
  exact mem_sUnion.mpr ⟨A,i,(in_events.mp (s' i)).2 _ v _ u j⟩

theorem opp_hit (g : Generic M P R G) (v : A ∈ X₀) : Hit G (opp P R A) ↔ ¬ Hit G A := by
  obtain ⟨⟨s',h⟩,d⟩ := in_events.mp v
  have l := in_events.mp (opp_mem b' h)
  constructor
  · rintro ⟨p,hp,z⟩ ⟨q,hq,u⟩
    obtain ⟨r,hr,i,j⟩ := g.directed _ hp _ hq
    exact (mem_sep.mp z).2 ⟨r,d q u r (g.cond _ hr) j,i⟩
  intro n
  have de : Dense (fun p => p ∈ P) (relates R) (A ∪ opp P R A) := by
    refine ⟨fun _ i => (mem_union.mp i).elim (fun j => s' j) (fun j => l.1.1 j),?_,?_⟩
    · intro p hp
      by_cases a' : ∃ q ∈ A, pair q p ∈ R
      · obtain ⟨q,j,k⟩ := a'
        exact ⟨_,mem_union.mpr (.inl j),k⟩
      exact ⟨_,mem_union.mpr (.inr (mem_sep.mpr ⟨hp,a'⟩)),b'.reflexive hp⟩
    intro p hp q hq u
    exact mem_union.mpr ((mem_union.mp hp).imp (fun a => d _ a _ hq u) (fun a => l.2 _ a _ hq u))
  obtain ⟨p,hp,j⟩ := g.meet _ (b'.model.un h l.1.2) de
  exact ⟨p,hp,(mem_union.mp j).resolve_left (fun a => n ⟨p,hp,a⟩)⟩
end BaseFacts
end
end CanonicalContinuum.Intermediate
