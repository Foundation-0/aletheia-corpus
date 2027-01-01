import Foundations.FreeFactor

/-! For each nonempty open part choose the first listed condition
which separates two subparts. Empty slots in an enumeration are harmless. -/
namespace UniversalDet.Foundations
noncomputable section
open ZFSet Iteration Search.Code
variable {M P F U V p q r : Z} {n : ℕ}

structure Listing (M P F : Z) : Prop where
  model : ModelsZF M
  carrier : P ∈ M
  nonempty : P.Nonempty
  atom : Atomless P
  graph : F ∈ M
  unique : UniqueValues F
  covers : Covers omegaZ P F

structure Part (M P U : Z) : Prop where
  inside : U ∈ M
  sub : U ⊆ P
  inhabited : U.Nonempty
  lower : ∀ p ∈ U, ∀ q ∈ P, p ⊆ q → q ∈ U

def below (p q : Z) := ∀ z ∈ p, z ∈ q
def conflict (P p q : Z) := ¬ ∃ r ∈ P, below p r ∧ below q r

theorem conflict_iff : conflict P p q ↔ Apart P p q := by
  apply not_congr
  exact exists_congr fun _ => and_congr_right fun _ =>
    ⟨fun h => ⟨fun _ u => h.1 _ u,fun _ u => h.2 _ u⟩,
      fun h => ⟨fun _ u => h.1 u,fun _ u => h.2 u⟩⟩

theorem Apart.symm (h : Apart P p q) : Apart P q p :=
  fun ⟨r,hr,u,v⟩ => h ⟨r,hr,v,u⟩

theorem Apart.refine (h : Apart P p q) (l : q ⊆ r) : Apart P p r :=
  fun ⟨t,ht,u,v⟩ => h ⟨t,ht,u,fun _ z => v (l z)⟩

def Divides (P U p : Z) :=
  (∃ x ∈ U, below p x) ∧ ∃ y ∈ U, conflict P p y

def FirstAt (P F U i p : Z) :=
  pair i p ∈ F ∧ p ∈ P ∧ Divides P U p ∧
    ∀ j ∈ i, ∀ q ∈ P, pair j q ∈ F → ¬ Divides P U q

def Pivot (P F U p : Z) := ∃ i ∈ omegaZ, FirstAt P F U i p

open Classical in
def pivot (P F U : Z) : Z :=
  if h : ∃ p, Pivot P F U p then h.choose else ∅

def piece (P U p : Z) (b : Bool) : Z :=
  if b then U.sep (below p) else U.sep (conflict P p)

def child (P F U : Z) (b : Bool) : Z := piece P U (pivot P F U) b

theorem yes : r ∈ piece P U p true ↔ r ∈ U ∧ p ⊆ r := by
  change r ∈ U.sep (below p) ↔ _
  exact mem_sep.trans (and_congr_right fun _ => ⟨fun h _ z => h _ z,fun h _ z => h z⟩)

theorem no : r ∈ piece P U p false ↔ r ∈ U ∧ Apart P p r :=
  mem_sep.trans (and_congr Iff.rfl conflict_iff)

theorem piece_sub (P U p : Z) (b : Bool) : piece P U p b ⊆ U := by
  cases b <;> exact sep_subset

theorem piece_mem (m : ModelsZF M) (hp : P ∈ M) (hu : U ∈ M) (h : p ∈ P) (b : Bool) :
    piece P U p b ∈ M := by
  cases b
  · have c : Expressible (fun _ (v : Option (Fin 2) → Z) =>
        conflict (v (some 0)) (v (some 1)) (v none)) := by unfold conflict below; firstOrder
    exact c.sep m hu ![P,p] (by intro i; fin_cases i; exact hp; exact m.trans _ hp h)
  · have c : Expressible (fun _ (v : Option (Fin 1) → Z) =>
        below (v (some 0)) (v none)) := by unfold below; firstOrder
    exact c.sep m hu (fun _ => p) (fun _ => m.trans _ hp h)

namespace Listing
variable (t : Listing M P F)
include t

theorem root : Part M P P := ⟨t.carrier,fun _ h => h,t.nonempty,fun _ _ _ h _ => h⟩

theorem exists_pivot (u : Part M P U) : ∃ p, Pivot P F U p := by
  classical
  let D (n : ℕ) := ∃ p ∈ P, pair (natZ n) p ∈ F ∧ Divides P U p
  have ex : ∃ n, D n := by
    obtain ⟨z,hz⟩ := u.inhabited
    obtain ⟨p,hp,q,hq,l,k,c⟩ := t.atom _ (u.sub hz)
    obtain ⟨i,hi,e⟩ := t.covers _ hp
    obtain ⟨n,rfl⟩ := omegaZ_cases hi
    exact ⟨n,p,hp,e,⟨p,u.lower _ hz _ hp l,fun _ h => h⟩,q,
      u.lower _ hz _ hq k,conflict_iff.mpr c⟩
  obtain ⟨p,hp,e,d⟩ := Nat.find_spec ex
  refine ⟨p,_,natZ_in_omega (Nat.find ex),e,hp,d,?_⟩
  intro i hi q hq k hd
  obtain ⟨n,lt,rfl⟩ := natZ_cases hi
  exact Nat.find_min ex lt ⟨q,hq,k,hd⟩

theorem chosen (u : Part M P U) : Pivot P F U (pivot P F U) := by
  rw [pivot,dite_eq_left (t.exists_pivot u)]
  exact (t.exists_pivot u).choose_spec

theorem determined (a : Pivot P F U p) (b : Pivot P F U q) : p = q := by
  obtain ⟨i,hi,pi,hp,dp,k⟩ := a
  obtain ⟨j,hj,qj,hq,dq,l⟩ := b
  obtain ⟨n,rfl⟩ := omegaZ_cases hi
  obtain ⟨m,rfl⟩ := omegaZ_cases hj
  rcases lt_trichotomy n m with h|rfl|h
  · exact (l _ (natZ_lt.mpr h) _ hp pi dp).elim
  · exact t.unique pi qj
  exact (k _ (natZ_lt.mpr h) _ hq qj dq).elim

theorem next (u : Part M P U) (b : Bool) : Part M P (child P F U b) := by
  obtain ⟨_,_,_,hp,⟨⟨x,hx,xp⟩,y,hy,yp⟩,_⟩ := t.chosen u
  have h := piece_mem t.model t.carrier u.inside hp b
  refine ⟨h,fun _ k => u.sub (piece_sub _ _ _ _ k),?_,?_⟩
  · cases b
    · exact ⟨y,no.mpr ⟨hy,conflict_iff.mp yp⟩⟩
    exact ⟨x,yes.mpr ⟨hx,fun _ z => xp _ z⟩⟩
  intro r hr s hs l
  have su := u.lower _ (piece_sub _ _ _ _ hr) _ hs l
  cases b
  · exact no.mpr ⟨su,(no.mp hr).2.refine l⟩
  exact yes.mpr ⟨su,fun _ z => l ((yes.mp hr).2 z)⟩

end Listing
end
end UniversalDet.Foundations
