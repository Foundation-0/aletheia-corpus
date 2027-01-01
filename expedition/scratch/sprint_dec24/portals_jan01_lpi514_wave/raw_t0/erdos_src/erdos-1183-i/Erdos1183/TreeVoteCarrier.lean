import Erdos1183.TreeVotes
import Mathlib.Algebra.BigOperators.Fin

/-! A fixed short list determines one colour, one tag and one
polynomial envelope per entry. The actual disjoint regions may
still depend on the outcome. -/

namespace Erdos1183.Tree.Compare.Clock.Labels
open Finset Filter Growth Growth.Time Growth.Design Word Terminal.Run Address
open Erdos1183.Tree.Dyadic
open scoped Classical BigOperators
noncomputable section

variable {Ω : Type} {B L N C i j n : ℕ} {r u : Address} {F : Profile B}
    {A : Setup F} {P : World} {S : Finset ℕ} {w : Ω → ℕ → Bool} {ω : Ω}
    {x y : Test} {s : List Name}

def tag : Name → Tag
  | .inl (r,b) => (idx r.n,0,none,b)
  | .inr (_,t) => t

theorem tag_eq (h : ω ∈ chosen A P S C N L w x) : tag (name x) = x.2 := by
  rcases x with ⟨r,a,i,f,b⟩
  have ht : form P C r.n (a,i,f,b) := h.2.2.1
  cases f with
  | none =>
    have ha : a = idx r.n := ht.1
    have hi : i = 0 := ht.2
    subst a i
    rfl
  | some _ => rfl

def fail (A : Setup F) (P : World) (S : Finset ℕ) (C N L : ℕ)
    (w : Ω → ℕ → Bool) (s : List Name) :=
  ((votes A P S C N L w).system F).hidden name s

structure Found (A : Setup F) (P : World) (S : Finset ℕ) (C N L : ℕ)
    (w : Ω → ℕ → Bool) (s : List Name) (ω : Ω) (t : Tag)
    (Z : Fin s.length → Address) : Prop where
  named : ∀ j, name (Z j,t) = s.get j
  selected : ∀ j, ω ∈ chosen A P S C N L w (Z j,t)
  distinct : ∀ j k, j ≠ k → Terminal.Run.Apart (P.refined t.2.1) (Z j).region (Z k).region

theorem found (h : ω ∈ fail A P S C N L w s) :
    Nonempty (Fin s.length) ∧ ∃ t Z, Found A P S C N L w s ω t Z := by
  obtain ⟨l,rfl,⟨⟨x,hx⟩,hp,t,ht⟩,he⟩ := h
  have hn : 0 < (l.map name).length := by
    rw [List.length_map]
    exact List.length_pos_of_mem hx
  let f := fun j : Fin (l.map name).length => l.get ⟨j,by simpa using j.isLt⟩
  have hf (j) : f j ∈ l := List.get_mem ..
  have hh (j) : ((f j).1,t) = f j := by
    have : (f j).2 = t := ht _ (hf j)
    rw [← this]
  refine ⟨⟨⟨0,hn⟩⟩,t,(fun j => (f j).1),?_,?_,?_⟩
  · intro j
    rw [hh]
    simp [f]
  · intro j
    rw [hh]
    exact he _ (hf j)
  have hrel (j k) (hjk : j < k) :
      Disjoint ((votes A P S C N L w).reads (f j)) ((votes A P S C N L w).reads (f k)) :=
    hp.rel_get_of_lt (a := ⟨j,by simpa using j.isLt⟩)
      (b := ⟨k,by simpa using k.isLt⟩) hjk
  intro j k hjk x hx y hy hxy
  have hd := (lt_or_gt_of_ne hjk).elim (hrel j k) (fun h => (hrel k j h).symm)
  rw [← hh j,← hh k] at hd
  exact disjoint_left.mp hd (mem_image_of_mem _ hx)
    (mem_image.mpr ⟨y,hy,(token_eq.mpr ⟨rfl,hxy⟩).symm⟩)

theorem choose_found (h : (fail A P S C N L w s).Nonempty) :
    ∃ t, ∃ Z : Ω → Fin s.length → Address, ∀ ω ∈ fail A P S C N L w s,
      Found A P S C N L w s ω t (Z ω) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨⟨j⟩,t,Y,hY⟩ := found ha
  have hkey : tag (s.get j) = t := by rw [← hY.named j]; exact tag_eq (hY.selected j)
  have hx (ω) (hω : ω ∈ fail A P S C N L w s) :
      ∃ X, Found A P S C N L w s ω t X := by
    obtain ⟨_,u,X,hX⟩ := found hω
    have he : t = u := by rw [← hkey,← hX.named j]; exact tag_eq (hX.selected j)
    exact ⟨_,he.symm ▸ hX⟩
  letI : Nonempty (Fin s.length → Address) := ⟨Y⟩
  choose! Z hz using hx
  exact ⟨t,Z,hz⟩

end
end Erdos1183.Tree.Compare.Clock.Labels

