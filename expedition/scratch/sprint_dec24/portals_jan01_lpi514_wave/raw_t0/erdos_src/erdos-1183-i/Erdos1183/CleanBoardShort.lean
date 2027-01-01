import Erdos1183.CleanUnsign
import Erdos1183.CleanVacancy

/-!
A shortage on a fresh board retains the fair sign price and all
independent trials through the current gate. The previous supermask
uses no one of these trial addresses.
-/
namespace Erdos1183.Near.Schedule.Board
open Finset Law
open scoped Classical
noncomputable section

variable {s : ℕ} {ι : Type*} {κ : ℕ → ℕ → Type*}
  {a : Board s ι κ} {p : Bank ι} {b : ℕ → ℕ} {old : Finset ι} {S : Sites s}

def fresh (a : Board s ι κ) (S : Sites s) : Fresh s ι := ⟨a.sign,S⟩

theorem MainFree.away [DecidableEq ι] (h : a.MainFree old S) :
    Disjoint old (a.fresh S).scope := by
  apply disjoint_left.mpr
  intro i hi hj
  obtain ⟨j,hmem,rfl⟩ := mem_image.mp hj
  exact h.sign j (mem_sdiff.mp hmem).2 hi

namespace Wired
variable (w : a.Wired p b)
include w

theorem valid (h : a.MainFree old S) : (a.fresh S).Valid p 2 :=
  ⟨h.small,fun _ _ _ _ hn => h.one.ne hn,fun j _ => w.fair j⟩

def firstPath (h : a.MainFree old S) (he : a.i = a.t) :
    Through a.J a.i a.h (a.A a.i) a.sample p S where
  tag := a.tag a.i
  unique j _ k _ l hl m hm het := by
    have hu := a.initial l hl he
    obtain ⟨_,he',hk⟩ := w.equal_tags hu (a.initial m hm he) het
    exact ⟨h.one (w.main _ _ le_rfl hu _ _ hk),he'⟩
  rate j _ k hk := by
    unfold Board.tag
    rw [w.rate _ _ le_rfl (a.initial k hk he),w.born]
  read x j _ k hk := by
    rw [a.original he x (a.initial k hk he)]
    rfl

variable [Fintype ι] [DecidableEq ι]

theorem prePath (h : a.MainFree old S) (he : a.i = a.t) :
    Avoids (w.firstPath h he).slots S (a.exterior (fun _ _ => True)) := by
  intro j _
  apply disjoint_left.mpr
  intro k hk hslot
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hslot
  exact private_pin (a.initial l (Nat.le_of_lt_succ (mem_range.mp hl)) he)
    (D := fun _ _ => True) trivial (a.key a.i l j) hk

omit [Fintype ι] in
theorem oldPath (h : a.MainFree old S) (he : a.i = a.t) :
    Avoids (w.firstPath h he).slots S old := by
  intro j hj
  apply disjoint_left.mpr
  intro k hk hslot
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hslot
  exact h.trials l _ le_rfl (a.initial l (Nat.le_of_lt_succ (mem_range.mp hl)) he) j hj hk

def short_term (h : a.MainFree old S) (ha : ¬a.actual) :
    a.event.Short p old :=
  let he := a.lower.eq_or_lt.resolve_right (fun ht => ha (Or.inl ht))
  { early := ha
    sign := a.fresh S
    fresh := w.valid h
    path := w.firstPath h he
    prev := a.exterior (fun _ _ => True)
    ext := a.nonsign
    away := h.away
    privateSign := a.away_sign S
    privatePath := w.oldPath h he
    afterZ := w.prePath h he
    visible := w.ext_Z _
    base := a.bare
    split := fun x _ => a.start_word x
    word := w.plain.comp (fun e => e.output a.J (a.i-a.J))
    target := w.plain_target
    entering := w.plain.comp (fun e => quota a.J a.i s (a.A a.i) 0 ≤ e.Z.card)
    mask := w.plain.comp (fun e => (e.masks a.i).through a.h) }

end Wired
end
end Erdos1183.Near.Schedule.Board
