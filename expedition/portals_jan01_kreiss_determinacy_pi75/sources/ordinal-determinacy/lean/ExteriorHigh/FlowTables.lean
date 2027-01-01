import ExteriorHigh.FlowStep

/-! One ground table for all finite inputs. Adapted from RaceTables and RacePlay with no strategy or restriction on the input. -/
namespace UniversalDet.ExteriorHigh.Flow
noncomputable section
open Foundations ZFSet Search.Code Search.Code.Small Iteration Order Preserve
open Foundations.Tower Foundations.Stretch Companion Successor Forcing
open Foundations.Program Foundations.Auxiliary
open Foundations.Race (AtNode Deck Ready Frame Bid Stream Can Landing Landed Answer Answered Past Stored
  State Linked Request Motion FromParent Route Round map_root search_child stay reply shift query
  length_eq common below init)
variable {M P X Y Z' : Z} {α β κ δ η ζ : Ord} {ι : Type} {n : ℕ}
variable {j k : Z → Z} {Λ Γ : Type 1}

structure Active (M P X : Z) where
  c : State
  inside : c.pack ∈ P
  sound : Sound M P X c

structure Input (M P X : Z) where
  a : Active M P X
  x : Letter X
def records (d : Base M P) (X : Z) : Stream M P (Active M P X) :=
  ⟨d,fun l => l.c.pack,fun l => l.inside⟩

def pairs (d : Base M P) (u : X ∈ P) : Stream M P (Input M P X) :=
  ⟨d,fun l => pair l.a.c.pack l.x.val,
    fun l => d.inner.1.ordered l.a.inside (d.inner.1.trans _ u l.x.property)⟩
def Works (M P X : Z) (f : Op M P) :=
  ∀ c : State, c.pack ∈ P → Sound M P X c →
    ∀ x ∈ X,
      ∃ t q b, Advance M P X c t x q b ∧ f (pair c.pack x) = (c.append t x q b).pack

theorem tables (d : Base M P) (u : X ∈ P) : ∃ f : Op M P, Works M P X f := by
  have h : State.Read (records d X) (fun l => l.c) :=
    State.unpack (records d X).self
  obtain ⟨t,k,p⟩ := prepare h (fun l => l.sound) u
  let a := fun l : Input M P X => l.a
  have w : Can (pairs d u) (fun l => pair l.a.c.pack l.x.val) := (pairs d u).self
  have i := h.fromKey a w.left
  have z := k.fromKey a w.left
  have e (l : Input M P X) : Lower l.a.c (t l.a) l.x.val :=
    (p l.a).all _ l.x.property
  obtain ⟨q,b,s,v,m⟩ := successors z (fun l => p l.a) w.right (fun l => l.x.property) e
  obtain ⟨f,j⟩ := (i.append z w.right s v).code
  refine ⟨f,?_⟩
  intro c x l
  let a' : Active M P X := ⟨c,x,l⟩
  intro x i
  let l' : Input M P X := ⟨a',⟨x,i⟩⟩
  exact ⟨t a',q l',b l',⟨p a',i,m l'⟩,j l'⟩

structure Execution (M P : Z) (s : State) {X : Z} (x : Play (Letter X))
    (r : Play (Letter P)) (c : ℕ → State) (t : ℕ → Round) : Prop where
  start : c 0 = s
  inside : playZ r ∈ M
  trace : ∀ n, (r n).val = (c n).pack
  length : ∀ n, (c n).n = n
  next : ∀ n, ∃ q b, Advance M P X (c n) (t n) (x n).val q b ∧
    c (n+1) = (c n).append (t n) (x n).val q b

namespace Execution
variable {s : State} {x : Play (Letter X)} {r : Play (Letter P)}
  {c : ℕ → State} {t : ℕ → Round} (h : Execution M P s x r c t)
include h

theorem pre (n : ℕ) : Prepared M P X (c n) (t n) := by
  obtain ⟨_,_,a,_⟩ := h.next n
  exact a.pre

theorem previous {i n : ℕ} (a : i < n) :
    (c n).past i = (t i).past (c i) (x i).val := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨_,_,_,e⟩ := h.next n
    rw [e]
    rcases (Nat.lt_succ_iff.mp a).eq_or_lt with rfl|g
    · simpa only [h.length] using State.last (c i) (t i) (x i).val _ _
    rw [State.old _ _ _ _ (by rwa [h.length]),ih g]

end Execution

end
end UniversalDet.ExteriorHigh.Flow
