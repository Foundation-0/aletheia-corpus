import Erdos1183.WorldSlice

/-! Recovery of a physical record on one class. At and below the
current prefix no extra tag is needed. One additional group costs
the two residues already included in the promotion allowance. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
open Ticket Erdos1183.Row Word.Layout.Rows
variable {α : Type*} {A : Finset α} {F : α → Ticket} {e w h B Q : ℕ}

abbrev Label := ℕ × ℕ

def extra (P : World) (F : α → Ticket) (l : ℕ) (z : α) := P.upgrade l (F z)

namespace Slice
variable (v : Slice P S F A i e n w k h)
include v

theorem rows (D : Finset α) (hd : D ⊆ A) :
    P.book.Rows P.top (back i) e i (border i) (pad i) D
      (tick (n := n) k) (P.center F k) (step F) := by
  refine ⟨v.prepared.back,border_gt v.prepared.pos,v.top,by unfold pad;positivity,
    ?_,fun _ hz => ⟨(v.band (hd hz)).pos.le,(v.band (hd hz)).high⟩,?_,
    v.anchored.restrict hd,fun _ hj _ => v.prepared.regular hj⟩
  · intro j
    have := v.within
    have := v.bound
    rw [tick,abs_le]
    omega
  intro z hz j
  have ht := at_tick (P.book.Q (border i)) P F z k j
  rw [stream] at ht
  rw [ht,v.localize (hd hz) j.isLt.le,center,v.localize (hd hz) v.within.le]

theorem visible {tag : α → Label}
    (hv : ∀ x ∈ A, ∀ y ∈ A, tag x = tag y → ∀ j < n,
      (channels l).symbol (P.fast+(F x).1.point j) =
        (channels l).symbol (P.fast+(F y).1.point j) →
      (channels h).symbol (P.fast+(F x).1.point j) =
        (channels h).symbol (P.fast+(F y).1.point j)) :
    Set.InjOn (fun x => (plain P.book P.top e tag (tick (n := n) k) (P.center F k) (step F) x,
      (channels l).literal n (P.pair F x))) ↑A := by
  intro x hx y hy he
  obtain ⟨ha,hb⟩ := Prod.mk.inj he
  obtain ⟨ht,hs⟩ := Prod.mk.inj ha
  refine v.unique x hx y hy ?_
  intro j hj
  have hw := congrFun hs ⟨j,hj⟩
  have hf := congrFun hb ⟨j,hj⟩
  rw [at_tick,at_tick] at hw
  rw [pair,pair,Ticket.symbol,Ticket.symbol] at hf
  exact ⟨hw,hv x hx y hy ht j hj hf⟩

theorem encoded {tag : α → Label} (ht : Few A tag B)
    (hu : Set.InjOn (fun x => (plain P.book P.top e tag (tick (n := n) k)
      (P.center F k) (step F) x,(channels l).literal n (P.pair F x))) ↑A) :
    Encoded A P.book (channels l) P.top (back i) e i (border i) (pad i)
      B tag (tick (n := n) k) (P.center F k) (step F) (P.pair F) := by
  refine ⟨v.length,tick_inj _ _,ht,fun D hd _ => v.rows _ hd,?_⟩
  intro x hx y hy he
  obtain ⟨ha,hb⟩ := Prod.mk.inj he
  exact hu hx hy (Prod.ext ha (Prod.mk.inj hb).1)

theorem direct (hl : h ≤ l) (hb : 0 < B) :
    Encoded A P.book (channels l) P.top (back i) e i (border i) (pad i) B
      (fun _ => (0,0)) (tick (n := n) k) (P.center F k) (step F) (P.pair F) :=
  v.encoded ((Fixed.few (fun _ _ _ _ => rfl)).mono hb)
    (v.visible (fun _ _ _ _ _ _ _ he => symbols hl he))

theorem upgraded (hl : h ≤ l+1) :
    Set.InjOn (fun x => (plain P.book P.top e (P.extra F l) (tick (n := n) k)
      (P.center F k) (step F) x,(channels l).literal n (P.pair F x))) ↑A :=
  v.visible fun _ _ _ _ he j _ hu => symbols hl (upgrade_symbol he j hu)
end Slice
end World
end
end Erdos1183
