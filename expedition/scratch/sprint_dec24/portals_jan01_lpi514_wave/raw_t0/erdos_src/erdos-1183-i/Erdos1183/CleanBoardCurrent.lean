import Erdos1183.CleanExterior
import Erdos1183.CleanVacancy

/-!
Recover the full current copy and the trail of independent private
coins directly from a wired board. A stale site can be removed along
the entire trail, including the final replica if its level agrees.
-/
namespace Erdos1183.Near.Schedule.Board
open Finset Law
open scoped Classical
noncomputable section

variable {s u : ℕ} {ι : Type*} {κ : ℕ → ℕ → Type*}
  {a : Board s ι κ} {p : Bank ι} {b : ℕ → ℕ} {old : Finset ι} {S : Sites s}

def currentSlot (a : Board s ι κ) (v k : ℕ) := v = a.t ∧ k = a.h

def suffix (u v k : ℕ) := u ≤ v ∧ group u = k

structure Begins (a : Board s ι κ) (u : ℕ) : Prop where
  after : a.i ≤ u
  before : u ≤ a.t
  level : group u ≤ a.h

theorem Begins.named (h : a.Begins u) {v : ℕ} (hv : u ≤ v) (ht : v ≤ a.t) :
    a.listed v (group u) :=
  a.path (h.after.trans hv) ht (group_mono (a.scale.large.1.trans_le h.after) hv) h.level

namespace Wired
variable (w : a.Wired p b)
include w

def trail (h : a.Begins u) (hs : S.card ≤ 4) : a.event.Trail u p where
  after := h.after
  before := h.before
  key := a.key u (group u)
  double := w.double _ _ (h.named le_rfl h.before)
  tag v := a.tag v (group u)
  stale := S
  small := hs
  separates v hv ht d hd ht' j k he := by
    obtain ⟨rfl,_,he⟩ := w.equal_tags (h.named hv ht) (h.named hd ht') he
    exact ⟨rfl,w.refine _ _ _ h.after hv (h.named le_rfl h.before) (h.named hv ht) _ _ he⟩
  probability v hv ht j _ := w.positive_rate (h.after.trans hv) (h.named hv ht) (group_pos _) j
  addresses x _ v hv ht := by
    change draw (a.key v (group u)) ((a.sample x).table v (group u)) = _
    rw [a.positive x (h.named hv ht) (group_pos _)]
    rfl

variable [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem present_read :
    Reads (κ := fun _ => Bool) (a.exterior a.currentSlot) a.event.test := by
  intro x y he
  have h : (a.sample x).Agrees (a.sample y) a.t a.h := by
    refine ⟨w.ext_word _ _ _ he,w.ext_Z _ _ _ he,rfl,?_,?_⟩
    · intro v hv
      funext k
      exact w.ext_column (fun h => hv.ne h.1) x y he
    · intro k hk
      exact w.ext_column (fun h => hk.ne h.2) x y he
  change (a.sample x).compiled a.J a.i (a.A a.i) (a.target x) a.t a.h =
    (a.sample y).compiled a.J a.i (a.A a.i) (a.target y) a.t a.h
  rw [w.ext_target _ _ _ he]
  exact h.compiled_eq

def copy (hc : a.CurrentFree old) : a.event.Copy p old where
  tag := a.pin a.t a.h
  injective := w.injective _ _ a.present
  rate := w.current_rate
  exterior := a.exterior a.currentSlot
  reads := w.present_read
  fresh := hc
  privateTrial := private_pin a.present (D := a.currentSlot) ⟨rfl,rfl⟩
  double _ _ := w.double _ _ a.present
  current x _ := a.current x

omit [Fintype ι] in
theorem avoids (h : a.Begins u) (hs : S.card ≤ 4) (hf : a.PrefixFree old (group u) S) :
    Avoids (w.trail h hs).series.slots S old := by
  intro j hj
  apply disjoint_left.mpr
  intro k hk hp
  obtain ⟨v,hv,ht,rfl⟩ := (w.trail h hs).slot hp
  exact hf v (h.after.trans hv) (h.named hv ht) j hj hk

theorem outside (h : a.Begins u) (hs : S.card ≤ 4) :
    Disjoint (a.exterior (suffix u)) (w.trail h hs).series.scope := by
  apply disjoint_left.mpr
  intro k hk hp
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp hp
  obtain ⟨v,hv,ht,rfl⟩ := (w.trail h hs).slot hj
  exact private_pin (h.named hv ht) (D := suffix u) ⟨hv,rfl⟩ (a.key v (group u) j) hk

end Wired
end
end Erdos1183.Near.Schedule.Board
