import Erdos1183.CleanEventLive
import Erdos1183.CleanProtect

/-!
A fresh literal has private fair signs outside two old sites. Late
positions may be erased only if both an old admission and all of its
designated private bits hold. Their cost stays symbolic until every
fresh site in the entire tuple has been specified.
-/
namespace Erdos1183.Near.Schedule.Event
open Finset Law
open scoped Classical
noncomputable section

variable {s : ℕ} {ι : Type*} [DecidableEq ι] {κ : ℕ → ℕ → Type*}
  {r : Event s ι κ} {bank : Bank ι} {old : Finset ι} {f : (ι → Bool) → ℝ}

def basePrice (s : ℕ) (R : ℝ) := (1/2:ℝ)^s * Real.exp (R/256)

structure Actual (r : Event s ι κ) (bank : Bank ι) (old : Finset ι) where
  active : r.actual
  sign : Fresh s ι
  fresh : sign.Valid bank 2
  ext : Finset ι
  away : Disjoint old sign.scope
  privateSign : Disjoint ext sign.scope
  base : (ι → Bool) → Word s
  split : ∀ x ∈ r.bad, (r.original x).initial.word = flip (base x) (draw sign.key x)
  word : Reads (κ := fun _ => Bool) ext (fun x => projected r.h (base x) (r.moves x))
  target : Reads (κ := fun _ => Bool) ext r.target
  outsideRead : Reads (κ := fun _ => Bool) ext (fun x => outside (group r.i) (r.moves x))
  path : Fin s → ℕ → Finset ι
  openY : Fin s → ℕ → Prop
  sep : Separate (univ \ sign.stale) (fun j => r.times.biUnion (path j))
  privatePath : Avoids (fun j => r.times.biUnion (path j)) sign.stale old
  pathExt : openSlots (fun j => r.times.biUnion (path j)) sign.stale ⊆ ext
  permission : ∀ x ∈ r.bad, ∀ j ∉ sign.stale, ∀ t ∈ r.times,
    j ∈ ((r.sample x).masks t).through (group r.i) →
      openY j t ∧ x ∈ passes (path j t)

namespace Actual
variable (a : r.Actual bank old)

def fee (j : Fin s) :=
  ∑ t ∈ r.times, if a.openY j t then (∏ k ∈ a.path j t, (bank k).1) else 0

def residual := ∏ j ∈ univ \ a.sign.stale, (1 + a.fee j)

theorem fee_nn (j : Fin s) : 0 ≤ a.fee j := by
  apply sum_nonneg
  intro t _
  split
  · exact prod_nonneg fun k _ => (bank k).2.1
  exact le_rfl

theorem residual_nn : 0 ≤ a.residual :=
  prod_nonneg (fun j _ => add_nonneg zero_le_one (a.fee_nn j))

theorem price [Fintype ι] (hf : Reads (κ := fun _ => Bool) old f)
    (hn : ∀ x, 0 ≤ f x) :
    bank.law.E (fun x => f x * ind r.bad x) ≤
      basePrice s r.R * a.residual * bank.law.E f := by
  let H := fun j => potential r.times (a.openY j) (a.path j)
  have he : ∀ x ∈ r.bad, liveCost (r.moves x) ≤ Schedule.live r.i * trigger r.R r.i ∧
      (lateUnion (group r.i) (r.moves x) \ a.sign.stale) ⊆
        select (univ \ a.sign.stale) H x := by
    intro x hx
    refine ⟨r.live_cost x,?_⟩
    intro j hj
    obtain ⟨hh,hs⟩ := mem_sdiff.mp hj
    obtain ⟨t,ht,hm⟩ := r.late hh
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hs⟩,t,ht,a.permission x hx j hs t ht hm⟩
  have h := a.fresh.protect (sizeBound_one _) r.scale.size hf hn a.away
    a.word a.target a.outsideRead a.privateSign a.privatePath a.pathExt
    (fun j _ => potential_reads r.times (a.openY j) (a.path j)) a.sep
    (fun j _ => potential_price bank r.times (a.openY j) (a.path j)) he
    (m := quotaErrors r.R r.i) (by
      intro x hx
      refine ⟨r.order x,r.live x,?_⟩
      rw [← a.split x hx]
      exact ⟨(r.status a.active hx).1.le,(r.status a.active hx).2⟩)
  rw [mul_assoc (basePrice s r.R)]
  exact h.trans (mul_le_mul_of_nonneg_right (r.scale.actual_fee le_rfl le_rfl)
    (mul_nonneg a.residual_nn (bank.law.E_nn hn)))

end Actual
end
end Erdos1183.Near.Schedule.Event
