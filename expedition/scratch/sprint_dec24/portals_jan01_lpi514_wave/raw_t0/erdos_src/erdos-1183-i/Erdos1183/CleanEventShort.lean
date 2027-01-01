import Erdos1183.CleanThrough
import Erdos1183.CleanCredits

/-!
The fresh first-shortage estimate on an actual failed opening event.
The whole fast channel may be paid for even when no fast anchor has
been observed at the current slot.
-/
namespace Erdos1183.Near.Schedule.Event
open Finset Law
open scoped Classical
noncomputable section

variable {s : ℕ} {ι : Type*} [DecidableEq ι] {κ : ℕ → ℕ → Type*}
  {r : Event s ι κ} {bank : Bank ι} {old : Finset ι} {f : (ι → Bool) → ℝ}

def coveredZ (r : Event s ι κ) :=
  {x | quota r.J r.i s r.R 0 ≤ (r.sample x).Z.card}

structure Short (r : Event s ι κ) (bank : Bank ι) (old : Finset ι) where
  early : ¬r.actual
  sign : Fresh s ι
  fresh : sign.Valid bank 2
  path : Through r.J r.i r.h r.R r.sample bank sign.stale
  prev : Finset ι
  ext : Finset ι
  away : Disjoint old sign.scope
  privateSign : Disjoint ext sign.scope
  privatePath : Avoids path.slots sign.stale old
  afterZ : Avoids path.slots sign.stale prev
  visible : Reads (κ := fun _ => Bool) prev (fun x => (r.sample x).Z)
  base : (ι → Bool) → Word s
  split : ∀ x ∈ r.bad, (r.original x).word = flip (base x) (draw sign.key x)
  word : Reads (κ := fun _ => Bool) ext base
  target : Reads (κ := fun _ => Bool) ext r.target
  entering : Reads (κ := fun _ => Bool) ext (fun x => x ∈ r.coveredZ)
  mask : Reads (κ := fun _ => Bool) ext (fun x => (r.original x).mask (r.h+1))

theorem Short.price [Fintype ι] (a : r.Short bank old)
    (hf : Reads (κ := fun _ => Bool) old f) (hn : ∀ x, 0 ≤ f x) :
    bank.law.E (fun x => f x * ind r.bad x) ≤
      (1/2:ℝ)^s * Real.exp (-coarseLoss r.R r.i) * bank.law.E f := by
  have v := r.scale
  have he := r.lower.eq_or_lt.resolve_right (fun ht => a.early (Or.inl ht))
  have hh : r.h < group r.i := lt_of_le_of_ne (by rw [he]; exact r.slot)
    (fun he => a.early (Or.inr he))
  let M := mean r.J r.i s r.R (r.h+1)
  have hs : ∀ x ∈ r.bad, x ∈ r.coveredZ ∧
      ((r.original x).mask (r.h+1)).card < quota r.J r.i s r.R (r.h+1) :=
    fun _ hx => ⟨(r.short a.early hx).2.1,(r.short a.early hx).2.2.1⟩
  have hb : ∀ x ∈ r.bad,
      (errors (flip (a.base x) (draw a.sign.key x)) (r.target x) \
        (r.original x).mask (r.h+1)).card ≤ excess r.R r.i := by
    intro x hx
    rw [← a.split x hx]
    exact (r.short a.early hx).2.2.2
  have hu : ∀ x ∈ r.coveredZ, cumulativeMean M ≤
      (((r.sample x).Z \ a.sign.stale).card:ℝ) * (density r.R r.i r.h / Zrate r.J) := by
    intro x hx
    refine (v.fresh_mean (c := (r.sample x).Z.card) hx a.fresh.small r.h).trans ?_
    have hp : 0 ≤ density r.R r.i r.h :=
      (final_pos v.large.1 (show 0 < r.R from v.pos)).le.trans
        (final_le v.large.sixteen v.pos.le _)
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le_iff_le_add.mpr cut_cost))
      (div_nonneg hp (Zrate_pos _).le)
  have hm : ∀ x ∈ r.coveredZ, select ((r.sample x).Z \ a.sign.stale)
      (fun j => passes (a.path.slots j)) x ⊆ (r.original x).mask (r.h+1) := by
    intro x _ j hj
    obtain ⟨hi,hp⟩ := mem_filter.mp hj
    exact (a.path.admitted x (mem_sdiff.mp hi).2).mpr ⟨(mem_sdiff.mp hi).1,hp⟩
  have h := a.fresh.cumulative (sizeBound_one _) v.size hf hn a.away
    a.word a.target a.mask a.privateSign a.entering hs hb a.visible a.privatePath a.afterZ
    (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num) (v.fresh_drop hh)
    a.path.sep (fun j hj => (a.path.product v.large.sixteen hh.le j hj).ge) hu hm
  rw [← mul_assoc] at h
  rw [coarseLoss,← neg_div]
  exact h.trans (mul_le_mul_of_nonneg_right
    ((v.cumulative_fee hh).trans (v.short_origin (r.h+1))) (bank.law.E_nn hn))

end
end Erdos1183.Near.Schedule.Event
