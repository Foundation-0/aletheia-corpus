import Erdos1183.CleanRaises
import Erdos1183.CleanTrail

/-!
Charge a later promoted-prefix failure at the first activating last
trial. The only activation requirement is a sufficiently large
preceding mask. Its actual comparison need not have succeeded.
-/
namespace Erdos1183.Near.Schedule.Event
open Finset Law
open scoped Classical
noncomputable section

variable {s d : ℕ} {ι : Type*} [DecidableEq ι] {κ : ℕ → ℕ → Type*}
  {r : Event s ι κ} {bank : Bank ι} {old : Finset ι} {f : (ι → Bool) → ℝ}

def previous (r : Event s ι κ) (d : ℕ) (x : ι → Bool) :=
  (r.sample x).incoming r.J r.i r.R d

def riseMask (r : Event s ι κ) (d : ℕ) (x : ι → Bool) :=
  ((r.sample x).masks (r.height d)).through (group r.i)

structure AtRise (r : Event s ι κ) (d : ℕ) (bank : Bank ι) (old : Finset ι) where
  trail : r.Trail (r.height d) bank
  ext : Finset ι
  prev : Avoids trail.series.slots trail.stale old
  outside : Disjoint ext trail.series.scope
  word : Reads (κ := fun _ => Bool) ext (fun x => (r.previous d x).word)
  target : Reads (κ := fun _ => Bool) ext r.target
  mask : Reads (κ := fun _ => Bool) ext (r.riseMask d)

namespace AtRise
variable (a : r.AtRise d bank old)

theorem slips (ha : r.actual) (hd : d < r.age) {x : ι → Bool} (hx : x ∈ r.activated d) :
    trigger r.R r.i ≤ (r.riseMask d x).card ∧
    a.trail.series.slips x (r.previous d x).word (r.target x) (r.riseMask d x)
      (quotaErrors r.R r.i) := by
  have he := r.activation_live hx
  have hw : ((r.sample x).later r.i r.R d).last ≤
      ((r.sample x).incoming r.J r.i r.R d).level+1 := by
    rw [hx.2.1]
    exact he.2.le
  have ho : ordered (group (r.height d))
      ((r.sample x).span r.i r.R (r.height d+1) (r.t-r.height d)) :=
    (r.sample x).span_order (Nat.succ_pos _)
      (group_mono (r.scale.large.1.trans_le (r.height_ge d)) (Nat.le_succ _))
  have hf := (r.status ha hx.1).2
  rw [r.following hd] at hf
  have h := Series.promotion hx.2.2 hw ho (a.trail.tracks hx.1)
    (a.trail.addresses x hx.1 (r.height d) le_rfl (r.height_le hd)) hf
  rw [hx.2.1] at h
  exact h

include a in
theorem price [Fintype ι] (ha : r.actual) (hd : d < r.age)
    (he : (r.activated d).Nonempty)
    (hf : Reads (κ := fun _ => Bool) old f) (hn : ∀ x, 0 ≤ f x) :
    bank.law.E (fun x => f x * ind (r.activated d) x) ≤
      Real.exp (-extraLoss r.R r.i) * bank.law.E f := by
  obtain ⟨x,hx⟩ := he
  have hl := (r.activation_live hx).1
  have hm : (quotaErrors r.R r.i:ℝ) ≤ promotionCredit r.R (r.height d) / 2 := by
    have he := promotion_fits (d := 0) r.scale.large.sixteen (r.height_ge d) hl r.scale.pos.le
    rw [allowance_zero] at he
    exact he
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (r.scale.extra_now hl) (bank.law.E_nn hn))
  refine a.trail.valid.repeated hm hf hn a.prev a.word a.target a.mask a.outside ?_
    (fun y hy => (a.slips ha hd hy).2)
  intro y hy
  have hs := (a.slips ha hd hy).1
  have ht := a.trail.small
  refine Or.inl ((promotion_credit (r.height_ge d) r.scale.root).trans ?_)
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (show
    trigger r.R r.i - 4 ≤ (r.riseMask d y).card - a.trail.stale.card by omega))
      (by positivity)

end AtRise
end
end Erdos1183.Near.Schedule.Event
