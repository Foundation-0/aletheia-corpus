import Erdos1183.CleanTrail

/-!
A repeated later row with at most four previously read sites at
its original full prefix. Eligibility at all earlier shortages is
retained on the bad event, with no exposure of any future draw.
-/
namespace Erdos1183.Near.Schedule.Event
open Finset Law
open scoped Classical
noncomputable section

variable {s : ℕ} {ι : Type*} [DecidableEq ι] {κ : ℕ → ℕ → Type*}
  {r : Event s ι κ} {bank : Bank ι} {old : Finset ι} {f : (ι → Bool) → ℝ}

structure Original (r : Event s ι κ) (bank : Bank ι) (old : Finset ι) where
  actual : r.actual
  guards : r.guards
  trail : r.Trail r.i bank
  ext : Finset ι
  prev : Avoids trail.series.slots trail.stale old
  outside : Disjoint ext trail.series.scope
  word : Reads (κ := fun _ => Bool) ext (fun x => (r.original x).word)
  target : Reads (κ := fun _ => Bool) ext r.target
  mask : Reads (κ := fun _ => Bool) ext
    (fun x => (r.original x).mask (r.original x).last)

theorem Original.price [Fintype ι] (a : r.Original bank old)
    (hf : Reads (κ := fun _ => Bool) old f) (hn : ∀ x, 0 ≤ f x) :
    bank.law.E (fun x => f x * ind r.bad x) ≤
      Real.exp (-coarseLoss r.R r.i) * bank.law.E f := by
  have hv := a.trail.valid
  rw [← last_gate r.J r.i r.R] at hv
  rw [coarseLoss,← neg_div]
  refine hv.origin (o := r.original) (gs := r.moves)
    r.scale.error_credit hf hn a.prev a.word a.target a.mask a.outside
    a.trail.small r.scale.origin_paid r.scale.excess_credit ?_ ?_
  · exact fun x hx => ⟨le_rfl,le_rfl,a.guards x hx⟩
  · intro x hx
    exact ⟨r.order x,a.trail.tracks hx,
      a.trail.addresses x hx r.i le_rfl r.lower,(r.status a.actual hx).2⟩

end
end Erdos1183.Near.Schedule.Event
