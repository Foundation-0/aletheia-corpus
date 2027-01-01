import Erdos1183.TerminalPlan

/-! Restricting the ambient poset preserves the word-side inputs.
Only the induced order and the weights of retained items matter. -/

namespace Erdos1183.Terminal.Run
open Finset Giant
open scoped Classical
noncomputable section

variable {α β : Type*} [PartialOrder α] [PartialOrder β] [Fintype α] [Fintype β]
variable [DecidableEq α] [DecidableEq β]
variable {wt : α → ℕ} {cw : β → ℕ} {f : α → β} {I Y : Finset α}
variable {S : Finset ℕ} {σ : Scope} {R : Plan} {v : RunRow} {K : ℕ}

structure Preserves (wt : α → ℕ) (cw : β → ℕ) (f : α → β) : Prop where
  order : ∀ x y, f x ≤ f y ↔ x ≤ y
  same : ∀ x, cw (f x) = wt x

namespace Preserves
variable (h : Preserves wt cw f)
include h

omit [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] in
theorem injective : Function.Injective f := by
  intro x y he
  exact le_antisymm ((h.order _ _).mp he.le) ((h.order _ _).mp he.ge)

omit [Fintype α] [Fintype β] [DecidableEq α] in
theorem sets : Function.Injective (Finset.image f) := by
  have hi (A : Finset α) (x : α) : f x ∈ A.image f ↔ x ∈ A := by
    rw [mem_image]
    exact ⟨fun ⟨y,hy,he⟩ => h.injective he ▸ hy, fun hx => ⟨x,hx,rfl⟩⟩
  intro A B he
  ext x
  rw [← hi A,he,hi]

omit [Fintype α] [Fintype β] [DecidableEq α] in
theorem total (X : Finset α) : weight cw (X.image f) = weight wt X := by
  rw [weight,sum_image h.injective.injOn]
  exact sum_congr rfl (fun x _ => h.same x)

omit [Fintype α] [Fintype β] [DecidableEq α] in
theorem anti (hi : Anti I) : Anti (I.image f) := by
  intro x y hx hy hxy
  obtain ⟨x,h₁,rfl⟩ := mem_image.mp hx
  obtain ⟨y,h₂,rfl⟩ := mem_image.mp hy
  exact congrArg _ (hi h₁ h₂ ((h.order _ _).mp hxy))

omit [Fintype α] [Fintype β] [DecidableEq α] in
theorem apart (hi : Apart I Y) : Apart (I.image f) (Y.image f) := by
  intro x y hx hy hxy
  obtain ⟨x,h₁,rfl⟩ := mem_image.mp hx
  obtain ⟨y,h₂,rfl⟩ := mem_image.mp hy
  exact hi h₁ h₂ (hxy.imp (h.order _ _).mp (h.order _ _).mp)

theorem trace (hi : I ∈ Tree.traces Y) : I.image f ∈ Tree.traces (Y.image f) := by
  obtain ⟨hs,hi⟩ := Tree.mem_traces.mp hi
  refine Tree.mem_traces.mpr ⟨image_mono _ hs,?_⟩
  intro x y hx hy hxy
  obtain ⟨x,h₁,rfl⟩ := mem_image.mp hx
  obtain ⟨y,h₂,rfl⟩ := mem_image.mp hy
  exact mem_image_of_mem _ (hi h₁ h₂ ((h.order _ _).mp hxy))

theorem starts (hs : AllStarts S wt Y v) : AllStarts S cw (Y.image f) v := by
  intro Z hz
  obtain ⟨hsub,hz⟩ := Tree.mem_traces.mp hz
  let V := Y.filter (fun x => f x ∈ Z)
  have hv : V ∈ Tree.traces Y := by
    refine Tree.mem_traces.mpr ⟨filter_subset _ _,?_⟩
    intro x y hx hy hxy
    exact mem_filter.mpr ⟨hx,hz (mem_image_of_mem _ hx) (mem_filter.mp hy).2
      ((h.order _ _).mpr hxy)⟩
  have he : V.image f = Z := by
    refine Subset.antisymm ?_ ?_
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact (mem_filter.mp hx).2
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp (hsub hy)
      exact mem_image_of_mem _ (mem_filter.mpr ⟨hx,hy⟩)
  rw [← he,h.total]
  exact hs _ hv

theorem ranks (hr : LightCap cw (Y.image f) K) : LightCap wt Y K := by
  intro j
  let L := rankFamily (inducedWeight wt Y) j
  let g := fun X : Finset ↥Y => (Tree.extend X).image f
  have hi : Function.Injective g := by
    intro X Z he
    simpa using congrArg (Tree.restrict Y) (h.sets he)
  have hm (X) (hx : X ∈ L) : g X ∈ Tree.traces (Y.image f) ∧ weight cw (g X) = j := by
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    exact ⟨h.trace (Tree.extend_ideal (mem_ideals.mp hx)),
      (h.total _).trans ((Tree.extend_weight wt X).trans he)⟩
  change L.card ≤ _
  rw [← card_image_of_injective L hi]
  have hsub : L.image g ⊆ Tree.traces (Y.image f) := by
    intro Z hz
    obtain ⟨X,hx,rfl⟩ := mem_image.mp hz
    exact (hm _ hx).1
  have hh : ∀ Z ∈ L.image g, weight cw Z ∈ ({j} : Finset ℕ) := by
    intro Z hz
    obtain ⟨X,hx,rfl⟩ := mem_image.mp hz
    exact mem_singleton.mpr (hm _ hx).2
  simpa using hr.records hsub hh

theorem inputs (hi : R.Inputs σ cw S) : R.Inputs σ wt S where
  pos := fun x => (hi.pos (f x)).trans_eq (h.same x)
  anti := by
    intro e he X hx hsize W hw hwa hxc
    have hx' : Flat cw e (X.image f) := by
      refine ⟨?_,h.anti (fun _ _ hx' hy hxy => hx.anti hx' hy hxy)⟩
      intro y hy
      obtain ⟨x,hx',rfl⟩ := mem_image.mp hy
      exact (h.same x).trans (hx.equal _ hx')
    have hw' : W.image f ⊆ incompatible cw e R.Q R.h := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      rw [mem_incompatible,h.same]
      exact mem_incompatible.mp (hw hx)
    rw [← card_image_of_injective W h.injective]
    exact hi.anti _ he _ hx' (by rwa [card_image_of_injective X h.injective]) _
      hw' (h.anti hwa) (h.apart hxc)
  single := by
    intro Y v hv hy hs
    obtain ⟨hr,hc⟩ := hi.single _ v hv (by rwa [h.total]) (h.starts hs)
    rw [h.total] at hc
    have hsub : (Tree.traces Y).image (Finset.image f) ⊆ Tree.traces (Y.image f) :=
      image_subset_iff.mpr (fun _ hx => h.trace hx)
    have hh := card_le_card hsub
    rw [card_image_of_injective _ h.sets] at hh
    exact ⟨h.ranks hr,(Nat.mul_le_mul_right _ hh).trans hc⟩

end Preserves
end
end Erdos1183.Terminal.Run
