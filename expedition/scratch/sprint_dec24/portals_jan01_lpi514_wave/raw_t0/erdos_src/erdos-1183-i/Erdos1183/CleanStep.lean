import Erdos1183.CleanMasks

/-!
Only a live transition with enough preceding support promotes to a
larger fast prefix. A same-prefix test always reads the actual output.
An erasure can be checked using only the earlier prefix.
-/
namespace Erdos1183.Near
open Finset
open scoped Classical
noncomputable section

structure Step (s : ℕ) where
  last : ℕ
  live : Bool
  threshold : ℕ
  masks : Masks s

namespace Step

variable {s m n a : ℕ} {q : State s} {z : Word s} {g : Step s}

def promotes (g : Step s) (q : State s) :=
  q.level < g.last ∧ g.live = true ∧ g.threshold ≤ (g.masks.through q.level).card

def refresh (g : Step s) (q : State s) := q.level = g.last ∨ g.promotes q

def edit (g : Step s) := g.masks.through g.last

def evolve (g : Step s) (q : State s) : State s :=
  let out := flip q.word g.edit
  if g.refresh q then State.clear out g.last
  else ⟨out, q.ignored ∪ g.masks.through q.level, q.level⟩

theorem evolve_word (g : Step s) (q : State s) :
    (g.evolve q).word = flip q.word g.edit := by
  unfold evolve
  split <;> rfl

theorem evolve_refresh (h : g.refresh q) :
    g.evolve q = State.clear (flip q.word g.edit) g.last := by
  simp [evolve,h]

theorem evolve_erase (h : ¬ g.refresh q) :
    g.evolve q = ⟨flip q.word g.edit, q.ignored ∪ g.masks.through q.level, q.level⟩ := by
  simp [evolve,h]

theorem level_mono (h : q.level ≤ g.last) :
    q.level ≤ (g.evolve q).level ∧ (g.evolve q).level ≤ g.last := by
  by_cases hr : g.refresh q
  · rw [evolve_refresh hr]
    exact ⟨h,le_rfl⟩
  · rw [evolve_erase hr]
    exact ⟨le_rfl,h⟩

theorem short_if_live (h : ¬g.refresh q) (h₀ : q.level ≤ g.last) (hl : g.live = true) :
    (g.masks.through q.level).card < g.threshold := by
  exact lt_of_not_ge (fun he => h (Or.inr ⟨lt_of_le_of_ne h₀ (fun e => h (Or.inl e)),hl,he⟩))

theorem promoted_support (h : g.promotes q) (h₀ : g.last ≤ q.level+1) :
    g.threshold ≤ (g.masks.through (g.last-1)).card := by
  have h₁ := h.1
  rw [show g.last-1 = q.level by omega]
  exact h.2.2

theorem erase_errors (h : ¬g.refresh q) (h₀ : q.level ≤ g.last) (z : Word s) :
    (g.evolve q).openErrors z = q.openErrors z \ g.masks.through q.level := by
  rw [evolve_erase h, State.openErrors, State.openErrors]
  change errors (flip q.word g.edit) z \ (q.ignored ∪ g.masks.through q.level) = _
  have hsub : g.edit ⊆ q.ignored ∪ g.masks.through q.level :=
    Subset.trans (g.masks.nested h₀) subset_union_right
  rw [errors_off _ _ hsub]
  ext x
  simp only [mem_sdiff, mem_union]
  tauto

theorem erase_good (h : ¬g.refresh q) (h₀ : q.level ≤ g.last) :
    (g.evolve q).Good z m ↔ m < (q.openErrors z \ g.masks.through q.level).card := by
  rw [State.Good, erase_errors h h₀]

/-- The subset certificate holds even when an earlier erasure is cleared. -/
theorem survivors (h₀ : q.level ≤ g.last) (z : Word s) :
    q.openErrors z \ g.masks.through q.level ⊆ (g.evolve q).openErrors z := by
  by_cases h : g.refresh q
  · rw [evolve_refresh h, State.clear_errors]
    intro i hi
    obtain ⟨hi,ho⟩ := mem_sdiff.mp hi
    have hs : i ∉ g.edit := fun h => ho (g.masks.nested h₀ h)
    rw [mem_errors, flip_off hs]
    exact mem_errors.mp (mem_sdiff.mp hi).1
  · rw [erase_errors h h₀]

theorem off_gate (h₀ : q.level ≤ g.last) (ha : a ≤ q.level) (hp : 0 < a)
    (z : Word s) : q.openErrors z \ g.masks.trial a ⊆ (g.evolve q).openErrors z := by
  apply Subset.trans _ (survivors h₀ z)
  intro i hi
  obtain ⟨hz,ht⟩ := mem_sdiff.mp hi
  exact mem_sdiff.mpr ⟨hz,fun hm => ht (g.masks.hit hp ha hm)⟩

theorem failure_forces_hits (h₀ : q.level ≤ g.last) (ha : a ≤ q.level) (hp : 0 < a)
    (hf : ¬(g.evolve q).Good z m) {I : Sites s} (hi : I ⊆ q.openErrors z) :
    I.card ≤ m + (I ∩ g.masks.trial a).card := by
  have he : ((g.evolve q).openErrors z).card ≤ m := Nat.le_of_not_gt hf
  have hsub : I \ g.masks.trial a ⊆ q.openErrors z \ g.masks.trial a := by
    intro i h
    exact mem_sdiff.mpr ⟨hi (mem_sdiff.mp h).1, (mem_sdiff.mp h).2⟩
  exact cut_cost_right.trans (Nat.add_le_add_right
    ((card_le_card (Subset.trans hsub (off_gate h₀ ha hp z))).trans he) _)

theorem current_witness (h₀ : q.level ≤ g.last) (hp : 0 < q.level)
    (hprev : q.Good z n) :
    ∃ I ⊆ q.openErrors z, I.card = n+1 ∧
      (¬(g.evolve q).Good z m → n+1 ≤ m + (I ∩ g.masks.trial q.level).card) := by
  obtain ⟨I,hi,hcard⟩ := exists_subset_card_eq (s := q.openErrors z) (n := n+1) hprev
  exact ⟨I,hi,hcard,fun hb => hcard.symm.le.trans (failure_forces_hits h₀ le_rfl hp hb hi)⟩

/-- A failure at an erasing gate is invariant under changes to the
unseen suffix. The actual word need only agree on previously visible sites. -/
theorem erase_projection {q' : State s} {g' : Step s}
    (hl : q.level = q'.level) (h₁ : q.level ≤ g.last) (h₂ : q'.level ≤ g'.last)
    (he : q.openErrors z = q'.openErrors z) (hf : g.last = g'.last)
    (hv : g.live = g'.live) (ht : g.threshold = g'.threshold)
    (hm : g.masks.through q.level = g'.masks.through q'.level) :
    (¬g.refresh q ∧ ¬(g.evolve q).Good z m) ↔
    (¬g'.refresh q' ∧ ¬(g'.evolve q').Good z m) := by
  have hr : g.refresh q ↔ g'.refresh q' := by
    unfold refresh promotes
    rw [hm,hf,hv,ht,hl]
  by_cases h : g.refresh q
  · simp [h,hr.mp h]
  · have h' : ¬g'.refresh q' := fun hx => h (hr.mpr hx)
    rw [erase_good h h₁, erase_good h' h₂, he, hm, hr]

end Step
end
end Erdos1183.Near
