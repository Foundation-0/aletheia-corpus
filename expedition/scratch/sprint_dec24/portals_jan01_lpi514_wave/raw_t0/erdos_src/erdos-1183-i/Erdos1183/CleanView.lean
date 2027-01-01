import Erdos1183.CleanRun

/-!
An unpromoted row does not query faster labels. Equality of all past
tables at prefix h makes its erasure eligibility and failure at h agree,
even when an earlier hidden edit has changed its actual word.
-/
namespace Erdos1183.Near
open Finset
noncomputable section

variable {s a b h m : ℕ} {q r : State s} {g g' : Step s}
  {L L' : List (Step s)} {z : Word s}

structure Same (h : ℕ) (g g' : Step s) : Prop where
  last : g.last = g'.last
  live : g.live = g'.live
  threshold : g.threshold = g'.threshold
  masks : ∀ j ≤ h, g.masks.through j = g'.masks.through j

def Visible (h b : ℕ) (z : Word s) (q r : State s) : Prop :=
  q.level ≤ b ∧ r.level ≤ b ∧ (b ≤ h → q = r) ∧
    ((h < q.level ∧ h < r.level) ∨
      (q.level ≤ h ∧ q.level = r.level ∧ q.openErrors z = r.openErrors z))

theorem Same.refresh_iff (hg : Same h g g') (hq : q.level ≤ h) (he : q.level = r.level) :
    g.refresh q ↔ g'.refresh r := by
  unfold Step.refresh Step.promotes
  rw [hg.masks _ hq, hg.last, hg.live, hg.threshold, he]

theorem Same.evolve_eq (hg : Same h g g') (h₁ : q.level ≤ h) (h₂ : g.last ≤ h) :
    g.evolve q = g'.evolve q := by
  have he := hg.refresh_iff (r := q) h₁ rfl
  by_cases hr : g.refresh q
  · rw [g.evolve_refresh hr, g'.evolve_refresh (he.mp hr), Step.edit, Step.edit,
      hg.masks _ h₂, hg.last]
  · rw [g.evolve_erase hr, g'.evolve_erase (fun hx => hr (he.mpr hx)), Step.edit, Step.edit,
      hg.masks _ h₂, hg.masks _ h₁, hg.last]

theorem Visible.step (hv : Visible h b z q r) (hg : Same h g g') (hb : b ≤ g.last) :
    Visible h g.last z (g.evolve q) (g'.evolve r) := by
  obtain ⟨hq,hr,he,hvis⟩ := hv
  have hq₁ := hq.trans hb
  have hr₁ := (hr.trans hb).trans_eq hg.last
  have hq₂ := g.level_mono hq₁
  have hr₂ := g'.level_mono hr₁
  refine ⟨hq₂.2, hr₂.2.trans_eq hg.last.symm, ?_, ?_⟩
  · intro hh
    rw [← he (hb.trans hh)]
    exact hg.evolve_eq (hq₁.trans hh) hh
  rcases hvis with ⟨h₀,h₁⟩|⟨h₀,h₁,h₂⟩
  · exact Or.inl ⟨h₀.trans_le hq₂.1, h₁.trans_le hr₂.1⟩
  by_cases hx : g.refresh q
  · rw [g.evolve_refresh hx, g'.evolve_refresh ((hg.refresh_iff h₀ h₁).mp hx)]
    rcases le_or_gt g.last h with hh|hh
    · have her := he (hb.trans hh)
      right
      rw [← her, Step.edit, Step.edit, hg.masks _ hh, hg.last]
      exact ⟨hg.last.symm.le.trans hh,rfl,rfl⟩
    · exact Or.inl ⟨hh,hh.trans_eq hg.last⟩
  · have hx' := fun hy => hx ((hg.refresh_iff h₀ h₁).mpr hy)
    right
    refine ⟨?_,?_,?_⟩
    · rw [g.evolve_erase hx]
      exact h₀
    · rw [g.evolve_erase hx, g'.evolve_erase hx']
      exact h₁
    · rw [g.erase_errors hx hq₁, g'.erase_errors hx' hr₁, hg.masks _ h₀, h₁, h₂]

theorem run_visible (hv : Visible h b z q r) (ho : ordered b L)
    (hg : List.Forall₂ (Same h) L L') :
    ∃ c, Visible h c z (run q L) (run r L') := by
  induction hg generalizing b q r with
  | nil => exact ⟨b,hv⟩
  | cons h hd ih => exact ih (hv.step h ho.1) ho.2

def eraseFailure (h m : ℕ) (z : Word s) (g : Step s) (q : State s) :=
  q.level = h ∧ ¬ g.refresh q ∧ ¬(g.evolve q).Good z m

theorem Visible.erase_iff (hv : Visible h b z q r) (hg : Same h g g') (h₀ : h ≤ g.last) :
    eraseFailure h m z g q ↔ eraseFailure h m z g' r := by
  unfold eraseFailure
  rcases hv.2.2.2 with ⟨h₁,h₂⟩|⟨h₁,h₂,h₃⟩
  · simp [ne_of_gt h₁,ne_of_gt h₂]
  have h₄ := h₁.trans h₀
  have h₅ := h₂.symm.le.trans (h₄.trans_eq hg.last)
  have hh : g.masks.through q.level = g'.masks.through r.level := by
    rw [hg.masks _ h₁,h₂]
  rw [Step.erase_projection h₂ h₄ h₅ h₃ hg.last hg.live hg.threshold hh,h₂]

theorem erase_reads_prefix (ho : ordered q.level L) (hl : List.Forall₂ (Same h) L L')
    (hg : Same h g g') (h₀ : h ≤ g.last) :
    eraseFailure h m z g (run q L) ↔ eraseFailure h m z g' (run q L') := by
  have hv : Visible h q.level z q q := by
    refine ⟨le_rfl,le_rfl,fun _ => rfl,?_⟩
    rcases le_or_gt q.level h with hh|hh
    · exact Or.inr ⟨hh,rfl,rfl⟩
    · exact Or.inl ⟨hh,hh⟩
  obtain ⟨_,hvis⟩ := run_visible hv ho hl
  exact hvis.erase_iff hg h₀

end
end Erdos1183.Near
