import Erdos1183.CleanPrefixFailure

/-!
At the opening time no columns above the current one have been drawn.
They are absent even if the row already has its full fast label.
-/
namespace Erdos1183.Near.Schedule.Epoch
open Finset
open scoped Classical
noncomputable section

variable {J i h s : ℕ} {R : ℝ} {κ : ℕ → ℕ → Type*}
  {p q : Epoch s κ} {z : Word s}

theorem current_iff (hh : h ≤ group i) (hz : p.Z = q.Z)
    (hw : (p.origin J i R).word = (q.origin J i R).word)
    (hm : ∀ k ≤ h, (p.masks i).through k = (q.masks i).through k) :
    p.Failed J i R z i h ↔ q.Failed J i R z i h := by
  have hc : (p.origin J i R).covered (h+1) ↔ (q.origin J i R).covered (h+1) := by
    have he : ∀ k < h+1, (p.origin J i R).mask k = (q.origin J i R).mask k := by
      intro k hk
      cases k with
      | zero => exact hz
      | succ k => exact hm _ (by omega)
    exact forall_congr' (fun k => forall_congr' (fun hk => by rw [he k hk]; rfl))
  rcases hh.eq_or_lt with rfl|hl
  · have he : p.edit i = q.edit i := hm _ le_rfl
    rw [final_iff,final_iff,hc,hw,he]
  rw [shortage_iff hl,shortage_iff hl,hc,hw,hm h le_rfl]

theorem edits_same {t n : ℕ} (he : ∀ u, t ≤ u → u < t+n → p.edit u = q.edit u)
    (w : Word s) : p.applyEdits t w n = q.applyEdits t w n := by
  induction n generalizing t w with
  | zero => rfl
  | succ n ih =>
    rw [applyEdits,applyEdits,he t le_rfl (by omega)]
    exact ih (fun u hu hl => he u (by omega) (by omega)) _

theorem word_same (hv : J ≤ i) (hw : p.word = q.word)
    (he : ∀ u, J ≤ u → u < i → p.edit u = q.edit u) :
    (p.origin J i R).word = (q.origin J i R).word := by
  change p.applyEdits J p.word (i-J) = q.applyEdits J q.word (i-J)
  rw [hw]
  exact edits_same (fun u hu hl => he u hu (by omega)) _

end
end Erdos1183.Near.Schedule.Epoch
