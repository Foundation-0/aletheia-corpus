import Erdos1183.CleanPredicates
import Erdos1183.CleanPrefix

/-!
For an original or a later event, the observation need contain no
letters beyond the larger of its original and tested prefixes.
-/
namespace Erdos1183.Near.Schedule.Epoch.Prefix
open Finset
open scoped Classical
noncomputable section

variable {J i d s t h H : ℕ} {R : ℝ} {κ : ℕ → ℕ → Type*}
  {p q : Epoch s κ} {z : Word s}

theorem covered (a : p.Prefix q J i H) (v : Scale J i s R)
    (hh : group i ≤ H) (hz : p.Z = q.Z) (hl : h ≤ group i) :
    (p.origin J i R).covered (h+1) ↔ (q.origin J i R).covered (h+1) := by
  have he : ∀ k < h+1, (p.origin J i R).mask k = (q.origin J i R).mask k := by
    intro k hk
    cases k with
    | zero => exact hz
    | succ k => exact a.original_mask v le_rfl hh (by omega)
  exact forall_congr' (fun k => forall_congr' (fun hk => by rw [he k hk]; rfl))

theorem opening_iff (a : p.Prefix q J i H) (v : Scale J i s R)
    (hh : group i ≤ H) (hz : p.Z = q.Z) (hl : h ≤ group i) :
    p.Failed J i R z i h ↔ q.Failed J i R z i h := by
  rcases hl.eq_or_lt with rfl|hl
  · rw [final_iff,final_iff,a.covered v hh hz le_rfl,a.entered v le_rfl hh,
      a.edit v.epoch le_rfl hh]
  rw [shortage_iff hl,shortage_iff hl,a.covered v hh hz hl.le,
    a.entered v le_rfl hh,a.masks i v.epoch le_rfl h (hl.le.trans hh) hl.le]

theorem later_iff (a : p.Prefix q J t h) (v : Scale J i s R)
    (hi : i < t) (hh : group i ≤ h) (hl : h ≤ group t) :
    p.Failed J i R z t h ↔ q.Failed J i R z t h := by
  let d := t-(i+1)
  have hb : i+d ≤ t := by unfold d; omega
  have ht := v.epoch.trans hi.le
  have hv := a.visible v hb hh z
  rw [Failed,Failed,compiled,compiled,ite_eq_right hi.ne,ite_eq_right hi.ne,
    ite_eq_left hi,ite_eq_left hi]
  rcases hl.eq_or_lt with rfl|hl
  · have hw := group_mono (show 0 < i+d by have := v.large.1; omega) hb
    have he := hv.2.2.1 hw
    have hu := hv.1.trans hw
    have hs : Same (group t) (p.step i R t) (q.step i R t) := a.same ht le_rfl le_rfl le_rfl
    have hr := hs.refresh_iff (r := p.incoming J i R d) hu rfl
    unfold d at he hr
    rw [refresh_iff,refresh_iff,← he,hr,a.edit ht le_rfl le_rfl]
  rw [erase_iff hl,erase_iff hl,a.masks t ht le_rfl h le_rfl hl.le]
  rcases hv.2.2.2 with ⟨h₁,h₂⟩|⟨_,he,her⟩
  · unfold d at h₁ h₂
    simp [ne_of_gt h₁,ne_of_gt h₂]
  unfold d at he her
  rw [State.Good,State.Good,he,her]

end
end Erdos1183.Near.Schedule.Epoch.Prefix
