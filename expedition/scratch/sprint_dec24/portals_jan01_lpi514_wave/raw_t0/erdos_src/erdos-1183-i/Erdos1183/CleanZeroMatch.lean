import Erdos1183.CleanBareMatch

/-!
Move each visible supermask into the W trial when the current
height is later than admission. Only the resulting intersection
and the positive ordinary levels are then compared.
-/
namespace Erdos1183.Near.Schedule
open Finset Law
open scoped Classical
noncomputable section

variable {α ι : Type*} {κ : ℕ → ℕ → Type*} {U : Finset Slot}
  {J : ℕ} {r : Track α κ} {w : Store α κ U}
  {b : Board r.length ι κ} {x : ι → Bool}

theorem Epoch.base_iff {s : ℕ} (p : Epoch s κ) (u : ℕ) (j : Fin s) :
    j ∈ (p.masks u).through 0 ↔ j ∈ p.Z ∧ p.table u 0 (p.key u 0 j) = true := by
  simp [Epoch.masks,draw]

theorem Epoch.through_of_zero {s : ℕ} (p : Epoch s κ) (u l : ℕ) (j : Fin s) :
    j ∈ (p.masks u).through l ↔ j ∈ (p.masks u).through 0 ∧
      ∀ m, 0 < m → m ≤ l → p.table u m (p.key u m j) = true := by
  rw [p.through_iff,p.base_iff]
  constructor
  · exact fun h => ⟨⟨h.1,h.2 _ (Nat.zero_le _)⟩,fun m _ => h.2 m⟩
  rintro ⟨⟨hz,hw⟩,hp⟩
  refine ⟨hz,?_⟩
  rintro (_|m) hm
  · exact hw
  exact hp _ (Nat.succ_pos _) hm

namespace Track

variable {u l : ℕ} (q : r.Displays J w.1 b x) (d : r.Draws J w b x)

include q d

theorem Displays.zero (hl : b.listed u 0) (j : Fin r.length) :
    j ∈ ((r.seen J w).masks u).through 0 ↔ j ∈ ((b.sample x).masks u).through 0 := by
  rw [Epoch.base_iff,Epoch.base_iff]
  change (j ∈ r.admission J w.1 ∧ r.column J w u 0 (r.key w.1 u 0 j) = true) ↔
    (j ∈ b.cover x ∧ b.column x u 0 (b.key u 0 j) = true)
  rw [d.key,column]
  by_cases hi : J ≤ r.height
  · have hu : J ≤ u := (d.birth hi).trans_le hl.1
    obtain ⟨hm,hx⟩ := d.table _ _ hu hl
    simp only [ite_eq_left hm,renew,ite_eq_right (not_lt.mpr hi),hx j]
    by_cases he : b.i = b.t
    · have he' : r.admission J w.1 = b.cover x := q.cover d he
      simp only [he',Board.column,ite_eq_left hl,ite_eq_left he]
      rfl
    simp [admission,not_lt.mpr hi,q.fresh hi u hl j,Board.column,hl,Board.cover,he,Board.tag]
  have ho := lt_of_not_ge hi
  have he : b.i ≠ b.t := ((d.height.symm.trans_lt ho).trans_le d.start).ne
  by_cases hu : J ≤ u
  · obtain ⟨hm,hx⟩ := d.table _ _ hu hl
    simp only [ite_eq_left hm,renew,ite_eq_left ho]
    simp [admission,ho,q.openW ho _ hu hl j,hx j,Board.column,hl,Board.cover,he,Board.tag]
  have hp := lt_of_not_ge hu
  rw [ite_eq_right (d.outside _ _ hp),q.old _ _ hp hl j]
  simp [admission,ho,Board.cover,he]

theorem Displays.matches : b.Matches (r.seen J w) (r.target w.1) x := by
  refine ⟨q.word,q.target,q.cover d,?_⟩
  intro u l hl
  have hk : ∀ m ≤ l, b.listed u m := fun m hm =>
    ⟨hl.1,hl.2.1,hm.trans hl.2.2.1,hm.trans hl.2.2.2.1,fun h => hm.trans (hl.2.2.2.2 h)⟩
  ext j
  rw [(r.seen J w).through_of_zero,(b.sample x).through_of_zero,q.zero d (hk 0 (Nat.zero_le _)) j]
  refine and_congr_right fun _ => forall_congr' fun m => forall_congr' fun hp =>
    forall_congr' fun hm => ?_
  rw [q.pin d (hk m hm) hp]
  rfl

end Track
end
end Erdos1183.Near.Schedule
