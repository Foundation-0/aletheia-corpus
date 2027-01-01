import Erdos1183.CleanQueries

/-!
Separate seed-only observations from the current ordinary bank. A
new track names one supermask. A carried track names its old masked
table and the current open-W bits. These fields never involve a
current-round ordinary trial.
-/
namespace Erdos1183.Near.Schedule.Track
open Finset Law
open scoped Classical
noncomputable section

variable {α ι : Type*} {κ : ℕ → ℕ → Type*} {U : Finset Slot}
  {J : ℕ} {r : Track α κ} {w : Store α κ U}
  {b : Board r.length ι κ} {x : ι → Bool}

structure Displays (r : Track α κ) (J : ℕ) (z : α) (b : Board r.length ι κ)
    (x : ι → Bool) : Prop where
  word : r.word z = (b.sample x).word
  target : r.target z = b.target x
  fresh : J ≤ r.height → ∀ u, b.listed u 0 → ∀ j,
    j ∈ r.Z z ↔ b.opening x u (b.key u 0 j) = true
  old : ∀ u l, u < J → b.listed u l → ∀ j,
    r.history z u l (b.key u l j) = b.column x u l (b.key u l j)
  openW : r.height < J → ∀ u, J ≤ u → b.listed u 0 → ∀ j,
    r.openW z u (b.key u 0 j) = b.opening x u (b.key u 0 j)

structure Draws (r : Track α κ) (J : ℕ) (w : Store α κ U) (b : Board r.length ι κ)
    (x : ι → Bool) : Prop where
  key : r.key w.1 = b.key
  height : r.height = b.i
  start : J ≤ b.t
  birth : J ≤ r.height → J = b.J
  outside : ∀ u l, u < J → (u,l) ∉ U
  table : ∀ u l, J ≤ u → b.listed u l → (u,l) ∈ U ∧
    ∀ j, unwrap w.2 u l (b.key u l j) = x (b.tag u l j)

variable (q : r.Displays J w.1 b x) (d : r.Draws J w b x)

include q d

theorem Displays.cover (he : b.i = b.t) : (r.seen J w).Z = b.cover x := by
  have hi := d.start.trans_eq (d.height.trans he).symm
  have hl : b.listed b.i 0 := b.initial 0 (Nat.zero_le _) he
  ext j
  simpa [seen,admission,not_lt.mpr hi,Board.cover,he,draw] using q.fresh hi _ hl j

theorem Displays.pin {u l : ℕ} (hl : b.listed u l) (hp : 0 < l) (j : Fin r.length) :
    (r.seen J w).table u l ((r.seen J w).key u l j) = (b.sample x).table u l (b.key u l j) := by
  change r.column J w u l (r.key w.1 u l j) = _
  rw [d.key,column]
  by_cases hu : J ≤ u
  · obtain ⟨hm,hx⟩ := d.table _ _ hu hl
    rw [ite_eq_left hm,b.positive x hl hp]
    cases l with
    | zero => omega
    | succ l => exact hx j
  have hn := lt_of_not_ge hu
  rw [ite_eq_right (d.outside _ _ hn)]
  exact q.old _ _ hn hl j

end
end Erdos1183.Near.Schedule.Track
