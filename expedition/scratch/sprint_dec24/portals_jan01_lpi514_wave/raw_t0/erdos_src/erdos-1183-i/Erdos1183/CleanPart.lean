import Erdos1183.CleanPaidRows
import Erdos1183.CleanRoles

/-!
Partition a deterministic design by the five roles. All members of
one class have one origin and its sampled rate. The earlier names of
a row can come from any band represented in the same tuple.
-/
namespace Erdos1183.Near.Schedule
open Finset Erdos1183.Row Erdos1183.Word Erdos1183.Word.Layout.Rows
open scoped Classical
noncomputable section

variable {τ Λ F γ β : Type*} {κ : ℕ → ℕ → Type*}
  [DecidableEq Λ] [DecidableEq F]
  {D : Design τ κ Λ F γ} {h : List τ} {i Q : ℕ} {r : Role}
  {T : Finset τ}

structure Part (D : Design τ κ Λ F γ) (h : List τ) (T : Finset τ) (i : ℕ) (r : Role) :
    Prop where
  pos : 0 < i
  active : ∀ x ∈ T, D.active x
  band : ∀ x, ∀ hx : x ∈ T, (D.form x (active x hx)).i = i
  value : ∀ x, ∀ hx : x ∈ T, (D.form x (active x hx)).A i = Growth.budget i
  role : ∀ x, ∀ hx : x ∈ T,
    (D.hits h x (active x hx)).role (D.form x (active x hx)) = r
  signs : ∀ x ∈ h, (D.palette.signs x i).card ≤ rowRoom i
  labels : ∀ l, group i ≤ l → l ≤ group i+1 →
    ∀ x ∈ h, (D.palette.labels x i l).card ≤ rowRoom i

theorem Part.priced (c : Part D h T i r) (x : τ) (hx : x ∈ T) :
    D.price h x =
      (D.hits h x (c.active x hx)).price (D.form x (c.active x hx)) :=
  dite_eq_left (c.active _ hx)

theorem Part.main_room (c : Part D h T i r) (hq : h.length < Q) :
    (D.palette.oldSigns i h).card ≤ inventory i Q :=
  name_room hq c.signs

theorem Part.fast_room (c : Part D h T i r) (hq : h.length < Q)
    {l : ℕ} (lo : group i ≤ l) (hi : l ≤ group i+1) :
    (D.palette.oldLabels i l h).card ≤ inventory i Q :=
  name_room hq (c.labels l lo hi)

variable {U : Layout} {H a e g M n l inc : ℕ} {X Y : τ → ℤ}
  {tag : τ → β} {t : Fin n → ℤ} {z : τ → ℕ × ℕ}

namespace Part

theorem coarse (c : Part D h T i .coarse) (hq : h.length < Q)
    (v : Thresholds U a e i g M Q inc)
    (d : Encoded T U (Growth.channels (group i)) H a e i g M
      (inventory i Q*2^(2*inc)) tag t X Y z)
    (m : τ → Fin n → Λ)
    (ha : ∀ x ∈ T, Align (D.letters x).main (m x))
    (hm : ∀ x ∈ T, ∀ y ∈ T, ∀ u v, m x u = m y v →
      stream (U.V H a i) t X Y x u = stream (U.V H a i) t X Y y v) :
    Paid (D.price h) T (saving i) := by
  refine Paid.coarse (d.repetition c.pos (Growth.valid _) (c.main_room hq) ?_ hm)
    (v.coarse _ d.length.1 d.length.2) ?_
  · intro x hx
    have he := (Hits.paid_coarse (c.role x hx)).1
    rw [Design.hits,c.band x hx] at he
    exact Palette.main_defect (ha _ hx) he
  intro x hx
  have he := (Hits.paid_coarse (c.role x hx)).2
  rw [c.band x hx,c.value x hx] at he
  rw [c.priced x hx]
  exact he

theorem current (c : Part D h T i .current) (hq : h.length < Q)
    (v : Thresholds U a e i g M Q inc)
    (d : Encoded T U (Growth.channels l) H a e i g M
      (inventory i Q*1) tag t X Y z)
    (lo : group i ≤ l) (hi : l ≤ group i+1)
    (lvl : ∀ x, ∀ hx : x ∈ T, (D.form x (c.active x hx)).h = l)
    (m : τ → Fin n → F)
    (ha : ∀ x ∈ T, Align ((D.letters x).fast l) (m x))
    (hm : ∀ x ∈ T, ∀ y ∈ T, ∀ u, m x u = m y u →
      stream (U.W H 0) t X Y x u = stream (U.W H 0) t X Y y u ∧
      (Growth.channels l).literal n (z x) u = (Growth.channels l).literal n (z y) u) :
    Paid (D.price h) T (saving i) := by
  have hd : ∀ x ∈ T, fiveOld (m x) (D.palette.oldLabels i l h) := by
    intro x hx
    have he := (Hits.paid_current (c.role x hx)).2.1
    rw [Design.hits,c.band x hx,lvl _ hx] at he
    exact Palette.five_old (ha _ hx) he
  have hc := d.interpolation c.pos (Growth.valid _) (c.fast_room hq lo hi) hd hm
  rw [mul_one] at hc
  refine Paid.current hc (v.fine n l d.length.1 d.length.2 lo hi) ?_
  intro x hx
  obtain ⟨ht,_,he⟩ := Hits.paid_current (c.role x hx)
  rw [c.band x hx,c.value x hx] at he
  rw [c.band x hx] at ht
  rw [c.priced x hx]
  exact ⟨_,ht,he⟩

theorem promoted (c : Part D h T i .promoted) (hq : h.length < Q)
    (v : Thresholds U a e i g M Q inc)
    (d : Encoded T U (Growth.channels (group i)) H a e i g M
      (inventory i Q*2^(2*inc)) tag t X Y z)
    (m : τ → Fin n → F)
    (ha : ∀ x ∈ T, Align ((D.letters x).fast (group i)) (m x))
    (hm : ∀ x ∈ T, ∀ y ∈ T, ∀ u, m x u = m y u →
      stream (U.W H 0) t X Y x u = stream (U.W H 0) t X Y y u ∧
      (Growth.channels (group i)).literal n (z x) u =
        (Growth.channels (group i)).literal n (z y) u) :
    Paid (D.price h) T (saving i) := by
  refine Paid.promotion (d.interpolation c.pos (Growth.valid _)
    (c.fast_room hq le_rfl (Nat.le_succ _)) ?_ hm)
    (v.promoted _ d.length.1 d.length.2) ?_
  · intro x hx
    have he := (Hits.paid_promotion (c.role x hx)).1
    rw [Design.hits,c.band x hx] at he
    exact Palette.five_old (ha _ hx) he
  intro x hx
  have he := (Hits.paid_promotion (c.role x hx)).2
  have ht := (D.form x (c.active x hx)).upper
  rw [c.band x hx,c.value x hx] at he
  rw [c.band x hx] at ht
  rw [c.priced x hx]
  exact ⟨_,(Nat.sub_le _ _).trans ht,he⟩

end Part
end
end Erdos1183.Near.Schedule
