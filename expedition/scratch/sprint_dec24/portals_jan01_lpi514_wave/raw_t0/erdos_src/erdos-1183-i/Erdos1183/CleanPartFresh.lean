import Erdos1183.CleanPart

/-!
The fresh branch retains the whole gain across classes even though
the tested length can vary by class. An initial shortage can instead
pay for both complete fast residues and the step class.
-/
namespace Erdos1183.Near.Schedule
open Finset Erdos1183.Row Erdos1183.Word Erdos1183.Word.Layout.Rows
open scoped Classical
noncomputable section

variable {τ Λ F γ β : Type*} {κ : ℕ → ℕ → Type*}
  [DecidableEq Λ] [DecidableEq F]
  {D : Design τ κ Λ F γ} {h : List τ} {i Q d : ℕ} {T : Finset τ}
  {U : Layout} {H a e g M n inc : ℕ} {X Y : τ → ℤ}
  {tag : τ → β} {t : Fin n → ℤ} {z : τ → ℕ × ℕ}

theorem inventory_le (hi : 0 < i) (Q : ℕ) : inventory i Q ≤ tagPrice i Q :=
  (Nat.le_self_pow (show 16 ≠ (0:ℕ) by decide) _).trans (inventory_room hi Q)

structure Anchored (T : Finset τ) (U : Layout) (C : Fast.Channel) (H a e i g M d B : ℕ)
    (tag : τ → β) (s : C.Class → ℕ) (t : ∀ k, Fin (s k) → ℤ)
    (X Y : τ → ℤ) (z : τ → ℕ × ℕ) : Prop where
  length : ∀ k, 2^i ≤ 2*s k ∧ s k ≤ 4*2^i
  fits : ∀ k, (factor U i d:ℝ) * C.U k ≤ (2:ℝ)^(s k) * 2^(bits i+1)
  small : ∀ k, Few (C.inClass z T k) tag B
  rows : ∀ k, ∀ S ⊆ C.inClass z T k, Fixed S tag → U.Rows H a e i g M S (t k) X Y
  step : ∀ x ∈ T, Y x < (d:ℤ)*U.D i
  first : ∀ k, ∃ j, Fixed (C.inClass z T k) (fun x => C.literal (s k) (z x) j)
  unique : ∀ k, Set.InjOn
    (fun x => (plain U H e tag (t k) X Y x,C.literal (s k) (z x))) ↑(C.inClass z T k)

namespace Part

theorem fresh (c : Part D h T i .fresh) (v : Thresholds U a e i g M Q inc)
    {s : (Growth.channels (group i)).Class → ℕ} {t : ∀ k, Fin (s k) → ℤ}
    (u : Anchored T U (Growth.channels (group i)) H a e i g M d
      (inventory i Q*2^(2*inc)) tag s t X Y z)
    (sizes : ∀ k, ∀ x ∈ (Growth.channels (group i)).inClass z T k, D.size x = s k) :
    Paid (D.price h) T (saving i) := by
  have hp := Growth.sampled_primes i
  have hh := v.large
  rw [← hp] at hh
  have hb : 64 * bits i ≤ (Growth.channels (group i)).primes := by
    rw [hp,bits]
    exact Nat.mul_div_le _ _
  refine Paid.fresh_words (Growth.valid _) hh hb v.bits_pos v.room v.tail
    s (fun _ => extraTag i Q inc) t u.fits
    (fun k => v.fresh _ (u.length k).1 (u.length k).2) ?_ u.rows u.step ?_ ?_
  · exact fun k => (u.small k).mono (Nat.mul_le_mul_right _ (inventory_le c.pos _))
  · intro k S hs hd _
    obtain ⟨j,hj⟩ := u.first k
    refine ⟨⟨j,hj.restrict hs⟩,?_⟩
    exact fun _ hx _ hy he => u.unique k (hs hx) (hs hy) (Prod.ext (hd _ hx _ hy) he)
  intro k x hx
  have ht := (mem_filter.mp hx).1
  have he := Hits.paid_fresh (c.role x ht)
  rw [c.band x ht,c.value x ht] at he
  rw [c.priced x ht,he,sizes k x hx]

theorem shortage (c : Part D h T i .shortage) (v : Thresholds U a e i g M Q inc)
    (u : Encoded T U (Growth.channels (group i)) H a e i g M
      (inventory i Q) tag t X Y z)
    (hd : 0 < factor U i d)
    (step : ∀ x ∈ T, Y x < (d:ℤ)*U.D i)
    (fit : ∀ x ∈ T, (factor U i d:ℝ) ≤ (2:ℝ)^(D.size x)*2^(bits i+1)) :
    Paid (D.price h) T (saving i) := by
  have hc := v.shortage _ u.length.1 u.length.2
  rw [← Fintype.card_fin n] at hc
  refine Paid.shortage_words (Growth.valid _) (u.small.mono (inventory_le c.pos _))
    u.rows step u.unique hd hc ?_
  intro x hx
  refine ⟨D.size x,?_,fit x hx⟩
  rw [c.priced x hx,Hits.paid_short (c.role x hx),c.band x hx,c.value x hx]

end Part
end
end Erdos1183.Near.Schedule
