import Erdos1183.CleanCountPrice

/-!
Substitution of the actual slow-word and fast-prefix counting formulas
into the five exponential coverage estimates for a literal block.
-/
namespace Erdos1183.Near.Schedule.Paid
open Finset Erdos1183.Row Erdos1183.Word Erdos1183.Word.Layout.Rows
open scoped Classical
noncomputable section

variable {α β ι : Type*} [Fintype ι] {U : Layout} {C : Fast.Channel}
  {T : Finset α} {H a e i g M B q d n : ℕ}
  {z : α → ℕ × ℕ} {X Y : α → ℤ} {tag : α → β} {t : ι → ℤ}
  {w : α → Price} {R u : ℝ}

theorem fresh_words (h : C.Valid) (hr : 16*C.batches ≤ C.primes)
    (hq : 64*q ≤ C.primes) (hq₀ : 0 < q) (hR : R ≤ 128*q) (hu : 2*u ≤ 3*q)
    (s B : C.Class → ℕ) (t : ∀ k, Fin (s k) → ℤ)
    (length : ∀ k, (factor U i d:ℝ) * C.U k ≤ (2:ℝ)^(s k) * 2^(q+1))
    (small : ∀ k, (B k:ℝ) * freshOverhead U a e i g M (s k) *
      C.anchorLoss (s k) ≤ (2:ℝ)^q)
    (hf : ∀ k, Few (C.inClass z T k) tag (B k))
    (hs : ∀ k, ∀ S ⊆ C.inClass z T k, Fixed S tag →
      U.Rows H a e i g M S (t k) X Y)
    (hy : ∀ x ∈ T, Y x < (d:ℤ)*U.D i)
    (ha : ∀ k, ∀ S ⊆ C.inClass z T k, Fixed S (plain U H e tag (t k) X Y) →
      S.Nonempty → C.OneAnchor (s k) z S)
    (hw : ∀ k, ∀ x ∈ C.inClass z T k, w x = .fresh R (s k)) :
    Paid w T u := by
  refine le_trans ?_ (bits_paid hu)
  refine fresh_total h hr hq hq₀ s B t (fun _ => Real.exp (R/128))
    (fun x => (w x).upper) length (fun _ => (Real.exp_pos _).le) ?_ hf hs hy ha ?_
  · intro k
    rw [mul_right_comm]
    exact small_actual hR (small k)
  · intro k x hx
    rw [hw _ _ hx,Price.upper,mul_comm]

theorem repeated_words (h : C.Valid) (hf : Few T tag B)
    (hs : ∀ S ⊆ T, Fixed S tag → U.Rows H a e i g M S t X Y)
    (he : ∀ S ⊆ T, Fixed S tag → repeatedOrOld U H a i S t X Y)
    (hi : Set.InjOn (fun x => (plain U H e tag t X Y x,C.withIndex n (z x))) ↑T)
    (hc : ((B * repeatCost U a e i g M (Fintype.card ι) * C.coarseLoss:ℕ):ℝ) ≤
      Real.exp (coarseLoss R i-u))
    (hw : ∀ j ∈ T, w j = .original R i ∨ w j = .now R i i) :
    Paid w T u :=
  coarse (repeated_count h hf hs he hi) hc hw

theorem current_words (h : C.Valid) (hf : Few T tag B)
    (hs : ∀ S ⊆ T, Fixed S tag → U.Rows H a e i g M S t X Y)
    (he : ∀ S ⊆ T, Fixed S tag → otherTwo U H S t X Y ∧ C.oldFive n z S)
    (hi : Set.InjOn (fun x => (plain U H e tag t X Y x,C.withIndex n (z x))) ↑T)
    (hc : ((B * fineCost U a e i g M (Fintype.card ι) * C.fiveLoss n:ℕ):ℝ) ≤
      Real.exp (fineLoss R i-u))
    (hw : ∀ j ∈ T, ∃ t, i < t ∧ w j = .now R i t) :
    Paid w T u :=
  current (interpolated h hf hs he hi) hc hw

theorem promoted_words (h : C.Valid) (hf : Few T tag B)
    (hs : ∀ S ⊆ T, Fixed S tag → U.Rows H a e i g M S t X Y)
    (he : ∀ S ⊆ T, Fixed S tag → otherTwo U H S t X Y ∧ C.oldFive n z S)
    (hi : Set.InjOn (fun x => (plain U H e tag t X Y x,C.withIndex n (z x))) ↑T)
    (hc : ((B * fineCost U a e i g M (Fintype.card ι) * C.fiveLoss n:ℕ):ℝ) * i^2 ≤
      Real.exp (extraLoss R i-u))
    (hw : ∀ j ∈ T, ∃ d ≤ i^2, w j = .raised R i d) :
    Paid w T u :=
  promotion (interpolated h hf hs he hi) hc hw


theorem shortage_words (h : C.Valid) (hf : Few T tag B)
    (hs : ∀ S ⊆ T, Fixed S tag → U.Rows H a e i g M S t X Y)
    (hy : ∀ x ∈ T, Y x < (d:ℤ)*U.D i)
    (hi : Set.InjOn (fun x => (plain U H e tag t X Y x,C.withIndex n (z x))) ↑T)
    (hd : 0 < factor U i d)
    (hc : ((B * freshOverhead U a e i g M (Fintype.card ι) * C.coarseLoss:ℕ):ℝ) *
      2^(q+1) ≤ Real.exp (coarseLoss R i-u))
    (hw : ∀ j ∈ T, ∃ s, w j = .short R i s ∧
      (factor U i d:ℝ) ≤ (2:ℝ)^s * 2^(q+1)) :
    Paid w T u := by
  apply shortage hd _ hc hw
  have he : Few T (plain U H e tag t X Y)
      (B * (factor U i d * freshOverhead U a e i g M (Fintype.card ι))) := by
    apply hf.tagged
    intro S hS htag
    exact (hs _ hS htag).anchored (fun x hx => hy _ (hS hx))
  exact (h.coarse_count he hi).trans_eq (by ring)

end
end Erdos1183.Near.Schedule.Paid
