import Erdos1183.CleanFreshCount
import Erdos1183.WordCounts

/-!
Aggregate the signed-time slow-word counts and the arithmetic fast
class estimate at the same anchor. The anchor position, the auxiliary
data and the signed-time set can vary between classes.
-/
namespace Erdos1183
open Finset Row
open scoped Classical
noncomputable section

theorem Row.Few.tagged {α β γ : Type*} {T : Finset α} {f : α → β} {g : α → γ}
    {k l : ℕ} (hf : Few T f k) (hg : ∀ S ⊆ T, Fixed S f → Few S g l) :
    Few T (fun x => (f x,g x)) (k*l) := by
  apply hf.after
  intro S hS he
  exact (hg S hS he).of_fibers (fun _ hx _ hy h => Prod.ext (he _ hx _ hy) h)

namespace Word.Layout.Rows

variable {α β : Type*} {U : Layout} {C : Fast.Channel} {T : Finset α}
  {H a e i g M q w : ℕ} {z : α → ℕ × ℕ} {X Y : α → ℤ} {tag : α → β}

def plain (U : Layout) (H e : ℕ) (tag : α → β) {ι : Type*}
    (t : ι → ℤ) (X Y : α → ℤ) (x : α) :=
  (tag x,stream (U.W H e) t X Y x)

def freshOverhead (U : Layout) (a e i g M n : ℕ) :=
  budget U a e i g n M (fun j => overhead U e j n M)

theorem fresh_total (h : C.Valid) (hr : 16*C.batches ≤ C.primes)
    (hq : 64*q ≤ C.primes) (hq₀ : 0 < q)
    (s B : C.Class → ℕ) (t : ∀ k, Fin (s k) → ℤ)
    (m : C.Class → ℝ) (price : α → ℝ)
    (length : ∀ k, (factor U i w:ℝ) * C.U k ≤ (2:ℝ)^(s k) * 2^(q+1))
    (hn : ∀ k, 0 ≤ m k)
    (small : ∀ k, (B k:ℝ) * freshOverhead U a e i g M (s k) * m k *
      C.anchorLoss (s k) ≤ (2:ℝ)^(3*q))
    (hf : ∀ k, Few (C.inClass z T k) tag (B k))
    (hs : ∀ k, ∀ S ⊆ C.inClass z T k, Fixed S tag →
      U.Rows H a e i g M S (t k) X Y)
    (hy : ∀ x ∈ T, Y x < (w:ℤ)*U.D i)
    (ha : ∀ k, ∀ S ⊆ C.inClass z T k, Fixed S (plain U H e tag (t k) X Y) →
      S.Nonempty → C.OneAnchor (s k) z S)
    (hw : ∀ k, ∀ x ∈ C.inClass z T k, price x ≤ m k * (1/2:ℝ)^(s k)) :
    ∑ x ∈ T, price x ≤ (1/2:ℝ)^(3*q) := by
  let B' := fun k => B k * (factor U i w * freshOverhead U a e i g M (s k))
  refine h.fresh_sum (slow := fun k => plain U H e tag (t k) X Y)
    hr hq hq₀ (fun _ => factor U i w) s B' m price length hn ?_ ?_ ha hw
  · intro k
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (small k) (Nat.cast_nonneg _))
    unfold B'
    push_cast
    exact le_of_eq (by ring)
  · intro k
    refine (hf k).tagged ?_
    intro S hS hfix
    have hc := (hs k S hS hfix).anchored (w := w)
      (fun x hx => hy _ (mem_filter.mp (hS hx)).1)
    simpa only [Fintype.card_fin,freshOverhead] using hc

end Word.Layout.Rows
end
end Erdos1183
