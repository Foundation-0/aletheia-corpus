import Erdos1183.PriceProduct
import Erdos1183.PriceWords
import Erdos1183.PriceSize

/-! A uniform geometric criterion for the whole ordinary stage. -/
namespace Erdos1183.Growth
open Finset Filter
open scoped Classical
noncomputable section

variable {a b c d e h i j k l m n p q r s t x y : ℕ}

open Row Row.Chart Word Word.Layout.Rows
variable {M R w g z P : ℕ} {B : ℤ} {U : Layout}
variable {fees : ℕ → ℕ}
open Erdos1183.Near.Schedule

structure FitsPrices (U : Layout) (a e i g M : ℕ) (fees : ℕ → ℕ) : Prop where
  inside : i < g
  top : g ≤ envelope i
  reach : Bits M (envelope i)
  small : Cover U a e g (envelope i)
  bins : ∀ j ≤ i, Bins U j (fees j)
  total : 8192*(∑ j ∈ range (i+1), fees j) ≤ budget i

theorem slow_fees : ∀ᶠ i in atTop, ∀ {U a e g M fees},
    FitsPrices U a e i g M fees → SlowFees U a e i g M := by
  filter_upwards [envelope_room,envelope_large 2 1,eventually_gt_atTop 0,
    lg_large.eventually (eventually_ge_atTop 64)] with i ht he hi hl
  intro U a e g M fees h
  have hW (n : ℕ) (hn : n ≤ 4*2^i) : Window n M (envelope i) := by
    rw [pow_one] at he
    exact ⟨(length_bits hn).mono (by omega),h.reach⟩
  have h₁ : allowance (envelope i)*g ≤ tiny i :=
    (Nat.mul_le_mul_left _ h.top).trans ht
  have h₂ : 8192*tiny i ≤ budget i := by
    have hv : 8192 ≤ i^8 := by
      have : 2^13 ≤ i := (Nat.pow_le_pow_right (by decide) (by omega : 13 ≤ lg i)).trans
        (lg_lo hi)
      exact this.trans (Nat.le_self_pow (by decide) _)
    simpa [tiny,mul_comm] using
      (Nat.mul_le_mul_left (budget i/i^8) hv).trans (Nat.div_mul_le_self _ _)
  have h₃ := h.total
  have h₄ : budget i ≤ budget i*i := Nat.le_mul_of_pos_right _ hi
  have hc : allowance (envelope i)*g+3*∑ j ∈ range (i+1), fees j ≤ budget i/1024 := by
    omega
  constructor
  · intro n hn
    have v := hW n hn
    exact (observed_cost v h.small h.inside (fees := fees) (fun j => overhead U e j n M)
      (fun j hj u => v.overhead_bits u (h.bins j hj))).mono hc
  · intro n hn
    have v := hW n hn
    have hp := observed_cost v h.small h.inside (fees := fees) (fun j => pairCost U e j n M)
      (fun j hj u => v.pairFee u (h.bins j hj))
    have hq := observed_cost v h.small h.inside (fees := fees) (fun j => secondCost U e j n M)
      (fun j hj u => v.secondFee u (h.bins j hj))
    exact (hp.max hq).mono (hc.trans ((Nat.div_le_self _ _).trans h₄))
  · intro n hn
    exact (interpolated_cost (hW n hn) h.small i).mono h₁

theorem thresholds : ∀ᶠ i in atTop, ∀ {U a e g M Q fees},
    FitsPrices U a e i g M fees → ListRoom i Q →
    Thresholds U a e i g M Q (burst i) := by
  filter_upwards [priced,slow_fees] with i hv hs
  exact fun h hq => hv.thresholds (hs h) hq
end
end Erdos1183.Growth
