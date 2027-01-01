import Erdos1183.WitnessInvoice
import Erdos1183.WitnessScale

/-! A uniform anchored count paid on the scale of a single
deficient slot. The same bound applies to any finer anchor. -/
namespace Erdos1183.Growth
open Finset Filter
open scoped Classical
noncomputable section

variable {a b c d e h i j k l m n p q r s t u x y : ℕ}

open Erdos1183.Near.Schedule

namespace Design
open Slot Word
namespace Kit
variable {H : ℕ} (v : Kit H)
open Word.Layout.Rows
variable {M g : ℕ}

theorem witness_price :
    ∀ᶠ i in atTop, ∀ {a e g M}, Mark i → Heights a e i g M →
      Bits (Layout.Lines.charge v.book a e i g M) (10*stretch i) := by
  filter_upwards [payment_low,tiny_stretch 8] with i hr ht
  intro a e g M hi h
  have u := v.fees h
  have w : Window (M+1) M (envelope i+1) :=
    ⟨h.time.succ,h.time.mono (Nat.le_succ _)⟩
  have wc : Cover v.book a e g (envelope i+1) := by
    refine ⟨u.small.inside,?_⟩
    intro j hj
    have hu := u.small.each j hj
    exact ⟨fun he => (hu.raw he).mono (Nat.le_succ _),
      fun he => (hu.exact he).mono (Nat.le_succ _),Nat.le_succ_of_le hu.dim⟩
  have hb := bridge_fee v u.small h.step
  have hp := observed_cost w wc h.step (fees := side H i)
    (fun j => pairCost v.book e j (M+1) M) (fun j _ u => side_fee v w u)
  rw [side_sum] at hp
  have hq := (Nat.mul_le_mul_left (allowance (envelope i)) h.exposure).trans hr.1
  have he : allowance (envelope i+1)*g ≤ 4*tiny i := by
    refine le_trans ?_ (Nat.mul_le_mul_left 4 hq)
    rw [← mul_assoc]
    apply Nat.mul_le_mul_right
    unfold allowance
    nlinarith [Nat.zero_le (envelope i),Nat.zero_le ((envelope i)^2)]
  have h1 := v.sound.earlier hi
  unfold fee at h1
  have h2 := hr.2
  have hx := h.time.succ
  exact ((hx.mul (hx.mul hx)).mul (hb.mul hp)).mono (by omega)
end Kit
end Design
end
end Erdos1183.Growth
