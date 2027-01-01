import Erdos1183.PriceFinal
import Erdos1183.World

/-! The reading cost of a coarse contact is small even when counted
at the price of a full fast period. Retain the slow estimate before
paying any of those periods. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
open Law Near.Schedule
namespace Stock
open Erdos1183.Row
variable {α : Type*} {R : α → Record} {G : Finset Ray} {A H e c w h q Q : ℕ}
    {M : Finset ℕ} {r : Ray}

def toll (i : ℕ) := 8*width i

structure Rates (i : ℕ) : Prop where
  low : i+2 ≤ budget i
  high : 8192*budget i ≤ width i
  period : Bits (channels (group i+1)).period (width i+budget i)
  order : ∀ J ≤ horizon i, Bits (moment J+1) (budget i)
  fees : ∀ (P : World), P.kit.Prepared i → ∀ J, i ≤ 2*J → J ≤ horizon i →
    ∀ m ≤ pad i,
    Bits (Word.Layout.Rows.freshOverhead P.book (back i) (exacted J) i (border i) (pad i) m)
      (2*budget i) ∧
    Bits (Word.Layout.Rows.repeatCost P.book (back i) (exacted J) i (border i) (pad i) m)
      (2*budget i)

theorem rates : ∀ᶠ i in atTop, Rates i := by
  filter_upwards [envelope_room, envelope_large 2 1, Growth.period, period_increment,
    burst_small,order_room, budget_strong 2 1] with i ht he hp hq hs ho hb
  rw [pow_one] at hb he
  have hs' := (Nat.le_mul_of_pos_right (burst i) (live_pos i)).trans hs
  refine ⟨by omega,?_,((show Bits _ _ from hp).mul (Bits.refl _)).sub hq |>.mono
    (Nat.add_le_add_left hs' _),?_,?_⟩
  · rw [width]
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega))
  · intro J hj
    exact ((show Bits _ _ from ho J hj).sub
      (Nat.le_self_pow (by decide : 32 ≠ 0) (moment J+1))).mono (Nat.div_le_self ..)
  · intro P hv J hi hj n hn
    let h := P.kit.fees (hv.heights J hi hj)
    have v : Growth.Window n (pad i) (envelope i) :=
      ⟨(length_bits hn).mono (by omega),h.reach⟩
    have h₁ : Growth.allowance (envelope i)*border i ≤ tiny i :=
      (Nat.mul_le_mul_left _ h.top).trans ht
    have h₂ := h.total
    have h₃ : tiny i ≤ budget i := Nat.div_le_self ..
    have hf := observed_cost v h.small h.inside (fees := invoice P.H)
      (fun j => Layout.Rows.overhead P.book (exacted J) j n (pad i))
      (fun j hj u => v.overhead_bits u (h.bins j hj))
    have hq' := observed_cost v h.small h.inside (fees := invoice P.H)
      (fun j => Layout.Rows.pairCost P.book (exacted J) j n (pad i))
      (fun j hj u => v.pairFee u (h.bins j hj))
    have hr := observed_cost v h.small h.inside (fees := invoice P.H)
      (fun j => Layout.Rows.secondCost P.book (exacted J) j n (pad i))
      (fun j hj u => v.secondFee u (h.bins j hj))
    exact ⟨hf.mono (by omega),(hq'.max hr).mono (by omega)⟩
end Stock
end World
end
end Erdos1183
