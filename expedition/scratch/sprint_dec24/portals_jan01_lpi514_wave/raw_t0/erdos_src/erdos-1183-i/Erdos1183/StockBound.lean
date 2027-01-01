import Erdos1183.StockPrice
import Erdos1183.StockCounts

/-! A uniform toll for initial readings and discarded candidates. -/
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
variable {z : Cut}
    (v : Slice P S (fun r : Ray => (r,z)) G i (exacted J) m w k (group i+1))
    (h₀ : Rates i) (hi : i ≤ 2*J) (hj : J ≤ horizon i)
include v h₀ hi hj

theorem book_size : G.card ≤ 2^(m+toll i) := by
  have ha : Word.Layout.Rows.factor P.book i w ≤ 2^m * 2^(bits i+1) := by exact_mod_cast v.cost
  have he : Bits (Word.Layout.Rows.factor P.book i w) (m+(bits i+1)) := by
    unfold Bits
    rwa [pow_add]
  have ht := (h₀.fees P v.prepared J hi hj _ v.bound).1
  have hr := ((he.mul ht).mul (h₀.period.mul h₀.period)).sub (count v Subset.rfl (total v))
  exact hr.mono (by
    have hw := h₀.high
    have hb := h₀.low
    unfold Near.Schedule.bits toll
    omega)

theorem discard (hm : M ⊆ range m) (hk : k ∉ M)
    (l : List Ray) (hl : l.length < moment J) :
    (G \ Sieve.next G (P.coarse i) Ray.point M l).card ≤ 2^toll i := by
  let T := Sieve.area Ray.point M l
  have he := rejected v hm hk T (sdiff_subset (s := G)
    (t := Sieve.next G (P.coarse i) Ray.point M l)) (by
      intro r hr hc
      obtain ⟨hs,hn⟩ := mem_sdiff.mp hr
      exact hn (mem_filter.mpr ⟨hs,hc⟩))
  have hh : Bits M.card (budget i) := by
    have hh := card_le_card hm
    rw [card_range] at hh
    exact (length_bits (hh.trans v.bound)).mono h₀.low
  have ha : M.card + T.card ≤ M.card * (moment J+1) := by
    rw [Nat.mul_succ,add_comm]
    exact Nat.add_le_add_right ((Sieve.area_bound ..).trans (Nat.mul_le_mul_left _ hl.le)) _
  have hw := hh.mul ((hh.mul (h₀.order J hj)).sub ha)
  have ht := (h₀.fees P v.prepared J hi hj _ v.bound).2
  have hr := ((hw.mul ht).mul (h₀.period.mul h₀.period)).sub (count v sdiff_subset he)
  exact hr.mono (by
    have := h₀.high
    unfold toll
    omega)
end Stock
end World
end
end Erdos1183
