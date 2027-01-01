import Erdos1183.CleanThresholds
import Erdos1183.CleanPalette

/-!
Every row may list as many as 2^((i+1)^4) relevant symbolic names.
This also accommodates an arbitrary target or auxiliary tag with
that many choices. Only one extra prefix can incur the burst cost.
-/
namespace Erdos1183.Near.Schedule
open Finset
noncomputable section

variable {i n m Q B D : ℕ}

def rowRoom (i : ℕ) := 2^((i+1)^4)
def inventory (i Q : ℕ) := (Q+1)*rowRoom i

theorem inventory_two (i Q : ℕ) : 2 ≤ inventory i Q := by
  refine le_trans ?_ (Nat.le_mul_of_pos_left (rowRoom i) (Nat.succ_pos Q))
  exact (show 2 = (2:ℕ)^1 by simp).le.trans
    (Nat.pow_le_pow_right (by decide) (show 1 ≤ (i+1)^4 from Nat.succ_le_of_lt (by positivity)))

theorem inventory_room (hi : 0 < i) (Q : ℕ) :
    inventory i Q ^ 16 ≤ tagPrice i Q := by
  rw [inventory,rowRoom,tagPrice,mul_pow,← pow_mul]
  refine Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by decide)) ?_
  apply Nat.pow_le_pow_right (by decide)
  have he : 16 ≤ (i+1)^4 := (show 16 = (2:ℕ)^4 by decide).le.trans
    (Nat.pow_le_pow_left (by omega) _)
  rw [show (8:ℕ) = 4+4 by decide,pow_add]
  exact Nat.mul_le_mul_left _ he

theorem length_room (hi : 0 < i) (hn : n ≤ 4*2^i) (Q : ℕ) :
    n ≤ inventory i Q := by
  have he : 2+i ≤ (i+1)^4 := by
    have h := Nat.pow_le_pow_right (show 0 < i+1 by omega) (show 2 ≤ (4:ℕ) by decide)
    nlinarith only [h,hi]
  refine hn.trans (le_trans ?_ (Nat.le_mul_of_pos_left (rowRoom i) (Nat.succ_pos Q)))
  rw [show (4:ℕ) = 2^2 by decide,← pow_add]
  exact Nat.pow_le_pow_right (by decide) he

theorem name_room {τ α : Type*} [DecidableEq α] {S : τ → Finset α} {h : List τ}
    (hq : h.length < Q) (hs : ∀ j ∈ h, (S j).card ≤ rowRoom i) :
    (priorScope (fun _ j => S j) h).card ≤ inventory i Q :=
  (prior_size hs).trans (Nat.mul_le_mul_right _ (show h.length ≤ Q+1 by omega))

theorem repeat_tags (hi : 0 < i) (hn : n ≤ 4*2^i) (hm : m ≤ inventory i Q)
    (hb : B ≤ inventory i Q * D) :
    (n*n+n*m)*B ≤ tagPrice i Q * D := by
  let L := inventory i Q
  have hl : 2 ≤ L := inventory_two _ _
  have he : n ≤ L := length_room hi hn Q
  have hc : n*n+n*m ≤ L^3 := by
    refine (Nat.add_le_add (Nat.mul_le_mul he he) (Nat.mul_le_mul he hm)).trans ?_
    rw [← two_mul]
    exact (Nat.mul_le_mul_right _ hl).trans_eq (by ring)
  refine (Nat.mul_le_mul hc hb).trans ?_
  rw [← Nat.mul_assoc,← pow_succ]
  exact Nat.mul_le_mul_right _
    ((Nat.pow_le_pow_right (show 0 < L by omega) (show 4 ≤ (16:ℕ) by decide)).trans
      (inventory_room hi _))

theorem five_tags (hi : 0 < i) (hn : n ≤ 4*2^i) (hm : m ≤ inventory i Q)
    (hb : B ≤ inventory i Q * D) :
    (n*m)^5*B ≤ tagPrice i Q * D := by
  let L := inventory i Q
  have hl : 2 ≤ L := inventory_two _ _
  have he : n ≤ L := length_room hi hn Q
  have hc : (n*m)^5 ≤ L^10 :=
    (Nat.pow_le_pow_left (Nat.mul_le_mul he hm) 5).trans_eq (by ring)
  refine (Nat.mul_le_mul hc hb).trans ?_
  rw [← Nat.mul_assoc,← pow_succ]
  exact Nat.mul_le_mul_right _
    ((Nat.pow_le_pow_right (show 0 < L by omega) (show 11 ≤ (16:ℕ) by decide)).trans
      (inventory_room hi _))

end
end Erdos1183.Near.Schedule
