import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Data.List.Nodup
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Tauto


namespace PlanarPathPairableFourRouting

def CI (s01 s02 s03 s12 s13 s23 d01 d02 d03 d12 d13 d23 : Nat) : Prop :=
  d01+d02+d03 ≤ s01+s02+s03 ∧ d01+d12+d13 ≤ s01+s12+s13 ∧
  d02+d12+d23 ≤ s02+s12+s23 ∧ d03+d13+d23 ≤ s03+s13+s23 ∧
  d02+d03+d12+d13 ≤ s02+s03+s12+s13 ∧ d01+d03+d12+d23 ≤ s01+s03+s12+s23 ∧
  d01+d02+d13+d23 ≤ s01+s02+s13+s23

def CP (s01 s02 s03 s12 s13 s23 d01 d02 d03 d12 d13 d23 : Nat) : Prop :=
  CI s01 s02 s03 s12 s13 s23 d01 d02 d03 d12 d13 d23 ∧
  (s01+s02+s03+d01+d02+d03) % 2 = 0 ∧ (s01+s12+s13+d01+d12+d13) % 2 = 0 ∧
  (s02+s12+s23+d02+d12+d23) % 2 = 0 ∧ (s03+s13+s23+d03+d13+d23) % 2 = 0

set_option maxHeartbeats 1000000 in
theorem coreStep (s01 s02 s03 s12 s13 s23 d01 d02 d03 d12 d13 d23 : Nat)
    (h : CP s01 s02 s03 s12 s13 s23 d01 d02 d03 d12 d13 d23)
    (hd : 0 < d01) :
    (0 < s01 ∧ CP (s01-1) s02 s03 s12 s13 s23 (d01-1) d02 d03 d12 d13 d23) ∨
    (0 < s02 ∧ 0 < s12 ∧ CP s01 (s02-1) s03 (s12-1) s13 s23 (d01-1) d02 d03 d12 d13 d23) ∨
    (0 < s03 ∧ 0 < s13 ∧ CP s01 s02 (s03-1) s12 (s13-1) s23 (d01-1) d02 d03 d12 d13 d23) ∨
    (0 < s02 ∧ 0 < s23 ∧ 0 < s13 ∧ CP s01 (s02-1) s03 s12 (s13-1) (s23-1) (d01-1) d02 d03 d12 d13 d23) ∨
    (0 < s03 ∧ 0 < s23 ∧ 0 < s12 ∧ CP s01 s02 (s03-1) (s12-1) s13 (s23-1) (d01-1) d02 d03 d12 d13 d23) := by
  obtain ⟨h, p0, p1, p2, p3⟩ := h
  unfold CI at h
  by_cases h1 : 0 < s01
  · left; refine ⟨h1, ?_⟩; unfold CP CI; omega
  · have h0 : s01 = 0 := by omega
    subst h0
    -- criteria
    have key : (0 < s02 ∧ 0 < s12 ∧ (d02+d12+d23)+2 ≤ s02+s12+s23 ∧ (d02+d03+d12+d13)+2 ≤ s02+s03+s12+s13) ∨
      (0 < s03 ∧ 0 < s13 ∧ (d03+d13+d23)+2 ≤ s03+s13+s23 ∧ (d02+d03+d12+d13)+2 ≤ s02+s03+s12+s13) ∨
      (0 < s02 ∧ 0 < s23 ∧ 0 < s13 ∧ (d02+d12+d23)+2 ≤ s02+s12+s23 ∧ (d03+d13+d23)+2 ≤ s03+s13+s23 ∧ (d02+d03+d12+d13)+2 ≤ s02+s03+s12+s13 ∧ (d01+d02+d13+d23)+2 ≤ 0+s02+s13+s23) ∨
      (0 < s03 ∧ 0 < s23 ∧ 0 < s12 ∧ (d02+d12+d23)+2 ≤ s02+s12+s23 ∧ (d03+d13+d23)+2 ≤ s03+s13+s23 ∧ (d02+d03+d12+d13)+2 ≤ s02+s03+s12+s13 ∧ (d01+d03+d12+d23)+2 ≤ 0+s03+s12+s23) := by
      omega
    right
    unfold CP CI
    rcases key with k | k | k | k
    · left; omega
    · right; left; omega
    · right; right; left; omega
    · right; right; right; omega


end PlanarPathPairableFourRouting
