/- Reading edition
Bounds projective levels, endpoint weights, and finite family sizes by explicit
exponential expressions used in transferring height estimates.
-/

import P.Arithmetic.L.LocalJacobianHeightTransferBounds
import P.Vojta.E.EndpointWeightAndGermBasicsPart2

namespace ArithmeticCore.ExplicitTowerBounds.ValuationMatrixEstimate
open ArithmeticCore.V.AtlasAssembly

theorem two_mul_le_two_pow4 (n : ℕ) : 2 * n ≤ 2 ^ n := by
  rcases n with _ | n
  · simp
  · have h : n < 2 ^ n := Nat.lt_two_pow_self
    rw [pow_succ]
    omega

theorem projective_size_le_family_bound (g : ℕ) : projectiveSizeBound g ≤ expProjectiveSizeBound g := by
  have h : projectiveSizeBound g < 2 ^ projectiveSizeBound g := Nat.lt_two_pow_self
  show projectiveSizeBound g ≤ 2 ^ (projectiveSizeBound g + 1)
  rw [pow_succ]
  omega

theorem level_with_weight_sq_le_size (g : ℕ) : (importedProjectiveLevelBound g + endpointCutWeight (g + 1) 2) ^ 2 ≤ projectiveSizeBound g := by
  show _ ≤ 2 ^ 2 ^ (importedProjectiveLevelBound g + endpointCutWeight (g + 1) 2)
  generalize importedProjectiveLevelBound g + endpointCutWeight (g + 1) 2 = U
  have h1 : U ≤ 2 ^ U := Nat.lt_two_pow_self.le
  calc U ^ 2 ≤ (2 ^ U) ^ 2 := Nat.pow_le_pow_left h1 2
    _ = 2 ^ (U * 2) := (pow_mul 2 U 2).symm
    _ ≤ 2 ^ 2 ^ U := Nat.pow_le_pow_right two_pos (by have := two_mul_le_two_pow4 U; omega)

theorem endpoint_weight_level_bounds (g : ℕ) : g + 1 + endpointCutWeight (g + 1) 4 ≤ expProjectiveSizeBound g ∧ importedProjectiveLevelBound g + endpointCutWeight (g + 1) 3 ≤ expProjectiveSizeBound g ∧
    g + 2 + endpointCutWeight (g + 1) 1 + endpointCutWeight (g + 1) 1 ≤ expProjectiveSizeBound g ∧ g + 1 + endpointCutWeight (g + 1) 1 ≤ importedProjectiveLevelBound g := by
  have hU := (level_with_weight_sq_le_size g).trans (projective_size_le_family_bound g)
  have hc : ∀ k, endpointCutWeight (g + 1) k = (1000 * (g + 2)) ^ k := fun k => rfl
  have hl : importedProjectiveLevelBound g = 10 ^ 10 * (g + 2) ^ 2 := rfl
  rw [hc, hl] at hU
  rw [hc, hc, hc, hl]
  rw [pow_one]
  generalize expProjectiveSizeBound g = r at hU
  generalize hx : g + 2 = x at hU ⊢
  have hd : g + 1 + 1000 * x ≤ 10 ^ 10 * x ^ 2 :=
    calc g + 1 + 1000 * x ≤ 1001 * x := by omega
      _ ≤ 10 ^ 10 * x := Nat.mul_le_mul_right x (by norm_num)
      _ ≤ 10 ^ 10 * x ^ 2 := Nat.mul_le_mul_left _ (Nat.le_self_pow two_ne_zero x)
  have hq : x ≤ 10 ^ 10 * x ^ 2 := by omega
  have hCubeLeFourth : (1000 * x) ^ 3 ≤ (1000 * x) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hLeSq : 1000 * x ≤ (1000 * x) ^ 2 := Nat.le_self_pow two_ne_zero _
  have h4 : (1000 * x) ^ 4 = ((1000 * x) ^ 2) ^ 2 := by rw [← pow_mul]
  rw [h4] at hCubeLeFourth ⊢
  generalize (1000 * x) ^ 3 = hStep16 at hCubeLeFourth ⊢
  generalize (1000 * x) ^ 2 = p at hLeSq hCubeLeFourth hU ⊢
  generalize 10 ^ 10 * x ^ 2 = q at hq hd hU ⊢
  generalize 1000 * x = y at hLeSq hd ⊢
  have hsq : (q + p) ^ 2 = q * q + 2 * (q * p) + p * p := by ring
  have hqLeSq : q ≤ q * q := Nat.le_mul_self q
  have hpq : p ≤ q * p := Nat.le_mul_of_pos_left p (by omega)
  rw [sq] at hCubeLeFourth
  rw [hsq] at hU
  refine ⟨?_, ?_, ?_, hd⟩
  · rw [sq]; linarith
  · linarith
  · linarith

theorem size_pow_le2 {g m : ℕ} (hm : m ≤ g) : (size (importedProjectiveLevelBound g) + 2) ^ (m + 3) ≤ projectiveSizeBound g := by
  have hc : g + 3 ≤ endpointCutWeight (g + 1) 2 :=
    calc g + 3 ≤ 1000 * (g + 1 + 1) := by omega
      _ ≤ (1000 * (g + 1 + 1)) ^ 2 := Nat.le_self_pow two_ne_zero _
  have hGrowth := two_mul_le_two_pow4 (endpointCutWeight (g + 1) 2)
  show (2 ^ 2 ^ importedProjectiveLevelBound g + 2) ^ (m + 3) ≤ 2 ^ 2 ^ (importedProjectiveLevelBound g + endpointCutWeight (g + 1) 2)
  generalize endpointCutWeight (g + 1) 2 = c at hc hGrowth
  generalize importedProjectiveLevelBound g = L
  have hL : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  have hS : 2 ^ 2 ^ L + 2 ≤ 2 ^ (2 ^ L + 1) := by
    have : 2 ^ 1 ≤ 2 ^ 2 ^ L := Nat.pow_le_pow_right two_pos hL
    rw [pow_succ]
    omega
  calc (2 ^ 2 ^ L + 2) ^ (m + 3) ≤ (2 ^ (2 ^ L + 1)) ^ (m + 3) := Nat.pow_le_pow_left hS _
    _ = 2 ^ ((2 ^ L + 1) * (m + 3)) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ 2 ^ (L + c) := by
      refine Nat.pow_le_pow_right two_pos ?_
      rw [pow_add]
      calc (2 ^ L + 1) * (m + 3) ≤ (2 * 2 ^ L) * (g + 3) := Nat.mul_le_mul (by omega) (by omega)
        _ = 2 ^ L * (2 * (g + 3)) := by ring
        _ ≤ 2 ^ L * 2 ^ c := Nat.mul_le_mul_left _ (by omega)

theorem projective_size_le_adjusted_level (g n : ℕ) : projectiveSizeBound g ≤ adjustedLevel g n := Nat.le_add_right _ _

theorem two_pow_level_le_adjusted_level (g n : ℕ) : 2 ^ (importedProjectiveLevelBound g + endpointCutWeight (g + 1) 2) ≤ adjustedLevel g n := by
  have h : 2 ^ (importedProjectiveLevelBound g + endpointCutWeight (g + 1) 2) < 2 ^ 2 ^ (importedProjectiveLevelBound g + endpointCutWeight (g + 1) 2) := Nat.lt_two_pow_self
  exact h.le.trans (projective_size_le_adjusted_level g n)

theorem self_le_imported_level_size (g : ℕ) : g ≤ size (importedProjectiveLevelBound g) := by
  have h := (endpoint_weight_level_bounds g).2.2.2
  exact (show g ≤ importedProjectiveLevelBound g by omega).trans (le_size _)

theorem add_le_family_bound {g s x : ℕ} (hs : s ≤ g) (hx : x ≤ 2 ^ projectiveSizeBound g) : s + x ≤ expProjectiveSizeBound g := by
  have h1 := (endpoint_weight_level_bounds g).2.2.2
  have h2 := level_with_weight_sq_le_size g
  have h3 : importedProjectiveLevelBound g ≤ (importedProjectiveLevelBound g + endpointCutWeight (g + 1) 2) ^ 2 :=
    (Nat.le_add_right _ _).trans (Nat.le_self_pow two_ne_zero _)
  have h4 : projectiveSizeBound g < 2 ^ projectiveSizeBound g := Nat.lt_two_pow_self
  show s + x ≤ 2 ^ (projectiveSizeBound g + 1)
  rw [pow_succ]
  omega

theorem add_pow_le_family_bound {g s m : ℕ} (hs : s ≤ g) (hm : m ≤ g) : s + s ^ m ≤ expProjectiveSizeBound g := by
  refine add_le_family_bound hs ?_
  have hg := self_le_imported_level_size g
  calc s ^ m ≤ (size (importedProjectiveLevelBound g) + 2) ^ m := Nat.pow_le_pow_left (by omega) m
    _ ≤ (size (importedProjectiveLevelBound g) + 2) ^ (m + 3) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ projectiveSizeBound g := size_pow_le2 hm
    _ ≤ 2 ^ projectiveSizeBound g := Nat.lt_two_pow_self.le

theorem succ_mul_size_le_pow (g n : ℕ) : (n + 1) * size (g + 1 + endpointCutWeight (g + 1) 3) ≤ 2 ^ adjustedLevel g n := by
  have hA : g + 1 + endpointCutWeight (g + 1) 3 ≤ 2 ^ (importedProjectiveLevelBound g + endpointCutWeight (g + 1) 2) := by
    have hU : 3003 * (g + 2) ≤ importedProjectiveLevelBound g + endpointCutWeight (g + 1) 2 := by
      show 3003 * (g + 2) ≤ 10 ^ 10 * (g + 2) ^ 2 + (1000 * (g + 2)) ^ 2
      generalize g + 2 = x
      have h2 : x ≤ x ^ 2 := Nat.le_self_pow two_ne_zero x
      ring_nf
      omega
    calc g + 1 + endpointCutWeight (g + 1) 3 ≤ (1001 * (g + 2)) ^ 3 := by
          show g + 1 + (1000 * (g + 2)) ^ 3 ≤ _
          generalize hx : g + 2 = x
          have h3 : x ≤ x ^ 3 := Nat.le_self_pow (by norm_num) x
          ring_nf
          omega
      _ ≤ (2 ^ (1001 * (g + 2))) ^ 3 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le 3
      _ = 2 ^ (1001 * (g + 2) * 3) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ (importedProjectiveLevelBound g + endpointCutWeight (g + 1) 2) :=
        Nat.pow_le_pow_right two_pos (by rw [show 1001 * (g + 2) * 3 = 3003 * (g + 2) by ring]; exact hU)
  have hn : n + 1 < 2 ^ (Nat.log 2 (n + 1) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hs : size (g + 1 + endpointCutWeight (g + 1) 3) ≤ 2 ^ projectiveSizeBound g := by
    show 2 ^ 2 ^ (g + 1 + endpointCutWeight (g + 1) 3) ≤ 2 ^ 2 ^ 2 ^ (importedProjectiveLevelBound g + endpointCutWeight (g + 1) 2)
    exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos hA)
  show _ ≤ 2 ^ (projectiveSizeBound g + (Nat.log 2 (n + 1) + 1))
  rw [pow_add, mul_comm]
  exact Nat.mul_le_mul hs hn.le

end ArithmeticCore.ExplicitTowerBounds.ValuationMatrixEstimate
