/- Reading edition
Proves numerical inequalities controlling the stagewise decrease of weight allowances, the
overall denominator exponent and the degree bounds required for the forward chain
reduction.
-/

import P.Arithmetic.F.ForwardChainVanishingData

noncomputable section
namespace ArithmeticCore.FixedDegree2.ForwardChainVanishingReduction
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.SplitGadget ArithmeticCore.NumberFields
open ArithmeticCore.V.PeriodRepresentation (evalSpace)
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

namespace AdmissibleBounds

theorem totalDegree_le3 (N n k t H len : ℕ) :
    (t + 1) * (4 * (n + 1) * (n * N + 1) * (2 * ((N + 2) * (k + 1)) * (H + 2) ^ (2 * len)) + n * N + N + 1) ≤
      ((N + n + k + t + 2) * (H + 2) ^ len) ^ 10 := by
  have hh : 1 ≤ (H + 2) ^ len := Nat.one_le_pow _ _ (by omega)
  rw [mul_comm 2 len, pow_mul]
  generalize (H + 2) ^ len = h at hh ⊢
  obtain ⟨s, hs⟩ : ∃ s, s = N + n + k + t + 2 := ⟨_, rfl⟩
  rw [← hs]
  have h2 : 2 ≤ s := by omega
  have ht : t + 1 ≤ s := by omega
  have hn : n + 1 ≤ s := by omega
  have hnN : n * N + 1 ≤ s ^ 2 := by nlinarith
  have hw : (N + 2) * (k + 1) ≤ s ^ 2 := by nlinarith
  have hB : n * N + N + 1 ≤ s ^ 2 := by nlinarith
  have hH2LeH10 : h ^ 2 ≤ h ^ 10 := Nat.pow_le_pow_right hh (by norm_num)
  have hOneLeH2 : 1 ≤ h ^ 2 := Nat.one_le_pow _ _ hh
  have hNineLeS4 : 9 ≤ s ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left h2 4)
  have hS2LeS5 : s ^ 2 ≤ s ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  calc (t + 1) * (4 * (n + 1) * (n * N + 1) * (2 * ((N + 2) * (k + 1)) * h ^ 2) + n * N + N + 1)
      = (t + 1) * (8 * ((n + 1) * (n * N + 1) * ((N + 2) * (k + 1))) * h ^ 2 + (n * N + N + 1)) := by ring
    _ ≤ s * (8 * (s * s ^ 2 * s ^ 2) * h ^ 2 + s ^ 2) := by gcongr
    _ ≤ s * (8 * (s * s ^ 2 * s ^ 2) * h ^ 2 + s ^ 5 * h ^ 2) := by
        gcongr
        exact le_trans hS2LeS5 (Nat.le_mul_of_pos_right _ hOneLeH2)
    _ = 9 * s ^ 6 * h ^ 2 := by ring
    _ ≤ s ^ 4 * s ^ 6 * h ^ 10 := Nat.mul_le_mul (Nat.mul_le_mul_right _ hNineLeS4) hH2LeH10
    _ = (s * h) ^ 10 := by ring

end AdmissibleBounds

namespace Data2
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ] (D : Data2 p α β κ)

theorem four_le_c : 4 ≤ D.c := by
  have hh : 1 ≤ (D.H + 2) ^ D.len := Nat.one_le_pow _ _ (by omega)
  have h1 : 2 ≤ (D.N + D.n + D.k + D.t + 2) * (D.H + 2) ^ D.len :=
    le_trans (by omega) (Nat.mul_le_mul (le_refl _) hh)
  rw [D.derivation_X_recursion]
  exact le_trans (by norm_num) (Nat.pow_le_pow_left h1 10)

theorem four_mul_c_sq_le_kPrime : 4 * D.c ^ 2 ≤ D.k' :=
  calc 4 * D.c ^ 2 ≤ D.c * D.c ^ 2 := Nat.mul_le_mul_right _ D.four_le_c
    _ = D.c ^ 3 := by ring
    _ ≤ D.k' := D.cubeLe

theorem transfer_bound_le_c :
    (D.t + 1) * (4 * (D.n + 1) * (D.n * D.N + 1) * D.globalWeightBound + D.n * D.N + D.N + 1) ≤ D.c := by
  rw [D.derivation_X_recursion]
  exact AdmissibleBounds.totalDegree_le3 D.N D.n D.k D.t D.H D.len

theorem stage_bound_succ_add_cost_le {a : ℕ} (ha : a < D.len) :
    D.spanLevel (a + 1) + D.baseWeight * ((D.H + 1) * (D.H + 2) ^ (a + 1)) ≤ D.spanLevel a := by
  have hle : (D.H + 2) ^ (a + 1 + 1) ≤ (D.H + 2) ^ (D.len + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hsplit : (D.H + 2) ^ (a + 1 + 1) = (D.H + 2) ^ (a + 1) + (D.H + 1) * (D.H + 2) ^ (a + 1) := by ring
  unfold spanLevel
  rw [hsplit] at hle ⊢
  generalize (D.H + 1) * (D.H + 2) ^ (a + 1) = R at hle ⊢
  generalize (D.H + 2) ^ (a + 1) = Q at hle ⊢
  generalize (D.H + 2) ^ (D.len + 1) = P at hle ⊢
  generalize D.baseWeight * (D.H + 2) ^ D.len = L
  have hPQ : P - (Q + R) + R = P - Q := by omega
  rw [← hPQ, Nat.mul_add]
  omega

theorem stage_bound_add_power_cost_le_global {a : ℕ} (ha : a ≤ D.len) :
    D.spanLevel a + (D.H + 2) ^ a * ((D.N + 1) * D.k) ≤ D.globalWeightBound := by
  have hk : (D.N + 1) * D.k ≤ D.baseWeight := by unfold baseWeight; nlinarith
  unfold spanLevel globalWeightBound
  rcases Nat.eq_zero_or_pos D.len with h0 | hpos
  · obtain rfl : a = 0 := by omega
    simp only [h0, Nat.sub_self, Nat.mul_zero, Nat.zero_add, pow_zero, Nat.mul_one, Nat.one_mul]
    omega
  · have hX : 0 < D.H + 2 := by omega
    have hQ : (D.H + 2) ^ (a + 1) ≤ (D.H + 2) ^ (D.len + 1) := Nat.pow_le_pow_right hX (by omega)
    have hP : (D.H + 2) ^ (D.len + 1) ≤ (D.H + 2) ^ (2 * D.len) := Nat.pow_le_pow_right hX (by omega)
    have hL : (D.H + 2) ^ D.len ≤ (D.H + 2) ^ (2 * D.len) := Nat.pow_le_pow_right hX (by omega)
    have hA : (D.H + 2) ^ a ≤ (D.H + 2) ^ (a + 1) := Nat.pow_le_pow_right hX (by omega)
    calc D.baseWeight * ((D.H + 2) ^ (D.len + 1) - (D.H + 2) ^ (a + 1)) + D.baseWeight * (D.H + 2) ^ D.len +
          (D.H + 2) ^ a * ((D.N + 1) * D.k)
        ≤ D.baseWeight * ((D.H + 2) ^ (D.len + 1) - (D.H + 2) ^ (a + 1)) + D.baseWeight * (D.H + 2) ^ D.len +
          D.baseWeight * (D.H + 2) ^ (a + 1) := by
          rw [Nat.mul_comm D.baseWeight ((D.H + 2) ^ (a + 1))]
          exact Nat.add_le_add_left (Nat.mul_le_mul hA hk) _
      _ = D.baseWeight * (D.H + 2) ^ (D.len + 1) + D.baseWeight * (D.H + 2) ^ D.len := by
          rw [Nat.add_right_comm, ← Nat.mul_add, Nat.sub_add_cancel hQ]
      _ ≤ D.baseWeight * (D.H + 2) ^ (2 * D.len) + D.baseWeight * (D.H + 2) ^ (2 * D.len) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hP) (Nat.mul_le_mul_left _ hL)
      _ = 2 * D.baseWeight * (D.H + 2) ^ (2 * D.len) := by ring

theorem terminal_power_mul_k_le_stage_bound : (D.H + 2) ^ D.len * D.k ≤ D.spanLevel D.len := by
  have hk : D.k ≤ D.baseWeight := by unfold baseWeight; nlinarith
  unfold spanLevel
  rw [Nat.sub_self, Nat.mul_zero, Nat.zero_add, Nat.mul_comm D.baseWeight]
  exact Nat.mul_le_mul_left _ hk

theorem succ_power_mul_step_bound_le_global {a : ℕ} (ha : a < D.len) : (D.H + 2) ^ (a + 1) * D.baseWeight ≤ D.globalWeightBound := by
  have hle : (D.H + 2) ^ (a + 1) ≤ (D.H + 2) ^ (2 * D.len) := Nat.pow_le_pow_right (by omega) (by omega)
  unfold globalWeightBound
  calc (D.H + 2) ^ (a + 1) * D.baseWeight ≤ (D.H + 2) ^ (2 * D.len) * D.baseWeight := Nat.mul_le_mul_right _ hle
    _ ≤ 2 * ((D.H + 2) ^ (2 * D.len) * D.baseWeight) := Nat.le_mul_of_pos_left _ (by norm_num)
    _ = 2 * D.baseWeight * (D.H + 2) ^ (2 * D.len) := by ring

end Data2
end ArithmeticCore.FixedDegree2.ForwardChainVanishingReduction
