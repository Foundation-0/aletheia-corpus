/- Reading edition
Develops power-of-two estimates for auxiliary polynomial parameters and bounds the
combined growth and coordinate transfer factors by an explicit exponential.
-/

import P.ExplicitBounds.C.CombinedArithmeticHeightConstant
import P.ExplicitBounds.A.AuxiliaryPresentationDegreeBounds
import P.PrimeSelection.E.ExplicitCertificateCoefficientGrowth
import P.ExplicitBounds.T.TowerArithmeticBounds

namespace ArithBounds.SubspaceTheorem2.AuxiliaryPolynomial
open ArithmeticCore ArithmeticCore.Roth2 ArithmeticCore.Roth2.Subspace2
open PrimeBounds E.TowerArith

section BasicProperties
variable {x y a b : ℕ}
private theorem mul_le_two_pow_add2 (h : x ≤ 2 ^ a) (h' : y ≤ 2 ^ b) : x * y ≤ 2 ^ (a + b) :=
  (Nat.mul_le_mul h h').trans_eq (pow_add 2 a b).symm
private theorem pow_le_two_pow_mul3 (h : x ≤ 2 ^ a) (k : ℕ) : x ^ k ≤ 2 ^ (a * k) :=
  (Nat.pow_le_pow_left h k).trans_eq (pow_mul 2 a k).symm
private theorem le_two_pow_of_exponent_le (h : x ≤ 2 ^ a) (hab : a ≤ b) : x ≤ 2 ^ b :=
  h.trans (Nat.pow_le_pow_right two_pos hab)
private theorem add_le_two_pow_succ_of_le (h : x ≤ 2 ^ a) (h' : y ≤ 2 ^ b) (hab : b ≤ a) : x + y ≤ 2 ^ (a + 1) := by
  have := le_two_pow_of_exponent_le h' hab
  rw [pow_succ]
  omega
private theorem add_one_le_two_pow_succ2 (h : x ≤ 2 ^ a) : x + 1 ≤ 2 ^ (a + 1) :=
  add_le_two_pow_succ_of_le h (b := 0) le_rfl (Nat.zero_le a)
private theorem add_le_two_pow_add_succ (h : x ≤ 2 ^ a) (h' : y ≤ 2 ^ b) : x + y ≤ 2 ^ (a + b + 1) :=
  add_le_two_pow_succ_of_le (le_two_pow_of_exponent_le h (Nat.le_add_right a b)) h' (Nat.le_add_left b a)
end BasicProperties

private theorem le_two_pow_self (x : ℕ) : x ≤ 2 ^ x := Nat.lt_two_pow_self.le

def logSizeBound2 (N q d t u : ℕ) : ℕ :=
  3 * (Nat.log 2 (importedKappa9 N q t) + Nat.log 2 (q + 1) + Nat.log 2 (d + 1) + Nat.log 2 (u + 1)) + 64

def dyadicCubeRootBound (N q : ℕ) : ℕ := 2 ^ (Nat.log 2 (N ^ 2 * (q + 1)) / 3 + 1)

def scaledLogSize (N q d t u : ℕ) : ℕ := 1024 * (logSizeBound2 N q d t u * (d + 1)) * dyadicCubeRootBound N q

def growthExponent2 (N q d t u : ℕ) : ℕ := 2 ^ 86 * (scaledLogSize N q d t u ^ 7 * (wittOrder N q t + 1) ^ 3)

structure Small2 (N q d t u z : ℕ) : Prop where
  hLogLarge : 64 ≤ z
  hNLeDAddOne : N ≤ wittOrder N q t + 1
  N_le : N ≤ 2 ^ z
  q_le_integrated_column_dimension : q ≤ 2 ^ z
  hdLe3 : d + 1 ≤ 2 ^ z
  hTLe6 : t ≤ 2 ^ z
  huLe : u ≤ 2 ^ z
  l_le : importedKappa9 N q t ≤ 2 ^ z
  kappa_le : importedKappa8 N q ≤ 2 ^ z
  r_le : substitutionPower N q t ≤ 2 ^ (2 * z)
  order : wittOrder N q t + 1 ≤ 2 ^ (2 * z)
  types : typeCount N q t ≤ 2 ^ (2 * z)

variable {N q d t u z P : ℕ}

theorem wittOrder_succ_eq (hN : 1 ≤ N) : wittOrder N q t + 1 = orderScale N t ^ 2 * (2 * importedKappa6 N q) :=
  Nat.sub_add_cancel (Nat.mul_pos (by unfold orderScale; positivity) (by unfold importedKappa6; omega))

theorem small_logSizeBound (hN : 1 ≤ N) : Small2 N q d t u (logSizeBound2 N q d t u) := by
  have log : ∀ x, x ≤ 2 ^ (Nat.log 2 x + 1) := fun x => (Nat.lt_pow_succ_log_self one_lt_two x).le
  have hs : importedKappa6 N q + 4 ≤ importedKappa8 N q := by unfold importedKappa8; omega
  have hX : orderScale N t ≤ importedKappa9 N q t := Nat.mul_le_mul_right _ (by nlinarith)
  have X₁ : 64 * N ≤ orderScale N t := Nat.le_mul_of_pos_right _ t.succ_pos
  have X₂ : t + 1 ≤ orderScale N t := Nat.le_mul_of_pos_left _ (by omega)
  have sl : 16 * importedKappa8 N q ≤ importedKappa9 N q t := le_trans (by nlinarith)
      (Nat.le_mul_of_pos_right _ t.succ_pos)
  have hl := log (importedKappa9 N q t)
  have hq := (Nat.le_succ q).trans (log (q + 1))
  have hm := (wittOrder_succ_eq (q := q) (t := t) hN).trans_le
    (mul_le_two_pow_add2 (pow_le_two_pow_mul3 (hX.trans hl) 2) ((show 2 * importedKappa6 N q ≤ _ by omega).trans hl))
  have hr : substitutionPower N q t ≤ orderScale N t * (wittOrder N q t + 1) := by
    rw [substitutionPower, orderScale, mul_right_comm]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  have hN' : N ≤ _ := (show N ≤ importedKappa9 N q t by omega).trans hl
  unfold logSizeBound2
  refine ⟨by omega, ?_, le_two_pow_of_exponent_le hN' (by omega), le_two_pow_of_exponent_le hq (by omega),
      le_two_pow_of_exponent_le (log _) (by omega),
    le_two_pow_of_exponent_le ((show t ≤ _ by omega).trans hl) (by omega),
        le_two_pow_of_exponent_le (Nat.le_of_succ_le (log (u + 1))) (by omega),
    le_two_pow_of_exponent_le hl (by omega), le_two_pow_of_exponent_le ((show importedKappa8 N q ≤ _ by omega).trans hl) (by omega),
    le_two_pow_of_exponent_le (hr.trans (mul_le_two_pow_add2 (hX.trans hl) hm)) (by omega), le_two_pow_of_exponent_le hm (by omega),
        le_two_pow_of_exponent_le (mul_le_two_pow_add2 hq hN') (by omega)⟩
  rw [wittOrder_succ_eq hN]
  exact (((show N ≤ _ by omega).trans X₁).trans (Nat.le_self_pow two_ne_zero _)).trans
    (Nat.le_mul_of_pos_right _ (by unfold importedKappa6; omega))

theorem stageCost_add_le_geometric {V : ℕ} (hV : stageIncrement N q d t + 2 + stageOverhead N q d t u ≤ V) :
    ∀ j, stageCost2 N q d t u j + V ≤ (4 * (d + 1)) ^ j * V
  | 0 => by simp [stageCost2]
  | 1 => by
    have := Nat.mul_le_mul_left d (show stageIncrement N q d t ≤ V by omega)
    rw [stageCost2]
    nlinarith [Nat.zero_le (d * V)]
  | j + 2 => by
    have ih := Nat.mul_le_mul_left (4 * (d + 1)) (stageCost_add_le_geometric hV (j + 1))
    have := Nat.mul_le_mul (Nat.sub_le d 1) (show 4 * (stageCost2 N q d t u (j + 1) + stageIncrement N q d t) + 2 +
        stageOverhead N q d t u ≤
      4 * (stageCost2 N q d t u (j + 1) + V) by omega)
    rw [stageCost2, pow_succ', mul_assoc]
    nlinarith

theorem Small2.intermediate_bounds_of_final_bound (h : Small2 N q d t u z) (hP : 1024 * (z * (d + 1)) ≤ P) :
    complexityBound N q d t u ≤ 2 ^ (2 ^ 9 * (P * (wittOrder N q t + 1))) ∧ importedKappa28 N q d t u ≤
        2 ^ (P * (wittOrder N q t + 1)) := by
  obtain ⟨hz, hzBound, hN, hq, hd', ht, hu, hl, hs, hr, hm', hy⟩ := h
  have hd := (Nat.le_succ d).trans hd'
  have hm := (Nat.le_succ _).trans hm'
  have P₂ : z ≤ z * (d + 1) := Nat.le_mul_of_pos_right z d.succ_pos
  have ha : importedKappa11 N q d t ≤ 2 ^ (6 * z) := le_two_pow_of_exponent_le
    (add_le_two_pow_add_succ (mul_le_two_pow_add2 (mul_le_two_pow_add2 (mul_le_two_pow_add2 (le_two_pow_self 2) hd)
        (pow_le_two_pow_mul3 hN 2)) (add_le_two_pow_add_succ hl hs)) (le_two_pow_self 1))
        (by omega)
  have hT : initialExponent N q d t ≤ 2 ^ (13 * z) := le_two_pow_of_exponent_le
    (add_le_two_pow_add_succ (add_le_two_pow_add_succ (mul_le_two_pow_add2 (mul_le_two_pow_add2 (add_le_two_pow_add_succ
        (mul_le_two_pow_add2 (le_two_pow_self 4) hm) (le_two_pow_self 4))
        (add_le_two_pow_add_succ hm (le_two_pow_self 1))) (add_le_two_pow_add_succ hr
    (le_two_pow_self 1))) (mul_le_two_pow_add2 (le_two_pow_self 8) ha)) (le_two_pow_self 5)) (by omega)
  have he : weightDenominator N q d t ≤ 2 ^ (7 * z) := le_two_pow_of_exponent_le
    (mul_le_two_pow_add2 hd (add_le_two_pow_add_succ (mul_le_two_pow_add2 (mul_le_two_pow_add2 (add_le_two_pow_add_succ hm
        (le_two_pow_self 1)) hN) (add_le_two_pow_add_succ hl hs)) (le_two_pow_self 1)))
        (by omega)
  have hg : scalarExponent N q t ≤ 2 ^ (4 * z) := le_two_pow_of_exponent_le
    (mul_le_two_pow_add2 (mul_le_two_pow_add2 hl hN) hr) (by omega)
  generalize hn : wittOrder N q t + 1 = n at hzBound ⊢
  have n₁ : z ≤ z * n := Nat.le_mul_of_pos_right z (by omega)
  have n₂ : z * n * 1024 ≤ P * n := (Nat.mul_right_comm _ _ _).trans_le
      (Nat.mul_le_mul_right n (by omega))
  have n₃ : P ≤ P * n := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨?_, ?_⟩
  swap
  · have hw : N.factorial ≤ 2 ^ (z * n) := le_two_pow_of_exponent_le ((Nat.factorial_le_pow N).trans (pow_le_two_pow_mul3 hN N))
        (Nat.mul_le_mul_left z hzBound)
    exact le_two_pow_of_exponent_le
      (mul_le_two_pow_add2 (add_le_two_pow_add_succ (add_le_two_pow_add_succ (add_le_two_pow_add_succ
          (add_le_two_pow_add_succ hg hr) (mul_le_two_pow_add2 he hd)) hd) (le_two_pow_self 4))
          (add_le_two_pow_add_succ (add_le_two_pow_add_succ (add_le_two_pow_add_succ
      (mul_le_two_pow_add2 (mul_le_two_pow_add2 (mul_le_two_pow_add2 (le_two_pow_self 8) (add_le_two_pow_add_succ hN
          (le_two_pow_self 1))) (add_le_two_pow_add_succ he (le_two_pow_self 1)))
          (add_le_two_pow_add_succ (add_le_two_pow_add_succ (add_le_two_pow_add_succ
      (add_le_two_pow_add_succ (add_le_two_pow_add_succ (mul_le_two_pow_add2 (le_two_pow_self 16)
          (pow_le_two_pow_mul3 (add_le_two_pow_add_succ hd (le_two_pow_self 1)) 2))
          (mul_le_two_pow_add2 (add_le_two_pow_add_succ hd (le_two_pow_self 1))
      (pow_le_two_pow_mul3 hN 2))) (mul_le_two_pow_add2 (add_le_two_pow_add_succ hd (le_two_pow_self 1)) hN))
          (mul_le_two_pow_add2 (le_two_pow_self 2) hN)) hd)
          (le_two_pow_self 3))) (add_le_two_pow_add_succ
      (add_le_two_pow_add_succ (mul_le_two_pow_add2 (mul_le_two_pow_add2 (le_two_pow_self 16)
          (pow_le_two_pow_mul3 (add_le_two_pow_add_succ hd (le_two_pow_self 1)) 2))
          (add_le_two_pow_add_succ (add_le_two_pow_add_succ (add_le_two_pow_add_succ (add_le_two_pow_add_succ
      (add_le_two_pow_add_succ (add_le_two_pow_add_succ (le_two_pow_self 2) (mul_le_two_pow_add2 hy hd))
          (mul_le_two_pow_add2 (mul_le_two_pow_add2 (add_le_two_pow_add_succ hd (le_two_pow_self 2)) hg) hy))
          (mul_le_two_pow_add2 (mul_le_two_pow_add2
      hg hy) hd)) hy) (mul_le_two_pow_add2 (mul_le_two_pow_add2 hr hy) hd)) (mul_le_two_pow_add2 hr hd))) hN) (le_two_pow_self 1)))
          (add_le_two_pow_add_succ (mul_le_two_pow_add2 (le_two_pow_self 2) hw)
      (mul_le_two_pow_add2 (mul_le_two_pow_add2 (mul_le_two_pow_add2 (le_two_pow_self 64) (pow_le_two_pow_mul3
          (add_le_two_pow_add_succ hd (le_two_pow_self 1)) 3))
          (add_le_two_pow_add_succ hu (le_two_pow_self 1))) hN)))
      (le_two_pow_self 1))) (by omega)
  have hD : baseWeightBound N q d t ≤ 2 ^ (17 * z) := le_two_pow_of_exponent_le
    (mul_le_two_pow_add2 (mul_le_two_pow_add2 hN (add_le_two_pow_add_succ hl hs)) hT) (by omega)
  have hw : (baseWeightBound N q d t + 2 * wittOrder N q t + 4) ^ (4 * wittOrder N q t + 2) ≤ 2 ^ (80 * (z * n)) :=
    le_two_pow_of_exponent_le (pow_le_two_pow_mul3 (le_two_pow_of_exponent_le (b :=
        20 * z) (add_le_two_pow_add_succ (add_le_two_pow_add_succ hD (mul_le_two_pow_add2 (le_two_pow_self 2) hm))
        (le_two_pow_self 4))
        (by omega)) _)
      ((Nat.mul_le_mul_left _ (show _ ≤ 4 * n by omega)).trans_eq (by ring))
  have hκ : stageIncrement N q d t ≤ 2 ^ (100 * (z * n)) := le_two_pow_of_exponent_le
    (add_le_two_pow_add_succ hw (mul_le_two_pow_add2 (add_le_two_pow_add_succ hm (le_two_pow_self 1)) hD)) (by omega)
  have hc : stageOverhead N q d t u ≤ 2 ^ (150 * (z * n)) := le_two_pow_of_exponent_le
    (mul_le_two_pow_add2 (mul_le_two_pow_add2 (mul_le_two_pow_add2 hd hN) (add_le_two_pow_add_succ hu (le_two_pow_self 1)))
        (add_le_two_pow_add_succ (add_le_two_pow_add_succ (mul_le_two_pow_add2 (mul_le_two_pow_add2
            (le_two_pow_self 2) hT) (add_le_two_pow_add_succ
    (mul_le_two_pow_add2 (mul_le_two_pow_add2 (le_two_pow_self 2) ha) he) (mul_le_two_pow_add2 (le_two_pow_self 2) ha))) hT)
        (mul_le_two_pow_add2 (mul_le_two_pow_add2 (le_two_pow_self 2) hκ) hN))) (by
    omega)
  have hE : stageCost2 N q d t u (d + 1) ≤ 2 ^ (3 * (P * n)) := by
    have e : (2 + z) * (d + 1) ≤ 2 * (z * (d + 1)) :=
        (Nat.mul_le_mul_right _ (show _ ≤ 2 * z by omega)).trans_eq (by ring)
    exact le_two_pow_of_exponent_le (((Nat.le_add_right _ _).trans (stageCost_add_le_geometric le_rfl (d +
        1))).trans (mul_le_two_pow_add2 (pow_le_two_pow_mul3
      (mul_le_two_pow_add2 (show 4 ≤ 2 ^ 2 by norm_num) hd') _) (add_le_two_pow_add_succ (add_le_two_pow_add_succ hκ
          (le_two_pow_self 2)) hc))) (by omega)
  have hEBound := (auxiliary_level_exponent_monotone N q d t u (Nat.le_succ d)).trans hE
  have hG : stageExponent3 N q d t u (d + 1) ≤ 2 ^ (4 * (P * n)) := le_two_pow_of_exponent_le
    (add_le_two_pow_add_succ (add_le_two_pow_add_succ (mul_le_two_pow_add2 (le_two_pow_self 4)
        (add_le_two_pow_add_succ hEBound hκ)) (le_two_pow_self 2)) hc) (by omega)
  replace hw : defaultVariableWeight N q d t ≤ 2 ^ (30 * z) := le_two_pow_of_exponent_le
    (add_le_two_pow_add_succ (add_le_two_pow_add_succ (add_le_two_pow_add_succ (add_le_two_pow_add_succ
        (mul_le_two_pow_add2 (mul_le_two_pow_add2 (le_two_pow_self 4) ha) he) (mul_le_two_pow_add2
        (le_two_pow_self 4) ha))
        (mul_le_two_pow_add2 (mul_le_two_pow_add2 hg
    hy) (add_le_two_pow_add_succ (mul_le_two_pow_add2 (mul_le_two_pow_add2 (le_two_pow_self 8) hd) hN)
        (le_two_pow_self 8)))) (mul_le_two_pow_add2 (le_two_pow_self 4) hN))
        (le_two_pow_self 4)) (by omega)
  exact le_two_pow_of_exponent_le
    (pow_le_two_pow_mul3 (add_le_two_pow_add_succ (add_le_two_pow_add_succ (add_le_two_pow_add_succ
        (add_le_two_pow_add_succ (add_le_two_pow_add_succ
        (add_le_two_pow_add_succ (add_le_two_pow_add_succ (add_le_two_pow_add_succ (add_le_two_pow_add_succ
            (add_le_two_pow_add_succ (add_le_two_pow_add_succ (add_le_two_pow_add_succ (add_le_two_pow_add_succ
    (add_le_two_pow_add_succ (add_le_two_pow_add_succ (add_le_two_pow_add_succ (add_le_two_pow_add_succ
        (add_le_two_pow_add_succ hN hq) hd) ht) hu) hm) hr) ha) hT) he) hg) hD) hκ) hc)
        hE) hG) hw) hy)
    (le_two_pow_self 10)) 8) (by omega)

theorem scaled_log_le_scaledLogSize : 1024 * (logSizeBound2 N q d t u * (d + 1)) ≤ scaledLogSize N q d t u :=
  Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)

theorem card_le_pow_two_of_fixed_squares (hN : 1 ≤ N) : Fintype.card (PresentationVariable N q d) * d ≤ 2 ^ 15 *
    scaledLogSize N q d t u ^ 3 := by
  have e : Fintype.card (PresentationVariable N q d) ≤ 16 * (N ^ 2 * (q + 1)) * (d + 1) := by
    have h₁ : N * (N - 1) ≤ N ^ 2 := sq N ▸ Nat.mul_le_mul_left N (Nat.sub_le N 1)
    have h₂ : N ≤ N ^ 2 := Nat.le_self_pow two_ne_zero N
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, mul_comm (N - 1) N]
    nlinarith [Nat.mul_le_mul_left d h₁, Nat.mul_le_mul_left q h₁, Nat.mul_le_mul_left q h₂,
      Nat.mul_le_mul_left d (hN.trans h₂), Nat.mul_le_mul_left q (hN.trans h₂),
          Nat.zero_le (N ^ 2 * q * d)]
  have c : N ^ 2 * (q + 1) ≤ dyadicCubeRootBound N q ^ 3 :=
    (le_two_pow_of_exponent_le (Nat.lt_pow_succ_log_self one_lt_two _).le (by omega)).trans_eq (pow_mul 2 _ 3)
  have s : (d + 1) * dyadicCubeRootBound N q ≤ scaledLogSize N q d t u := Nat.mul_le_mul_right _
    ((Nat.le_mul_of_pos_left _ (by unfold logSizeBound2; omega)).trans
        (Nat.le_mul_of_pos_left _ (by norm_num)))
  calc _ ≤ 16 * dyadicCubeRootBound N q ^ 3 * (d + 1) * (d + 1) ^ 2 := Nat.mul_le_mul (e.trans (by gcongr))
        (d.le_succ.trans (Nat.le_self_pow two_ne_zero _))
    _ = 16 * ((d + 1) * dyadicCubeRootBound N q) ^ 3 := by ring
    _ ≤ _ := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left s 3)

theorem scaledLogSize_product_bounds (hN : 1 ≤ N) : logSizeBound2 N q d t u * 1024 ≤ scaledLogSize N q d t u * (wittOrder N q t + 1) ∧
    scaledLogSize N q d t u * (wittOrder N q t + 1) ≤ scaledLogSize N q d t u ^ 7 * (wittOrder N q t + 1) ^ 3 :=
  ⟨(((mul_comm _ _).trans_le (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ d.succ_pos))).trans
      scaled_log_le_scaledLogSize).trans
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)),
    Nat.mul_le_mul (Nat.le_self_pow (by omega) _) (Nat.le_self_pow (by omega) _)⟩

theorem growth_mul_transfer_bound_le_two_pow (hN : 1 ≤ N) : (enlargeGrowth explicitGrowth (Fintype.card
    (PresentationVariable N q d) * d) (d + 1)
    (wittOrder N q t + 1)
    (IntegralCoordinateTransfer.transferBound (5 * complexityBound N q d t u ^ 2)) +
        1) * IntegralCoordinateTransfer.transferBound (5 * complexityBound N q d t u ^ 2) ≤
            2 ^ growthExponent2 N q d t u := by
  have h := small_logSizeBound (q := q) (d := d) (t := t) (u := u) hN
  have hz := h.hLogLarge
  have hP := scaled_log_le_scaledLogSize (N := N) (q := q) (d := d) (t := t) (u := u)
  have z₁ : logSizeBound2 N q d t u ≤ logSizeBound2 N q d t u * (d + 1) := Nat.le_mul_of_pos_right _ d.succ_pos
  have z₂ : d + 1 ≤ logSizeBound2 N q d t u * (d + 1) := Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨s₁, s₂⟩ := scaledLogSize_product_bounds (q := q) (d := d) (t := t) (u := u) hN
  have hk := le_two_pow_of_exponent_le (b := 2 ^ 17 * (scaledLogSize N q d t u * (wittOrder N q t + 1)))
    (code_size_le_two_pow (by omega) (mul_le_two_pow_add2 (show 5 ≤ 2 ^ 3 by norm_num) (pow_le_two_pow_mul3
        (h.intermediate_bounds_of_final_bound hP).1 2))) (by omega)
  have hB := enlarged_growth_le_two_pow (s := d + 1) (by omega) (by omega) (card_le_pow_two_of_fixed_squares hN) (Nat.succ_pos _)
    (le_two_pow_of_exponent_le (mul_le_two_pow_add2 (show 4 ≤ 2 ^ 2 by norm_num) h.order) (by omega)) hk
  refine le_two_pow_of_exponent_le (mul_le_two_pow_add2 (add_one_le_two_pow_succ2 hB) hk) ?_
  rw [growthExponent2, mul_assoc (_ ^ 7), ← pow_succ]
  generalize scaledLogSize N q d t u ^ 7 * (wittOrder N q t + 1) ^ 3 = w at s₂ ⊢
  omega

theorem growthExponent_le_explicit {n R t' : ℕ} (hn : 2 ≤ n) (h₁ : 1 ≤ N) (hN : N ≤ 2 ^ n)
    (ht : t' + 1 ≤ 4 * (n + R + 1) * (n ^ 2 * (t + 1)))
    (hu : u ≤ 2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1)) :
    growthExponent2 N (R ^ n) d t' u ≤ 2 ^ 109 * ((16 * (n + R + 1)) ^ (3 * n + 38) *
      ((d + 1) ^ 7 * (t + 1) ^ 6 * (Nat.log 2 ((d + 1) * (t + 1)) + 1) ^ 7)) := by
  have log : ∀ {x a : ℕ}, x ≤ 2 ^ a → Nat.log 2 x ≤ a := fun h =>
    (Nat.log_mono_right h).trans_eq (Nat.log_pow one_lt_two _)
  have hdt := (Nat.lt_pow_succ_log_self one_lt_two ((d + 1) * (t + 1))).le
  have hd := (Nat.le_mul_of_pos_right (d + 1) t.succ_pos).trans hdt
  have ht₀ := (Nat.le_mul_of_pos_left (t + 1) d.succ_pos).trans hdt
  have hq : R ^ n + 1 ≤ (n + R + 1) ^ n := Nat.pow_lt_pow_left (by omega) (by omega)
  have hR := pow_le_two_pow_mul3 (le_two_pow_self R) n
  have sq : R * n + 3 * n + R + 3 ≤ (n + R + 1) ^ 2 := by
    nlinarith [Nat.zero_le (R * R), Nat.zero_le (R * n)]
  have hb : importedKappa6 N (R ^ n) ≤ (n + R + 1) ^ 2 := by
    have := log (mul_le_two_pow_add2 (mul_le_two_pow_add2 (show 8 ≤ 2 ^ 3 by norm_num) (add_one_le_two_pow_succ2 hR)) hN)
    unfold importedKappa6
    omega
  have hρ := le_two_pow_self (n + R + 1)
  have hb' := hb.trans (pow_le_two_pow_mul3 hρ 2)
  have ht' := ht.trans (mul_le_two_pow_add2 (mul_le_two_pow_add2 (le_two_pow_self 4) hρ) (mul_le_two_pow_add2
      (pow_le_two_pow_mul3 (le_two_pow_self n) 2) ht₀))
  have hl := log (x := importedKappa9 N (R ^ n) t') (mul_le_two_pow_add2
      (mul_le_two_pow_add2 (mul_le_two_pow_add2 (show 16 ≤ 2 ^ 4 by norm_num) hN) (add_le_two_pow_add_succ (add_le_two_pow_add_succ hb'
    (mul_le_two_pow_add2 (le_two_pow_self 2) (add_le_two_pow_add_succ (add_le_two_pow_add_succ hN (mul_le_two_pow_add2
        (add_one_le_two_pow_succ2 hb') hN)) hb'))) (le_two_pow_self 4))) ht')
  have hu' := log (add_one_le_two_pow_succ2 (hu.trans (mul_le_two_pow_add2 (mul_le_two_pow_add2
      (mul_le_two_pow_add2 (mul_le_two_pow_add2 (le_two_pow_self 2) hR) (pow_le_two_pow_mul3 (le_two_pow_self n) 2)) hρ) ht₀)))
  have hY : dyadicCubeRootBound N (R ^ n) ^ 3 ≤ 8 * (4 * (n + R + 1)) ^ n :=
    calc _ ≤ 2 ^ (3 + Nat.log 2 (N ^ 2 * (R ^ n + 1))) := le_two_pow_of_exponent_le (pow_le_two_pow_mul3 le_rfl 3) (by omega)
      _ ≤ 8 * ((2 ^ n) ^ 2 * (n + R + 1) ^ n) := (pow_add 2 3 _).trans_le (Nat.mul_le_mul_left _
          ((Nat.pow_log_le_self 2 (by positivity)).trans
              (Nat.mul_le_mul (Nat.pow_le_pow_left hN 2) hq)))
      _ = _ := by rw [mul_pow, show 4 ^ n = 2 ^ n * 2 ^ n from mul_pow 2 2 n, pow_two]
  have hq' := log (add_one_le_two_pow_succ2 hR)
  have hd' := log hd
  have hnLe : n ≤ n + R + 1 := by omega
  rw [growthExponent2, scaledLogSize, logSizeBound2, wittOrder_succ_eq h₁, orderScale]
  generalize hL : Nat.log 2 ((d + 1) * (t + 1)) + 1 = L at *
  have L₁ : (n + R + 1) ^ 2 ≤ (n + R + 1) ^ 2 * L := Nat.le_mul_of_pos_right _ (by omega)
  have L₂ : 9 * L ≤ (n + R + 1) ^ 2 * L := Nat.mul_le_mul_right _ (by omega)
  generalize hz : 3 * (_ + Nat.log 2 (u + 1)) + 64 = z
  have z₁ : z ≤ 64 * ((n + R + 1) ^ 2 * L) := by omega
  have Y₁ : dyadicCubeRootBound N (R ^ n) ^ 7 ≤ (8 * (4 * (n + R + 1)) ^ n) ^ 3 :=
    ((Nat.pow_le_pow_right (Nat.two_pow_pos _) (by norm_num)).trans_eq (pow_mul _ 3 3)).trans
        (Nat.pow_le_pow_left hY 3)
  generalize n + R + 1 = ρ at *
  calc _ ≤ 2 ^ 86 * ((1024 * (64 * (ρ ^ 2 * L) * (d + 1))) ^ 7 * (8 * (4 * ρ) ^ n) ^ 3 *
        ((64 * 2 ^ n * (4 * ρ * (ρ ^ 2 * (t + 1)))) ^ 2 * (2 * ρ ^ 2)) ^ 3) := by
        rw [mul_pow _ (dyadicCubeRootBound _ _)]
        gcongr
        exact ht.trans (by gcongr)
    _ = 2 ^ 106 * (((2 * 2 * (4 * ρ)) ^ n) ^ 3 * (16 * ρ) ^ 38 * ((d + 1) ^ 7 * (t +
        1) ^ 6 * L ^ 7)) := by
        simp only [mul_pow _ _ n]
        ring
    _ ≤ _ := by
        rw [show 2 * 2 * (4 * ρ) = 16 * ρ by ring, ← pow_mul, ← pow_add, mul_comm n]
        exact Nat.mul_le_mul_right _ (by norm_num)

end ArithBounds.SubspaceTheorem2.AuxiliaryPolynomial
