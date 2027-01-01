import Erdos1183.TerminalBinomial
import Erdos1183.TerminalDyadic

/-! Exact geometric tail bound in bits for the deterministic dyadic
split. The potential is multiplied by four because a pair of adjacent
levels uses the same tilt and each level uses two splits. -/

namespace Erdos1183.Terminal

open Finset

def maskBits (d L Z q : ℕ) :=
  1 + ((q+1)*(2*d/2^q)+d/2^q+1) + ((q+1)*(2*Z+2*L/2^q)+d/2^q+1)

def maskPotential (d L q : ℕ) := (2*q+4)*(4*d+2*L)/2^q
def maskLoss (Z n : ℕ) := (n+1)*(2*Z)+3

theorem mask_bits (d L Z q : ℕ) :
    thresholdCost d (2^q) (2*Z+2*L/2^q) ≤ 2^maskBits d L Z q := by
  unfold thresholdCost maskBits
  rw [Nat.pow_add,Nat.pow_add 2 1,Nat.pow_one]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (binom_bits d _ q)) (binom_bits d _ q)

theorem mask_potential_step (d L q : ℕ) :
    (q+1)*(2*d/2^q+2*L/2^q) + 2*(d/2^q) + maskPotential d L (q+1) ≤
      maskPotential d L q := by
  let t := 2^q
  let W := 4*d+2*L
  have ht : 0 < t := Nat.pow_pos (by decide)
  have hp : maskPotential d L (q+1) = (q+3)*W/t := by
    unfold maskPotential
    rw [show 2*(q+1)+4=2*(q+3) by omega,Nat.pow_succ,Nat.mul_comm (2^q) 2,
      Nat.mul_assoc,Nat.mul_div_mul_left _ _ (by decide : 0 < 2)]
  have hsum : 2*d/t+2*L/t+2*(d/t) ≤ W/t := by
    apply (Nat.le_div_iff_mul_le ht).mpr
    rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc 2]
    have h1 := Nat.div_mul_le_self (2*d) t
    have h2 := Nat.div_mul_le_self (2*L) t
    have h3 := Nat.div_mul_le_self d t
    unfold W
    omega
  have hbig : (q+1)*(2*d/t+2*L/t) + 2*(d/t) ≤ (q+1)*(W/t) := by
    have hh := Nat.mul_le_mul_left (q+1) hsum
    rw [Nat.mul_add (q+1)] at hh
    have hle : 2*(d/t) ≤ (q+1)*(2*(d/t)) := Nat.le_mul_of_pos_left _ (Nat.succ_pos q)
    omega
  rw [hp]
  apply (Nat.le_div_iff_mul_le ht).mpr
  calc
    _ ≤ ((q+1)*(W/t)+(q+3)*W/t)*t := Nat.mul_le_mul_right _ (Nat.add_le_add_right hbig _)
    _ = (q+1)*(W/t*t)+((q+3)*W/t)*t := by rw [Nat.add_mul,Nat.mul_assoc]
    _ ≤ (q+1)*W+(q+3)*W := Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _))
      (Nat.div_mul_le_self _ _)
    _ = (2*q+4)*W := by ring

theorem mask_budget (d L Z q n : ℕ) (h : q ≤ n) :
    maskBits d L Z q + maskPotential d L (q+1) ≤ maskPotential d L q + maskLoss Z n := by
  have hs := mask_potential_step d L q
  rw [Nat.mul_add] at hs
  have hle : (q+1)*(2*Z) ≤ (n+1)*(2*Z) := Nat.mul_le_mul_right _ (Nat.succ_le_succ h)
  unfold maskBits maskLoss
  rw [Nat.mul_add (q+1) (2*Z)]
  omega

def levelBound (L Z j : ℕ) := 2*Z + 2*L / splitGap j

theorem dyadic_cost_bits (d L Z j : ℕ) :
    dyadicCost d (levelBound L Z) j ≤ 2^(2*maskBits d L Z (j/2)) := by
  rw [Nat.mul_comm 2 (maskBits _ _ _ _),Nat.pow_mul]
  exact Nat.pow_le_pow_left (mask_bits d L Z (j/2)) _

theorem dyadic_pair_bits (d L Z q : ℕ) :
    dyadicCost d (levelBound L Z) (2*q) * dyadicCost d (levelBound L Z) (2*q+1) ≤
      2^(4*maskBits d L Z q) := by
  apply (Nat.mul_le_mul (dyadic_cost_bits _ _ _ _) (dyadic_cost_bits _ _ _ _)).trans
  rw [← Nat.pow_add,show 2*q/2=q by omega,show (2*q+1)/2=q by omega]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem dyadic_total_bits {k n : ℕ} (d L Z : ℕ) (hk : k ≤ n) :
    dyadicTotal d (levelBound L Z) (2*k) (2*n) ≤
      2^(4*(maskPotential d L k+(n-k)*maskLoss Z n)) := by
  have haux : ∀ q, k ≤ q → q ≤ n →
      dyadicTotal d (levelBound L Z) (2*k) (2*q) * 2^(4*maskPotential d L q) ≤
        2^(4*(maskPotential d L k+(q-k)*maskLoss Z n)) := by
    intro q hq
    induction q, hq using Nat.le_induction with
    | base => intro _; simp [dyadicTotal]
    | succ q hle ih =>
      intro hqn
      let W := dyadicTotal d (levelBound L Z) (2*k) (2*q)
      let f := dyadicCost d (levelBound L Z)
      have he : dyadicTotal d (levelBound L Z) (2*k) (2*(q+1)) = W*(f (2*q)*f (2*q+1)) := by
        unfold W f dyadicTotal
        rw [show 2*(q+1)=2*q+1+1 by omega,prod_Ico_succ_top (by omega),
          prod_Ico_succ_top (by omega),Nat.mul_assoc]
      have hb := mask_budget d L Z q n (by omega)
      have hh := ih (by omega)
      rw [he,Nat.mul_assoc]
      calc
        _ ≤ W*(2^(4*maskBits d L Z q)*2^(4*maskPotential d L (q+1))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (dyadic_pair_bits _ _ _ _))
        _ ≤ W*(2^(4*maskPotential d L q)*2^(4*maskLoss Z n)) := by
          rw [← Nat.pow_add,← Nat.pow_add]
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
        _ ≤ 2^(4*(maskPotential d L k+(q-k)*maskLoss Z n))*2^(4*maskLoss Z n) := by
          rw [← Nat.mul_assoc]
          exact Nat.mul_le_mul_right _ hh
        _ = _ := by
          rw [← Nat.pow_add,show q+1-k=q-k+1 by omega,Nat.add_mul (q-k) 1,one_mul]
          congr 1
          omega
  exact (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < 2))).trans (haux n hk le_rfl)

end Erdos1183.Terminal
