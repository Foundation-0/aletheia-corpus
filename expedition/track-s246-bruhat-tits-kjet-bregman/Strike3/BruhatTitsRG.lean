-- SPDX-License-Identifier: MIT
/-
Part A: Twisted monopole Schur renormalization on the rooted p-ary tree T_{p,L}
(the depth-L ball of the Bruhat-Tits tree of Q_p when p is prime) and the
subcritical / critical-supercritical dichotomy rho < p versus rho >= p.

Every statement below only uses a natural branching number p >= 2; primality of p
is never needed, so the results apply to all rooted p-ary trees.
Pure-Init Lean 4.36.0, axioms strictly within [propext, Quot.sound].
-/

import Strike3.RatQ

namespace Strike3.BruhatTitsRG

open Strike3.RatQ

/-- Exact single-level p-ary star Schur complement conductance:
    eliminating p identical children each with edge conductance w and subtree conductance g
    yields p * (w - w^2 / (w + g)) = p / (1/w + 1/g).
    DEGENERATE p = 0 CONVENTION: the statement is quantified over all p : Nat, including
    p = 0, where both sides reduce to 0 under RatQ's totalized convention inv 0 = 0
    (see PreRat.inv). The p = 0 case carries no tree content; every substantive result
    below imposes 2 ≤ p. -/
def starSchurConductance (p : Nat) (w g : RatQ) : RatQ :=
  RatQ.ofNat p * (w - (w * w) / (w + g))

theorem star_schur_elim_exact (p : Nat) (w g : RatQ) (hw : 0 < w) (hg : 0 < g) :
    starSchurConductance p w g = RatQ.ofNat p / (1 / w + 1 / g) := by
  have hwne : w ≠ 0 := RatQ.ne_of_gt hw
  have hgne : g ≠ 0 := RatQ.ne_of_gt hg
  have hwgpos : 0 < w + g := by
    have := RatQ.add_lt_add hw hg
    rwa [RatQ.add_zero] at this
  have hwgne : w + g ≠ 0 := RatQ.ne_of_gt hwgpos
  have hwg_prod_ne : w * g ≠ 0 := RatQ.ne_of_gt (RatQ.mul_pos hw hg)
  have h1 : w - (w * w) / (w + g) = (w * g) / (w + g) := by
    calc w - (w * w) / (w + g)
        = (w * (w + g)) / (w + g) - (w * w) / (w + g) := by rw [RatQ.mul_div_cancel hwgne]
      _ = (w * (w + g) - w * w) / (w + g) := RatQ.div_sub_div_same _ _ _
      _ = (w * g) / (w + g) := by
          congr 1
          rw [RatQ.mul_add, RatQ.sub_eq_add_neg, RatQ.add_comm (w * w), RatQ.add_assoc,
              RatQ.add_neg_cancel, RatQ.add_zero]
  have h2 : (1 : RatQ) / w + 1 / g = (w + g) / (w * g) := by
    have ha : (1 : RatQ) / w = g / (w * g) := by
      calc (1 : RatQ) / w = (1 / w) * (g / g) := by rw [RatQ.div_self hgne, RatQ.mul_one]
        _ = (1 * g) / (w * g) := RatQ.div_mul_div 1 w g g hwne hgne
        _ = g / (w * g) := by rw [RatQ.one_mul]
    have hb : (1 : RatQ) / g = w / (w * g) := by
      calc (1 : RatQ) / g = (w / w) * (1 / g) := by rw [RatQ.div_self hwne, RatQ.one_mul]
        _ = (w * 1) / (w * g) := RatQ.div_mul_div w w 1 g hwne hgne
        _ = w / (w * g) := by rw [RatQ.mul_one]
    rw [ha, hb, RatQ.div_add_div_same, RatQ.add_comm g w]
  unfold starSchurConductance
  rw [h1, h2]
  change RatQ.ofNat p * ((w * g) / (w + g)) = RatQ.ofNat p * RatQ.inv ((w + g) / (w * g))
  rw [RatQ.inv_div hwgne hwg_prod_ne]

theorem star_schur_resistance_step (p : Nat) (hp : 0 < p) (w g : RatQ) (hw : 0 < w) (hg : 0 < g) :
    RatQ.inv (starSchurConductance p w g) = (1 / w + 1 / g) / RatQ.ofNat p := by
  rw [star_schur_elim_exact p w g hw hg]
  have hp_ne : RatQ.ofNat p ≠ 0 := RatQ.ne_of_gt (RatQ.ofNat_pos hp)
  have hr_pos : 0 < 1 / w + 1 / g := by
    have h1 : (0 : RatQ) < 1 / w := RatQ.div_pos (by decide) hw
    have h2 : (0 : RatQ) < 1 / g := RatQ.div_pos (by decide) hg
    have := RatQ.add_lt_add h1 h2
    rwa [RatQ.add_zero] at this
  exact RatQ.inv_div hp_ne (RatQ.ne_of_gt hr_pos)

/-- Normalized depth-L Bruhat-Tits Schur decimation resistance recurrence:
    R_0(p, rho) = 0,  R_{L+1}(p, rho) = 1 + (rho / p) * R_L(p, rho). -/
def schurRes (p : Nat) (rho : RatQ) : Nat → RatQ
  | 0 => 0
  | L + 1 => 1 + (rho / RatQ.ofNat p) * schurRes p rho L

theorem schurRes_zero (p : Nat) (rho : RatQ) : schurRes p rho 0 = 0 := rfl

theorem schurRes_succ (p : Nat) (rho : RatQ) (L : Nat) :
    schurRes p rho (L + 1) = 1 + (rho / RatQ.ofNat p) * schurRes p rho L := rfl

theorem schurRes_one (p : Nat) (rho : RatQ) : schurRes p rho 1 = 1 := by
  rw [schurRes_succ, schurRes_zero, RatQ.mul_zero, RatQ.add_zero]

private theorem geomSum_step (q : RatQ) (k : Nat) :
    1 + q * RatQ.sumNat k (fun j => q ^ j) = RatQ.sumNat (k + 1) (fun j => q ^ j) := by
  induction k with
  | zero =>
    rw [RatQ.sumNat_zero, RatQ.mul_zero, RatQ.add_zero, RatQ.sumNat_succ, RatQ.sumNat_zero,
        RatQ.zero_add, RatQ.pow_zero]
  | succ m ihm =>
    rw [RatQ.sumNat_succ, RatQ.mul_add, ← RatQ.add_assoc, ihm]
    rw [RatQ.sumNat_succ (m + 1), RatQ.pow_succ, RatQ.mul_comm (q ^ m) q]

/-- Exact geometric-series closed form: R_L(p, rho) = sum_{k=0}^{L-1} (rho / p)^k.
    DEGENERATE p = 0 CONVENTION: quantified over all p : Nat. At p = 0 the totalized
    convention inv 0 = 0 gives rho / p = 0, so both sides equal 0 at L = 0 and 1 at
    L ≥ 1 (only the k = 0 term 0^0 = 1 survives); no tree content is claimed there.
    Every substantive resistance theorem below imposes 2 ≤ p. -/
theorem schurRes_eq_geomSum (p : Nat) (rho : RatQ) (L : Nat) :
    schurRes p rho L = RatQ.sumNat L (fun k => (rho / RatQ.ofNat p) ^ k) := by
  induction L with
  | zero => rfl
  | succ k ih =>
    rw [schurRes_succ, ih]
    exact geomSum_step (rho / RatQ.ofNat p) k

/-- Exact Schur decimation semigroup composition law:
    R_{L1 + L2}(p, rho) = R_{L1}(p, rho) + (rho / p)^{L1} * R_{L2}(p, rho). -/
theorem schurRes_semigroup (p : Nat) (rho : RatQ) (L1 L2 : Nat) :
    schurRes p rho (L1 + L2) =
      schurRes p rho L1 + (rho / RatQ.ofNat p) ^ L1 * schurRes p rho L2 := by
  rw [schurRes_eq_geomSum, schurRes_eq_geomSum, schurRes_eq_geomSum]
  rw [RatQ.sumNat_split L1 L2]
  congr 1
  rw [← RatQ.sumNat_mul_left]
  exact RatQ.sumNat_congr (fun k _ => RatQ.pow_add (rho / RatQ.ofNat p) L1 k)

private theorem geomSum_cleared (q : RatQ) (L : Nat) :
    (1 - q) * RatQ.sumNat L (fun k => q ^ k) = 1 - q ^ L := by
  induction L with
  | zero =>
    rw [RatQ.sumNat_zero, RatQ.mul_zero, RatQ.pow_zero, RatQ.sub_self]
  | succ k ih =>
    rw [← geomSum_step q k, RatQ.mul_add, RatQ.mul_one, ← RatQ.mul_assoc,
        RatQ.mul_comm (1 - q) q, RatQ.mul_assoc, ih, RatQ.mul_sub, RatQ.mul_one]
    have hpow : q * q ^ k = q ^ (k + 1) := by rw [RatQ.pow_succ, RatQ.mul_comm]
    rw [hpow, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg]
    rw [RatQ.add_assoc, ← RatQ.add_assoc (-q) q, RatQ.neg_add_cancel, RatQ.zero_add]

/-- Exact cleared-denominator geometric series identity (valid for ALL rho, including rho = p):
    (p - rho) * R_L(p, rho) = p * (1 - (rho / p)^L). -/
theorem schurRes_cleared_closed_form (p : Nat) (hp : 2 ≤ p) (rho : RatQ) (L : Nat) :
    (RatQ.ofNat p - rho) * schurRes p rho L =
      RatQ.ofNat p * (1 - (rho / RatQ.ofNat p) ^ L) := by
  have hp_ne : RatQ.ofNat p ≠ 0 := RatQ.ne_of_gt (RatQ.ofNat_pos (by omega))
  have hfac : RatQ.ofNat p - rho = RatQ.ofNat p * (1 - rho / RatQ.ofNat p) := by
    rw [RatQ.mul_sub, RatQ.mul_one, RatQ.mul_div_assoc, RatQ.mul_comm (RatQ.ofNat p) rho,
        RatQ.mul_div_cancel hp_ne]
  rw [hfac, RatQ.mul_assoc, schurRes_eq_geomSum, geomSum_cleared]

theorem schurRes_nonneg (p : Nat) (hp : 2 ≤ p) (rho : RatQ) (hrho : 0 ≤ rho) (L : Nat) :
    0 ≤ schurRes p rho L := by
  rw [schurRes_eq_geomSum]
  have hq : 0 ≤ rho / RatQ.ofNat p := RatQ.div_nonneg hrho (RatQ.ofNat_pos (by omega))
  exact RatQ.sumNat_nonneg (fun k _ => RatQ.pow_nonneg hq k)

theorem schurRes_ge_one (p : Nat) (hp : 2 ≤ p) (rho : RatQ) (hrho : 0 ≤ rho)
    (L : Nat) (hL : 1 ≤ L) :
    1 ≤ schurRes p rho L := by
  cases L with
  | zero => omega
  | succ k =>
    rw [schurRes_succ]
    have hq : 0 ≤ rho / RatQ.ofNat p := RatQ.div_nonneg hrho (RatQ.ofNat_pos (by omega))
    have hterm : 0 ≤ (rho / RatQ.ofNat p) * schurRes p rho k :=
      RatQ.mul_nonneg hq (schurRes_nonneg p hp rho hrho k)
    have := RatQ.add_le_add_left hterm 1
    rwa [RatQ.add_zero] at this

theorem schurRes_pos (p : Nat) (hp : 2 ≤ p) (rho : RatQ) (hrho : 0 ≤ rho)
    (L : Nat) (hL : 1 ≤ L) :
    0 < schurRes p rho L :=
  RatQ.lt_of_lt_of_le (by decide : (0 : RatQ) < 1) (schurRes_ge_one p hp rho hrho L hL)

/-- Exact rational continuum limit of normalized Schur resistance in the subcritical regime rho < p. -/
def schurResInf (p : Nat) (rho : RatQ) : RatQ :=
  RatQ.ofNat p / (RatQ.ofNat p - rho)

theorem schurResInf_pos (p : Nat) (hp : 2 ≤ p) (rho : RatQ) (hlt : rho < RatQ.ofNat p) :
    0 < schurResInf p rho :=
  RatQ.div_pos (RatQ.ofNat_pos (by omega)) (RatQ.sub_pos_iff.mpr hlt)

/-- Exact subcritical gap identity:
    R_inf(p, rho) - R_L(p, rho) = R_inf(p, rho) * (rho / p)^L. -/
theorem schurRes_subcritical_limit_gap (p : Nat) (hp : 2 ≤ p) (rho : RatQ)
    (hlt : rho < RatQ.ofNat p) (L : Nat) :
    schurResInf p rho - schurRes p rho L =
      schurResInf p rho * (rho / RatQ.ofNat p) ^ L := by
  have hd_pos : 0 < RatQ.ofNat p - rho := RatQ.sub_pos_iff.mpr hlt
  have hd_ne : RatQ.ofNat p - rho ≠ 0 := RatQ.ne_of_gt hd_pos
  have hcl := schurRes_cleared_closed_form p hp rho L
  have hRL : schurRes p rho L =
      (RatQ.ofNat p * (1 - (rho / RatQ.ofNat p) ^ L)) / (RatQ.ofNat p - rho) := by
    rw [← hcl, RatQ.mul_comm, RatQ.mul_div_cancel hd_ne]
  rw [hRL]
  unfold schurResInf
  rw [RatQ.div_sub_div_same, RatQ.mul_sub, RatQ.mul_one]
  have hnum : RatQ.ofNat p - (RatQ.ofNat p - RatQ.ofNat p * (rho / RatQ.ofNat p) ^ L) =
      RatQ.ofNat p * (rho / RatQ.ofNat p) ^ L := by
    rw [RatQ.sub_eq_add_neg, RatQ.sub_eq_add_neg, RatQ.neg_add, RatQ.neg_neg,
        ← RatQ.add_assoc, RatQ.add_neg_cancel, RatQ.zero_add]
  rw [hnum, RatQ.div_mul_eq_mul_div]

/-- Part A Core Theorem 1 (Subcritical Uniform Resistance Bound):
    For rho < p, R_L(p, rho) < p / (p - rho) strictly for ALL depths L. -/
theorem schurRes_subcritical_uniform_bound (p : Nat) (hp : 2 ≤ p) (rho : RatQ)
    (hrho : 0 < rho) (hlt : rho < RatQ.ofNat p) (L : Nat) :
    schurRes p rho L < schurResInf p rho := by
  rw [← RatQ.sub_pos_iff, schurRes_subcritical_limit_gap p hp rho hlt L]
  have hinf := schurResInf_pos p hp rho hlt
  have hq : 0 < rho / RatQ.ofNat p := RatQ.div_pos hrho (RatQ.ofNat_pos (by omega))
  exact RatQ.mul_pos hinf (RatQ.pow_pos hq L)

/-- Constructive geometric Cauchy bound in the subcritical regime:
    |R_{L1 + m}(p, rho) - R_{L1}(p, rho)| < R_inf(p, rho) * (rho / p)^{L1}. -/
theorem schurRes_subcritical_cauchy (p : Nat) (hp : 2 ≤ p) (rho : RatQ)
    (hrho : 0 < rho) (hlt : rho < RatQ.ofNat p) (L1 m : Nat) :
    RatQ.abs (schurRes p rho (L1 + m) - schurRes p rho L1) <
      schurResInf p rho * (rho / RatQ.ofNat p) ^ L1 := by
  rw [schurRes_semigroup p rho L1 m]
  have hsub : schurRes p rho L1 + (rho / RatQ.ofNat p) ^ L1 * schurRes p rho m - schurRes p rho L1 =
      (rho / RatQ.ofNat p) ^ L1 * schurRes p rho m := by
    rw [RatQ.sub_eq_add_neg, RatQ.add_comm (schurRes p rho L1), RatQ.add_assoc,
        RatQ.add_neg_cancel, RatQ.add_zero]
  rw [hsub]
  have hq_pos : 0 < rho / RatQ.ofNat p := RatQ.div_pos hrho (RatQ.ofNat_pos (by omega))
  have hqL_pos : 0 < (rho / RatQ.ofNat p) ^ L1 := RatQ.pow_pos hq_pos L1
  have hRm_nn : 0 ≤ schurRes p rho m := schurRes_nonneg p hp rho (RatQ.le_of_lt hrho) m
  rw [RatQ.abs_of_nonneg (RatQ.mul_nonneg (RatQ.le_of_lt hqL_pos) hRm_nn)]
  rw [RatQ.mul_comm (schurResInf p rho)]
  exact RatQ.mul_lt_mul_of_pos_left (schurRes_subcritical_uniform_bound p hp rho hrho hlt m) hqL_pos

/-- Exact value at the critical threshold rho = p: R_L(p, p) = L. -/
theorem schurRes_critical_exact (p : Nat) (hp : 2 ≤ p) (L : Nat) :
    schurRes p (RatQ.ofNat p) L = RatQ.ofNat L := by
  have hp_ne : RatQ.ofNat p ≠ 0 := RatQ.ne_of_gt (RatQ.ofNat_pos (by omega))
  rw [schurRes_eq_geomSum, RatQ.div_self hp_ne]
  have h1 : RatQ.sumNat L (fun k => (1 : RatQ) ^ k) = RatQ.sumNat L (fun _ => (1 : RatQ)) :=
    RatQ.sumNat_congr (fun k _ => RatQ.one_pow k)
  rw [h1, RatQ.sumNat_const, RatQ.mul_one]

private theorem pow_ge_one_of_ge_one {q : RatQ} (hq : 1 ≤ q) (k : Nat) : 1 ≤ q ^ k := by
  induction k with
  | zero => exact RatQ.le_refl 1
  | succ m ih =>
    rw [RatQ.pow_succ]
    have hq_nn : 0 ≤ q := RatQ.le_trans (RatQ.le_of_lt (by decide : (0 : RatQ) < 1)) hq
    have h1 := RatQ.mul_le_mul_of_nonneg_right ih hq_nn
    rw [RatQ.one_mul] at h1
    exact RatQ.le_trans hq h1

/-- Part A Core Theorem 2 (Critical & Supercritical Unbounded Divergence):
    For rho >= p, R_L(p, rho) >= L for ALL depths L. -/
theorem schurRes_critical_supercritical_diverges (p : Nat) (hp : 2 ≤ p) (rho : RatQ)
    (hge : RatQ.ofNat p ≤ rho) (L : Nat) :
    RatQ.ofNat L ≤ schurRes p rho L := by
  have hp_pos : (0 : RatQ) < RatQ.ofNat p := RatQ.ofNat_pos (by omega)
  have hq_ge : (1 : RatQ) ≤ rho / RatQ.ofNat p := by
    rw [RatQ.le_div_iff hp_pos, RatQ.one_mul]
    exact hge
  rw [schurRes_eq_geomSum]
  have hsum : RatQ.sumNat L (fun _ => (1 : RatQ)) ≤ RatQ.sumNat L (fun k => (rho / RatQ.ofNat p) ^ k) :=
    RatQ.sumNat_le_sumNat (fun k _ => pow_ge_one_of_ge_one hq_ge k)
  rwa [RatQ.sumNat_const, RatQ.mul_one] at hsum

/-- Supercritical exponential lower bound: for rho >= 0 and L >= 1, (rho/p)^(L-1) <= R_L(p, rho). -/
theorem schurRes_supercritical_exp_lower (p : Nat) (hp : 2 ≤ p) (rho : RatQ)
    (hrho : 0 ≤ rho) (L : Nat) (hL : 1 ≤ L) :
    (rho / RatQ.ofNat p) ^ (L - 1) ≤ schurRes p rho L := by
  cases L with
  | zero => omega
  | succ k =>
    rw [Nat.succ_sub_one, schurRes_eq_geomSum, RatQ.sumNat_succ]
    have hq_nn : 0 ≤ rho / RatQ.ofNat p := RatQ.div_nonneg hrho (RatQ.ofNat_pos (by omega))
    have hprev : 0 ≤ RatQ.sumNat k (fun j => (rho / RatQ.ofNat p) ^ j) :=
      RatQ.sumNat_nonneg (fun j _ => RatQ.pow_nonneg hq_nn j)
    have := RatQ.add_le_add_right hprev ((rho / RatQ.ofNat p) ^ k)
    rwa [RatQ.zero_add] at this

/-! ### Exact Twisted Monopole Energy on Bruhat-Tits Trees T_{p, L} -/

/-- Effective subtree resistance R_sub(d, L) from a vertex at depth d to the boundary B_L
    under arbitrary positive radial edge conductances w(k) > 0. -/
def subtreeEffRes (p L : Nat) (w : Nat → RatQ) (d : Nat) : RatQ :=
  RatQ.sumNat (L - d) (fun k => (1 / w (d + k)) / (RatQ.ofNat p ^ (k + 1)))

/-- Exact upward parallel-series complement conductance C_up(d) looking toward the root
    from a depth-d vertex along a twisted edge path (verified identically against
    literal twisted graph Laplacians L_L^{chi_e}). -/
def extUpConductance (p L : Nat) (w : Nat → RatQ) : Nat → RatQ
  | 0 => 0
  | k + 1 =>
      let cSib := RatQ.ofNat (p - 1) / (1 / w k + subtreeEffRes p L w (k + 1))
      let cParent := extUpConductance p L w k + cSib
      1 / (1 / cParent + 1 / w k)

/-- Exact complement conductance from the parent endpoint u=(d,0) of a twisted edge e=(u,v)
    to the complement boundary B_L \ U_e. -/
def extConductance (p L : Nat) (w : Nat → RatQ) (d : Nat) : RatQ :=
  extUpConductance p L w d + RatQ.ofNat (p - 1) / (1 / w d + subtreeEffRes p L w (d + 1))

/-- Exact twisted monopole energy Phi_{B_L}(chi_e) = 4 / (R_ext(d,L) + 1/w(d) + R_sub(d+1,L))
    for a single-edge Z_2 twist at depth d. The formula is only meaningful for d < L
    (the theorems below carry that hypothesis explicitly). -/
def monopoleEnergy (p L : Nat) (w : Nat → RatQ) (d : Nat) : RatQ :=
  RatQ.ofNat 4 / (1 / extConductance p L w d + (1 / w d + subtreeEffRes p L w (d + 1)))

/-- Exact root-edge twisted monopole energy for power-law conductances w(k) = (1 / rho)^k:
    Phi_{B_L}(chi_{e_0}) = 4(p - 1) / (p * R_L(p, rho)). -/
def monopoleEnergyRoot (p L : Nat) (rho : RatQ) : RatQ :=
  (RatQ.ofNat 4 * RatQ.ofNat (p - 1)) / (RatQ.ofNat p * schurRes p rho L)

theorem subtreeEffRes_nonneg (p L : Nat) (hp : 2 ≤ p) (w : Nat → RatQ)
    (hw : ∀ k, 0 < w k) (d : Nat) :
    0 ≤ subtreeEffRes p L w d := by
  unfold subtreeEffRes
  apply RatQ.sumNat_nonneg
  intro k _
  have h1 : (0 : RatQ) < 1 / w (d + k) := RatQ.div_pos (by decide) (hw (d + k))
  have h2 : (0 : RatQ) < RatQ.ofNat p ^ (k + 1) := RatQ.pow_pos (RatQ.ofNat_pos (by omega)) (k + 1)
  exact RatQ.le_of_lt (RatQ.div_pos h1 h2)

theorem extUpConductance_nonneg (p L : Nat) (hp : 2 ≤ p) (w : Nat → RatQ)
    (hw : ∀ k, 0 < w k) (d : Nat) :
    0 ≤ extUpConductance p L w d := by
  induction d with
  | zero => exact RatQ.le_refl 0
  | succ k ih =>
    unfold extUpConductance
    have hbr_pos : 0 < 1 / w k + subtreeEffRes p L w (k + 1) :=
      RatQ.lt_of_lt_of_le (RatQ.div_pos (by decide : (0 : RatQ) < 1) (hw k))
        (by have := RatQ.add_le_add_left (subtreeEffRes_nonneg p L hp w hw (k + 1)) (1 / w k)
            rwa [RatQ.add_zero] at this)
    have hsib_pos : 0 < RatQ.ofNat (p - 1) / (1 / w k + subtreeEffRes p L w (k + 1)) :=
      RatQ.div_pos (RatQ.ofNat_pos (by omega)) hbr_pos
    have hpar_pos : 0 < extUpConductance p L w k +
        RatQ.ofNat (p - 1) / (1 / w k + subtreeEffRes p L w (k + 1)) := by
      have h1 : extUpConductance p L w k + 0 < extUpConductance p L w k +
          RatQ.ofNat (p - 1) / (1 / w k + subtreeEffRes p L w (k + 1)) :=
        RatQ.add_lt_add_left hsib_pos (extUpConductance p L w k)
      rw [RatQ.add_zero] at h1
      exact RatQ.lt_of_le_of_lt ih h1
    have hden_pos : 0 < 1 / (extUpConductance p L w k +
        RatQ.ofNat (p - 1) / (1 / w k + subtreeEffRes p L w (k + 1))) + 1 / w k := by
      have h1 := RatQ.div_pos (by decide : (0 : RatQ) < 1) hpar_pos
      have h2 := RatQ.div_pos (by decide : (0 : RatQ) < 1) (hw k)
      have := RatQ.add_lt_add h1 h2
      rwa [RatQ.add_zero] at this
    exact RatQ.le_of_lt (RatQ.div_pos (by decide) hden_pos)

private theorem div_pm1_add_self (p : Nat) (hp : 2 ≤ p) (x : RatQ) :
    x / RatQ.ofNat (p - 1) + x = (RatQ.ofNat p * x) / RatQ.ofNat (p - 1) := by
  have hne : RatQ.ofNat (p - 1) ≠ 0 := RatQ.ne_of_gt (RatQ.ofNat_pos (by omega))
  calc x / RatQ.ofNat (p - 1) + x
      = x / RatQ.ofNat (p - 1) + (RatQ.ofNat (p - 1) * x) / RatQ.ofNat (p - 1) := by
          rw [RatQ.mul_comm (RatQ.ofNat (p - 1)) x, RatQ.mul_div_cancel hne]
    _ = (x + RatQ.ofNat (p - 1) * x) / RatQ.ofNat (p - 1) := RatQ.div_add_div_same _ _ _
    _ = (RatQ.ofNat p * x) / RatQ.ofNat (p - 1) := by
        congr 1
        have hp_split : (1 : RatQ) + RatQ.ofNat (p - 1) = RatQ.ofNat p := by
          rw [← RatQ.ofNat_one, ← RatQ.ofNat_add]
          have : 1 + (p - 1) = p := by omega
          rw [this]
        calc x + RatQ.ofNat (p - 1) * x
            = 1 * x + RatQ.ofNat (p - 1) * x := by rw [RatQ.one_mul]
          _ = (1 + RatQ.ofNat (p - 1)) * x := (RatQ.add_mul _ _ _).symm
          _ = RatQ.ofNat p * x := by rw [hp_split]

/-- Peeling identity for the subtree resistance, valid exactly when d < L:
    p * R_sub(d, L) = 1/w(d) + R_sub(d+1, L).
    For d >= L the truncated subtraction L - d is 0 and R_sub(d, L) = 0, so the
    hypothesis d < L is what makes the edge at depth d an actual edge of T_{p,L}. -/
theorem subtreeEffRes_peel (p L d : Nat) (hp : 2 ≤ p) (w : Nat → RatQ) (hd : d < L) :
    RatQ.ofNat p * subtreeEffRes p L w d = 1 / w d + subtreeEffRes p L w (d + 1) := by
  have hp_pos : (0 : RatQ) < RatQ.ofNat p := RatQ.ofNat_pos (by omega)
  have hp_ne : RatQ.ofNat p ≠ 0 := RatQ.ne_of_gt hp_pos
  unfold subtreeEffRes
  have hlen : L - d = 1 + (L - (d + 1)) := by omega
  rw [hlen, RatQ.sumNat_split, RatQ.mul_add, RatQ.sumNat_succ, RatQ.sumNat_zero, RatQ.zero_add,
      ← RatQ.sumNat_mul_left]
  congr 1
  · rw [Nat.add_zero, RatQ.pow_one, RatQ.mul_comm, RatQ.div_mul_cancel hp_ne]
  · apply RatQ.sumNat_congr
    intro k _
    have hidx : d + (1 + k) = d + 1 + k := by omega
    have hpow : 1 + k + 1 = (k + 1) + 1 := by omega
    rw [hidx, hpow, RatQ.pow_succ, RatQ.mul_comm (RatQ.ofNat p ^ (k + 1)) (RatQ.ofNat p)]
    have hpk_ne : RatQ.ofNat p ^ (k + 1) ≠ 0 := RatQ.ne_of_gt (RatQ.pow_pos hp_pos (k + 1))
    rw [RatQ.mul_div_assoc, RatQ.mul_comm (RatQ.ofNat p) (1 / w (d + 1 + k)),
        RatQ.mul_comm (RatQ.ofNat p) (RatQ.ofNat p ^ (k + 1)),
        ← RatQ.div_mul_div (1 / w (d + 1 + k)) (RatQ.ofNat p ^ (k + 1)) (RatQ.ofNat p) (RatQ.ofNat p)
          hpk_ne hp_ne,
        RatQ.div_self hp_ne, RatQ.mul_one]

/-- Exact general-depth Kirchhoff two-sided sandwich for the twisted monopole energy of a
    single Z_2-twisted edge e_d at depth d of T_{p,L}. The hypothesis d < L guarantees the
    edge exists (no silent truncation of L - d to 0), and the branch resistance is then
    R_branch(d,L) = 1/w(d) + R_sub(d+1, L) = p * R_sub(d, L):
      4(p-1) / (p * R_branch(d,L)) <= Phi_{B_L}(chi_{e_d}) <= 4 / R_branch(d,L).
    Valid for arbitrary positive radial conductances w (not only power laws). -/
theorem monopoleEnergy_depth_sandwich (p L d : Nat) (hp : 2 ≤ p) (hd : d < L)
    (w : Nat → RatQ) (hw : ∀ k, 0 < w k) :
    let rBr := 1 / w d + subtreeEffRes p L w (d + 1)
    rBr = RatQ.ofNat p * subtreeEffRes p L w d ∧
    (RatQ.ofNat 4 * RatQ.ofNat (p - 1)) / (RatQ.ofNat p * rBr) ≤ monopoleEnergy p L w d ∧
    monopoleEnergy p L w d ≤ RatQ.ofNat 4 / rBr := by
  intro rBr
  refine ⟨(subtreeEffRes_peel p L d hp w hd).symm, ?_⟩
  have hrBr_pos : 0 < rBr :=
    RatQ.lt_of_lt_of_le (RatQ.div_pos (by decide : (0 : RatQ) < 1) (hw d))
      (by have := RatQ.add_le_add_left (subtreeEffRes_nonneg p L hp w hw (d + 1)) (1 / w d)
          rwa [RatQ.add_zero] at this)
  have hpm1_pos : (0 : RatQ) < RatQ.ofNat (p - 1) := RatQ.ofNat_pos (by omega)
  have hp_pos : (0 : RatQ) < RatQ.ofNat p := RatQ.ofNat_pos (by omega)
  have hsib_pos : 0 < RatQ.ofNat (p - 1) / rBr := RatQ.div_pos hpm1_pos hrBr_pos
  have hup_nn : 0 ≤ extUpConductance p L w d := extUpConductance_nonneg p L hp w hw d
  have hCext_ge : RatQ.ofNat (p - 1) / rBr ≤ extConductance p L w d := by
    unfold extConductance
    have := RatQ.add_le_add_right hup_nn (RatQ.ofNat (p - 1) / rBr)
    rwa [RatQ.zero_add] at this
  have hCext_pos : 0 < extConductance p L w d := RatQ.lt_of_lt_of_le hsib_pos hCext_ge
  have hRext_pos : 0 < 1 / extConductance p L w d := RatQ.div_pos (by decide) hCext_pos
  have hRext_le : 1 / extConductance p L w d ≤ rBr / RatQ.ofNat (p - 1) := by
    have h1 := RatQ.inv_le_inv hsib_pos hCext_pos hCext_ge
    rw [RatQ.inv_div (RatQ.ne_of_gt hpm1_pos) (RatQ.ne_of_gt hrBr_pos)] at h1
    rwa [RatQ.one_div_eq_inv]
  have hRtot_pos : 0 < 1 / extConductance p L w d + rBr := by
    have := RatQ.add_lt_add hRext_pos hrBr_pos
    rwa [RatQ.add_zero] at this
  have hRtot_le : 1 / extConductance p L w d + rBr ≤ (RatQ.ofNat p * rBr) / RatQ.ofNat (p - 1) := by
    have hsum := RatQ.add_le_add_right hRext_le rBr
    rwa [div_pm1_add_self p hp rBr] at hsum
  have h4_pos : (0 : RatQ) < RatQ.ofNat 4 := RatQ.ofNat_pos (by decide)
  constructor
  · unfold monopoleEnergy
    change (RatQ.ofNat 4 * RatQ.ofNat (p - 1)) / (RatQ.ofNat p * rBr) ≤
      RatQ.ofNat 4 / (1 / extConductance p L w d + rBr)
    rw [RatQ.le_div_iff hRtot_pos, RatQ.div_mul_eq_mul_div,
        RatQ.div_le_iff (RatQ.mul_pos hp_pos hrBr_pos)]
    have hmul := RatQ.mul_le_mul_of_nonneg_left hRtot_le (RatQ.le_of_lt (RatQ.mul_pos h4_pos hpm1_pos))
    have hsimp : (RatQ.ofNat 4 * RatQ.ofNat (p - 1)) * ((RatQ.ofNat p * rBr) / RatQ.ofNat (p - 1)) =
        RatQ.ofNat 4 * (RatQ.ofNat p * rBr) := by
      rw [RatQ.mul_div_assoc, RatQ.mul_assoc (RatQ.ofNat 4),
          RatQ.mul_comm (RatQ.ofNat (p - 1)) (RatQ.ofNat p * rBr), ← RatQ.mul_assoc,
          RatQ.mul_div_cancel (RatQ.ne_of_gt hpm1_pos)]
    rwa [hsimp] at hmul
  · unfold monopoleEnergy
    change RatQ.ofNat 4 / (1 / extConductance p L w d + rBr) ≤ RatQ.ofNat 4 / rBr
    have hge : rBr ≤ 1 / extConductance p L w d + rBr := by
      have := RatQ.add_le_add_right (RatQ.le_of_lt hRext_pos) rBr
      rwa [RatQ.zero_add] at this
    have hinv := RatQ.inv_le_inv hrBr_pos hRtot_pos hge
    exact RatQ.mul_le_mul_of_nonneg_left hinv (RatQ.le_of_lt h4_pos)

/-- Exact root-edge monopole identity: at depth d = 0 with power-law conductances
    w(k) = (1 / rho)^k, monopoleEnergy equals 4(p-1) / (p * schurRes p rho L). -/
theorem monopoleEnergy_root_exact (p L : Nat) (hp : 2 ≤ p) (hL : 1 ≤ L)
    (rho : RatQ) (hrho : 0 < rho) :
    monopoleEnergy p L (fun k => (1 / rho) ^ k) 0 = monopoleEnergyRoot p L rho := by
  have hp_pos : (0 : RatQ) < RatQ.ofNat p := RatQ.ofNat_pos (by omega)
  have hp_ne : RatQ.ofNat p ≠ 0 := RatQ.ne_of_gt hp_pos
  have hpm1_pos : (0 : RatQ) < RatQ.ofNat (p - 1) := RatQ.ofNat_pos (by omega)
  have hpm1_ne : RatQ.ofNat (p - 1) ≠ 0 := RatQ.ne_of_gt hpm1_pos
  have hrho_ne : rho ≠ 0 := RatQ.ne_of_gt hrho
  have hinv_pow : ∀ k : Nat, (1 : RatQ) / ((1 / rho) ^ k) = rho ^ k := by
    intro k
    rw [RatQ.one_div_eq_inv]
    apply RatQ.inv_eq_of_mul_eq_one
    rw [← RatQ.mul_pow, RatQ.div_mul_cancel hrho_ne, RatQ.one_pow]
  have hbranch : 1 / ((1 / rho) ^ (0 : Nat)) + subtreeEffRes p L (fun k => (1 / rho) ^ k) 1 =
      schurRes p rho L := by
    cases L with
    | zero => omega
    | succ m =>
      rw [hinv_pow 0, RatQ.pow_zero, schurRes_succ, schurRes_eq_geomSum]
      congr 1
      unfold subtreeEffRes
      rw [Nat.succ_sub_one, ← RatQ.sumNat_mul_left]
      apply RatQ.sumNat_congr
      intro k _
      rw [hinv_pow (1 + k), RatQ.div_pow rho (RatQ.ofNat p) hp_ne k]
      rw [RatQ.div_mul_div _ _ _ _ hp_ne (RatQ.ne_of_gt (RatQ.pow_pos hp_pos k))]
      have h1 : 1 + k = k + 1 := Nat.add_comm 1 k
      rw [h1, RatQ.pow_succ rho k, RatQ.pow_succ (RatQ.ofNat p) k,
          RatQ.mul_comm rho (rho ^ k), RatQ.mul_comm (RatQ.ofNat p) (RatQ.ofNat p ^ k)]
  have hRL_pos : 0 < schurRes p rho L := schurRes_pos p hp rho (RatQ.le_of_lt hrho) L hL
  have hRL_ne : schurRes p rho L ≠ 0 := RatQ.ne_of_gt hRL_pos
  have hnum_ne : RatQ.ofNat p * schurRes p rho L ≠ 0 := RatQ.ne_of_gt (RatQ.mul_pos hp_pos hRL_pos)
  unfold monopoleEnergy extConductance extUpConductance monopoleEnergyRoot
  rw [RatQ.zero_add, hbranch, RatQ.one_div_div hpm1_ne hRL_ne, div_pm1_add_self p hp (schurRes p rho L)]
  change RatQ.ofNat 4 * RatQ.inv ((RatQ.ofNat p * schurRes p rho L) / RatQ.ofNat (p - 1)) = _
  rw [RatQ.inv_div hnum_ne hpm1_ne, RatQ.mul_div_assoc]

private theorem monopoleEnergyRoot_split (p L : Nat) (hp : 2 ≤ p) (rho : RatQ)
    (hRL_ne : schurRes p rho L ≠ 0) :
    monopoleEnergyRoot p L rho =
      ((RatQ.ofNat 4 * RatQ.ofNat (p - 1)) / RatQ.ofNat p) / schurRes p rho L := by
  have hp_ne : RatQ.ofNat p ≠ 0 := RatQ.ne_of_gt (RatQ.ofNat_pos (by omega))
  unfold monopoleEnergyRoot
  change (RatQ.ofNat 4 * RatQ.ofNat (p - 1)) * RatQ.inv (RatQ.ofNat p * schurRes p rho L) =
    ((RatQ.ofNat 4 * RatQ.ofNat (p - 1)) * RatQ.inv (RatQ.ofNat p)) * RatQ.inv (schurRes p rho L)
  rw [RatQ.inv_mul_rev (RatQ.ofNat p) (schurRes p rho L) hp_ne hRL_ne, ← RatQ.mul_assoc]

/-- Root-edge monopole dichotomy on T_{p,L} (rho < p versus rho >= p).
    - Subcritical (rho < p): strictly positive rational continuum monopole limit
      phiInf = 4(p-1)(p-rho)/p^2 > 0 with explicit geometric convergence rate
      |Phi_L - phiInf| <= (4(p-1)/p) * (rho/p)^L for ALL L >= 1.
    - Critical and supercritical (rho >= p): collapse to 0 — for every eps > 0,
      there exists L0 such that Phi_L < eps for ALL L >= L0. -/
theorem bruhat_tits_monopole_continuum_dichotomy (p : Nat) (rho : RatQ)
    (hp : 2 ≤ p) (hrho : 0 < rho) :
    (rho < RatQ.ofNat p →
      ∃ phiInf C : RatQ, 0 < phiInf ∧ 0 < C ∧
        ∀ L : Nat, 1 ≤ L →
          phiInf < monopoleEnergyRoot p L rho ∧
          RatQ.abs (monopoleEnergyRoot p L rho - phiInf) ≤ C * (rho / RatQ.ofNat p) ^ L) ∧
    (RatQ.ofNat p ≤ rho →
      ∀ eps : RatQ, 0 < eps →
        ∃ L0 : Nat, 1 ≤ L0 ∧ ∀ L : Nat, L0 ≤ L → monopoleEnergyRoot p L rho < eps) := by
  have hp_pos : (0 : RatQ) < RatQ.ofNat p := RatQ.ofNat_pos (by omega)
  have hpm1_pos : (0 : RatQ) < RatQ.ofNat (p - 1) := RatQ.ofNat_pos (by omega)
  have h4_pos : (0 : RatQ) < RatQ.ofNat 4 := RatQ.ofNat_pos (by decide)
  have hC_pos : 0 < (RatQ.ofNat 4 * RatQ.ofNat (p - 1)) / RatQ.ofNat p :=
    RatQ.div_pos (RatQ.mul_pos h4_pos hpm1_pos) hp_pos
  constructor
  · -- Subcritical branch: rho < p
    intro hlt
    have hinf_pos : 0 < schurResInf p rho := schurResInf_pos p hp rho hlt
    have hinf_ne : schurResInf p rho ≠ 0 := RatQ.ne_of_gt hinf_pos
    let C := (RatQ.ofNat 4 * RatQ.ofNat (p - 1)) / RatQ.ofNat p
    let phiInf := C / schurResInf p rho
    refine ⟨phiInf, C, RatQ.div_pos hC_pos hinf_pos, hC_pos, ?_⟩
    intro L hL
    have hRL_pos : 0 < schurRes p rho L := schurRes_pos p hp rho (RatQ.le_of_lt hrho) L hL
    have hRL_ne : schurRes p rho L ≠ 0 := RatQ.ne_of_gt hRL_pos
    have hRL_ge1 : 1 ≤ schurRes p rho L := schurRes_ge_one p hp rho (RatQ.le_of_lt hrho) L hL
    have hmono_eq : monopoleEnergyRoot p L rho = C / schurRes p rho L :=
      monopoleEnergyRoot_split p L hp rho hRL_ne
    have hdiff : monopoleEnergyRoot p L rho - phiInf =
        C * ((rho / RatQ.ofNat p) ^ L / schurRes p rho L) := by
      rw [hmono_eq]
      change C * RatQ.inv (schurRes p rho L) - C * RatQ.inv (schurResInf p rho) = _
      rw [← RatQ.mul_sub]
      congr 1
      have h1 : RatQ.inv (schurRes p rho L) - RatQ.inv (schurResInf p rho) =
          (schurResInf p rho - schurRes p rho L) / (schurRes p rho L * schurResInf p rho) := by
        have ha : RatQ.inv (schurRes p rho L) =
            schurResInf p rho / (schurRes p rho L * schurResInf p rho) := by
          calc RatQ.inv (schurRes p rho L)
              = (1 / schurRes p rho L) * (schurResInf p rho / schurResInf p rho) := by
                  rw [RatQ.div_self hinf_ne, RatQ.mul_one, RatQ.one_div_eq_inv]
            _ = (1 * schurResInf p rho) / (schurRes p rho L * schurResInf p rho) :=
                  RatQ.div_mul_div 1 (schurRes p rho L) (schurResInf p rho) (schurResInf p rho) hRL_ne hinf_ne
            _ = schurResInf p rho / (schurRes p rho L * schurResInf p rho) := by rw [RatQ.one_mul]
        have hb : RatQ.inv (schurResInf p rho) =
            schurRes p rho L / (schurRes p rho L * schurResInf p rho) := by
          calc RatQ.inv (schurResInf p rho)
              = (schurRes p rho L / schurRes p rho L) * (1 / schurResInf p rho) := by
                  rw [RatQ.div_self hRL_ne, RatQ.one_mul, RatQ.one_div_eq_inv]
            _ = (schurRes p rho L * 1) / (schurRes p rho L * schurResInf p rho) :=
                  RatQ.div_mul_div (schurRes p rho L) (schurRes p rho L) 1 (schurResInf p rho) hRL_ne hinf_ne
            _ = schurRes p rho L / (schurRes p rho L * schurResInf p rho) := by rw [RatQ.mul_one]
        rw [ha, hb, RatQ.div_sub_div_same]
      rw [h1, schurRes_subcritical_limit_gap p hp rho hlt L]
      rw [RatQ.mul_comm (schurRes p rho L) (schurResInf p rho)]
      rw [← RatQ.div_mul_div (schurResInf p rho) (schurResInf p rho) ((rho / RatQ.ofNat p) ^ L)
            (schurRes p rho L) hinf_ne hRL_ne]
      rw [RatQ.div_self hinf_ne, RatQ.one_mul]
    have hqL_pos : 0 < (rho / RatQ.ofNat p) ^ L :=
      RatQ.pow_pos (RatQ.div_pos hrho hp_pos) L
    have hdiff_pos : 0 < monopoleEnergyRoot p L rho - phiInf := by
      rw [hdiff]
      exact RatQ.mul_pos hC_pos (RatQ.div_pos hqL_pos hRL_pos)
    constructor
    · exact RatQ.sub_pos_iff.mp hdiff_pos
    · rw [RatQ.abs_of_nonneg (RatQ.le_of_lt hdiff_pos), hdiff]
      apply RatQ.mul_le_mul_of_nonneg_left _ (RatQ.le_of_lt hC_pos)
      rw [RatQ.div_le_iff hRL_pos]
      have := RatQ.mul_le_mul_of_nonneg_left hRL_ge1 (RatQ.le_of_lt hqL_pos)
      rwa [RatQ.mul_one] at this
  · -- Critical & supercritical branch: rho >= p
    intro hge eps heps
    obtain ⟨N, hN⟩ := RatQ.archimedean_nat (((RatQ.ofNat 4 * RatQ.ofNat (p - 1)) / RatQ.ofNat p) / eps)
    refine ⟨N + 1, by omega, ?_⟩
    intro L hL
    have hRL_ge : RatQ.ofNat L ≤ schurRes p rho L :=
      schurRes_critical_supercritical_diverges p hp rho hge L
    have hN_lt_L : RatQ.ofNat N < RatQ.ofNat L := RatQ.ofNat_lt_ofNat (by omega)
    have hbound : ((RatQ.ofNat 4 * RatQ.ofNat (p - 1)) / RatQ.ofNat p) / eps < schurRes p rho L :=
      RatQ.lt_of_lt_of_le (RatQ.lt_trans hN hN_lt_L) hRL_ge
    have hRL_pos : 0 < schurRes p rho L :=
      schurRes_pos p hp rho (RatQ.le_of_lt hrho) L (by omega)
    have hRL_ne : schurRes p rho L ≠ 0 := RatQ.ne_of_gt hRL_pos
    rw [monopoleEnergyRoot_split p L hp rho hRL_ne, RatQ.div_lt_iff hRL_pos]
    have h1 := (RatQ.div_lt_iff heps).mp hbound
    rwa [RatQ.mul_comm (schurRes p rho L) eps] at h1

end Strike3.BruhatTitsRG
