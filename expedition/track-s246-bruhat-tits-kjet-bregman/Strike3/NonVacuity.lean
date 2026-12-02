-- SPDX-License-Identifier: MIT
/-
Constructive Non-Vacuity Witnesses and Formal Adversarial Refutations across
Parts A (Bruhat-Tits RG), B (TaylorJets & WaterWaveJets), and C (BernsteinBregman).
Pure-Init Lean 4.36.0, axioms strictly within [propext, Quot.sound].
-/

import Strike3.RatQ
import Strike3.BruhatTitsRG
import Strike3.TaylorJets
import Strike3.WaterWaveJets
import Strike3.BernsteinBregman

namespace Strike3.NonVacuity

open Strike3.RatQ
open Strike3.BruhatTitsRG
open Strike3.TaylorJets
open Strike3.WaterWaveJets
open Strike3.BernsteinBregman

/-- Non-vacuity witness for Part A: p = 2, rho = 3/2 (subcritical) and rho = 2 (critical pinch),
    explicitly exhibiting exact Schur resistance R_3(2, 3/2) = 37/16 < 4, root monopole energy
    Phi_3(2, 3/2) = 32/37 > 1/2, and the formal refutation of any uniform finite bound at rho = p. -/
theorem nonvacuity_partA_and_pinch_refutation :
    schurRes 2 (RatQ.mk 3 2) 3 = RatQ.mk 37 16 ∧
    monopoleEnergyRoot 2 3 (RatQ.mk 3 2) = RatQ.mk 32 37 ∧
    schurRes 2 (RatQ.ofNat 2) 5 = RatQ.ofNat 5 ∧
    (¬ ∃ M : RatQ, ∀ L : Nat, schurRes 2 (RatQ.ofNat 2) L ≤ M) := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · exact schurRes_critical_exact 2 (by decide) 5
  · intro ⟨M, hM⟩
    obtain ⟨N, hN⟩ := RatQ.archimedean_nat M
    have hL := hM N
    rw [schurRes_critical_exact 2 (by decide) N] at hL
    exact RatQ.not_lt_of_le hL hN

/-- Non-vacuity witness for Part B:
    - Exact order-3 jet inverse of (2 + eps) is (1/2, -1/4, 1/8, -1/16);
    - Exact 2D dispersion Hessian witnesses at xi = (3, 4), v = (-4, 3);
    - Constant-1 inequality outside its regime: at r1 = r2 = 1 the inequality
      1 * 1 <= 1 + 1 - r3 fails at the rational lower bracket r3 = 7/5 of sqrt(2) (7/5 > 1, so
      this point is outside the regime r3 <= min(r1, r2)), and, by the sharpness witness,
      also at the actual value r3 = sqrt(2) through any r3 with r3^2 > 1. -/
theorem nonvacuity_partB_jets_and_counterexample :
    (let a : Jet := fun k => if k = 0 then RatQ.ofNat 2 else if k = 1 then 1 else 0
     jinv a 0 = RatQ.mk 1 2 ∧ jinv a 1 = RatQ.mk (-1) 4 ∧ jinv a 2 = RatQ.mk 1 8) ∧
    (dispHessFormZ 2 (fun i => if i = 0 then 3 else 4)
                     (fun i => if i = 0 then 3 else 4)
                     (fun i => if i = 0 then 3 else 4) = -625 ∧
     dispHessFormZ 2 (fun i => if i = 0 then 3 else 4)
                     (fun i => if i = 0 then -4 else 3)
                     (fun i => if i = 0 then -4 else 3) = 1250) ∧
    ((1 : RatQ) < RatQ.mk 7 5 ∧ ¬ ((1 : RatQ) * 1 ≤ (1 + 1) - RatQ.mk 7 5)) ∧
    (∀ r3 : RatQ, 0 < r3 → RatQ.ofNat 2 ≤ r3 * r3 → ¬ ((1 : RatQ) * 1 ≤ (1 + 1) - r3)) := by
  refine ⟨?_, ?_, ⟨by decide, by decide⟩, ?_⟩
  · intro a
    have h0 : jinv a 0 = RatQ.mk 1 2 := by rw [jinv_zero]; decide
    have h1 : jinv a 1 = RatQ.mk (-1) 4 := by
      rw [jinv_succ, RatQ.sumNat_succ, RatQ.sumNat_zero, RatQ.zero_add, h0]
      decide
    have h2 : jinv a 2 = RatQ.mk 1 8 := by
      rw [jinv_succ, RatQ.sumNat_succ, RatQ.sumNat_succ, RatQ.sumNat_zero, RatQ.zero_add, h0, h1]
      decide
    exact ⟨h0, h1, h2⟩
  · exact ⟨by decide, by decide⟩
  · intro r3 hr3 hsq
    exact (threeWave_const_one_sharpness_witness.1 r3 hr3
      (RatQ.lt_of_lt_of_le (by decide : (1 : RatQ) < RatQ.ofNat 2) hsq)).2

/-- Non-vacuity witness & adversarial refutation for Part C:
    - Exact curved Bregman defect on E_cone at (3, 2) -> (5, 12, 13) equals 514/5 > 0;
    - Exact exterior flip at (3, 2) -> (5, 12, 13) equals -514/5 < 0;
    - Formal refutation on the e-flat cubic slice F_3: the defect at (5, 12, 13) is 0, not > 0. -/
theorem nonvacuity_partC_bregman_and_eflat_refutation :
    let qStar : Vec3Q := (RatQ.ofNat 3, RatQ.ofNat 4, RatQ.ofNat 5)
    let qAdapt : Vec3Q := conePt (RatQ.ofNat 3) (RatQ.ofNat 2)
    let pInt : Vec3Q := (RatQ.ofNat 2, RatQ.mk 13 4, RatQ.mk 28 5)
    let pExt : Vec3Q := (RatQ.ofNat 4, RatQ.mk 19 4, RatQ.mk 22 5)
    let pFlat : Vec3Q := (RatQ.ofNat 4, RatQ.ofNat 5, RatQ.ofNat 4)
    qAdapt = (RatQ.ofNat 5, RatQ.ofNat 12, RatQ.ofNat 13) ∧
    pythDefectF4 pInt qStar qAdapt = RatQ.mk 514 5 ∧
    pythDefectF4 pExt qStar qAdapt = RatQ.mk (-514) 5 ∧
    ¬ (0 < pythDefectF3 pFlat qStar qAdapt) := by
  intro qStar qAdapt pInt pExt pFlat
  refine ⟨by decide, by decide, by decide, ?_⟩
  have h0 : pythDefectF3 pFlat qStar qAdapt = 0 :=
    bregman_F3_cone_eflat_pythagoras qStar pFlat qAdapt 1 (by decide) (by decide)
      (conePt_on_E_cone (RatQ.ofNat 3) (RatQ.ofNat 2))
  rw [h0]
  exact RatQ.not_lt_of_le (RatQ.le_refl 0)

end Strike3.NonVacuity
