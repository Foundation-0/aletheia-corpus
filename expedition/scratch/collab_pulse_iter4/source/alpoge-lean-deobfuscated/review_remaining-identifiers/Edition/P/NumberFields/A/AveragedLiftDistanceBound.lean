/- Reading edition
Collects the parameter inequalities for nonexceptional valuation bounds and bounds the
distance from a point to an averaged plane lift, together with a lower bound on its
centered norm.
-/

import P.NumberFields.S.SlopeReductionAndMetricFoundations
import P.NumberFields.B.BusemannAndAveragedLiftBounds
import P.Auxiliary.F.FiltrationTruncationAndDefectBounds
import P.Auxiliary.G.GenericFiberReductionAtIntegralNodes

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone CompleteCATZeroSpace

namespace AveragedLift
variable {A : LocalExpansionData} {n : ℕ} {L : LiftParameters A n}
structure ParameterConditions (L : LiftParameters A n) (K : ℕ) : Prop where
  range : (K + 2) * L.ρ ≤ L.S.depth5 ∧ 2 * (K + 2) < L.S.pmin ∧ ((K + 2 : ℕ) : ℝ) ≤
      Real.exp L.x ∧ 4 ≤ L.ρ
  piBound2 : 2 * L.N * Real.exp (n * L.S.logP2 - L.x) ≤ L.π ∧ 2 * L.N * Real.exp (-L.x) ≤ L.π
  height : 0 ≤ L.h ∧ L.U * L.h ≤ L.top / 2 ∧
      (((K + 2 : ℕ) : ℝ) + 1) * evaluationError L.S.c₀ (K + 2) L.ρ (K + 2) ≤ L.h ∧
    (2 + K / 2) * L.top + boxErrorTerm L.S.c₀ (K + 2) L.ρ (K + 2) ≤ (L.U : ℝ) ^ 14 * L.top
  levelBounds3 : 4 * ((K + 2 : ℕ) * L.ρ) * ((L.U : ℝ) ^ 14 * L.top) / L.S.η + 2 * (K + 2 : ℕ) *
      (2 * L.J) ≤ L.μ₁ ∧
    ((K + 2 : ℕ) : ℝ) + 1 ≤ L.J ∧ (L.U + 1) * L.μ₁ < L.S.card ∧ 0 ≤ L.μ₁
  hPointwiseEstimate4 : 0 < L.ε ∧ √(4 * ((K + 2 : ℕ) * L.ρ) * L.S.η) ≤ 1 ∧ 1 + 2 * (K + 2) + √(2 * L.S.κ) ≤
      (2 + K / 2) * (L.ε / 2)
  auxiliary_structure_of_components : ∀ r e : ℝ, 0 ≤ r → 0 ≤ e → e ≤ L.U * L.ε → L.S.κ ≤ r ^ 2 → r ^ 2 ≤
      n * L.S.κ * (L.U : ℝ) ^ 2 →
    (0 : ℝ) < L.S.lam ∧ L.S.lam / 2 ≤ r ∧ 2 * e ≤ r ∧
    L.S.κ + K * e ^ 2 + r * (4 * e + 4 * (K + 2) + 1) ≤ (L.S.lam : ℝ) ^ 2 / 2 ∧
    L.S.κ + K * e ^ 2 + r * (4 * e + 4 * (K + 2) + 1) + (e + L.ε / 2) * L.S.lam ≤ L.κ₁

end AveragedLift

end ArithmeticCore.NumberFields.SlopeEstimates

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone CompleteCATZeroSpace
open ArithmeticCore.E (IntegerObservable JointLawApproximation IsAdapted renameFamily2 ModApprox)
open ArithmeticCore.E.InfiniteDepthScaling (map_mem2)

namespace AveragedLift
variable {A : LocalExpansionData} {n : ℕ} {S : IntervalDimensionModel A n} {P : A.pairConsistencyIndicator} {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜]
  {w : 𝒜 → A.CoordPolynomial} {j : Fin n}
  {K : ℕ} {N : Fin (K + 2) → ℤ} {s : A.CoordPolynomial} {E : PrimePowerApproximation A n P (𝒜 ⊕ 𝒜)}
  {u y : Fin (K + 2) → (A.upper_companion P).M.F} {x : (A.upper_companion P).M.F}
  {e : ℝ} (hP : P ∈ S.W) (exists_uniform_multiplier_of_lifts : Uniform2 fun ω α => E α ω) (frame : IsFrameAtPrime P (shearedRowWeights w 0))
  (inj : Function.Injective fun v => (N v : ZMod P.1))
  (unit : ∀ v, IsUnit (P.2 s - (N v : ResidueClosureWittVectors P.1)))
  (hd : ∀ v, dist (y v) (S.point2 (shearedRowWeights w (N v)) (adjacentLevelWeights j) P E) ≤ e)
  (hu : ∀ v, dist (u v) (exists_rounded_average v • y v) ≤ 2)
  (hx : dist x (perfectFieldFiltration P.1 (fun v => residueProjectivePoint (N v : ZMod P.1)) u (wittResiduePoint (P.2 s))) ≤ 1)
include hP exists_uniform_multiplier_of_lifts frame inj unit hd hu hx

theorem dist_averaged_lift_le : dist x ((∑ v : Fin (K + 2), exists_rounded_average v) • S.point2 (shearedRowWeights w s)
    (adjacentLevelWeights j) P E) ≤
    (2 + K / 2) * e + (1 + 2 * (K + 2) + √(2 * S.κ)) := by
  have exact := (S.cont P hP).fibre E _ j K N exists_rounded_average (P.2 s) exists_uniform_multiplier_of_lifts frame inj unit (if_pos (by simp))
      (if_pos (by simp))
    fun v => by unfold exists_rounded_average; split_ifs <;> norm_num
  simp only [← map_intCast P.2, ← planeMatrix_eq_addScaledRows] at exact
  have hMassAux := (dist_and_norm_charPGlued_le (A.upper_companion P).mass P.1 (N := fun v => residueProjectivePoint (N v : ZMod P.1))
      (ClassWordReduction.residue_point_injective.comp inj) u
    (fun v => exists_rounded_average v • S.point2 (shearedRowWeights w (N v)) (adjacentLevelWeights j) P E) (wittResiduePoint (P.2 s))).1
  have sum : ∑ v, dist (u v) (exists_rounded_average v • S.point2 (shearedRowWeights w (N v)) (adjacentLevelWeights j) P E) ≤
      (2 + K / 2) * e + 2 * (K + 2) := by
    refine (Finset.sum_le_sum (g := fun v : Fin (K + 2) => (exists_rounded_average v : ℝ) * e + 2) fun v _ =>
        ?_).trans_eq ?_
    · have hDistTriangle := dist_triangle (u v) (exists_rounded_average v • y v)
          (exists_rounded_average v • S.point2 (shearedRowWeights w (N v)) (adjacentLevelWeights j) P E)
      rw [MetricCone.dist_smul_smul] at hDistTriangle
      linarith [hu v, mul_le_mul_of_nonneg_left (hd v) (exists_rounded_average v).coe_nonneg]
    · rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_weights_eq_two_add_half]
      simp
      ring
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add hx (hMassAux.trans sum)) exact).trans_eq
      (by ring))

theorem centered_norm_mul_radius_lower_bound (cellsFromWires : midpointContractionStatement) {r ρ : ℝ} (hLowerPos : 0 < r) (he : 2 * e ≤ r)
    (hy : ∀ v, norm2 (y v) = ρ)
    (hr : ∀ t, norm2 (S.point2 (shearedRowWeights w t) (adjacentLevelWeights j) P E) = r ∧
        (S.point2 (shearedRowWeights w t) (adjacentLevelWeights j) P E).firstMoment = 0) :
    r * ((2 + K / 2) * ρ - 2 * (K + 2) - 4 * e - 1) - K * e ^ 2 - S.κ ≤ norm2 x.centerByFirstMoment * r := by
  have hm : AuxiliaryTheory.mass2 ((A.upper_companion P).M.Sub Unit) = 1 := (A.upper_companion P).mass
  have saturated_of_lift_base := (S.cont P hP).saturated_of_lift_base E _ (adjacentLevelWeights j) (fun _ : Unit => false) (fun _ => true)
      (K + 2) N u (P.2 s) exists_uniform_multiplier_of_lifts frame
    (by rintro (_ | _) (_ | _) h <;> simp_all) (fun _ => compat7 j) inj unit
  simp only [← map_intCast P.2, ← planeMatrix_eq_addScaledRows, lattice_unitDim_pi, Finset.univ_unique,
      Finset.sum_singleton] at saturated_of_lift_base
  have hSumBound : ∑ v, r * (r - dist (u v) (S.point2 (shearedRowWeights w (N v)) (adjacentLevelWeights j) P E)) - S.κ ≤
      pairing2 (perfectFieldFiltration P.1 (fun v => residueProjectivePoint (N v : ZMod P.1)) u (wittResiduePoint (P.2 s)))
               (S.point2 (shearedRowWeights w s) (adjacentLevelWeights j) P E) :=
    (hr 0).1 ▸ saturated_of_lift_base
  have hApproxAux := averaged_midpoint_lower_bound cellsFromWires hLowerPos he (fun v => (hr (N v)).1) hy hd hu
  have hValueAux := inner_sub_le_norm_mul_dist (S.point2 (shearedRowWeights w s) (adjacentLevelWeights j) P E)
    (perfectFieldFiltration P.1 (fun v => residueProjectivePoint (N v : ZMod P.1)) u (wittResiduePoint (P.2 s))) x
  have cs := (abs_le.1 (abs_inner_le_norm_mul_norm x.centerByFirstMoment (S.point2 (shearedRowWeights w s) (adjacentLevelWeights j) P E).centerByFirstMoment)).2
  have c₂ := mul_le_mul_of_nonneg_left ((Filtration2.norm_centerByFirstMoment_le hm _).trans_eq (hr s).1) (normOf_nonneg x.centerByFirstMoment)
  rw [Filtration2.inner_centerByFirstMoment hm, (hr s).2, mul_zero, sub_zero, inner_comm] at cs
  rw [(hr s).1, dist_comm, inner_comm] at hValueAux
  linarith [mul_le_mul_of_nonneg_left hx hLowerPos.le]
end AveragedLift
open AveragedLift

end ArithmeticCore.NumberFields.SlopeEstimates

end

end
