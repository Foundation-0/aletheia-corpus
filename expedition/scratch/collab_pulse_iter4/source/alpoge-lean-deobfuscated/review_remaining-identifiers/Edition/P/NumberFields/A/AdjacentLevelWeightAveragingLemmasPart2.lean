/- Reading edition
Computes tail sums of adjacent level weights, shows they interlace with mass difference κ,
and proves rounded-average sums and a midpoint contraction inequality used for the
averaged lift step.
-/

import P.NumberFields.S.SlopeEstimateDependencyReductionsPart2
import P.Auxiliary.G.GluedFiltrationAndEntropyBounds
import P.Auxiliary.M.MetricConeInnerProductsAndAddition
import P.Auxiliary.F.FiltrationTruncationGeometry

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone CompleteCATZeroSpace

namespace AdjacentLevelShearLift
section Weights
variable {n : ℕ} (j : Fin n)
theorem tailSum_adjacent_false (l : ℕ) : tailWeight (fun i => adjacentLevelWeights j (false, i)) l = if l ≤ j then 1 else 0 := by
  rw [tailWeight, Finset.sum_eq_single j (fun i _ h => by simp [adjacentLevelWeights, h]) (by simp)]
  simp [adjacentLevelWeights]
theorem sum_shift_indicator {M : Type} [AddCommMonoid M] (f : ℕ → M) :
    ∑ i : Fin n, (if (i : ℕ) + 1 = j then f i else 0) = if 0 < (j : ℕ) then f (j - 1) else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨j - 1, by omega⟩ : Fin n) (fun i _ hi => if_neg fun e => hi (Fin.ext (by simp; omega))) (by simp),
      if_pos (by simp; omega)]
  · exact Finset.sum_eq_zero fun i _ => if_neg (by omega)
theorem tailSum_adjacent_true (l : ℕ) : tailWeight (fun i => adjacentLevelWeights j (true, i)) l = if l + 1 ≤ j then 1 else 0 := by
  rw [tailWeight, Finset.sum_congr rfl (g := fun i : Fin n => if (i : ℕ) + 1 = j then (if l ≤ (i : ℕ) then 1 else 0) else 0)
    fun i _ => by simp only [adjacentLevelWeights, if_true]; split_ifs <;> rfl, sum_shift_indicator j fun i => if l ≤ i then (1 : ℝ≥0) else 0]
  split_ifs <;> first | rfl | omega
theorem compat7 : InterlacingTails (fun i => adjacentLevelWeights j (false, i)) fun i => adjacentLevelWeights j (true, i) := fun l => by
  simp only [tailSum_adjacent_false, tailSum_adjacent_true]
  refine ⟨?_, ?_, le_rfl⟩ <;> split_ifs <;> first | omega | simp
theorem lattice_unitDim_pi (κ : ℝ) :
    GrowthScaleModels.weightedLevelMass n κ (fun i => adjacentLevelWeights j (false, i)) - GrowthScaleModels.weightedLevelMass n κ (fun i => adjacentLevelWeights j (true, i)) = κ := by
  rw [GrowthScaleModels.weightedLevelMass, GrowthScaleModels.weightedLevelMass, Finset.sum_eq_single j (fun i _ h => by simp [adjacentLevelWeights, h]) (by simp),
    Finset.sum_congr rfl (g := fun i : Fin n => if (i : ℕ) + 1 = j then (((i : ℕ) : ℝ) + 1) * κ else 0)
      fun i _ => by simp only [adjacentLevelWeights, if_true]; split_ifs <;> simp, sum_shift_indicator j fun i => ((i : ℝ) + 1) * κ]
  split_ifs with h
  · rw [Nat.cast_sub h]
    simp [adjacentLevelWeights]
    ring
  · simp [adjacentLevelWeights, Nat.eq_zero_of_not_pos h]
theorem weighted_bound_adjacent_bounds {A : LocalExpansionData} (S : IntervalDimensionModel A n) :
    S.κ ≤ hRelation3 S (adjacentLevelWeights j) 0 ^ 2 ∧ hRelation3 S (adjacentLevelWeights j) 0 ^ 2 ≤ n * S.κ * (∑ q, (adjacentLevelWeights j q : ℝ)) ^ 2 := by
  have hK6 := S.kappa_nonneg3
  have hGramNonneg : ∀ x y, 0 ≤ blockMinGram Bool n S.κ x y := fun x y => by unfold blockMinGram; split_ifs <;> positivity
  have g1 : ∀ x y, blockMinGram Bool n S.κ x y ≤ n * S.κ := fun x y => by
    unfold blockMinGram
    split_ifs
    · refine mul_le_mul_of_nonneg_right ?_ hK6
      exact_mod_cast (show min (x.2 : ℕ) y.2 + 1 ≤ n by have := x.2.2; omega)
    · positivity
  have t0 : ∀ x y, 0 ≤ (adjacentLevelWeights j x : ℝ) * blockMinGram Bool n S.κ x y * adjacentLevelWeights j y := fun x y =>
    mul_nonneg (mul_nonneg (NNReal.coe_nonneg _) (hGramNonneg x y)) (NNReal.coe_nonneg _)
  simp only [hRelation3, blockMinGramForm, Pi.zero_apply, NNReal.coe_zero, sub_zero]
  rw [Real.sq_sqrt (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => t0 x y)]
  constructor
  · refine le_trans ?_ ((Finset.single_le_sum (fun y _ => t0 (false, j) y) (Finset.mem_univ (false, j))).trans
      (Finset.single_le_sum (f := fun x => ∑ y, (adjacentLevelWeights j x : ℝ) * blockMinGram Bool n S.κ x y * adjacentLevelWeights j y)
        (fun x _ => Finset.sum_nonneg fun y _ => t0 x y) (Finset.mem_univ (false, j))))
    simp only [adjacentLevelWeights, blockMinGram, Bool.false_eq_true, if_false, if_true, NNReal.coe_one, one_mul, mul_one, min_self]
    exact le_mul_of_one_le_left hK6 (le_add_of_nonneg_left (Nat.cast_nonneg _))
  · rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    have := mul_le_mul_of_nonneg_left (g1 x y) (mul_nonneg (adjacentLevelWeights j x).coe_nonneg (adjacentLevelWeights j y).coe_nonneg)
    linarith
end Weights

def shearedRowWeights {R 𝒜 : Type} [CommRing R] (w : 𝒜 → R) (s : R) : Bool → 𝒜 ⊕ 𝒜 → R :=
  fun b => cond b (Sum.elim 0 w) (Sum.elim w fun l => s * w l)
def shift {𝒜 : Type} (N : ℤ) (v : 𝒜 ⊕ 𝒜 → ℤ) : 𝒜 ⊕ 𝒜 → ℤ := Sum.elim (fun α => N * v (.inr α)) 0
def exists_rounded_average {K : ℕ} (v : Fin (K + 2)) : ℝ≥0 := if (v : ℕ) < 2 then 1 else 2⁻¹

theorem shift_relates_planeHeight {R 𝒜 : Type} [CommRing R] [Fintype 𝒜] (w : 𝒜 → R) (N : ℤ) :
    IsRowFormPullback (fun v => v + shift N v) (shearedRowWeights w 0) (shearedRowWeights w N) := by
  refine ⟨⟨fun v v' => funext fun x => ?_, fun v => ⟨v + shift (-N) v, funext fun x => ?_⟩⟩, fun b v => ?_⟩
  · cases x <;> simp [shift]
    ring
  · cases x <;> simp [shift]
  · cases b <;> simp [tripleForm, shearedRowWeights, shift, Fintype.sum_sum_type, mul_add, Finset.sum_add_distrib, mul_left_comm, mul_assoc]
theorem planeMatrix_eq_addScaledRows {A : LocalExpansionData} {𝒜 : Type} (P : A.pairConsistencyIndicator) (w : 𝒜 → A.CoordPolynomial) (s : A.CoordPolynomial) :
    (Matrix.of fun α l => P.2 (shearedRowWeights w s α l)) =
      inverseBasisMatrix (fun _ : Unit => false) (fun _ => true) (P.2 s) (Matrix.of fun α l => P.2 (shearedRowWeights w 0 α l)) := by
  ext b l : 1
  cases b <;> cases l <;> simp [shearedRowWeights, inverseBasisMatrix]
theorem sum_two_then_const {K : ℕ} (a b : ℝ) : ∑ v : Fin (K + 2), (if (v : ℕ) < 2 then a else b) = 2 * a + K * b := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Finset.sum_congr rfl fun i _ => if_neg (by simp)]
  simp
  ring
theorem sum_weights_eq_two_add_half (K : ℕ) : ∑ v : Fin (K + 2), (exists_rounded_average v : ℝ) = 2 + K / 2 := by
  rw [Finset.sum_congr rfl (g := fun v : Fin (K + 2) => if (v : ℕ) < 2 then (1 : ℝ) else 2⁻¹)
    fun v _ => by unfold exists_rounded_average; split_ifs <;> simp, sum_two_then_const]
  ring
theorem averaged_midpoint_lower_bound (cellsFromWires : midpointContractionStatement) {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {K : ℕ} {u y z : Fin (K + 2) → X}
    {r ρ e : ℝ} (hLowerPos : 0 < r) (he : 2 * e ≤ r) (hz : ∀ v, norm2 (z v) = r) (hy : ∀ v, norm2 (y v) = ρ)
    (hd : ∀ v, dist (y v) (z v) ≤ e) (hu : ∀ v, dist (u v) (exists_rounded_average v • y v) ≤ 2) :
    r * ((2 + K / 2) * ρ - 2 * (K + 2) - 4 * e) - K * e ^ 2 ≤ ∑ v, r * (r - dist (u v) (z v)) := by
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum (f := fun v : Fin (K + 2) =>
    if (v : ℕ) < 2 then r * (ρ - 2 * e - 2) else r * (ρ / 2 - e ^ 2 / r - 2)) fun v _ => ?_)
  · rw [sum_two_then_const]
    field_simp
    ring
  · have hTriangle := dist_triangle (u v) (exists_rounded_average v • y v) (z v)
    have hu := hu v
    unfold exists_rounded_average at hTriangle hu
    split_ifs at hTriangle hu ⊢
    · have : ρ ≤ e + r := hy v ▸ (dist_triangle (y v) (z v) 0).trans (add_le_add (hd v) (hz v).le)
      rw [one_smul] at hTriangle hu
      exact mul_le_mul_of_nonneg_left (by linarith [hd v]) hLowerPos.le
    · have := cellsFromWires (y v) (z v) r e (hz v) (hd v) hLowerPos he
      rw [hy v] at this
      exact mul_le_mul_of_nonneg_left (by linarith) hLowerPos.le
theorem mul_sub_le_of_radius_bounds {h S k r e G lam κ₁ : ℝ} (h0 : 0 ≤ h) (hK6 : 0 ≤ k) (e0 : 0 ≤ e) (hLamPos13 : 0 < lam) (hr : lam / 2 ≤ r)
    (hh : h ≤ k * (r + e)) (hG : (S - h) * r ≤ G) (hGNonneg7 : 0 ≤ G) (hOneLe11 : G ≤ lam ^ 2 / 2) (hκ : G + e * lam ≤ κ₁) :
    h * (S - h) ≤ k * κ₁ := by
  rcases le_total (S - h) 0 with d | d
  · exact (mul_nonpos_of_nonneg_of_nonpos h0 d).trans (mul_nonneg hK6 (le_trans (by positivity) hκ))
  · have h₁ : S - h ≤ lam := le_of_mul_le_mul_right (by nlinarith [mul_le_mul_of_nonneg_left hr d]) (half_pos hLamPos13)
    have h₂ := mul_le_mul_of_nonneg_left h₁ e0
    calc h * (S - h) ≤ k * (r + e) * (S - h) := mul_le_mul_of_nonneg_right hh d
      _ = k * ((S - h) * r + e * (S - h)) := by ring
      _ ≤ k * κ₁ := mul_le_mul_of_nonneg_left (by linarith) hK6
end AdjacentLevelShearLift

end ArithmeticCore.NumberFields.SlopeEstimates
