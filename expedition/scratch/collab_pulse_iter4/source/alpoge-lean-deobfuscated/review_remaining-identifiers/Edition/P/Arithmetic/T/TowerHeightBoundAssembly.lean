/- Reading edition
Shows the recursive height factor is at least one, derives the relative height inequality
from a descent contradiction, gives double exponential bounds, and assembles imported
hypotheses into the tower height bound.
-/

import P.Arithmetic.S.StageChainSmallTangentRelations
import P.Arithmetic.G.GrowthIterateComparison
import P.Arithmetic.P.ProjectiveIterateMonotonicity
import P.Arithmetic.D.DoubleExponentialGrowthBounds
import P.Arithmetic.D.DescentHeightIterationEstimate
import P.Arithmetic.H.HeightExcessFromFailedInequality
import P.Arithmetic.D.DescentLevelDoubleExponentialBound
import P.Arithmetic.R.RecursiveScaleExponentialEstimate
import P.Arithmetic.D.DescentExponentFactorialBound
import P.Arithmetic.R.RationalTangentSystemSizeMonotonicity
import P.Arithmetic.T.TrivialRationalTangentSystem

noncomputable section
namespace ArithmeticCore.FixedDegree2
open NumberField Module ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.NumberFields ArithmeticCore.NumberFields.Constants2 ArithmeticCore.UniformExplicitBoundsForm
open StatementData (ht logarithmicRadical2)

namespace TowerHeightBound

theorem height_nonneg22 {k γ : Type} [Field k] [NumberField k] [Fintype γ] (c : γ → k) : 0 ≤ height2 c := by
  have h : ∀ i, 0 ≤ ht (c i) := fun i => div_nonneg (Height.zero_le_logHeight₁ (c i)) (Nat.cast_nonneg _)
  unfold height2
  have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => h i
  linarith

theorem one_le_towerBound (hG : ProjectiveBoundDominatesInput) (d n : ℕ) : ∀ s L, 1 ≤ recursiveHeightFactor d n s L
  | 0, L => Nat.one_le_two_pow.trans (hG d _)
  | s + 1, L => by
    rw [recursiveHeightFactor]
    have h₁ : 1 ≤ 2 ^ 2 ^ descentBound2 d n L := Nat.one_le_two_pow
    have h₂ : 1 ≤ (descentProjectiveBound d L + 1) ^ (d + 1) := Nat.one_le_pow _ _ (Nat.succ_pos _)
    calc 1 = 1 * 1 * 1 := rfl
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) (one_le_towerBound hG d n s (L + descentLevelIncrement d))

theorem tower_bound_of_hypotheses (hS : heightScaleProperties) (hG : ProjectiveBoundDominatesInput) (hO : ExtensionReductionStatement) (hDataZ : ∀ d, zeroDimHeightBound d (importedProjectiveLevelBound d 3))
    (hC : charpolyCoeffHeightComparison) : TangentSystemDescentContradiction := by
  intro k F _ _ _ _ _ d n s
  induction s with
  | zero =>
    intro L x₀ 𝓛 c hd _ _ hs hAtomCount2 hst _ _ hIndexJ
    have z := hDataZ d k d (2 ^ 2 ^ L) 𝓛 c (lmulCharpolyCoeffs k d x₀) le_rfl hAtomCount2 hst hs
    have ch := (hC k F d x₀ hd).1
    have sl := ((hS k).2 (recursiveScaleExponent d n 0 L)).1
    have hc0 := height_nonneg22 c
    have : (importedProjectiveLevelBound d 3 (2 ^ 2 ^ L) : ℝ) * height2 c ≤
        (recursiveHeightFactor d n 0 L : ℝ) * (height2 c + logDegreeDiscScale (recursiveScaleExponent d n 0 L) k) := by
      rw [recursiveHeightFactor]
      exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    linarith
  | succ s ih =>
    intro L x₀ 𝓛 c hd h0 h1 hs hAtomCount2 hst hL hX hIndexJ
    have hOneLeScale := ((hS k).2 (recursiveScaleExponent d n (s + 1) L)).1
    have m₁ : logDegreeDiscScale (2 ^ descentBound2 d n L) k ≤ logDegreeDiscScale (recursiveScaleExponent d n (s + 1) L) k :=
      ((hS k).2 _).2.2 _ (by rw [recursiveScaleExponent]; exact le_max_left _ _)
    have m₂ : logDegreeDiscScale (recursiveScaleExponent d n s (L + descentLevelIncrement d)) k ≤ logDegreeDiscScale (recursiveScaleExponent d n (s + 1) L) k :=
      ((hS k).2 _).2.2 _ (by rw [recursiveScaleExponent]; exact le_max_right _ _)
    have hc0 := height_nonneg22 c
    have A1 : (1 : ℝ) ≤ ((2 ^ 2 ^ descentBound2 d n L : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
    have hOneLePow : (1 : ℝ) ≤ (((descentProjectiveBound d L + 1) ^ (d + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hOneLeBound : (1 : ℝ) ≤ (recursiveHeightFactor d n s (L + descentLevelIncrement d) : ℝ) := by
      exact_mod_cast one_le_towerBound hG d n s (L + descentLevelIncrement d)
    rw [recursiveHeightFactor, Nat.cast_mul, Nat.cast_mul] at hIndexJ
    set A : ℝ := ((2 ^ 2 ^ descentBound2 d n L : ℕ) : ℝ)
    set B : ℝ := (((descentProjectiveBound d L + 1) ^ (d + 1) : ℕ) : ℝ)
    set Fs : ℝ := (recursiveHeightFactor d n s (L + descentLevelIncrement d) : ℝ)
    set X : ℝ := height2 c + logDegreeDiscScale (recursiveScaleExponent d n (s + 1) L) k
    have hXNonneg : 0 ≤ X := by linarith
    have hOneLeBMulFs : 1 ≤ B * Fs := by nlinarith
    have step : A * (height2 c + logDegreeDiscScale (2 ^ descentBound2 d n L) k) ≤ ht x₀ :=
      calc A * (height2 c + logDegreeDiscScale (2 ^ descentBound2 d n L) k) ≤ A * X :=
            mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        _ ≤ A * X * (B * Fs) := le_mul_of_one_le_right (mul_nonneg (by linarith) hXNonneg) hOneLeBMulFs
        _ = A * B * Fs * X := by ring
        _ ≤ ht x₀ := hIndexJ
    obtain ⟨nextSys, c', hs', hsz', hst', hh'⟩ := hO k F d n L s x₀ 𝓛 c hd h0 h1 hs hAtomCount2 hst hL hX step
    refine ih (L + descentLevelIncrement d) x₀ nextSys c' hd h0 h1 hs' hsz' hst' (by omega) hX ?_
    have hb : height2 c' + logDegreeDiscScale (recursiveScaleExponent d n s (L + descentLevelIncrement d)) k ≤ B * X := by
      have e : B * X = B * height2 c + B * logDegreeDiscScale (recursiveScaleExponent d n (s + 1) L) k := by ring
      have : logDegreeDiscScale (recursiveScaleExponent d n (s + 1) L) k ≤ B * logDegreeDiscScale (recursiveScaleExponent d n (s + 1) L) k :=
        le_mul_of_one_le_left (by linarith) hOneLePow
      linarith
    calc Fs * (height2 c' + logDegreeDiscScale (recursiveScaleExponent d n s (L + descentLevelIncrement d)) k) ≤ Fs * (B * X) :=
          mul_le_mul_of_nonneg_left hb (by linarith)
      _ = 1 * (B * Fs * X) := by ring
      _ ≤ A * (B * Fs * X) := mul_le_mul_of_nonneg_right A1 (mul_nonneg (mul_nonneg (by linarith) (by linarith)) hXNonneg)
      _ = A * B * Fs * X := by ring
      _ ≤ ht x₀ := hIndexJ

theorem height_bound_of_tower (hS : heightScaleProperties) (hDescentContradiction : TangentSystemDescentContradiction) : RecursiveRelativeHeightInequality := by
  intro r n k F _ _ _ _ _ hd x h0 h1
  by_contra hlt
  rw [not_le] at hlt
  set D := recursiveHeightFactor r n r (r + n + 2)
  set E := recursiveScaleExponent r n r (r + n + 2)
  have hOneLeScaleE : 1 ≤ logDegreeDiscScale E k := ((hS k).2 E).1
  have hY : (0 : ℝ) ≤ ((2 * D : ℕ) : ℝ) * logDegreeDiscScale E k := by positivity
  obtain ⟨witness, hWitness⟩ := radical_discriminant_estimate F n x _ hY hlt
  obtain ⟨𝓛, c, hs, hSize, hc, hCoeffCond⟩ := trivial_system_exists k r
  have hsize : 𝓛.Size2 (2 ^ 2 ^ (r + n + 2)) := rational_tangent_system_size_mono _ 0 𝓛 0 _ (Nat.zero_le _) hSize
  refine hDescentContradiction k F r n r (r + n + 2) x 𝓛 c hd h0 h1 hs hsize (hCoeffCond _) le_rfl witness ?_
  rw [hc]
  push_cast at hWitness ⊢
  have hDNonneg : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  nlinarith

theorem towerExponent_mono {d n L L' : ℕ} (h : L ≤ L') : descentBound2 d n L ≤ descentBound2 d n L' := by
  unfold descentBound2 mainScaleExponent
  gcongr

theorem towerBound_le_double_exp (hF : RecursiveHeightFactorBound) {r n : ℕ} (hr : 0 < r) :
    2 * recursiveHeightFactor r n r (r + n + 2) ≤ 2 ^ 2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2) ∧
      recursiveScaleExponent r n r (r + n + 2) ≤ 2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2) := by
  have hA := descent_exponent_factorial_bound r n hr
  set A := descentBound2 r n (r + n + 2 + (r + 1) * descentLevelIncrement r)
  constructor
  · calc 2 * recursiveHeightFactor r n r (r + n + 2) ≤ 2 * 2 ^ 2 ^ (A + r + 2) := by gcongr; exact hF r n r (r + n + 2)
      _ = 2 ^ (2 ^ (A + r + 2) + 1) := by ring
      _ ≤ 2 ^ 2 ^ (A + r + 3) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.pow_lt_pow_right (by norm_num) (by omega))
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hA)
  · calc recursiveScaleExponent r n r (r + n + 2) ≤ 2 ^ descentBound2 r n (r + n + 2 + r * descentLevelIncrement r) := iterated_bound_holds _ _ _ _
      _ ≤ 2 ^ A := Nat.pow_le_pow_right (by norm_num) (towerExponent_mono (by nlinarith))
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)

end TowerHeightBound

open TowerHeightBound in
theorem tower_height_bound3 : TowerHeightBound := by
  intro hS hF hN hDataZ hC hD r n k F _ _ _ _ _ hd x h0 h1
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have : Module.Finite k F := Module.Finite.of_restrictScalars_finite ℚ k F
    exact absurd hd (Module.finrank_pos).ne'
  have hFProp := iterate_growth_bound hF
  have sizes := iteration_size_upper_bound hF
  have derivation_triangular_induction := tower_bound_of_hypotheses hS hFProp (height_iteration_component hS hN hD hFProp sizes rational_tangent_system_size_mono) hDataZ hC
  obtain ⟨hC', hB'⟩ := towerBound_le_double_exp (descent_level_double_exp_bound (iterate_mono hF) sizes) (n := n) hr
  have h := height_bound_of_tower hS derivation_triangular_induction r n k F hd x h0 h1
  have l1 := ((hS k).2 (recursiveScaleExponent r n r (r + n + 2))).1
  have hScaleBound := ((hS k).2 (recursiveScaleExponent r n r (r + n + 2))).2.2 _ hB'
  have c2 : ((2 * recursiveHeightFactor r n r (r + n + 2) : ℕ) : ℝ) ≤
      ((2 ^ 2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2) : ℕ) : ℝ) := by exact_mod_cast hC'
  have c0 : (0 : ℝ) ≤ ((2 * recursiveHeightFactor r n r (r + n + 2) : ℕ) : ℝ) := Nat.cast_nonneg _
  have e : logDegreeDiscScale (2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2)) k =
      Real.log |(discr k : ℝ)| / finrank ℚ k + (1 + Real.log (finrank ℚ k)) ^ 2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2) := by
    simp only [logDegreeDiscScale, logRootDiscriminant]; ring
  refine h.trans ?_
  rw [← e]
  gcongr

end ArithmeticCore.FixedDegree2
