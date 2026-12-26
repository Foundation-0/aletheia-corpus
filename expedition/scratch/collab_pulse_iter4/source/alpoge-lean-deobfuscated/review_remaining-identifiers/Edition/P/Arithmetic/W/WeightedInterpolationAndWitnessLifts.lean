/- Reading edition
Proves half-scale distance and test family estimates, derives a weighted norm defect
bound, controls interpolation beyond two nodes, and establishes level witness lifts.
-/

import P.Arithmetic.L.LevelInductionApproximationFrameworkPart2
import P.Auxiliary.T.ThreePointNormAndFourVertexInequality
import P.PrimeCoordinates.I.IntegerIndexedFiltrationEvaluation
import P.PrimeCoordinates.S.ShiftedStepInterpolationDefect

section

open scoped NNReal
noncomputable section
namespace ArithmeticCore.E.Lifting6
open AuxiliaryTheory MetricCone

namespace halfScaleEstimate

variable {X : Type*} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X]

theorem four_mul_dist_half_sq (x y : X) :
    4 * dist ((1 / 2 : ℝ≥0) • y) x ^ 2 = 2 * norm2 x ^ 2 - norm2 y ^ 2 + 2 * dist y x ^ 2 := by
  have hc : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  rw [dist_sq_eq_norm_sq_sub_inner, normOf_smul, inner_smul_left2, hc, pairing2]
  ring

theorem dist_half_le_norm_sub_add_error (x y : X) (e c : ℝ) (hd : dist y x ≤ e) (hc : 0 < c) (hx : c / 2 + e ≤ norm2 x) :
    dist ((1 / 2 : ℝ≥0) • y) x ≤ norm2 x - norm2 y / 2 + e ^ 2 / c := by
  have h4 := four_mul_dist_half_sq x y
  have hr : norm2 y ≤ norm2 x + dist y x := by
    have := dist_triangle y x 0
    unfold norm2
    linarith
  have hDistNonneg : 0 ≤ dist y x := dist_nonneg
  have hD0 : 0 ≤ dist ((1 / 2 : ℝ≥0) • y) x := dist_nonneg
  have hq : e ^ 2 / c * c = e ^ 2 := div_mul_cancel₀ _ hc.ne'
  have hRatioNonneg : 0 ≤ e ^ 2 / c := div_nonneg (sq_nonneg e) hc.le
  have hA : c / 2 ≤ 2 * norm2 x - norm2 y := by linarith
  have hDistSqLe : dist y x ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ hDistNonneg hd 2
  have hsq : 4 * dist ((1 / 2 : ℝ≥0) • y) x ^ 2 ≤ 4 * (norm2 x - norm2 y / 2 + e ^ 2 / c) ^ 2 := by
    have key : 2 * e ^ 2 ≤ 4 * ((2 * norm2 x - norm2 y) * (e ^ 2 / c)) := by
      nlinarith [mul_le_mul_of_nonneg_right hA hRatioNonneg]
    nlinarith [sq_nonneg (norm2 x - norm2 y), sq_nonneg (e ^ 2 / c)]
  nlinarith

end halfScaleEstimate

theorem half_scale_distance : halfScaleEstimate := fun x y e c hd hc hx => by
  have := halfScaleEstimate.dist_half_le_norm_sub_add_error x y e c hd hc hx
  linarith

end ArithmeticCore.E.Lifting6

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.Lifting6
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone
open AuxiliaryTheory.PrimeCoordinates.LevelStepLifting (negatedNodeIndex)

section Branching
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {k : ℕ} {c : Fin k → ℤ}

open Classical in
private def nodeSupport (K : Type) [Field K] (c : Fin k → ℤ) : Finset (OnePoint K) :=
  Finset.univ.image fun i => ((c i : K) : OnePoint K)

open Classical in
private def nodeValues (c : Fin k → ℤ) (z : Fin k → M.F) (v : OnePoint K) : M.F :=
  if h : ∃ i, ((c i : K) : OnePoint K) = v then z h.choose else 0

private theorem dependent_eq_support_fiber_limit [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
    (z : Fin k → M.F)
    (s : ℤ) : fiberInterpInt p c z s = supportFiberLimit p (nodeSupport K c) (nodeValues c z) ((s : K) : OnePoint K) := rfl

private theorem node_values_first_moment_zero {z : Fin k → M.F} (hz : ∀ i, (z i).firstMoment = 0) (v : OnePoint K) :
    (nodeValues c z v).firstMoment = 0 := by
  unfold nodeValues
  split_ifs
  · exact hz _
  · exact Filtration2.first_moment_eq_zero2

variable (hc : Function.Injective fun i => (c i : K))
include hc

private theorem node_values_at_node (z : Fin k → M.F) (i : Fin k) :
    nodeValues c z ((c i : K) : OnePoint K) = z i := by
  have h : ∃ i', ((c i' : K) : OnePoint K) = ((c i : K) : OnePoint K) := ⟨i, rfl⟩
  rw [nodeValues, dite_eq_left h, hc (OnePoint.coe_injective h.choose_spec)]

private theorem sum_node_support {A : Type} [AddCommMonoid A] (f : OnePoint K → A) :
    ∑ v ∈ nodeSupport K c, f v = ∑ i, f ((c i : K) : OnePoint K) := by
  classical
  exact Finset.sum_image fun _ _ _ _ e => hc (OnePoint.coe_injective e)

private theorem card_node_support : (nodeSupport K c).card = k := by
  classical
  rw [nodeSupport, Finset.card_image_of_injective _ fun _ _ e => hc (OnePoint.coe_injective e),
      Finset.card_univ,
    Fintype.card_fin]
end Branching

private theorem int_cast_ne_of_gap_lt_char {K : Type} [Ring K] {p : ℕ} [CharP K p] {a b : ℤ} (h0 : a < b)
    (hp : b - a < p) :
    (a : K) ≠ b := by
  intro e
  have h : ((b - a : ℤ) : K) = 0 := by rw [Int.cast_sub, e, sub_self]
  rw [CharP.intCast_eq_zero_iff K p] at h
  obtain ⟨m, hm⟩ := h
  rcases lt_trichotomy m 0 with hm0 | rfl | hm0
  · nlinarith
  · omega
  · nlinarith

private theorem node_casts_injective_and_disjoint (K : Type) [Field K] {p k h : ℕ} [CharP K p] (hp : h + 1 + k < p) :
    (Function.Injective fun i : Fin k => ((((i : ℕ) : ℤ) + 1 : ℤ) : K)) ∧
      (Function.Injective fun v : Fin (h + 2) => ((negatedNodeIndex (h + 2) v : ℤ) : K)) ∧
      ∀ (i : Fin k) (v : Fin (h + 2)), ((((i : ℕ) : ℤ) + 1 : ℤ) : K) ≠
          ((negatedNodeIndex (h + 2) v : ℤ) : K) := by
  refine ⟨fun i j e => ?_, LevelStepLifting.nodeIndex_cast_injective K p (by omega), fun i v e => ?_⟩
  · rcases lt_trichotomy (i : ℕ) j with hij | hij | hij
    · exact absurd e (int_cast_ne_of_gap_lt_char (by omega) (by omega))
    · exact Fin.ext hij
    · exact absurd e.symm (int_cast_ne_of_gap_lt_char (by omega) (by omega))
  · refine int_cast_ne_of_gap_lt_char (p := p) ?_ ?_ e.symm
    · simp only [negatedNodeIndex]; omega
    · simp only [negatedNodeIndex]; omega

theorem choose_test_family : testFamilyEstimate := by
  intro p _ _ V n t η l ν q hWidthParams hν hRegularFamily
  unfold lineEstimates at hRegularFamily
  have t0 : 0 < t := by linarith [hWidthParams.hundred_le_lam]
  have t1 : 1 ≤ t := by linarith [hWidthParams.hundred_le_lam]
  have hl : l ≤ ⌈l⌉₊ := Nat.le_ceil l
  have hCeilLt : (⌈l⌉₊ : ℝ) < l + 1 := Nat.ceil_lt_add_one (by linarith [hWidthParams.par.two_le_l])
  have hPowAddThreeLe : t ^ 7 + 3 ≤ l := by
    have a : t ≤ t ^ 7 := le_self_pow₀ t1 (by norm_num)
    have b : t ≤ t ^ 13 := le_self_pow₀ t1 (by norm_num)
    have : t ^ 7 * t ≤ t ^ 7 * t ^ 13 := mul_le_mul_of_nonneg_left b (by positivity)
    nlinarith [hWidthParams.pow, pow_add t 7 13, hWidthParams.hundred_le_lam]
  have hh : (ceilSeventhPower t : ℝ) < t ^ 7 + 1 := Nat.ceil_lt_add_one (by positivity)
  generalize hk : ⌈l⌉₊ = k at hRegularFamily hl hCeilLt
  generalize hH : ceilSeventhPower t = h at hh ⊢
  have hp : h + 1 + k < p := by
    have : (h : ℝ) + 1 + k < p := by linarith [hWidthParams.par.lp]
    exact_mod_cast this
  have hThreeLeK : 3 ≤ k := by
    have : (3 : ℝ) ≤ k := by linarith [pow_pos t0 7]
    exact_mod_cast this
  obtain ⟨hc', hc, hd⟩ := node_casts_injective_and_disjoint (AlgebraicClosure (ZMod p)) hp
  have hkPos : (0 : ℝ) < k := by positivity
  set c' : Fin k → ℤ := fun i => ((i : ℕ) : ℤ) + 1
  set z : Fin k → V.M.F := fun i => q (c' i)
  set g : ℤ → V.M.F := fiberInterpInt p c' z
  have hz : ∑ i, norm2 (z i) = k * ν := by simp [z, fun σ => (hRegularFamily σ).1]
  have hNormConst : ∀ σ, norm2 (g σ) = norm2 (g 0) := fun σ => by
    simp only [g, dependent_eq_support_fiber_limit]
    exact norm_supportFiberLimit_indep p _ _ _ _
  refine ⟨fun σ => (k : ℝ≥0)⁻¹ • g σ, (k : ℝ)⁻¹ * norm2 (g 0), fun σ => ?_⟩
  obtain ⟨hq, -, hg⟩ := hRegularFamily σ
  obtain ⟨low, controlled_approx_of_same_point⟩ := hg (g σ) rfl
  have hNormInvSmul : norm2 ((k : ℝ≥0)⁻¹ • g σ) = (k : ℝ)⁻¹ * norm2 (g σ) := by rw [normOf_smul]; simp
  have hdist : dist ((k : ℝ≥0)⁻¹ • g σ) (q σ) ≤ 3 / t := by
    have e : q σ = (k : ℝ≥0)⁻¹ • ((k : ℝ≥0) • q σ) := by
      rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    rw [e, MetricCone.dist_smul_smul]
    calc ((k : ℝ≥0)⁻¹ : ℝ) * dist (g σ) ((k : ℝ≥0) • q σ) ≤ (k : ℝ)⁻¹ * (3 * l / t) := by
          push_cast; gcongr
      _ = 3 / t * (l / k) := by ring
      _ ≤ 3 / t := mul_le_of_le_one_right (by positivity) ((div_le_one hkPos).2 hl)
  refine ⟨by rw [hNormInvSmul, hNormConst], hdist, fun a ha => ?_⟩
  set G := norm2 (g σ) with hG
  have hGNonneg : 0 ≤ G := normOf_nonneg _
  rw [← hNormConst σ, ← hG]
  have key : k * ν - G ≤ scaleGapProduct η l / (ν - 1) := by
    have hKNuSubGNonneg : 0 ≤ k * ν - G := by linarith [(norm_eval_int_le_sum p hc' z σ).trans_eq hz]
    have hNuGapLe : ν - (k : ℝ)⁻¹ * G ≤ 3 / t := by
      have := LevelStepLifting.abs_norm_sub_norm_le_dist (q σ) ((k : ℝ≥0)⁻¹ • g σ)
      rw [hq, hNormInvSmul, dist_comm] at this
      exact (le_abs_self _).trans (this.trans hdist)
    have hThreeDivTLeTwo : 3 / t ≤ 2 := by rw [div_le_iff₀ t0]; linarith [hWidthParams.hundred_le_lam]
    have hGLower : k * (ν - 2) ≤ G := by
      have : k * (ν - (k : ℝ)⁻¹ * G) ≤ k * 2 := mul_le_mul_of_nonneg_left (by linarith) hkPos.le
      rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hkPos.ne', one_mul] at this
      linarith
    rw [le_div_iff₀ (by linarith)]
    have : 2 * k * ((k * ν - G) * (ν - 1)) ≤ 2 * k * scaleGapProduct η l := by
      nlinarith [mul_le_mul_of_nonneg_left (show 2 * k * (ν - 1) ≤ k * ν + G by linarith) hKNuSubGNonneg]
    exact le_of_mul_le_mul_left this (by positivity)
  have hDisjoint : Disjoint (nodeSupport (AlgebraicClosure (ZMod p)) (negatedNodeIndex (h + 2))) (nodeSupport _ c') := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [nodeSupport, Finset.mem_image, Finset.mem_univ, true_and] at hx hx'
    obtain ⟨v, rfl⟩ := hx
    obtain ⟨i, e⟩ := hx'
    exact hd i v (OnePoint.coe_injective e)
  have test := GrowthScaleModels.gram_lower_bound_of_disjoint p V.mass _ _ hDisjoint (by rw [card_node_support hc']; exact hThreeLeK)
      (nodeValues (negatedNodeIndex (h + 2)) a)
    (fun _ => 0) (nodeValues c' z)
    (fun v => ⟨node_values_first_moment_zero ha v, Filtration2.first_moment_eq_zero2, node_values_first_moment_zero (fun i => (hRegularFamily _).2.1) v⟩)
        (k : ℝ≥0)
    (by rw [card_node_support hc']; simp) ((σ : AlgebraicClosure (ZMod p)) : OnePoint _)
  have hz' : ∑ v ∈ nodeSupport _ c', norm2 (nodeValues c' z v) = k * ν := by
    rw [sum_node_support hc', ← hz]
    exact Finset.sum_congr rfl fun i _ => congrArg norm2 (node_values_at_node hc' z i)
  simp only [box_zero, inner_zero_right2, Finset.sum_const_zero, add_zero, sum_node_support hc,
      node_values_at_node hc, hz',
    ← dependent_eq_support_fiber_limit] at test
  change ∑ v, (G ^ 2 / ((k : ℝ≥0) : ℝ) - dist (a v) ((k : ℝ≥0)⁻¹ • g (negatedNodeIndex (h + 2) v)) * G) - G *
      (k * ν - G) ≤
    pairing2 (fiberInterpInt p (negatedNodeIndex (h + 2)) a σ) (g σ) at test
  change _ ≤ pairing2 (fiberInterpInt p (negatedNodeIndex (h + 2)) a σ) ((k : ℝ≥0)⁻¹ • g σ)
  rw [inner_smul_right2]
  have e : ∑ v, (G ^ 2 / ((k : ℝ≥0) : ℝ) - dist (a v) ((k : ℝ≥0)⁻¹ • g (negatedNodeIndex (h + 2) v)) * G) =
      G * ∑ v, ((k : ℝ)⁻¹ * G - dist (a v) ((k : ℝ≥0)⁻¹ • g (negatedNodeIndex (h + 2) v))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by push_cast; ring
  rw [e] at test
  have main : G * (∑ v, ((k : ℝ)⁻¹ * G - dist (a v) ((k : ℝ≥0)⁻¹ • g (negatedNodeIndex (h + 2) v))) - scaleGapProduct
      η l / (ν - 1))
      ≤ pairing2 (fiberInterpInt p (negatedNodeIndex (h + 2)) a σ) (g σ) := by
    nlinarith [mul_le_mul_of_nonneg_left key hGNonneg]
  push_cast
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left main (by positivity)

end ArithmeticCore.E.Lifting6

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.Lifting6
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone
open AuxiliaryTheory.PrimeCoordinates.LevelStepLifting (negatedNodeIndex)

namespace normDefectOfTestAndHalf

variable {X : Type*} [MetricSpace X] [MetricCone X]

theorem norm_le_norm_add_dist (x y : X) : norm2 x ≤ norm2 y + dist x y := by
  unfold norm2
  linarith [dist_triangle x y 0]

theorem gram_le_norm_mul_norm2 (x y : X) : pairing2 x y ≤ norm2 x * norm2 y := by
  have h₁ := norm_le_norm_add_dist x y
  have h₂ := norm_le_norm_add_dist y x
  rw [dist_comm] at h₂
  have h₃ : 0 ≤ (dist x y - (norm2 x - norm2 y)) * (dist x y + (norm2 x - norm2 y)) :=
    mul_nonneg (by linarith) (by linarith)
  unfold pairing2
  nlinarith

end normDefectOfTestAndHalf

open normDefectOfTestAndHalf in
theorem control_sum_defect : normDefectOfTestAndHalf := by
  intro hT hH p _ _ V n t η l ν r e r₀ q y a σ hR hν hq he hWitness
  obtain ⟨γ, μ, hγ⟩ := hT hR (by linarith) hq
  have hTPos : (0 : ℝ) < t := by linarith [hR.hundred_le_lam]
  have hThreeDivLe : 3 / t ≤ 1 := by rw [div_le_one hTPos]; linarith [hR.hundred_le_lam]
  have hThreeDivNonneg : 0 ≤ 3 / t := by positivity
  have hμ : ν - 3 / t ≤ μ := by
    have h := norm_le_norm_add_dist (q σ) (γ σ)
    rw [(hq σ).1, (hγ σ).1, dist_comm] at h
    linarith [(hγ σ).2.1]
  have hMuPos : 0 < μ := by linarith
  have hS : ∑ v, (μ - dist (a v) (γ (negatedNodeIndex _ v))) - scaleGapProduct η l / (ν - 1) ≤
      norm2 (fiberInterpInt p (negatedNodeIndex _) a σ) := by
    have h := ((hγ σ).2.2 a fun v => (hWitness v).2.2.1).trans (gram_le_norm_mul_norm2 _ _)
    rw [(hγ σ).1, mul_comm (norm2 _)] at h
    exact le_of_mul_le_mul_left h hMuPos
  have hNormDistLe : ∀ v, norm2 (a v) - μ + dist (a v) (γ (negatedNodeIndex _ v)) ≤
      if (v : ℕ) < 2 then 2 * e + 2 * r₀ else e ^ 2 / ν + 2 * r₀ := by
    intro v
    obtain ⟨hy, hYSpec, -, ha⟩ := hWitness v
    obtain ⟨hGammaEq, hNodeMem, -⟩ := hγ (negatedNodeIndex _ v)
    have hBranchBound := (hq (negatedNodeIndex _ v)).1
    have hYDistGamma : dist (y v) (γ (negatedNodeIndex _ v)) ≤ e - 1 + 3 / t := by
      linarith [dist_triangle (y v) (q (negatedNodeIndex _ v)) (γ (negatedNodeIndex _ v)),
          dist_comm (q (negatedNodeIndex _ v)) (γ (negatedNodeIndex _ v))]
    have hay := norm_le_norm_add_dist (a v) (exists_rounded_average v • y v)
    have hDistTriangle := dist_triangle (a v) (exists_rounded_average v • y v) (γ (negatedNodeIndex _ v))
    unfold exists_rounded_average at hay hDistTriangle ha
    split_ifs at hay hDistTriangle ha ⊢ with hVSpec3
    · rw [one_smul] at hay hDistTriangle ha
      have hr := norm_le_norm_add_dist (y v) (q (negatedNodeIndex _ v))
      rw [hy, hBranchBound] at hr
      rw [hy] at hay
      linarith
    · have hGammaYEstimate := hH (γ (negatedNodeIndex _ v)) (y v) e ν (by linarith) (by linarith) (by rw [hGammaEq]; linarith)
      rw [MetricCone.normOf_smul, hy] at hay
      rw [hy] at hGammaYEstimate
      push_cast at hay hGammaYEstimate
      linarith
  have hsum : ∑ v : Fin (ceilSeventhPower t + 2), (norm2 (a v) - μ + dist (a v) (γ (negatedNodeIndex _ v))) ≤
      2 * (2 * e + 2 * r₀) + ceilSeventhPower t * (e ^ 2 / ν + 2 * r₀) := by
    refine (Finset.sum_le_sum fun v _ => hNormDistLe v).trans (le_of_eq ?_)
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ring
  have hsplit : ∑ v, norm2 (a v) - ∑ v, (μ - dist (a v) (γ (negatedNodeIndex _ v))) =
      ∑ v, (norm2 (a v) - μ + dist (a v) (γ (negatedNodeIndex _ v))) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have hBoundExpansion : normDefectBound t η l ν e (2 * r₀) =
      scaleGapProduct η l / (ν - 1) + (2 * (2 * e + 2 * r₀) + ceilSeventhPower t * (e ^ 2 / ν + 2 * r₀)) := by
    unfold normDefectBound
    ring
  rw [hBoundExpansion]
  linarith

end ArithmeticCore.E.Lifting6

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.Lifting6
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone
open AuxiliaryTheory.PrimeCoordinates.LevelStepLifting (negatedNodeIndex)

namespace twoNodeEstimate

section Field
variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
  [PerfectRing K p]

theorem combination_eq_box_of_tail_zero {k : ℕ} {c : Fin (k + 2) → ℤ} (hc : Function.Injective fun i => (c i : K))
    (z : Fin (k + 2) → M.F) (hz : ∀ v : Fin (k + 2), 2 ≤ (v : ℕ) → z v = 0) (s : ℤ) :
    fiberInterpInt p c z s = z 0 ⊞₂ z 1 := by
  classical
  have component2 : ∀ i, (if h : ∃ j, ((c j : K) : OnePoint K) =
      ((c i : K) : OnePoint K) then z h.choose else 0) =
      z i := fun i => by
    have h : ∃ j, ((c j : K) : OnePoint K) = ((c i : K) : OnePoint K) := ⟨i, rfl⟩
    simp only [dite_eq_left h]
    rw [hc (OnePoint.coe_injective h.choose_spec)]
  have ne : ((c 0 : K) : OnePoint K) ≠ ((c 1 : K) : OnePoint K) := fun e => by
    have := hc (OnePoint.coe_injective e)
    simp at this
  unfold fiberInterpInt
  rw [supportFiberLimit_subset_zero (N := {((c 0 : K) : OnePoint K), ((c 1 : K) : OnePoint K)}) p]
  · refine Eq.trans ?_ (congrArg₂ (· ⊞₂ ·) (component2 0) (component2 1))
    convert supportFiberLimit_pair p _ _ ne
  · intro v hWitness
    rcases Finset.mem_insert.1 hWitness with rfl | hWitness
    · exact Finset.mem_image.2 ⟨0, Finset.mem_univ _, rfl⟩
    · rw [Finset.mem_singleton.1 hWitness]
      exact Finset.mem_image.2 ⟨1, Finset.mem_univ _, rfl⟩
  · intro v hWitness hn
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hWitness
    rw [component2]
    refine hz i ?_
    by_contra hi
    have : i = 0 ∨ i = 1 := by
      simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one]
      omega
    rcases this with rfl | rfl <;> simp at hn
end Field

end twoNodeEstimate

open twoNodeEstimate in
theorem tail_distance : twoNodeEstimate := by
  intro p _ _ V k z r σ hk hz
  have hc := LevelStepLifting.nodeIndex_cast_injective (AlgebraicClosure (ZMod p)) p hk
  let z' : Fin (k + 2) → V.M.F := fun v => if 2 ≤ (v : ℕ) then 0 else z v
  have two : fiberInterpInt p (negatedNodeIndex _) z' σ = z 0 ⊞₂ z 1 := by
    rw [combination_eq_box_of_tail_zero p hc z' (fun v hWitness => ite_eq_left_iff.2 fun h => absurd hWitness h) σ]
    simp [z']
  rw [← two]
  refine (dist_eval_int_le_sum p hc z z' σ).trans ?_
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  have hTailDistLe : ∀ i : Fin k, dist (z i.succ.succ) (z' i.succ.succ) ≤ r := fun i => by
    simp only [z', Fin.val_succ, le_add_iff_nonneg_left, zero_le, ite_true]
    exact hz _ (by simp)
  have sum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hTailDistLe i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at sum
  simp only [z', Fin.val_zero, Fin.val_succ]
  simp only [show ¬ 2 ≤ 0 from by omega, show ¬ 2 ≤ 0 + 1 from by omega, ite_false, dist_self,
                                                                    zero_add]
  exact sum

end ArithmeticCore.E.Lifting6

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.Lifting6
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

namespace levelWitnessLift

theorem sum_eq_two_add_half (k : ℕ) : ∑ v : Fin (k + 2), (exists_rounded_average v : ℝ) = 2 + k / 2 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [exists_rounded_average, Fin.val_succ]
  ring

end levelWitnessLift

theorem approximate_weighted_points : levelWitnessLift := by
  intro K A d C n j s _ _ _ 𝒮 ε₁ ε₂ D₁ D₂ U hA hs hj hFirstBound hSecondBound
  have ok := hs.ok
  obtain ⟨C', rfl, hMeasurable2⟩ := ArithmeticCore.Scale3.exists_rat_approx_add_reduction (C₀ := 10) hA le_rfl 1
      (ArithmeticCore.Scale3.affineLineGrading (by intro _ _; omega))
  have hMeasurable2 := ArithmeticCore.Scale3.eventually_scale_iff.1 hMeasurable2 s ok
  have hw := ArithmeticCore.Scale3.eventually_scale_iff.1 ArithmeticCore.Scale3.eventually_unitIntervalModel s ok
  have hEventually := ArithmeticCore.Scale3.eventually_scale_iff.1 (ArithmeticCore.Scale3.eventually_mul_log_pow_le_lambda 8 1 (ArithmeticCore.Scale3.le_T_of_le_million (by norm_num))
    (ArithmeticCore.Scale3.affineLineGrading (by intro _ _; omega))) s ok
  obtain ⟨ht, hScalePos, hScaleSpec⟩ := ArithmeticCore.Scale3.eventually_scale_iff.1 ArithmeticCore.Scale3.eventually_scale_pos s ok
  rw [pow_one] at hEventually
  have hlo : 0 ≤ lo (ArithmeticCore.Scale3.etaOfScale s) s.lam := by linarith [hw.lamLower]
  have e : (lowerScaleNN (ArithmeticCore.Scale3.etaOfScale s) s.lam : ℝ) = lo (ArithmeticCore.Scale3.etaOfScale s) s.lam :=
      Real.coe_toNNReal _ hlo
  have hJGeOne : 1 ≤ s.J := by linarith
  obtain ⟨w, hw₀, -, hReductionBound⟩ := hMeasurable2 U.y₁ U.y₂ _ _ _ _ U.hRatOne U.hRatTwo (by linarith) (by linarith)
    (by nlinarith) (by nlinarith)
  set c := lowerScaleNN (ArithmeticCore.Scale3.etaOfScale s) s.lam
  have hz := hw₀.smul hA c
  set R := ⌈(c : ℝ) * (ArithmeticCore.Scale3.tOfScale s + 1 + (ArithmeticCore.Scale3.tOfScale s + 1) + 1) + 2⌉₊
  have round : ∀ v : Fin (ceilSeventhPower (ArithmeticCore.Scale3.tOfScale s) + 2), ∃ u, A.isFiniteBasic u ∧ IsDiscreteBounded u 1 R ∧
      d.D u ≤ exists_rounded_average v * (c * (D₁ + D₂ + s.lam ^ (3 * 1 + 2))) ∧ dist u (exists_rounded_average v • c • w) ≤
          2 ∧ |u.firstMoment| ≤ 2 := by
    intro v
    have hWitness : (exists_rounded_average v : ℝ) ≤ 1 := by unfold exists_rounded_average; split_ifs <;> norm_num
    obtain ⟨u, fin, hUBounded, hD, controlled_approx_of_same_point, mean⟩ := (hz.smul hA (exists_rounded_average v)).discretize hA one_pos
      (R' := R) (by
        refine le_trans ?_ (Nat.le_ceil _)
        have : 0 ≤ (c : ℝ) * (ArithmeticCore.Scale3.tOfScale s + 1 + (ArithmeticCore.Scale3.tOfScale s + 1) + 1) := by positivity
        nlinarith [(exists_rounded_average v).2])
    exact ⟨u, fin, hUBounded, hD, by simpa using controlled_approx_of_same_point, by simpa using mean⟩
  choose u fin hUBounded hD controlled_approx_of_same_point mean using round
  have hCoordZero : ∀ v, (exists_rounded_average v • U.g v • c • w).firstMoment = 0 := fun v => by
    rw [Filtration2.firstMoment_smul, (smul_preserves_law_moment _ _).2, hz.mean, mul_zero]
  have hDistLeTwo : ∀ v, dist (U.g v • u v) (exists_rounded_average v • U.g v • c • w) ≤ 2 := fun v => by
    rw [← smul_comm (U.g v) (exists_rounded_average v), _root_.dist_smul]
    exact controlled_approx_of_same_point v
  refine ⟨fun v => U.g v • c • w, fun v => U.g v • u v, R, norm2 (c • w), ?_, fun v => ⟨(fin v).actOn _,
    grid_bounded_one_iff_integer_step.1 ((action_preserves_bounds_and_grid (U.g v)).2 (hUBounded v)), by
      rw [(smul_preserves_law_moment _ _).2]; exact mean v, by
        rw [norm2, norm2, ← _root_.dist_smul (U.g v) (c • w) 0, action_zero], hDistLeTwo v,
    (dist_center_le (mass_sub_eq_one A) _ (hCoordZero v)).1.trans (hDistLeTwo v)⟩, ?_, ?_⟩
  · have hc : (c : ℝ) ≤ s.lam := e ▸ hw.lo_le
    refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    nlinarith
  · calc ∑ v, d.D (U.g v • u v) = ∑ v, d.D (u v) := Finset.sum_congr rfl fun v _ => d.D_actOn _ (fin v)
      _ ≤ ∑ v, (exists_rounded_average v : ℝ) * (c * (D₁ + D₂ + s.lam ^ (3 * 1 + 2))) :=
          Finset.sum_le_sum fun v _ => hD v
      _ = _ := by
        rw [← Finset.sum_mul, levelWitnessLift.sum_eq_two_add_half, e, total_layout_size_le]
        push_cast
        ring
  · have hti : lo (ArithmeticCore.Scale3.etaOfScale s) s.lam * s.invLambdaPow 1 ≤ 1 := by
      rw [Sc.invLambdaPow, pow_one, ← div_eq_mul_inv, div_le_one (by linarith)]
      exact hw.lo_le
    refine ((U.hApproxFirst.conj2 U.lift₂).conj2 hReductionBound).mono le_rfl fun p ⟨⟨h₁, h₂⟩, h₃⟩ v => ?_
    rw [reduce_smul_action]
    refine LevelStepLifting.shiftedStep_approx_rename (𝒮 p) hj ⟨zero_le_one, le_rfl⟩ U.hLocX U.hLoc18 (fun E E' hE hESecond => ?_) _
        (U.hat p v).1
      (U.hat p v).2
    rw [LevelStepLifting.shiftedStep, TowerTransport.pushforward_smul, TowerTransport.pushforward_add, ArithmeticModel.reduce_smul, MetricCone.dist_smul_smul, e]
    have h₄ := (dist_triangle _ _ _).trans
        (add_le_add h₃ (dist_box_le_add_dist _ _ ((𝒮 p).pushforward ((𝒮 p).T.interpolated j 1 E))
      ((𝒮 p).pushforward ((𝒮 p).T.G j E'))))
    nlinarith [mul_le_mul_of_nonneg_left h₄ hlo, h₁ E hE, h₂ E' hESecond]

end ArithmeticCore.E.Lifting6

end

end
