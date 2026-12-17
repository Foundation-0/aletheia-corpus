/- Reading edition
Uses bounds on chart coordinates and logarithmic norms to establish the global and local
weight conditions for an atlas with weighted transitions.
-/

import P.GeometricBounds.M.MonomialChartsAndAnalyticSectionBounds
import P.GeometricBounds.V.ValuationInputsForSolutionCounting

noncomputable section

open Metric Set

namespace ArithmeticCore.MilnorWood2.Cone
open ArithmeticModel
open Hyperbolic2 (normSq2)

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n d : ℕ}

section Algebra
variable {y : Fin d → K} (A : MonomialChartModel k y n) {R : Subalgebra k K}

private lemma weight_div_scale_mem_chart_ring (b : Fin A.N) (i : Fin A.M) : A.w i / A.σ b ∈ A.ring b :=
  Algebra.subset_adjoin ⟨i, rfl⟩

private lemma ring_le (hR : A.AdmissibleScale R) (b : Fin A.N) : A.ring b ≤ R := by
  refine Algebra.adjoin_le ?_
  rintro _ ⟨i, rfl⟩
  simpa only [div_eq_mul_inv, SetLike.mem_coe] using R.mul_mem (hR.1 i) (hR.2.2 b).1

private lemma chart_count_pos_of_compatible {c : ℕ} (hc : A.IsAdmissibleAtlas c) : 0 < A.N := by
  obtain ⟨b, -⟩ := hc.1 ⊤ fun _ => trivial
  exact Fin.pos b

end Algebra

variable [Algebra k ℂ]

section Values
variable {R : Subalgebra k K}

private lemma val_of_mem15 {s : K} (hs : s ∈ R) (φ : ComplexPoint R) :
    φ.val s = (show R →ₐ[k] ℂ from φ) ⟨s, hs⟩ := by
  simp only [ComplexPoint.val, hs, dite_true]

private lemma val_one2 (φ : ComplexPoint R) : φ.val (1 : K) = 1 := by
  rw [val_of_mem15 R.one_mem]; exact map_one (show R →ₐ[k] ℂ from φ)

private lemma val_mul39 {s t : K} (hs : s ∈ R) (ht : t ∈ R) (φ : ComplexPoint R) : φ.val (s * t) = φ.val s * φ.val t := by
  rw [val_of_mem15 (R.mul_mem hs ht), val_of_mem15 hs, val_of_mem15 ht]
  exact map_mul (show R →ₐ[k] ℂ from φ) ⟨s, hs⟩ ⟨t, ht⟩

private lemma val_pow2 {s : K} (hs : s ∈ R) (m : ℕ) (φ : ComplexPoint R) : φ.val (s ^ m) = φ.val s ^ m := by
  rw [val_of_mem15 (R.pow_mem hs m), val_of_mem15 hs]
  exact map_pow (show R →ₐ[k] ℂ from φ) ⟨s, hs⟩ m

private lemma val_ne_zero6 {s : K} (hs : s ∈ R) (hs' : s⁻¹ ∈ R) (h0 : s ≠ 0) (φ : ComplexPoint R) : φ.val s ≠ 0 := by
  intro h
  have := val_mul39 hs hs' φ
  rw [mul_inv_cancel₀ h0, val_one2, h, zero_mul] at this
  exact one_ne_zero this

private lemma continuous_val2 (s : K) : Continuous fun φ : ComplexPoint R => φ.val s := by
  have : Continuous fun φ : ComplexPoint R => fun s : K => φ.val s := continuous_induced_dom
  exact (continuous_apply s).comp this

end Values

section WeightedDescent
variable {y : Fin d → K} (A : MonomialChartModel k y n) {R : Subalgebra k K} {U : BranchedDomain (ComplexPoint R) n}

private lemma chart_ring_eval_norm_bounded {b : Fin A.N} {T : LocalChart3 (ComplexPoint R) n} (hT : A.IsSmoothFormDisk b T) {s : K} (hs : s ∈ A.ring b) :
    ∃ C : ℝ, ∀ ζ ∈ T.regularLocus, ‖(T.ι ζ).val s‖ ≤ C := by
  obtain ⟨Φ, hΦ, -, hPhiSpec⟩ := hT.2
  obtain ⟨C, hC⟩ := (isCompact_closedBall T.c (2 * T.r)).exists_bound_of_continuousOn
    ((continuous_val2 (R := A.ring b) s).comp_continuousOn hΦ)
  exact ⟨C, fun ζ hζ => (hPhiSpec ζ hζ s hs).symm ▸ hC ζ (ball_subset_closedBall hζ.1)⟩

private lemma sq_norm_weights_eq_one_add_coords (φ : ComplexPoint R) : normSq2 (φ.evalFamily (A.w ∘ A.o)) = 1 + normSq2 (φ.evalFamily A.affineCoordinates3) := by
  simp only [normSq2, ComplexPoint.evalFamily, Function.comp_apply, Fin.sum_univ_succ, A.one, val_one2, norm_one, one_pow, MonomialChartModel.affineCoordinates3]

private lemma scale_norm_sq_le_coord_bound (hR : A.AdmissibleScale R) (hB : AdmissibleBounds R) (b : Fin A.N) :
    ∃ B : ℝ, ∀ φ : ComplexPoint R, ‖φ.val (A.σ b)‖ ^ 2 ≤ B * (1 + normSq2 (φ.evalFamily A.affineCoordinates3)) := by
  obtain ⟨B, hB⟩ := hB (Fin (n + 1)) (A.w ∘ A.o) (A.σ b) (fun _ => hR.1 _) (hR.1 _) (A.dom (A.s b)).1
  exact ⟨B, fun φ => (hB φ).trans_eq (by rw [sq_norm_weights_eq_one_add_coords A φ])⟩

private lemma alpha_compared_to_chart_scale (hR : A.AdmissibleScale R) (hU : IsGoodAnalyticModel U A.affineCoordinates3 A.D) {b : Fin A.N} {T : LocalChart3 (ComplexPoint R) n}
    (hT : A.IsSmoothFormDisk b T) : T.HasBoundedLogDifference U.α (ComplexPoint.val (A.σ b) ∘ T.ι) := by
  have hSigmaMem : A.σ b ∈ R := hR.1 (A.s b)
  have hSigmaNe6 : A.σ b ≠ 0 := A.ne b
  choose C hC using fun i : Fin (n + 1) => chart_ring_eval_norm_bounded A hT (weight_div_scale_mem_chart_ring A b (A.o i))
  obtain ⟨B, hB⟩ := scale_norm_sq_le_coord_bound A hR hU.bounds2 b
  have hM : 0 < ∑ i, C i ^ 2 + 1 := by positivity
  have hB' : 0 < max B 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨max (Real.log (∑ i, C i ^ 2 + 1)) (Real.log (max B 1)), fun ζ hζ => ?_⟩
  set x := T.ι ζ
  have hWitness : x.val (A.σ b) ≠ 0 := val_ne_zero6 hSigmaMem (hR.2.2 b).1 hSigmaNe6 x
  have hs : 0 < ‖x.val (A.σ b)‖ ^ 2 := by positivity
  have ht : 0 < 1 + normSq2 (x.evalFamily A.affineCoordinates3) := by unfold normSq2; positivity
  have hSumBound42 : 1 + normSq2 (x.evalFamily A.affineCoordinates3) ≤ (∑ i, C i ^ 2 + 1) * ‖x.val (A.σ b)‖ ^ 2 := by
    rw [← sq_norm_weights_eq_one_add_coords A x]
    calc ∑ i, ‖x.evalFamily (A.w ∘ A.o) i‖ ^ 2 ≤ ∑ i, ‖x.val (A.σ b)‖ ^ 2 * C i ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have he : x.evalFamily (A.w ∘ A.o) i = x.val (A.σ b) * x.val (A.w (A.o i) / A.σ b) := by
            rw [← val_mul39 hSigmaMem (ring_le A hR b (weight_div_scale_mem_chart_ring A b (A.o i))), mul_div_cancel₀ _ hSigmaNe6]; rfl
          rw [he, norm_mul, mul_pow]
          gcongr
          exact hC i ζ hζ
      _ ≤ (∑ i, C i ^ 2 + 1) * ‖x.val (A.σ b)‖ ^ 2 := by
          rw [← Finset.mul_sum, mul_comm]; gcongr; linarith
  have hNormSq16 : ‖x.val (A.σ b)‖ ^ 2 ≤ max B 1 * (1 + normSq2 (x.evalFamily A.affineCoordinates3)) :=
    (hB x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ht.le)
  have hα : U.α x = Real.log (1 + normSq2 (x.evalFamily A.affineCoordinates3)) := by simp only [BranchedDomain.α, hU.proj]
  refine ⟨hWitness, ?_⟩
  rw [Function.comp_apply, hα, abs_sub_le_iff]
  constructor
  · have h := Real.log_le_log ht hSumBound42
    rw [Real.log_mul hM.ne' hs.ne'] at h
    linarith [le_max_left (Real.log (∑ i, C i ^ 2 + 1)) (Real.log (max B 1))]
  · have h := Real.log_le_log hs hNormSq16
    rw [Real.log_mul hB'.ne' ht.ne'] at h
    linarith [le_max_right (Real.log (∑ i, C i ^ 2 + 1)) (Real.log (max B 1))]

private lemma differentiable_on_chart_eval {ξ : Fin n → K} {D : Fin n → Derivation k K K} (hU : IsGoodAnalyticModel U ξ D)
    {T : LocalChart3 (ComplexPoint R) n} (hon : T.Adapted2 U) {s : K} (hs : s ∈ R) :
    DifferentiableOn ℂ (ComplexPoint.val s ∘ T.ι) T.regularLocus :=
  (hon.1.2.2.2.1 _ (hU.hData27 s hs)).1 T.regularLocus T.ι hon.2.2

private lemma log_sq_norm_compared_to_unit (hR : A.AdmissibleScale R) {b : Fin A.N} {T : LocalChart3 (ComplexPoint R) n} (hT : A.IsSmoothFormDisk b T)
    {r : ℕ} (w : Fin r → K) {s : K} (hs0 : s ≠ 0) (hsMem24 : s ∈ R) (hsAux10 : s⁻¹ ∈ R) (hw : ∀ j, w j / s ∈ A.ring b)
    {j : Fin r} (hj : s / w j ∈ A.ring b) (hj0 : w j ≠ 0) :
    T.HasBoundedLogDifference (fun φ => Real.log (normSq2 (φ.evalFamily w))) (ComplexPoint.val s ∘ T.ι) := by
  choose M hM using fun i => chart_ring_eval_norm_bounded A hT (hw i)
  obtain ⟨M₀, hBound⟩ := chart_ring_eval_norm_bounded A hT hj
  have hDivMemR : ∀ i, w i / s ∈ R := fun i => ring_le A hR b (hw i)
  have hwMem : ∀ i, w i ∈ R := fun i => by
    simpa only [div_mul_cancel₀ _ hs0] using R.mul_mem (hDivMemR i) hsMem24
  have hM1 : 0 < ∑ i, M i ^ 2 + 1 := by positivity
  have hM2 : 0 < max M₀ 1 ^ 2 := by positivity
  refine ⟨max (Real.log (∑ i, M i ^ 2 + 1)) (Real.log (max M₀ 1 ^ 2)), fun ζ hζ => ?_⟩
  set x := T.ι ζ
  have hWitness : x.val s ≠ 0 := val_ne_zero6 hsMem24 hsAux10 hs0 x
  have hs : 0 < ‖x.val s‖ ^ 2 := by positivity
  have he : ∀ i, x.val (w i) = x.val (w i / s) * x.val s := fun i => by
    rw [← val_mul39 (hDivMemR i) hsMem24, div_mul_cancel₀ _ hs0]
  have hSumBound42 : normSq2 (x.evalFamily w) ≤ (∑ i, M i ^ 2 + 1) * ‖x.val s‖ ^ 2 := by
    calc normSq2 (x.evalFamily w) = ∑ i, ‖x.val (w i / s)‖ ^ 2 * ‖x.val s‖ ^ 2 := by
          simp only [normSq2, ComplexPoint.evalFamily, he, norm_mul, mul_pow]
      _ ≤ ∑ i, M i ^ 2 * ‖x.val s‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => by gcongr; exact hM i ζ hζ
      _ ≤ (∑ i, M i ^ 2 + 1) * ‖x.val s‖ ^ 2 := by
          rw [← Finset.sum_mul]; gcongr; linarith
  have hNormSq16 : ‖x.val s‖ ^ 2 ≤ max M₀ 1 ^ 2 * normSq2 (x.evalFamily w) := by
    have hsj : x.val s = x.val (s / w j) * x.val (w j) := by
      rw [← val_mul39 (ring_le A hR b hj) (hwMem j), div_mul_cancel₀ _ hj0]
    have hle : ‖x.val (w j)‖ ^ 2 ≤ normSq2 (x.evalFamily w) :=
      Finset.single_le_sum (f := fun i => ‖x.evalFamily w i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ j)
    rw [hsj, norm_mul, mul_pow]
    gcongr
    exact (hBound ζ hζ).trans (le_max_left _ _)
  have hn : 0 < normSq2 (x.evalFamily w) := by
    by_contra h
    nlinarith [not_lt.mp h]
  refine ⟨hWitness, ?_⟩
  rw [Function.comp_apply, abs_sub_le_iff]
  constructor
  · have h := Real.log_le_log hn hSumBound42
    rw [Real.log_mul hM1.ne' hs.ne'] at h
    linarith [le_max_left (Real.log (∑ i, M i ^ 2 + 1)) (Real.log (max M₀ 1 ^ 2))]
  · have h := Real.log_le_log hs hNormSq16
    rw [Real.log_mul hM2.ne' hn.ne'] at h
    linarith [le_max_right (Real.log (∑ i, M i ^ 2 + 1)) (Real.log (max M₀ 1 ^ 2))]

end WeightedDescent

section CommonTransitionExponent
variable (A : BasicAtlas k K n) {R : Subalgebra k K} {U : BranchedDomain (ComplexPoint R) n}

private lemma weighted_form_add_alpha_bound {c : ℕ} (hc : A.IsAdmissibleAtlas c) (hR : A.AdmissibleScale R) (hU : IsGoodAnalyticModel U A.affineCoordinates3 A.D)
    {ω : Fin A.N → K} (hω : HasWeightedTransitions A c ω) (hUnits2 : ∀ b, ω b ∈ R ∧ (ω b)⁻¹ ∈ R) :
    U.IsLogSumOfSquares (weightedLogNorm A U c ω + (c : ℝ) • U.α) := by
  have hm : ∀ b, A.σ b ^ c * ω b ∈ R := fun b => R.mul_mem (R.pow_mem (hR.1 _) c) (hUnits2 b).1
  refine ⟨A.N, fun b => ComplexPoint.val (A.σ b ^ c * ω b), fun b => hU.hData27 _ (hm b), fun x _ => ⟨?_, ?_⟩⟩
  · have hValNeZero : ∀ b, x.val (A.σ b ^ c * ω b) ≠ 0 := fun b => by
      refine val_ne_zero6 (hm b) ?_ (mul_ne_zero (pow_ne_zero _ (A.ne _)) (hω b).1) x
      rw [mul_inv, ← inv_pow]
      exact R.mul_mem (R.pow_mem (hR.2.2 b).1 c) (hUnits2 b).2
    show 0 < ∑ b, ‖x.val (A.σ b ^ c * ω b)‖ ^ 2
    exact Finset.sum_pos' (fun b _ => by positivity)
      ⟨⟨0, chart_count_pos_of_compatible A hc⟩, Finset.mem_univ _, pow_pos (norm_pos_iff.2 (hValNeZero _)) 2⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, weightedLogNorm, sub_add_cancel]
    rfl

private lemma weighted_form_compared_to_transition {c : ℕ} (hR : A.AdmissibleScale R) (hU : IsGoodAnalyticModel U A.affineCoordinates3 A.D) {ω : Fin A.N → K}
    (hω : HasWeightedTransitions A c ω) (hUnits2 : ∀ b, ω b ∈ R ∧ (ω b)⁻¹ ∈ R) {b : Fin A.N} {T : LocalChart3 (ComplexPoint R) n}
    (hT : A.IsSmoothFormDisk b T) : T.HasBoundedLogDifference (weightedLogNorm A U c ω) (ComplexPoint.val (ω b) ∘ T.ι) := by
  have hσ : ∀ b, A.σ b ∈ R := fun b => hR.1 _
  have hF : ∀ b, A.σ b ^ c * ω b ∈ R := fun b => R.mul_mem (R.pow_mem (hσ b) c) (hUnits2 b).1
  have hg : ∀ b', (A.σ b' / A.σ b) ^ c * (ω b' / ω b) ∈ A.ring b := fun b' => (hω b').2 b
  choose M hM using fun b' => chart_ring_eval_norm_bounded A hT (hg b')
  obtain ⟨C₀, hC₀⟩ := alpha_compared_to_chart_scale A hR hU hT
  refine ⟨Real.log (∑ b', M b' ^ 2) + c * C₀, fun ζ hζ => ?_⟩
  obtain ⟨hSigmaNe6, hα⟩ := hC₀ ζ hζ
  simp only [Function.comp_apply] at hSigmaNe6 hα ⊢
  set x := T.ι ζ
  have hOmegaNeZero : x.val (ω b) ≠ 0 := val_ne_zero6 (hUnits2 b).1 (hUnits2 b).2 (hω b).1 x
  refine ⟨hOmegaNeZero, ?_⟩
  set t : Fin A.N → ℝ := fun b' => ‖x.val (A.σ b' ^ c * ω b')‖ ^ 2 with ht
  have hS : normSq2 (x.evalFamily fun b' => A.σ b' ^ c * ω b') = ∑ b', t b' := rfl
  have hTEq : t b = (‖x.val (A.σ b)‖ ^ 2) ^ c * ‖x.val (ω b)‖ ^ 2 := by
    simp only [ht, val_mul39 (R.pow_mem (hσ b) c) (hUnits2 b).1, val_pow2 (hσ b), norm_mul, norm_pow, mul_pow]
    rw [← pow_mul]; ring
  have hTPos : 0 < t b := by rw [hTEq]; positivity
  have hle : ∀ b', t b' ≤ M b' ^ 2 * t b := by
    intro b'
    have hK : A.σ b' ^ c * ω b' = ((A.σ b' / A.σ b) ^ c * (ω b' / ω b)) * (A.σ b ^ c * ω b) := by
      have h1 : A.σ b ≠ 0 := A.ne _
      have h2 : ω b ≠ 0 := (hω b).1
      rw [div_pow]; field_simp
    have hWitness : x.val (A.σ b' ^ c * ω b') =
        x.val ((A.σ b' / A.σ b) ^ c * (ω b' / ω b)) * x.val (A.σ b ^ c * ω b) := by
      rw [hK, val_mul39 (ring_le A hR b (hg b')) (hF b)]
    simp only [ht, hWitness, norm_mul, mul_pow]
    gcongr
    exact hM b' ζ hζ
  have hSumLe : ∑ b', t b' ≤ (∑ b', M b' ^ 2) * t b := by
    rw [Finset.sum_mul]; exact Finset.sum_le_sum fun b' _ => hle b'
  have hSingleLe : t b ≤ ∑ b', t b' := Finset.single_le_sum (fun b' _ => by positivity) (Finset.mem_univ b)
  have hSumPos : 0 < ∑ b', M b' ^ 2 := by
    by_contra h
    nlinarith [not_lt.mp h]
  have hLogMono : Real.log (t b) ≤ Real.log (∑ b', t b') := Real.log_le_log hTPos hSingleLe
  have hLogSumLe : Real.log (∑ b', t b') ≤ Real.log (∑ b', M b' ^ 2) + Real.log (t b) := by
    rw [← Real.log_mul hSumPos.ne' hTPos.ne']; exact Real.log_le_log (hTPos.trans_le hSingleLe) hSumLe
  have hLogEq : Real.log (t b) = c * Real.log (‖x.val (A.σ b)‖ ^ 2) + Real.log (‖x.val (ω b)‖ ^ 2) := by
    rw [hTEq, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  obtain ⟨hα1, hα2⟩ := abs_le.mp hα
  have e1 := mul_le_mul_of_nonneg_left hα1 hc0
  have e2 := mul_le_mul_of_nonneg_left hα2 hc0
  unfold weightedLogNorm
  rw [hS, abs_le]
  constructor <;> nlinarith

end CommonTransitionExponent

theorem atlas_weights_from_jacobian_hypotheses : AtlasWeightsFromJacobianHypotheses := by
  intro _ k K _ _ _ _ n c A R U hc hR hU
  refine ⟨fun ω hω hUnits2 => ⟨weighted_form_add_alpha_bound A hc hR hU hω hUnits2,
    fun b T hT _ => weighted_form_compared_to_transition A hR hU hω hUnits2 hT⟩, fun b T hT hon => ⟨fun s hs =>
    differentiable_on_chart_eval hU hon hs, fun r w s hs0 hsMem24 hsAux10 hw ⟨j, hj, hj0⟩ =>
    log_sq_norm_compared_to_unit A hR hT w hs0 hsMem24 hsAux10 hw hj hj0⟩⟩

end ArithmeticCore.MilnorWood2.Cone
