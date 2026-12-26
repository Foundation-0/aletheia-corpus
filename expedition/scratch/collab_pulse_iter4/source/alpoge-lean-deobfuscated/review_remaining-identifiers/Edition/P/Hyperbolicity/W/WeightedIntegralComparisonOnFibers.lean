/- Reading edition
Combines compact lower bounds, holomorphic mean-value estimates on coordinate fibers, and
weighted approximation to establish the intermediate comparison for period
representations.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights
import P.Hyperbolicity.F.FiberwiseWeightedIntegralBound
import P.Hyperbolicity.D.DiscSubMeanValueOnSlices
import P.Hyperbolicity.R.RootBranchPlurisubharmonic
import P.Hyperbolicity.B.BranchWeightedTupleBound

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace ArithmeticCore.Hyperbolic2

open FiberwiseWeightedIntegral DiscSubMeanValueSlice RootBranchPlurisubharmonic BranchWeightedTupleBound

variable {n : ℕ}

private lemma sq_norm_nonneg2 {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ normSq2 v :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma hPosOfBounded (Z : PeriodRepresentation n) (a : ℕ) {ξ : ComplexVec n} (h : MvPolynomial.eval ξ Z.additional_joint_input_proof ≠ 0) :
    0 < Z.scaledEvalPower a ξ := by
  have h2 : 0 < 2 + normSq2 ξ := by have := sq_norm_nonneg2 ξ; linarith
  exact pow_pos (div_pos (norm_pos_iff.mpr h) (pow_pos h2 a)) a

private lemma uniform_period_weight_lower_bound (Z : PeriodRepresentation n) (a : ℕ) {K : Set (ComplexVec n)} (hK : IsCompact K)
    (hd : ∀ ξ ∈ K, MvPolynomial.eval ξ Z.additional_joint_input_proof ≠ 0) : ∃ γ > 0, ∀ ξ ∈ K, γ ≤ Z.scaledEvalPower a ξ := by
  rcases K.eq_empty_or_nonempty with rfl | hNonzero
  · exact ⟨1, one_pos, by simp⟩
  have h2 : Continuous fun ξ : ComplexVec n => 2 + normSq2 ξ := by unfold normSq2; fun_prop
  have hc : ContinuousOn (Z.scaledEvalPower a) K := by
    refine Continuous.continuousOn ?_
    unfold PeriodRepresentation.scaledEvalPower
    refine Continuous.pow (Continuous.div (MvPolynomial.continuous_eval _).norm (h2.pow a) fun ξ => ?_) a
    exact pow_ne_zero _ (by have := sq_norm_nonneg2 ξ; linarith)
  obtain ⟨x, hx, hMin⟩ := hK.exists_isMinOn hNonzero hc
  exact ⟨Z.scaledEvalPower a x, hPosOfBounded Z a (hd x hx), fun ξ hξ => hMin hξ⟩

private lemma lower_bound_on_compact_of_local {f : ComplexVec n → ℝ} {K U : Set (ComplexVec n)} (hK : IsCompact K) (hKU : K ⊆ U)
    (hf : ∀ y ∈ U, ∃ b, ∀ᶠ z in 𝓝 y, b ≤ f z) : ∃ b, ∀ y ∈ K, b ≤ f y := by
  refine hK.induction_on (p := fun s => ∃ b, ∀ y ∈ s, b ≤ f y) ⟨0, by simp⟩
    (fun s u hsu ⟨b, hb⟩ => ⟨b, fun y hy => hb y (hsu hy)⟩)
    (fun s u ⟨b, hb⟩ ⟨c, hc⟩ => ⟨min b c, fun y hy => hy.elim (fun h => (min_le_left _ _).trans (hb y h))
      (fun h => (min_le_right _ _).trans (hc y h))⟩) (fun y hy => ?_)
  obtain ⟨b, hb⟩ := hf y (hKU hy)
  exact ⟨{z | b ≤ f z}, mem_nhdsWithin_of_mem_nhds hb, b, fun z hz => hz⟩

private lemma dbar_sq_norm_eq_zero_off_tsupport {g : ComplexVec n → ℂ} {ξ : ComplexVec n} (hξ : ξ ∉ tsupport g) :
    (normSq2 fun j => wirtingerDbar g ξ (restrictToVar j)) = 0 := by
  have h0 : fderiv ℝ g ξ = 0 := by
    by_contra h
    exact hξ (support_fderiv_subset ℝ h)
  simp [normSq2, wirtingerDbar, h0]

private lemma fiber_mean_value_le_lintegral (hHL : holomorphicMeanValueAndMontel) {Ω : Set (ComplexVec (n + 1))} (hOmegaOpen5 : IsOpen Ω) {K : ComplexVec (n + 1) → ℂ}
    (hK : DifferentiableOn ℂ K Ω) (ξ : ComplexVec n) (c : ℂ) {ρ : ℝ} (hρ : 0 < ρ)
    (hsub : ∀ s ∈ ball c ρ, (Fin.cons s ξ : ComplexVec (n + 1)) ∈ Ω) (Φ : ComplexVec (n + 1) → ENNReal) {e : ℝ}
    (hΦ : ∀ s ∈ ball c ρ, ENNReal.ofReal (‖K (Fin.cons s ξ)‖ ^ 2 * e) ≤ Φ (Fin.cons s ξ)) :
    ENNReal.ofReal (ρ ^ 2 * ‖K (Fin.cons c ξ)‖ ^ 2 * e) * NNReal.pi ≤ ∫⁻ s, Φ (Fin.cons s ξ) := by
  calc ENNReal.ofReal (ρ ^ 2 * ‖K (Fin.cons c ξ)‖ ^ 2 * e) * NNReal.pi
      = ENNReal.ofReal (ρ ^ 2 * ‖K (Fin.cons c ξ)‖ ^ 2) * NNReal.pi * ENNReal.ofReal e := by
        rw [ENNReal.ofReal_mul (by positivity)]; ring
    _ ≤ (∫⁻ s in ball c ρ, ENNReal.ofReal (‖K (Fin.cons s ξ)‖ ^ 2)) * ENNReal.ofReal e := by
        gcongr; exact sq_norm_center_le_disc_integral hHL hOmegaOpen5 hK ξ c hρ hsub
    _ = ∫⁻ s in ball c ρ, ENNReal.ofReal (‖K (Fin.cons s ξ)‖ ^ 2 * e) := by
        rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
        congr 1; funext s; rw [ENNReal.ofReal_mul (by positivity)]
    _ ≤ ∫⁻ s in ball c ρ, Φ (Fin.cons s ξ) := setLIntegral_mono' measurableSet_ball hΦ
    _ ≤ ∫⁻ s, Φ (Fin.cons s ξ) := setLIntegral_le_lintegral _ _

private lemma lintegral_le_twice_add_twice {α : Type} [MeasurableSpace α] {μ : Measure α} {f f₁ f₂ : α → ENNReal}
    (h : ∀ x, f x ≤ 2 * f₁ x + 2 * f₂ x) (hf₁ : AEMeasurable f₁ μ) :
    ∫⁻ x, f x ∂μ ≤ 2 * ∫⁻ x, f₁ x ∂μ + 2 * ∫⁻ x, f₂ x ∂μ := by
  calc ∫⁻ x, f x ∂μ ≤ ∫⁻ x, (2 * f₁ x + 2 * f₂ x) ∂μ := lintegral_mono h
    _ = ∫⁻ x, 2 * f₁ x ∂μ + ∫⁻ x, 2 * f₂ x ∂μ := lintegral_add_left' (hf₁.const_mul 2) _
    _ = _ := by rw [lintegral_const_mul' _ _ (by simp), lintegral_const_mul' _ _ (by simp)]

theorem intermediate_comparison_of_inputs : IntermediateComparisonStep := by
  intro hL hHL hP hHyp hS hT n Z
  obtain ⟨Ω, root, a, hOmegaOpen3, hRoot, hNorm5, hdisc⟩ := hT n Z
  have hOmegaOpen5 : IsOpen Ω := hOmegaOpen3.1
  have hPeriodMem : ∀ q ∈ Ω, (Fin.tail q, root q) ∈ Z.periodPoints2 := fun q hq => (hNorm5 q hq).1
  have hScalePos : ∀ p ∈ Z.periodPoints2, 0 < Z.scaledEvalPower a p.1 := fun p hp => hPosOfBounded Z a hp.2
  have hsq : ∀ p ∈ Z.periodPoints2, Real.sqrt (Z.scaledEvalPower a p.1) ^ 2 = Z.scaledEvalPower a p.1 := fun p hp =>
    Real.sq_sqrt (hScalePos p hp).le
  have hBallProp : ∀ p ∈ Z.periodPoints2, ∀ s ∈ ball p.2 (Real.sqrt (Z.scaledEvalPower a p.1)),
      (Fin.cons s p.1 : ComplexVec (n + 1)) ∈ Ω ∧ root (Fin.cons s p.1) = p.2 := by
    intro p hp s hs
    refine hdisc p hp s ?_
    rw [mem_ball, dist_eq_norm] at hs
    rw [← hsq p hp]
    exact pow_lt_pow_left₀ hs (norm_nonneg _) two_ne_zero
  refine ⟨a, fun U t y₀ r ht hU => ?_⟩
  have hGraph : ∀ ξ ∈ U, (ξ, t ξ) ∈ Z.periodPoints2 := ht.2.2
  obtain ⟨γ, hγ, hGamma⟩ := uniform_period_weight_lower_bound Z a (isCompact_closedBall y₀ r) fun ξ hξ => (hGraph ξ (hU hξ)).2
  obtain ⟨M₀, hMZero⟩ := (isCompact_closedBall y₀ r).exists_bound_of_continuousOn
    (f := fun ξ : ComplexVec n => (1 + normSq2 ξ) ^ 2) (by unfold normSq2; fun_prop)
  set M := max M₀ 0
  have hM : ∀ ξ ∈ closedBall y₀ r, (1 + normSq2 ξ) ^ 2 ≤ M := fun ξ hξ =>
    (le_abs_self _).trans ((hMZero ξ hξ).trans (le_max_left _ _))
  have hMNonneg : 0 ≤ M := le_max_right _ _
  refine ⟨Real.toNNReal (2 * M / γ), fun w l g hw hl hg => ?_⟩
  set S : Set (ComplexVec (n + 1)) := {q | Fin.tail q ∈ U ∧ root q = t (Fin.tail q)} with hSDef
  set G : ComplexVec (n + 1) → ℂ := S.indicator fun q => g (Fin.tail q) with hGDef
  set F : ComplexVec (n + 1) → ℝ := S.indicator fun q =>
    (1 + normSq2 (Fin.tail q)) ^ 2 / l * normSq2 fun j => wirtingerDbar g (Fin.tail q) (restrictToVar j) with hFDef3
  set φ : ComplexVec (n + 1) → ℝ := fun q => l * Real.log (1 + normSq2 (Fin.tail q)) with hPhiDef3
  set W : ComplexVec (n + 1) → ℝ := fun q => w (Fin.tail q, root q) with hWDef2
  have heq : ∀ q ∈ Ω, Fin.tail q ∈ U → root q = t (Fin.tail q) → ∀ᶠ q' in 𝓝 q, root q' = t (Fin.tail q') :=
    fun q hq h1 h2 => eventually_root_eq_branch Z hS hOmegaOpen5 hRoot hPeriodMem ht hq h1 h2
  have hW12 : isPlurisubharmonic Ω W := psh_comp_root Z hS hL hP hOmegaOpen5 hRoot hPeriodMem hw
  have hD : Dominated Ω G F φ :=
    weighted_tuple_bound_on_branch hL hOmegaOpen5 hRoot.continuousOn ht.1 ht.2.1.continuousOn heq hU hg hl
  obtain ⟨H, hH, hest⟩ := hHyp (n + 1) Ω G F φ W hOmegaOpen3 hW12 hD

  have hNormSqCont : Continuous fun v : ComplexVec n => normSq2 v := by unfold normSq2; fun_prop
  have htail : Continuous fun q : ComplexVec (n + 1) => Fin.tail q := continuous_pi fun i => continuous_apply _
  have hPhiNonneg : ∀ q, 0 ≤ φ q := fun q =>
    mul_nonneg hl.le (Real.log_nonneg (by have := sq_norm_nonneg2 (Fin.tail q); linarith))
  have hφc : Continuous φ := continuous_const.mul (Continuous.log (continuous_const.add (hNormSqCont.comp htail))
    fun q => ne_of_gt (by have := sq_norm_nonneg2 (Fin.tail q); show (0 : ℝ) < 1 + normSq2 (Fin.tail q); linarith))
  have hUSC : UpperSemicontinuousOn (fun q => W q + φ q) Ω :=
    hW12.1.1.add hφc.continuousOn.upperSemicontinuousOn
  have hMassEq : ∀ f : ComplexVec (n + 1) → ℝ, mass2 Ω f (W + φ) =
      ∫⁻ q, Ω.indicator (fun q => ENNReal.ofReal (f q * Real.exp (-(W q + φ q)))) q := fun f => by
    rw [mass2, lintegral_indicator hOmegaOpen5.measurableSet]; rfl
  have hContTest : ∀ K : ComplexVec (n + 1) → ℝ, ContinuousOn K Ω →
      AEMeasurable (Ω.indicator fun q => ENNReal.ofReal (K q * Real.exp (-(W q + φ q)))) :=
    fun K hK => aemeasurable_indicator_weight hOmegaOpen5 hK hUSC
  have hGCont : ContinuousOn G Ω := hD.1.continuousOn
  have hHCont : ContinuousOn H Ω := hH.continuousOn
  have hFc : ContinuousOn F Ω := hD.2.2.1
  obtain ⟨b, hb⟩ := lower_bound_on_compact_of_local (f := fun ξ => w (ξ, t ξ)) hg.2.1.isCompact
    (hg.2.2.trans (ball_subset_closedBall.trans hU)) fun y hy => (hw U t ht).1.2 y hy
  have hExpLe : ∀ ξ ∈ tsupport g, Real.exp (-(w (ξ, t ξ) + l * Real.log (1 + normSq2 ξ))) ≤ Real.exp (-b) := by
    intro ξ hξ
    have h1 := hb ξ hξ
    have h2 : 0 ≤ l * Real.log (1 + normSq2 ξ) :=
      mul_nonneg hl.le (Real.log_nonneg (by have := sq_norm_nonneg2 ξ; linarith))
    exact Real.exp_le_exp.mpr (by linarith)
  have hfd : Continuous (fderiv ℝ g) := hg.1.continuous_fderiv (by simp)
  have hDbarCont : Continuous fun ξ => normSq2 fun j => wirtingerDbar g ξ (restrictToVar j) := by
    unfold normSq2 wirtingerDbar
    exact continuous_finsetSum _ fun j _ => ((((hfd.clm_apply continuous_const).add
      (continuous_const.mul (hfd.clm_apply continuous_const))).div_const 2).norm.pow 2)
  obtain ⟨boundD, hBoundD3⟩ := (isCompact_closedBall y₀ r).exists_bound_of_continuousOn hDbarCont.continuousOn
  obtain ⟨boundG, hBoundG3⟩ := (isCompact_closedBall y₀ r).exists_bound_of_continuousOn
    (f := fun ξ => ‖g ξ‖ ^ 2) (hg.1.continuous.norm.pow 2).continuousOn
  have hDbarBound : ∀ ξ ∈ closedBall y₀ r, (normSq2 fun j => wirtingerDbar g ξ (restrictToVar j)) ≤ max boundD 0 := fun ξ hξ =>
    (le_abs_self _).trans ((hBoundD3 ξ hξ).trans (le_max_left _ _))
  have hgSqBound : ∀ ξ ∈ closedBall y₀ r, ‖g ξ‖ ^ 2 ≤ max boundG 0 := fun ξ hξ =>
    (le_abs_self _).trans ((hBoundG3 ξ hξ).trans (le_max_left _ _))
  have hMassBall : mass2 (ball y₀ r) (fun ξ => normSq2 fun j => wirtingerDbar g ξ (restrictToVar j))
      (fun ξ => w (ξ, t ξ) + l * Real.log (1 + normSq2 ξ)) < ⊤ := by
    refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_ball
      (g := fun _ => ENNReal.ofReal (max boundD 0 * Real.exp (-b))) fun ξ hξ => ?_) ?_
    · apply ENNReal.ofReal_le_ofReal
      beta_reduce
      by_cases hTailMem4 : ξ ∈ tsupport g
      · exact mul_le_mul (hDbarBound ξ (ball_subset_closedBall hξ)) (hExpLe ξ hTailMem4) (Real.exp_pos _).le
          (le_max_right _ _)
      · rw [dbar_sq_norm_eq_zero_off_tsupport hTailMem4, zero_mul]; exact mul_nonneg (le_max_right _ _) (Real.exp_pos _).le
    · rw [setLIntegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top
  have hMassBound : mass2 Ω F (W + φ) ≤ NNReal.pi * (ENNReal.ofReal (M / l) *
      mass2 (ball y₀ r) (fun ξ => normSq2 fun j => wirtingerDbar g ξ (restrictToVar j))
        (fun ξ => w (ξ, t ξ) + l * Real.log (1 + normSq2 ξ))) := by
    rw [hMassEq]
    refine (lintegral_le_pi_mul_of_unit_disk_fibers (hContTest F hFc) t ((ball y₀ r).indicator fun ξ => ENNReal.ofReal (M / l) *
      ENNReal.ofReal ((normSq2 fun j => wirtingerDbar g ξ (restrictToVar j)) * Real.exp (-(w (ξ, t ξ) + l * Real.log (1 + normSq2 ξ)))))
      fun q hIndicator7 => ?_).trans_eq ?_
    · have hqMem22 : q ∈ Ω := by
        by_contra h; exact hIndicator7 (Set.indicator_of_notMem h _)
      rw [Set.indicator_of_mem hqMem22] at hIndicator7 ⊢
      have hqMem17 : q ∈ S := by
        by_contra h; apply hIndicator7; simp [hFDef3, Set.indicator_of_notMem h]
      have hTailMem : Fin.tail q ∈ U := hqMem17.1
      have hqt : root q = t (Fin.tail q) := hqMem17.2
      have hTailMem4 : Fin.tail q ∈ tsupport g := by
        by_contra h; apply hIndicator7; simp [hFDef3, Set.indicator_of_mem hqMem17, dbar_sq_norm_eq_zero_off_tsupport h]
      have hTailBall : Fin.tail q ∈ ball y₀ r := hg.2.2 hTailMem4
      refine ⟨?_, ?_⟩
      · rw [← hqt]; exact (hNorm5 q hqMem22).2
      · rw [Set.indicator_of_mem hTailBall, ← ENNReal.ofReal_mul (div_nonneg hMNonneg hl.le)]
        apply ENNReal.ofReal_le_ofReal
        simp only [hFDef3, Set.indicator_of_mem hqMem17, hWDef2, hPhiDef3, hqt]
        have h1 := hM _ (ball_subset_closedBall hTailBall)
        have h2 := sq_norm_nonneg2 (fun j => wirtingerDbar g (Fin.tail q) (restrictToVar j))
        have h3 := Real.exp_pos (-(w (Fin.tail q, t (Fin.tail q)) + l * Real.log (1 + normSq2 (Fin.tail q))))
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h1 hl.le) (mul_nonneg h2 h3.le)
    · rw [lintegral_indicator measurableSet_ball, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      rfl
  have hGMass : mass2 Ω (fun q => ‖G q‖ ^ 2) (W + φ) < ⊤ := by
    rw [hMassEq]
    refine lt_of_le_of_lt (lintegral_le_pi_mul_of_unit_disk_fibers (hContTest (fun q => ‖G q‖ ^ 2) (hGCont.norm.pow 2)) t
      ((ball y₀ r).indicator fun _ => ENNReal.ofReal (max boundG 0 * Real.exp (-b))) fun q hIndicator7 => ?_) ?_
    · have hqMem22 : q ∈ Ω := by
        by_contra h; exact hIndicator7 (Set.indicator_of_notMem h _)
      rw [Set.indicator_of_mem hqMem22] at hIndicator7 ⊢
      have hqMem17 : q ∈ S := by
        by_contra h; apply hIndicator7; simp [hGDef, Set.indicator_of_notMem h]
      have hqt : root q = t (Fin.tail q) := hqMem17.2
      have hTailMem4 : Fin.tail q ∈ tsupport g := by
        by_contra h; apply hIndicator7
        simp [hGDef, Set.indicator_of_mem hqMem17, image_eq_zero_of_notMem_tsupport h]
      have hTailBall : Fin.tail q ∈ ball y₀ r := hg.2.2 hTailMem4
      refine ⟨?_, ?_⟩
      · rw [← hqt]; exact (hNorm5 q hqMem22).2
      · rw [Set.indicator_of_mem hTailBall]
        apply ENNReal.ofReal_le_ofReal
        simp only [hGDef, Set.indicator_of_mem hqMem17, hWDef2, hPhiDef3, hqt]
        exact mul_le_mul (hgSqBound _ (ball_subset_closedBall hTailBall)) (hExpLe _ hTailMem4) (Real.exp_pos _).le
          (le_max_right _ _)
    · rw [lintegral_indicator_const measurableSet_ball]
      exact ENNReal.mul_lt_top (by simp) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top)
  have hHMass : mass2 Ω (fun q => ‖H q‖ ^ 2) (W + φ) < ⊤ := by
    have h2 : mass2 Ω (fun q => ‖H q‖ ^ 2) (W + φ) ≤
        2 * mass2 Ω (fun q => ‖G q - H q‖ ^ 2) (W + φ) + 2 * mass2 Ω (fun q => ‖G q‖ ^ 2) (W + φ) := by
      rw [hMassEq, hMassEq, hMassEq]
      refine lintegral_le_twice_add_twice (fun q => ?_) (hContTest (fun q => ‖G q - H q‖ ^ 2) ((hGCont.sub hHCont).norm.pow 2))
      by_cases hq : q ∈ Ω
      · simp only [Set.indicator_of_mem hq]
        have e0 := Real.exp_pos (-(W q + φ q))
        have hn : ‖H q‖ ≤ ‖G q‖ + ‖G q - H q‖ := by
          calc ‖H q‖ = ‖G q - (G q - H q)‖ := by ring_nf
            _ ≤ _ := norm_sub_le _ _
        have hHSqLe : ‖H q‖ ^ 2 ≤ 2 * ‖G q - H q‖ ^ 2 + 2 * ‖G q‖ ^ 2 := by
          have := pow_le_pow_left₀ (norm_nonneg _) hn 2
          nlinarith [sq_nonneg (‖G q‖ - ‖G q - H q‖)]
        calc ENNReal.ofReal (‖H q‖ ^ 2 * Real.exp (-(W q + φ q)))
            ≤ ENNReal.ofReal (2 * (‖G q - H q‖ ^ 2 * Real.exp (-(W q + φ q))) +
                2 * (‖G q‖ ^ 2 * Real.exp (-(W q + φ q)))) := by
              apply ENNReal.ofReal_le_ofReal
              have := mul_le_mul_of_nonneg_right hHSqLe e0.le
              linarith
          _ = _ := by
              rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
                ENNReal.ofReal_mul (by norm_num)]
              simp
      · simp [Set.indicator_of_notMem hq]
    refine lt_of_le_of_lt h2 (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by simp) ?_,
      ENNReal.mul_lt_top (by simp) hGMass⟩)
    refine lt_of_le_of_lt (hest.trans (mul_le_mul_of_nonneg_left hMassBound (by simp))) ?_
    exact ENNReal.mul_lt_top (by simp) (ENNReal.mul_lt_top (by simp)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hMassBall))
  have hon : ∀ p ∈ Z.periodPoints2, ∀ s ∈ ball p.2 (Real.sqrt (Z.scaledEvalPower a p.1)),
      W (Fin.cons s p.1) + φ (Fin.cons s p.1) = w (p.1, p.2) + l * Real.log (1 + normSq2 p.1) := by
    intro p hp s hs
    simp only [hWDef2, hPhiDef3, Fin.tail_cons, (hBallProp p hp s hs).2]
  refine ⟨fun p => H (Fin.cons p.2 p.1), ?_, ?_, ?_⟩
  · intro U' t' ht'
    have hConsDiff : DifferentiableOn ℂ (fun ξ : ComplexVec n => (Fin.cons (t' ξ) ξ : ComplexVec (n + 1))) U' := by
      intro ξ hξ
      refine differentiableWithinAt_pi.mpr fun i => ?_
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using ht'.2.1 ξ hξ
      · simp only [Fin.cons_succ]
        fun_prop
    refine hH.comp hConsDiff fun ξ hξ => ?_
    have hp := ht'.2.2 ξ hξ
    exact (hBallProp _ hp (t' ξ) (mem_ball_self (Real.sqrt_pos.mpr (hScalePos _ hp)))).1
  · refine ⟨(mass2 Ω (fun q => ‖H q‖ ^ 2) (W + φ)).toNNReal, fun U' t' ht' => ?_⟩
    rw [ENNReal.coe_toNNReal hHMass.ne]
    show mass2 U' (fun ξ => Z.scaledEvalPower a ξ * ‖H (Fin.cons (t' ξ) ξ)‖ ^ 2)
      (fun ξ => w (ξ, t' ξ) + l * Real.log (1 + normSq2 ξ)) ≤ _
    rw [hMassEq, lintegral_fin_cons_split (hContTest (fun q => ‖H q‖ ^ 2) (hHCont.norm.pow 2))]
    refine (setLIntegral_mono' ht'.1.measurableSet fun ξ hξ => ?_).trans (setLIntegral_le_lintegral _ _)
    have hp := ht'.2.2 ξ hξ
    have hρ := Real.sqrt_pos.mpr (hScalePos _ hp)
    have key := fiber_mean_value_le_lintegral hHL hOmegaOpen5 hH ξ (t' ξ) hρ (fun s hs => (hBallProp _ hp s hs).1)
      (Ω.indicator fun q => ENNReal.ofReal (‖H q‖ ^ 2 * Real.exp (-(W q + φ q))))
      (e := Real.exp (-(w (ξ, t' ξ) + l * Real.log (1 + normSq2 ξ)))) fun s hs => by
        rw [Set.indicator_of_mem (hBallProp _ hp s hs).1, hon _ hp s hs]
    rw [hsq _ hp] at key
    refine le_trans ?_ key
    refine le_mul_of_one_le_right (by simp) ?_
    exact ENNReal.one_le_coe_iff.mpr (by
      rw [← NNReal.coe_le_coe, NNReal.coe_real_pi, NNReal.coe_one]; linarith [Real.pi_gt_three])
  · show ENNReal.ofReal l * mass2 (ball y₀ r) (fun ξ => ‖g ξ - H (Fin.cons (t ξ) ξ)‖ ^ 2)
      (fun ξ => w (ξ, t ξ) + l * Real.log (1 + normSq2 ξ)) ≤ ENNReal.ofReal (2 * M / γ) * _
    set X := mass2 (ball y₀ r) (fun ξ => ‖g ξ - H (Fin.cons (t ξ) ξ)‖ ^ 2)
      (fun ξ => w (ξ, t ξ) + l * Real.log (1 + normSq2 ξ))
    set Y := mass2 (ball y₀ r) (fun ξ => normSq2 fun j => wirtingerDbar g ξ (restrictToVar j))
      (fun ξ => w (ξ, t ξ) + l * Real.log (1 + normSq2 ξ))
    have hX : ENNReal.ofReal γ * NNReal.pi * X ≤ mass2 Ω (fun q => ‖G q - H q‖ ^ 2) (W + φ) := by
      rw [hMassEq, lintegral_fin_cons_split (hContTest (fun q => ‖G q - H q‖ ^ 2) ((hGCont.sub hHCont).norm.pow 2))]
      simp only [X, mass2]
      rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp))]
      refine (setLIntegral_mono' measurableSet_ball fun ξ hξ => ?_).trans (setLIntegral_le_lintegral _ _)
      have hxiU : ξ ∈ U := hU (ball_subset_closedBall hξ)
      have hp := hGraph ξ hxiU
      have hρ := Real.sqrt_pos.mpr (hScalePos _ hp)
      have key := fiber_mean_value_le_lintegral hHL hOmegaOpen5 ((differentiableOn_const (g ξ)).sub hH) ξ (t ξ) hρ
        (fun s hs => (hBallProp _ hp s hs).1)
        (Ω.indicator fun q => ENNReal.ofReal (‖G q - H q‖ ^ 2 * Real.exp (-(W q + φ q))))
        (e := Real.exp (-(w (ξ, t ξ) + l * Real.log (1 + normSq2 ξ)))) fun s hs => by
          have hm := hBallProp _ hp s hs
          have hS' : (Fin.cons s ξ : ComplexVec (n + 1)) ∈ S := ⟨by simpa using hxiU, by simpa using hm.2⟩
          rw [Set.indicator_of_mem hm.1, hon _ hp s hs]
          simp only [hGDef, Set.indicator_of_mem hS', Fin.tail_cons]
          rfl
      rw [hsq _ hp] at key
      have hNormEq : ‖((fun _ : ComplexVec (n + 1) => g ξ) - H) (Fin.cons (t ξ) ξ)‖ = ‖g ξ - H (Fin.cons (t ξ) ξ)‖ := rfl
      rw [hNormEq] at key
      refine le_trans (le_of_eq ?_) (le_trans (?_ : ENNReal.ofReal (γ * (‖g ξ - H (Fin.cons (t ξ) ξ)‖ ^ 2 *
        Real.exp (-(w (ξ, t ξ) + l * Real.log (1 + normSq2 ξ))))) * NNReal.pi ≤ _) key)
      · rw [ENNReal.ofReal_mul hγ.le]; ring
      · gcongr ?_ * _
        apply ENNReal.ofReal_le_ofReal
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (hGamma ξ (ball_subset_closedBall hξ)) (by positivity)
    have h0 : ENNReal.ofReal γ * NNReal.pi ≠ 0 :=
      mul_ne_zero (ENNReal.ofReal_pos.mpr hγ).ne' (ENNReal.coe_pos.mpr NNReal.pi_pos).ne'
    have htop : ENNReal.ofReal γ * NNReal.pi ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp)
    have e1 : ENNReal.ofReal l * ENNReal.ofReal (M / l) = ENNReal.ofReal M := by
      rw [← ENNReal.ofReal_mul hl.le]; congr 1; field_simp
    have e2 : ENNReal.ofReal γ * ENNReal.ofReal (2 * M / γ) = 2 * ENNReal.ofReal M := by
      rw [← ENNReal.ofReal_mul hγ.le, show γ * (2 * M / γ) = 2 * M by field_simp,
        ENNReal.ofReal_mul (by norm_num)]
      simp
    have key : (ENNReal.ofReal γ * NNReal.pi) * (ENNReal.ofReal l * X) ≤
        (ENNReal.ofReal γ * NNReal.pi) * (ENNReal.ofReal (2 * M / γ) * Y) := by
      calc (ENNReal.ofReal γ * NNReal.pi) * (ENNReal.ofReal l * X)
          = ENNReal.ofReal l * (ENNReal.ofReal γ * NNReal.pi * X) := by ring
        _ ≤ ENNReal.ofReal l * (2 * (NNReal.pi * (ENNReal.ofReal (M / l) * Y))) := by
          exact mul_le_mul_of_nonneg_left (hX.trans (hest.trans (mul_le_mul_of_nonneg_left hMassBound (by simp))))
            (by simp)
        _ = 2 * NNReal.pi * (ENNReal.ofReal l * ENNReal.ofReal (M / l)) * Y := by ring
        _ = NNReal.pi * (ENNReal.ofReal γ * ENNReal.ofReal (2 * M / γ)) * Y := by rw [e1, e2]; ring
        _ = _ := by ring
    exact (ENNReal.mul_le_mul_iff_right h0 htop).mp key

end ArithmeticCore.Hyperbolic2
