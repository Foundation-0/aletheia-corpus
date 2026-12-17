/- Reading edition
Packages paired local lifts and prime-power approximations, then constructs integer-step
approximations and rational interpolants for splitting a level into α − 1/k and 1/k.
-/

module
public import P.PrimeCoordinates.I.IntegralNodeEvaluationEstimates
public import P.PrimeCoordinates.R.RationalLiftAndBoxApproximationConditions
public import P.Arithmetic.E.ExplicitScaleRegimeBounds
public import P.PrimeCoordinates.S.ScaleRegimeBoxLiftConditions
public import P.PrimeCoordinates.S.ScaleGenericFiberNodeEstimates
public import P.PrimeCoordinates.R.RationalLiftsOfSplitLevelSteps

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.LevelStepLifting
variable [ArithmeticCore.Scales.logT]
open MetricCone
variable {A : ArithmeticModel} {d : DegreeTheory A} {C : ℝ} {n C₀ : ℕ}
theorem _root_.ArithmeticCore.Scales.eventually_level_tolerance_bounds (hn : 0 < n) (κ : ℕ)
    [ArithmeticCore.Scales.Control (n : ℝ)] (hAlBound2 : κ + 3 ≤ ArithmeticCore.Scales.logT.al) : ∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter, √(windowLogWidth (ArithmeticCore.Scales.etaOfScale s)) / (16 * √n * √(ArithmeticCore.Scales.tOfScale s)) ≤ 1 / 16 ∧
    12 * (ArithmeticCore.Scales.tOfScale s) ^ κ ≤ lo (ArithmeticCore.Scales.etaOfScale s) s.lam * (√(windowLogWidth (ArithmeticCore.Scales.etaOfScale s)) / (16 * √n * √(ArithmeticCore.Scales.tOfScale s))) ∧ (ArithmeticCore.Scales.etaOfScale s) ≤ 1 / √(ArithmeticCore.Scales.tOfScale s) := by
  filter_upwards [ArithmeticCore.Scales.eventually_unitIntervalModel,
    ArithmeticCore.Scales.eventually_sqrt_variance_bounds,
    ArithmeticCore.Scales.eventually_mul_log_pow_le_lambda (768 * √n) (κ + 2) (ArithmeticCore.Scales.mul_sqrt_le_T n) (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.Scales.eventually_scale_pos] with s hw ⟨w₁, w₂⟩ hl ⟨ht, hLe3, _⟩
  clear hAlBound2
  have hn' : 1 ≤ √n := Real.one_le_sqrt.2 (by exact_mod_cast hn)
  have ht' : 1 ≤ √(ArithmeticCore.Scales.tOfScale s) := Real.one_le_sqrt.2 (by linarith)
  have ht₀ : 0 < (ArithmeticCore.Scales.tOfScale s) := by linarith
  have hst : √(ArithmeticCore.Scales.tOfScale s) ≤ (ArithmeticCore.Scales.tOfScale s) := Real.sqrt_le_iff.2 ⟨ht₀.le, by nlinarith⟩
  have hinv : (ArithmeticCore.Scales.tOfScale s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    nlinarith
  · calc 12 * (ArithmeticCore.Scales.tOfScale s) ^ κ = 768 * √n * (ArithmeticCore.Scales.tOfScale s) ^ (κ + 2) / 2 * ((ArithmeticCore.Scales.tOfScale s)⁻¹ / 2 / (16 * √n * (ArithmeticCore.Scales.tOfScale s))) := by field_simp; ring
      _ ≤ s.lam / 2 * (√(windowLogWidth (ArithmeticCore.Scales.etaOfScale s)) / (16 * √n * √(ArithmeticCore.Scales.tOfScale s))) := by
          have : 0 ≤ s.lam := by linarith
          gcongr
      _ ≤ _ := by gcongr; exact hw.lamLower
  · calc (ArithmeticCore.Scales.etaOfScale s) = (ArithmeticCore.Scales.tOfScale s)⁻¹ * (ArithmeticCore.Scales.tOfScale s)⁻¹ := sq _
      _ ≤ 1 * (ArithmeticCore.Scales.tOfScale s)⁻¹ := by gcongr
      _ ≤ 1 / √(ArithmeticCore.Scales.tOfScale s) := by rw [one_mul, one_div]; gcongr
structure _root_.ArithmeticCore.Scales.FinitePlace2 (d : DegreeTheory A) {s : Sc} (𝒮 : ArithmeticCore.Scales.StructuralData A n C₀ s) (j k : ℕ) (α ε₁ ε₂ D₁ D₂ : ℝ) where
  X : SampleDomain → ℤ
  Y : SampleDomain → ℤ
  hLocX : Loc X
  hLoc18 : Loc Y
  y₁ : A.M.F
  y₂ : A.M.F
  hRatOne : IsRat d y₁ ((ArithmeticCore.Scales.tOfScale s) + 1) D₁
  hRatTwo : IsRat d y₂ ((ArithmeticCore.Scales.tOfScale s) + 1) D₂
  hApproxFirst : ArithmeticCore.Scales.GoodApprox 𝒮 ε₁ ε₁ y₁ (fun p => (𝒮 p).T.interpolated j α) X
  lift₂ : ArithmeticCore.Scales.GoodApprox 𝒮 ε₂ ε₂ y₂ (fun p => (𝒮 p).T.G j) Y
  g : Fin k → RenamingGroup
  E₁ : ∀ p : PrimeInDyadicInterval C₀ s.J, SampleDomain → ZMod ((p.1 : ℕ) ^ n)
  E₂ : ∀ p : PrimeInDyadicInterval C₀ s.J, SampleDomain → ZMod ((p.1 : ℕ) ^ n)
  exists_uniform_multiplier_of_lifts : ∀ p, Uniform2 (pair2 (E₁ p) (E₂ p))
  hat : ∀ p v, PrimePowerApproximation s (linearCombo (E₁ p) (E₂ p) (negatedNodeIndex k v)) (rename2 (g v) X) ∧ PrimePowerApproximation s (E₂ p) (rename2 (g v) Y)
abbrev _root_.ArithmeticCore.Scales.FinitePlace2.x {s : Sc} {𝒮 : ArithmeticCore.Scales.StructuralData A n C₀ s} {j k α ε₁ ε₂ D₁ D₂} (U : ArithmeticCore.Scales.FinitePlace2 d 𝒮 j k α ε₁ ε₂ D₁ D₂) (p : PrimeInDyadicInterval C₀ s.J)
    (v : Fin k) : (𝒮 p).W.M.F := shiftedStep (𝒮 p).T j α (linearCombo (U.E₁ p) (U.E₂ p) (negatedNodeIndex k v)) (U.E₂ p)
variable (hA : DegreeEstimates d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem _root_.ArithmeticCore.Scales.exists_log_nat_between
    [ArithmeticCore.Scales.Control (C : ℝ)] : ∃ C' : ℕ, C' = 5 ∧ (∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter, ∀ (𝒮 : ArithmeticCore.Scales.StructuralData A n C₀ s) (j k : ℕ) (α ε₁ ε₂ D₁ D₂ : ℝ)
    (U : ArithmeticCore.Scales.FinitePlace2 d 𝒮 j k α ε₁ ε₂ D₁ D₂), j < n → α ∈ Set.Icc (0 : ℝ) 1 → D₁ ≤ s.J ^ 3 → D₂ ≤ s.J ^ 3 →
    ∃ (z : Fin k → A.M.F) (R : ℕ), (∀ v, A.isFiniteBasic (z v)) ∧ (∀ v, LocalModels.IsIntegerStep (z v) R) ∧ (R : ℝ) ≤ s.lam ^ 2 ∧
      (∀ v, |(z v).firstMoment| ≤ 2) ∧ ∑ v, d.D (z v) ≤ k * (lo (ArithmeticCore.Scales.etaOfScale s) s.lam * (D₁ + D₂ + s.lam ^ C')) ∧
      ForMostGoodPrimes (ε₁ + ε₂ + s.invLambdaPow 1) fun p => ∀ v,
        dist (A.reduceFiltration p.1 (z v)) ((𝒮 p).pushforward (U.x p v)) ≤ lo (ArithmeticCore.Scales.etaOfScale s) s.lam * (ε₁ + ε₂) + 3) := by
  obtain ⟨C', hScale40, hCover18⟩ := ArithmeticCore.Scales.exists_eventually_scaled_box_dist_bound hA h₀
  refine ⟨C', by omega, ?_⟩
  filter_upwards [hCover18,
    ArithmeticCore.Scales.eventually_unitIntervalModel,
    ArithmeticCore.Scales.eventually_le_lambda 0 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num))] with s hCover18 hw hl 𝒮 j k α ε₁ ε₂ D₁ D₂ U hj hα hDFirst hDSecond
  clear hScale40
  obtain ⟨z, R, fin, int, hR, mean, hD, controlled_approx_of_same_point⟩ := hCover18 _ _ _ _ U.hRatOne U.hRatTwo hDFirst hDSecond
  refine ⟨fun v => U.g v • z, R, fun v => fin.actOn _, fun v => grid_bounded_one_iff_integer_step.1
    ((action_preserves_bounds_and_grid (U.g v)).2 (grid_bounded_one_iff_integer_step.2 int)), hR, fun v => by rwa [(smul_preserves_law_moment _ _).2], ?_, ?_⟩
  · exact sum_fin_le_mul fun v => (d.D_actOn (U.g v) fin).trans_le hD
  · refine ((U.hApproxFirst.conj2 U.lift₂).conj2 controlled_approx_of_same_point).mono le_rfl fun p ⟨⟨h₁, h₂⟩, h₃⟩ v => ?_
    rw [reduce_smul_action]
    refine shiftedStep_approx_rename (𝒮 p) hj hα U.hLocX U.hLoc18 (fun E E' hE hEProp => ?_) _ (U.hat p v).1 (U.hat p v).2
    rw [shiftedStep, TowerTransport.pushforward_smul, TowerTransport.pushforward_add]
    refine (h₃ _ _).trans ?_
    have : 0 ≤ lo (ArithmeticCore.Scales.etaOfScale s) s.lam := by linarith [hw.lamLower]
    gcongr
    exacts [h₁ E hE, h₂ E' hEProp]
theorem _root_.ArithmeticCore.Scales.exists_analytic_tangent_curve (C₁ : ℝ)
    [ArithmeticCore.Scales.Control (C₁ : ℝ)] [ArithmeticCore.Scales.Control (C : ℝ)] : ∃ C' : ℕ, C' = 21 ∧ (∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter, ∀ (𝒮 : ArithmeticCore.Scales.StructuralData A n C₀ s) (j k Q : ℕ)
    (α ε₁ ε₂ D₁ D₂ : ℝ) (U : ArithmeticCore.Scales.FinitePlace2 d 𝒮 j k α ε₁ ε₂ D₁ D₂), j < n → 1 ≤ k → k ≤ s.lam → 1 ≤ Q →
    Real.log Q ≤ C₁ * s.J → α ∈ Set.Icc (0 : ℝ) 1 → D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    ∃ (h : A.M.F) (a : Fin k → ℝ), IsRat d h (s.lam ^ 4)
        (k * lo (ArithmeticCore.Scales.etaOfScale s) s.lam * (D₁ + D₂ + s.lam ^ C') + Real.log Q * (norm2 h * (∑ v, a v - norm2 h))) ∧
      ForMostGoodPrimes (ε₁ + ε₂ + 3 * s.invLambdaPow 1) fun p => (∀ v, k * |a v - norm2 (U.x p v)| ≤ k * (lo (ArithmeticCore.Scales.etaOfScale s) s.lam * (ε₁ + ε₂) + 6)) ∧
        dist (A.reduceFiltration p.1 h) ((𝒮 p).pushforward (fiberInterpInt p.1 (negatedNodeIndex k) (U.x p) Q)) ≤ k * (lo (ArithmeticCore.Scales.etaOfScale s) s.lam * (ε₁ + ε₂) + 6)) := by
  obtain ⟨c₁, hScale40, hCover18⟩ := ArithmeticCore.Scales.exists_log_nat_between (n := n) hA h₀
  obtain ⟨c₂, hc2, hHeightEq7⟩ := ArithmeticCore.Scales.eventually_generic_fiber_degree_le hA 2
  refine ⟨c₁ + c₂ + 1, by omega, ?_⟩
  filter_upwards [hCover18,
    hHeightEq7,
    ArithmeticCore.Scales.most_primes_node_evaluation_dist_le (n := n) hA h₀ C₁,
    ArithmeticCore.Scales.eventually_unitIntervalModel,
    ArithmeticCore.Scales.eventually_mul_lambda_pow_le_J 1 c₁ (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)) (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.Scales.eventually_mul_lambda_pow_le_J 2 2 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)) (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.Scales.eventually_scale_pos,
    ArithmeticCore.Scales.eventually_le_lambda 4 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num))]
    with s hCover18 hHeightEq7 hDistLe17 hw hc₁ hSmall13 ⟨_, _, hLamPowLeJ⟩ hl 𝒮 j k Q α ε₁ ε₂ D₁ D₂ U hj hk hkLeLam hQ hLogBound28 hα hDFirst hDSecond
  clear hScale40 hc2
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hJOne : 1 ≤ s.J := by linarith
  have hl₁ : 1 ≤ s.lam := by linarith
  have hlo : 1 ≤ lo (ArithmeticCore.Scales.etaOfScale s) s.lam := by linarith [hw.lamLower]
  have hJ₁ : s.J ≤ s.J ^ 2 := le_self_pow₀ hJOne two_ne_zero
  have hJCube : s.J ^ 2 / 2 ≤ s.J ^ 3 := (half_le_self (sq_nonneg _)).trans (pow_le_pow_right₀ hJOne (by norm_num))
  obtain ⟨z, R, hf, hz, hR, mean, hD, controlled_approx_of_same_point⟩ := hCover18 𝒮 j k α ε₁ ε₂ D₁ D₂ U hj hα (hDFirst.trans hJCube) (hDSecond.trans hJCube)
  obtain ⟨hBoundMean, hParam6⟩ := integer_step_fiber_estimate hA hf hz hQ mean
  have hHeightEq7 := hHeightEq7 (nodeIntegralSupportData z R hf hz) R Q hQ (fun _ => rfl) (fun _ => rfl) rfl
    (hkLeLam.trans (le_self_pow₀ hl₁ two_ne_zero)) hR
  have hDistLe17 := hDistLe17 𝒮 z R Q hf hz hQ hkLeLam hR hLogBound28 (hD.trans <|
    calc k * (lo (ArithmeticCore.Scales.etaOfScale s) s.lam * (D₁ + D₂ + s.lam ^ c₁)) ≤ k * (lo (ArithmeticCore.Scales.etaOfScale s) s.lam * (2 * s.J ^ 2)) := by
          gcongr; linarith
      _ ≤ s.lam * (s.lam * (2 * s.J ^ 2)) := by gcongr; exact hw.lo_le
      _ = 2 * s.lam ^ 2 * s.J ^ 2 := by ring
      _ ≤ s.J ^ 2 * s.J ^ 2 := by gcongr; linarith
      _ = s.J ^ 4 := by ring)
  refine ⟨_, fun v => norm2 (z v).centerByFirstMoment, hParam6.mono ?_ (hHeightEq7.trans ?_),
    (controlled_approx_of_same_point.conj2 hDistLe17).mono (by linarith) fun p ⟨h₁, h₂⟩ => ⟨fun v => ?_, ?_⟩⟩
  · calc (k : ℝ) * R + 2 * k ≤ s.lam * s.lam ^ 2 + 2 * s.lam ^ 3 := by
          gcongr; exact hkLeLam.trans (le_self_pow₀ hl₁ three_ne_zero)
      _ = 3 * s.lam ^ 3 := by ring
      _ ≤ s.lam * s.lam ^ 3 := by gcongr; linarith
      _ = s.lam ^ 4 := by ring
  · have one : 1 ≤ k * lo (ArithmeticCore.Scales.etaOfScale s) s.lam := one_le_mul_of_one_le_of_one_le hk' hlo
    have h₂ : s.lam ^ c₂ ≤ k * lo (ArithmeticCore.Scales.etaOfScale s) s.lam * s.lam ^ c₂ := le_mul_of_one_le_left (by positivity) one
    have h₃ := mul_le_mul_of_nonneg_left (add_powers_le_power_sum_succ (show 2 ≤ s.lam by linarith) c₁ c₂) (zero_le_one.trans one)
    change ∑ v, d.D (z v) + Real.log Q * (_ * (∑ v, norm2 (z v).centerByFirstMoment - _)) + _ ≤ _
    linarith
  · have := (abs_norm_sub_le_dist_pushforward (𝒮 p) _ _).trans ((dist_reduce_centered_le p.1 _ _).trans (add_le_add (mean v) (h₁ v)))
    gcongr
    linarith
  · linarith [(dist_reduce_centered_le p.1 _ _).trans (add_le_add hBoundMean (h₂ (U.x p))), sum_fin_le_mul h₁]
theorem _root_.ArithmeticCore.Scales.exists_rat_split_level_approx (C₁ : ℝ) (κ : ℕ)
    [ArithmeticCore.Scales.Control (n : ℝ)] [ArithmeticCore.Scales.Control (C₁ : ℝ)] [ArithmeticCore.Scales.Control (C : ℝ)] (hAlBound2 : κ + 3 ≤ ArithmeticCore.Scales.logT.al) : ∃ C' : ℕ, C' = 21 ∧ (∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter, ∀ (𝒮 : ArithmeticCore.Scales.StructuralData A n C₀ s) (j k Q : ℕ)
    (α ε₁ ε₂ D₁ D₂ : ℝ) (U : ArithmeticCore.Scales.FinitePlace2 d 𝒮 j k α ε₁ ε₂ D₁ D₂), j < n → 5 ≤ k → k ≤ 2 * (ArithmeticCore.Scales.tOfScale s) ^ κ → 1 ≤ Q →
    Real.log Q ≤ C₁ * s.J → 1 / 2 ≤ α → α ≤ 1 → k * (ε₁ + ε₂) ≤ √(windowLogWidth (ArithmeticCore.Scales.etaOfScale s)) / (16 * √n * √(ArithmeticCore.Scales.tOfScale s)) →
    D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    ∃ w, IsRat d w (s.lam ^ 4) (D₁ + D₂ + (ArithmeticCore.Scales.residueRatio s) * Real.log Q + s.lam ^ C') ∧
      ForMostGoodPrimes (ε₁ + ε₂ + 3 * s.invLambdaPow 1) fun p => dist (A.reduceFiltration p.1 w) ((𝒮 p).pushforward
        ((𝒮 p).T.interpolated j (α - 1 / k) (linearCombo (U.E₁ p) (U.E₂ p) Q) ⊞₂ (𝒮 p).T.interpolated j (1 / k) (U.E₂ p))) ≤
        ε₁ + ε₂ + 12 * s.invLambdaPow 1 + 2 * (ArithmeticCore.Scales.etaOfScale s) * √(windowLogWidth (ArithmeticCore.Scales.etaOfScale s)) / k) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨_, rfl, .of_forall fun _ _ _ _ _ _ _ _ _ _ _ hj => absurd hj (Nat.not_lt_zero _)⟩
  obtain ⟨C', hScale40, hCBound⟩ := ArithmeticCore.Scales.exists_analytic_tangent_curve (n := n) hA h₀ C₁
  refine ⟨C', by omega, ?_⟩
  filter_upwards [hCBound,
    ArithmeticCore.Scales.eventually_level_tolerance_bounds (n := n) hn κ (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.Scales.eventually_unitIntervalModel,
    ArithmeticCore.Scales.eventually_mul_log_pow_le_lambda 2 κ (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)) (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.Scales.eventually_scale_pos,
    ArithmeticCore.Scales.eventually_le_lambda 4 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)),
    ArithmeticCore.Scales.eventually_goodPrimeCount_pos h₀]
    with s hCBound ⟨b₁, b₂, b₃⟩ hw hκ ⟨ht, _, hLamPowLeJ⟩ hl hLogPowLe 𝒮 j k Q α ε₁ ε₂ D₁ D₂ U hj hk hkBound7 hQ hLogBound28 hα hα' hε hDFirst hDSecond
  clear hAlBound2 hScale40
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hlo : 1 ≤ lo (ArithmeticCore.Scales.etaOfScale s) s.lam := by linarith [hw.lamLower]
  have one : 1 ≤ k * lo (ArithmeticCore.Scales.etaOfScale s) s.lam := one_le_mul_of_one_le_of_one_le hk' hlo
  have hkp : ∀ p : PrimeInDyadicInterval C₀ s.J, k ≤ p.1 := fun p => by
    have : s.J ≤ s.J ^ C₀ := le_self_pow₀ (by linarith) (by omega)
    exact_mod_cast (hkBound7.trans hκ).trans (hLamPowLeJ.trans (this.trans p.2.1))
  obtain ⟨h, a, hParam6, good⟩ := hCBound 𝒮 j k Q α ε₁ ε₂ D₁ D₂ U hj (by omega) (hkBound7.trans hκ) hQ hLogBound28
    ⟨by linarith, hα'⟩ hDFirst hDSecond
  have hti : s.invLambdaPow 1 = s.lam⁻¹ := pow_one _
  have coe : ((((k : ℝ≥0) * lowerScaleNN (ArithmeticCore.Scales.etaOfScale s) s.lam)⁻¹ : ℝ≥0) : ℝ) = (k * lo (ArithmeticCore.Scales.etaOfScale s) s.lam)⁻¹ := by
    rw [NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, lowerScaleNN, Real.coe_toNNReal _ (by linarith)]
  refine ⟨_, (hParam6.smul hA ((k : ℝ≥0) * lowerScaleNN (ArithmeticCore.Scales.etaOfScale s) s.lam)⁻¹).mono ?_ ?_, good.mono le_rfl fun p hp => ?_⟩
  · rw [coe, inv_mul_le_iff₀ (by linarith)]
    exact le_mul_of_one_le_left (by positivity) one
  ·
    have small : ε₁ + ε₂ + 3 * s.invLambdaPow 1 < 1 := by
      have h₁ : s.lam⁻¹ ≤ 4⁻¹ := by gcongr
      have h₂ := le_mul_of_one_le_left (add_nonneg (error_nonneg U.hApproxFirst hLogPowLe) (error_nonneg U.lift₂ hLogPowLe)) hk'
      linarith
    obtain ⟨p, ha, hb⟩ := good.exists_of_lt_one small hLogPowLe
    have hβ : k * (lo (ArithmeticCore.Scales.etaOfScale s) s.lam * (ε₁ + ε₂) + 6) ≤ lo (ArithmeticCore.Scales.etaOfScale s) s.lam * √(windowLogWidth (ArithmeticCore.Scales.etaOfScale s)) / (8 * √n * √(ArithmeticCore.Scales.tOfScale s)) :=
      calc _ = lo (ArithmeticCore.Scales.etaOfScale s) s.lam * (k * (ε₁ + ε₂)) + 6 * k := by ring
        _ ≤ lo (ArithmeticCore.Scales.etaOfScale s) s.lam * (√(windowLogWidth (ArithmeticCore.Scales.etaOfScale s)) / (16 * √n * √(ArithmeticCore.Scales.tOfScale s))) +
            lo (ArithmeticCore.Scales.etaOfScale s) s.lam * (√(windowLogWidth (ArithmeticCore.Scales.etaOfScale s)) / (16 * √n * √(ArithmeticCore.Scales.tOfScale s))) :=
            add_le_add (mul_le_mul_of_nonneg_left hε (by linarith)) (by linarith)
        _ = _ := by ring
    have count := shiftedStep_norm_defect_le hw (by linarith) hj hk (hkp p) hα hα' (U.exists_uniform_multiplier_of_lifts p) Q (𝒮 p).T (by linarith) b₃ hβ ha
      ((abs_norm_sub_le_dist_pushforward (𝒮 p) _ _).trans hb)
    rw [coe, inv_mul_le_iff₀ (by linarith), ArithmeticCore.Scales.residueRatio]
    linarith [mul_le_mul_of_nonneg_left count (Real.log_natCast_nonneg Q)]
  · rw [ArithmeticModel.reduce_smul]
    refine dist_rescaled_split_step_le (𝒮 p) hw (by linarith) hj hk (hkp p) hα hα' (U.exists_uniform_multiplier_of_lifts p) Q (hp.2.trans ?_)
    have : 6 ≤ lo (ArithmeticCore.Scales.etaOfScale s) s.lam * (12 * s.invLambdaPow 1) := by
      calc (6 : ℝ) = s.lam / 2 * (12 * s.lam⁻¹) := by field_simp; norm_num
        _ ≤ _ := by rw [hti]; gcongr; exact hw.lamLower
    rw [mul_assoc, mul_add _ (ε₁ + ε₂)]
    gcongr
end AuxiliaryTheory.PrimeCoordinates.LevelStepLifting
