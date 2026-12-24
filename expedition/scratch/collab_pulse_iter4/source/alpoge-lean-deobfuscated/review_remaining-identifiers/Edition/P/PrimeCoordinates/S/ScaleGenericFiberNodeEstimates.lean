/- Reading edition
Establishes generic fiber degree bounds and constructs integer-step approximations to
scaled sums, with interpolated evaluation error bounded by the sum of node errors plus
one.
-/

module
public import P.PrimeCoordinates.S.ShiftedStepInterpolationDefect
public import P.Arithmetic.E.ExplicitScaleRegimeBounds
public import P.PrimeCoordinates.S.ScaleUnitIntervalVarianceBounds
public import P.PrimeCoordinates.I.IntegralNodeEvaluationEstimates

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.LevelStepLifting
variable [ArithmeticCore.Scales.logT]
open MetricCone
variable {A : ArithmeticModel} {d : DegreeTheory A} {C : ℝ} {n C₀ : ℕ}
theorem _root_.ArithmeticCore.Scales.eventually_generic_fiber_degree_le (hA : DegreeEstimates d C) (c : ℕ)
    [ArithmeticCore.Scales.Control (C : ℝ)] : ∃ C' : ℕ, C' = 7 * c + 1 ∧ (∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter, ∀ {k : ℕ} (E : ArithmeticModel.IntegralSupportData A k) (R Q : ℕ),
    1 ≤ Q → (∀ v, E.R v = R) → (∀ v, E.integralMatrices v = !![1, ((v : ℕ) : ℤ); 0, 1]) → E.H = k → (k : ℝ) ≤ s.lam ^ c →
    (R : ℝ) ≤ s.lam ^ c → d.D (E.eval2 (intPairToRat (Q, 1))) ≤ ∑ v, d.D (E.z v) +
      Real.log Q * (norm2 (E.eval2 (intPairToRat (Q, 1))).centerByFirstMoment * (∑ v, norm2 (E.z v).centerByFirstMoment - norm2 (E.eval2 (intPairToRat (Q, 1))).centerByFirstMoment)) +
      s.lam ^ C') := by
  refine ⟨7 * c + 1, by omega, ?_⟩
  filter_upwards [ArithmeticCore.Scales.eventually_le_lambda (8 * C) (ArithmeticCore.Scales.eight_mul_le_T C),
    ArithmeticCore.Scales.eventually_le_lambda 1 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num))] with s hC h1 k E R Q hQ hR hg hH hk hR'
  refine (generic_fiber_degree_le_of_translations hA E hQ hR hg).trans (add_le_add_right ?_ _)
  have hl : 1 ≤ s.lam ^ c := one_le_pow₀ h1
  have := hA.nonneg
  have h₀ : 0 ≤ evaluationError C k R k := by
    have h₃ : 0 ≤ Real.log (2 * k) := by exact_mod_cast Real.log_natCast_nonneg (2 * k)
    have h₄ : 0 ≤ Real.log (2 * k * R) := by exact_mod_cast Real.log_natCast_nonneg (2 * k * R)
    unfold evaluationError
    positivity
  calc (k + 1) * evaluationError C k R E.H ≤ (s.lam ^ c + s.lam ^ c) * (4 * C * (s.lam ^ c) ^ 6) := by
        rw [hH]
        gcongr
        exact evaluation_error_le_sixth_power hA.nonneg hl hk hR'
    _ = 8 * C * s.lam ^ (7 * c) := by ring
    _ ≤ s.lam * s.lam ^ (7 * c) := by gcongr
    _ = s.lam ^ (7 * c + 1) := by ring
variable (hA : DegreeEstimates d C) (h₀ : 10 ≤ C₀)
include h₀
theorem _root_.ArithmeticCore.Scales.eventually_not_dvd_of_exp_bound (C₁ : ℝ)
    [ArithmeticCore.Scales.Control (C₁ : ℝ)] : ∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter, ∀ k Q : ℕ, 1 ≤ Q → (k : ℝ) ≤ s.lam → Real.log Q ≤ C₁ * s.J →
    ForMostGoodPrimes (s.invLambdaPow 1) fun p : PrimeInDyadicInterval C₀ s.J => ∀ v : Fin k, ¬ ((p.1.1 : ℕ) : ℤ) ∣ (Q : ℤ) + (v : ℕ) := by
  filter_upwards [ArithmeticCore.Scales.eventually_J_pow_nine_le_primeCount h₀,
    ArithmeticCore.Scales.eventually_le_J (2 * C₁ + 2) (ArithmeticCore.Scales.two_mul_add_two_le_T C₁),
    ArithmeticCore.Scales.eventually_mul_lambda_pow_le_J 1 2 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)) (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.Scales.eventually_scale_pos] with s hn hC h2 ⟨ht, hLe3, hLamPowLeJ⟩ k Q hQ hk hLogBound28
  have hl : 0 < s.lam := by linarith
  have hOneLeJ : 1 ≤ s.J := by linarith
  have hQ' : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have one : ∀ v : Fin k, ForMostGoodPrimes (s.invLambdaPow 2) fun p : PrimeInDyadicInterval C₀ s.J => ¬ ((p.1.1 : ℕ) : ℤ) ∣ (Q : ℤ) + (v : ℕ) := fun v => by
    refine ForMostGoodPrimes.not_dvd_of_log_bound (by omega) ?_
    have hvLeJ : ((v : ℕ) : ℝ) ≤ s.J := (Nat.cast_le.2 v.2.le).trans (hk.trans hLamPowLeJ)
    have hvNonneg : (0 : ℝ) ≤ (v : ℕ) := Nat.cast_nonneg _
    have h₁ : Real.log |(((Q : ℤ) + (v : ℕ) : ℤ) : ℝ)| ≤ Real.log Q + (v : ℕ) := by
      push_cast
      rw [abs_of_pos (by linarith)]
      calc Real.log (Q + (v : ℕ)) ≤ Real.log (Q * ((v : ℕ) + 1)) := Real.log_le_log (by linarith) (by nlinarith)
        _ = Real.log Q + Real.log ((v : ℕ) + 1) := Real.log_mul (by linarith) (by linarith)
        _ ≤ _ := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < (v : ℕ) + 1 by linarith)]
    have h₂ : s.J ^ 2 ≤ s.invLambdaPow 2 * s.J ^ 9 := by
      rw [Sc.invLambdaPow, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
      calc s.J ^ 2 * s.lam ^ 2 ≤ s.J ^ 2 * s.J := by gcongr; linarith
        _ = s.J ^ 3 := by ring
        _ ≤ _ := pow_le_pow_right₀ hOneLeJ (by norm_num)
    have h₃ : 0 ≤ s.invLambdaPow 2 := by unfold Sc.invLambdaPow; positivity
    calc _ ≤ (2 * C₁ + 2) * s.J := by linarith
      _ ≤ s.J * s.J := by gcongr
      _ ≤ s.invLambdaPow 2 * s.J ^ 9 := by rwa [← sq]
      _ ≤ _ := by gcongr
  refine (ForMostGoodPrimes.forall_fin one).mono ?_ fun _ h => h
  calc k * s.invLambdaPow 2 ≤ s.lam * s.lam⁻¹ ^ 2 := by unfold Sc.invLambdaPow; gcongr
    _ = s.invLambdaPow 1 := by unfold Sc.invLambdaPow; field_simp
include hA
theorem _root_.ArithmeticCore.Scales.exists_eventually_scaled_box_dist_bound
    [ArithmeticCore.Scales.Control (C : ℝ)] : ∃ C' : ℕ, C' = 5 ∧ (∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter, ∀ (y₁ y₂ : A.M.F) (D₁ D₂ : ℝ), IsRat d y₁ ((ArithmeticCore.Scales.tOfScale s) + 1) D₁ →
    IsRat d y₂ ((ArithmeticCore.Scales.tOfScale s) + 1) D₂ → D₁ ≤ s.J ^ 3 → D₂ ≤ s.J ^ 3 → ∃ (z : A.M.F) (R : ℕ), A.isFiniteBasic z ∧ LocalModels.IsIntegerStep z R ∧
      (R : ℝ) ≤ s.lam ^ 2 ∧ |z.firstMoment| ≤ 2 ∧ d.D z ≤ lo (ArithmeticCore.Scales.etaOfScale s) s.lam * (D₁ + D₂ + s.lam ^ C') ∧
      ForMostGoodPrimes (s.invLambdaPow 1) fun p : PrimeInDyadicInterval C₀ s.J => ∀ a b, dist (A.reduceFiltration p.1 z) (lowerScaleNN (ArithmeticCore.Scales.etaOfScale s) s.lam • (a ⊞₂ b)) ≤
        lo (ArithmeticCore.Scales.etaOfScale s) s.lam * (dist (A.reduceFiltration p.1 y₁) a + dist (A.reduceFiltration p.1 y₂) b) + 3) := by
  obtain ⟨C', hC2, hCBound⟩ := ArithmeticCore.Scales.exists_rat_approx_add_reduction hA h₀ 1 (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [hCBound,
    ArithmeticCore.Scales.eventually_unitIntervalModel,
    ArithmeticCore.Scales.eventually_mul_log_pow_le_lambda 8 1 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)) (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.Scales.eventually_scale_pos] with s hCBound hw hMulLe33 ⟨ht, hLe3, _⟩ y₁ y₂ D₁ D₂ h₁ h₂ hDFirst hDSecond
  clear hC2
  rw [pow_one] at hCBound hMulLe33
  have hlo : 0 ≤ lo (ArithmeticCore.Scales.etaOfScale s) s.lam := by linarith [hw.lamLower]
  have e : (lowerScaleNN (ArithmeticCore.Scales.etaOfScale s) s.lam : ℝ) = lo (ArithmeticCore.Scales.etaOfScale s) s.lam := Real.coe_toNNReal _ hlo
  obtain ⟨w, hw₀, -, hwBound⟩ := hCBound y₁ y₂ _ _ _ _ h₁ h₂ (by linarith) (by linarith) hDFirst hDSecond
  obtain ⟨z, fin, hBound, hD, hW, mean⟩ := (hw₀.smul hA (lowerScaleNN (ArithmeticCore.Scales.etaOfScale s) s.lam)).discretize hA one_pos
    (Nat.le_ceil (lowerScaleNN (ArithmeticCore.Scales.etaOfScale s) s.lam * ((ArithmeticCore.Scales.tOfScale s) + 1 + ((ArithmeticCore.Scales.tOfScale s) + 1) + 1) + 2 * 1))
  refine ⟨z, _, fin, grid_bounded_one_iff_integer_step.1 hBound, ?_, by simpa using mean, e ▸ hD, hwBound.mono le_rfl fun p hp a b => ?_⟩
  · refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    rw [e]
    have := mul_le_mul_of_nonneg_right hw.lo_le (show 0 ≤ (ArithmeticCore.Scales.tOfScale s) + 1 + ((ArithmeticCore.Scales.tOfScale s) + 1) + 1 by linarith)
    nlinarith
  · have hti : lo (ArithmeticCore.Scales.etaOfScale s) s.lam * s.invLambdaPow 1 ≤ 1 := by
      rw [Sc.invLambdaPow, pow_one, ← div_eq_mul_inv, div_le_one (by linarith)]
      exact hw.lo_le
    have h₃ := (lipschitz_reduce p.1 _ _).trans hW
    rw [ArithmeticModel.reduce_smul] at h₃
    have h₄ := (dist_triangle _ _ _).trans (add_le_add hp (dist_box_le_add_dist _ _ a b))
    have h₅ := dist_triangle (A.reduceFiltration p.1 z) (lowerScaleNN (ArithmeticCore.Scales.etaOfScale s) s.lam • A.reduceFiltration p.1 w) (lowerScaleNN (ArithmeticCore.Scales.etaOfScale s) s.lam • (a ⊞₂ b))
    rw [MetricCone.dist_smul_smul, e] at h₅
    nlinarith [mul_le_mul_of_nonneg_left h₄ hlo]
theorem _root_.ArithmeticCore.Scales.most_primes_node_evaluation_dist_le (C₁ : ℝ)
    [ArithmeticCore.Scales.Control (C₁ : ℝ)] [ArithmeticCore.Scales.Control (C : ℝ)] : ∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter, ∀ (𝒮 : ArithmeticCore.Scales.StructuralData A n C₀ s) {k : ℕ} (z : Fin k → A.M.F) (R Q : ℕ) hf hz, 1 ≤ Q →
    (k : ℝ) ≤ s.lam → (R : ℝ) ≤ s.lam ^ 2 → Real.log Q ≤ C₁ * s.J → ∑ v, d.D (z v) ≤ s.J ^ 4 →
    ForMostGoodPrimes (2 * s.invLambdaPow 1) fun p => ∀ x, dist (A.reduceFiltration p.1 ((nodeIntegralSupportData z R hf hz).eval2 (intPairToRat (Q, 1))))
      ((𝒮 p).pushforward (fiberInterpInt p.1 (negatedNodeIndex k) x Q)) ≤ ∑ v, dist (A.reduceFiltration p.1 (z v)) ((𝒮 p).pushforward (x v)) + 1 := by
  filter_upwards [ArithmeticCore.Scales.reduction_genericFiber_close hA h₀ 5 (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.Scales.eventually_not_dvd_of_exp_bound h₀ C₁,
    ArithmeticCore.Scales.eventually_invPowers_pos_antitone,
    ArithmeticCore.Scales.eventually_scale_pos]
    with s hNormConst3 hdvd ⟨_, _, _, anti⟩ ⟨ht, hLe3, hLamPowLeJ⟩ 𝒮 k z R Q hf hz hQ hk hR hLogBound28 hD
  have hl : 2 ≤ s.lam := ht.trans hLe3
  have degree2 : ((nodeIntegralSupportData z R hf hz).totalRadius : ℝ) ≤ s.lam * s.lam ^ 2 := by
    have : (nodeIntegralSupportData z R hf hz).totalRadius = k * R := by simp [LocalModels.Data2.totalRadius, nodeIntegralSupportData, chartData]
    rw [this, Nat.cast_mul]
    gcongr
  have hNormConst3 := hNormConst3 (nodeIntegralSupportData z R hf hz) (degree2.trans (by rw [← pow_succ']; gcongr <;> linarith))
    ((Real.log_le_self (by positivity)).trans ?_) hD
  · refine (hNormConst3.conj2 (hdvd k Q hQ hk hLogBound28)).mono (by linarith [anti (show 1 ≤ 5 by norm_num)]) fun p hp x => ?_
    have hkp : k ≤ p.1 := by
      have : s.J ≤ s.J ^ C₀ := le_self_pow₀ (by linarith) (by omega)
      exact_mod_cast hk.trans (hLamPowLeJ.trans (this.trans p.2.1))
    let D := chartData (M := (A.res p.1).M) (nodeIndex_cast_injective _ p.1 hkp) (fun v => A.reduceFiltration p.1 (z v)) R
      fun v => ArithmeticModel.bounded_by_reduce _ (hz v)
    have off : D.IsAdapted ((Q : ℤ), (1 : ℤ)) := isAdapted_of_unipotent D (fun _ => rfl) fun v h =>
      hp.2 v ((CharP.intCast_eq_zero_iff _ _ _).1 h)
    have h₁ := hp.1 D ⟨fun _ => rfl, fun _ => rfl, rfl⟩ (Q, 1) off
    have h₂ := dist_genericFiber_le (𝒮 p) hkp D (fun _ => rfl) off x
    have h₃ : s.invLambdaPow 5 ≤ 1 := by simpa [Sc.invLambdaPow] using anti (Nat.zero_le 5)
    exact (dist_triangle _ _ _).trans ((add_le_add (h₁.trans h₃) h₂).trans_eq (add_comm _ _))
  · calc 2 * ((nodeIntegralSupportData z R hf hz).H : ℝ) * (nodeIntegralSupportData z R hf hz).totalRadius ≤ s.lam * s.lam * (s.lam * s.lam ^ 2) := by
          gcongr
          exact hk
      _ = s.lam ^ 5 := by ring
end AuxiliaryTheory.PrimeCoordinates.LevelStepLifting
