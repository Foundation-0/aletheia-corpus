/- Reading edition
Derives initial rational approximations from the column induction and diagonal estimate,
then extends them across all levels using radius doubling and geometric bounds.
-/

import P.Arithmetic.L.LevelInductionApproximationFrameworkPart2

section

open Filter
open scoped NNReal
noncomputable section
namespace ArithmeticCore.E.Lifting6
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone
open ArithmeticCore.Scale3 (logT tOfScale invLogPow)
open ArithmeticCore.E.Admissible9 (hasLevelRealization ScaleAssumptions PairedLevelSystems levelApproxInvariant)

namespace initialApproxOfPreliminaries

variable [K : logT] {A : ArithmeticModel} {d : DegreeTheory A} {C : ℝ} {n : ℕ} {s : Sc} [Scale3.Control (n : ℝ)]
  [Scale3.Control ((10 : ℕ) : ℝ)] [Scale3.Control C]

theorem good_approx_of_preliminary_induction (num : Admissible9.PrimeParameterBounds) (zero : Admissible9.InitialColumn) (succ : Admissible9.SuccessorColumn)
    (small : Admissible9.DiagonalApproximation) (𝒮 : ArithmeticCore.Scale3.StructuralData A n 10 s) (hA : d.DegreeEstimates C)
    (adm : ScaleAssumptions n 6 s)
    (hLevelRealization : ∀ p, hasLevelRealization (𝒮 p)) {j : ℕ} (hj : j ≤ n) (V : SampleDomain → ℤ) (hV : HasUniformPrimePowerApproximations s n 10 V)
    (sz : ∀ ω, |(V ω : ℝ)| ≤ s.budget n 10 (ex n j)) :
    ∃ y, IsRat d y (tOfScale s + 1) (s.lam ^ 256) ∧
        ArithmeticCore.Scale3.GoodApprox 𝒮 (invLogPow s 6) (invLogPow s 6) y (fun p => (𝒮 p).T.G j) V := by
  have pos := ArithmeticCore.Scale3.eventually_scale_iff.1 ArithmeticCore.Scale3.eventually_scale_pos s adm.ok
  have e : ((s.lambdaNNReal : ℝ≥0) : ℝ) = s.lam := Real.coe_toNNReal _ (by linarith [pos.1, pos.2.1])
  have low : ∀ p, ∃ (D : WeightedSupportSystem (𝒮 p).W) (L : OrderedLevels D (ArithmeticCore.Scale3.etaOfScale s) s.lambdaNNReal), ∀ j, (𝒮 p).T.G j =
      (L.G j).up n :=
    fun p => by rw [e]; exact hLevelRealization p
  choose D L link using low
  let T : PairedLevelSystems 6 𝒮 := ⟨D, L, fun p => (nonempty_orderedLevels (num adm p).2.2.1).some, link⟩
  have all : ∀ k j, k ≤ j → j ≤ n → levelApproxInvariant d T k j := fun k => by
    induction k with
    | zero => exact fun j _ hj => zero T hA adm j hj
    | succ k ih =>
      rintro (_ | j) hk hj
      · omega
      · exact succ T hA adm k j (by omega) hj (ih _ (by omega) hj) (ih _ (by omega) (by omega))
  exact small T hA adm j hj (all j j le_rfl hj) V hV sz

end initialApproxOfPreliminaries

theorem small_size_lifts : initialApproxOfPreliminaries := by
  intro num zero succ small K A d C n s _ _ _ 𝒮 hA adm hLevelRealization j hj z hz hz'
  have facts := ArithmeticCore.Scale3.eventually_scale_iff.1 ((ArithmeticCore.Scale3.approximable_of_good_approx (n := n) hA (le_refl 10)).and
    ((ArithmeticCore.Scale3.eventually_box_law_size_params n (C₀ := 10) (by omega)).and
        ((ArithmeticCore.Scale3.eventually_size_and_log_bounds n (C₀ := 10) (by omega)).and
    ((ArithmeticCore.Scale3.eventually_invLambda_le_invLogPow 1 6 (ArithmeticCore.Scale3.le_T_of_le_million (by norm_num))
        (by have := adm.exponent; omega)).and
    (ArithmeticCore.Scale3.eventually_invPowers_pos_antitone.and (ArithmeticCore.Scale3.eventually_le_J 1 (ArithmeticCore.Scale3.le_T_of_le_million (by norm_num))))))))
        s adm.ok
  obtain ⟨hFirst, hSecond, ⟨hΔ, -, hbase⟩, hti, ⟨pos, -⟩, hIndexJ⟩ := facts
  have hL := centeredCoord_nearly_uniform (J := s.J) (z := z) (by linarith) (by linarith) 0
  have one : (1 : ℝ) ≤ s.baseSizeBound n 10 := le_trans (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by linarith [one_le_pow₀ (n := 10) hIndexJ])) (one_le_pow₀ hIndexJ)) hbase
  have size : Real.exp z ≤ s.budget n 10 (ex n j) :=
    calc Real.exp z ≤ Real.exp ((30 : ℕ) * s.logSizeBound n 10) := Real.exp_le_exp.2 (by exact_mod_cast hz')
      _ = (s.baseSizeBound n 10 : ℝ) ^ 30 := by rw [Real.exp_nat_mul, Sc.logSizeBound, Real.exp_log (by linarith)]
      _ ≤ (s.baseSizeBound n 10 : ℝ) ^ ex n j := pow_le_pow_right₀ one (by unfold ex; omega)
      _ ≤ _ := by exact_mod_cast Nat.le_add_right _ 2
  obtain ⟨y, hy, hl⟩ := initialApproxOfPreliminaries.good_approx_of_preliminary_induction num zero succ small 𝒮 hA adm hLevelRealization hj _ (hSecond z _ hz hL)
    fun ω => (abs_centeredCoord_le_exp (by linarith) 0 ω).trans size
  exact hFirst 𝒮 _ y _ z _ _ _ _ (fun p => ⟨((𝒮 p).T.G_equivariant j hj).eqv, (𝒮 p).T.G_le_partition j hj⟩) hz hL hy hl
    (by linarith [pos 6]) (by linarith)

end ArithmeticCore.E.Lifting6

end

end

noncomputable section
namespace ArithmeticCore.E.Lifting6
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone
open ArithmeticCore.Scale3 (logT tOfScale invLogPow residueRatio)

private theorem five_mul_sub_four_step_le {R x u e r : ℝ} (hx : 1 ≤ x) (hu : 0 ≤ u) (he : e ≤ u) (hr : r ≤ R - 1) :
    e + r * ((5 * x - 4) * u + 4 * u) ≤ (5 * (R * x) - 4) * u := by
  have h₁ : r * (5 * x * u) ≤ (R - 1) * (5 * x * u) :=
    mul_le_mul_of_nonneg_right hr (mul_nonneg (by linarith) hu)
  nlinarith [mul_nonneg (sub_nonneg.2 hx) hu]

private theorem two_mul_sub_one_step_le {R x L r : ℝ} (hx : 1 ≤ x) (hL : 0 ≤ L) (hr : r ≤ R - 1) :
    L + r * ((2 * x - 1) * L + L) ≤ (2 * (R * x) - 1) * L := by
  have h₁ : r * (2 * x * L) ≤ (R - 1) * (2 * x * L) :=
    mul_le_mul_of_nonneg_right hr (mul_nonneg (by linarith) hL)
  nlinarith [mul_nonneg (sub_nonneg.2 hx) hL]

private theorem two_mul_le_geometric_radius {J Δ : ℝ} (hIndexJ : 1 ≤ J) (hΔ : 1 ≤ 30 * Δ) :
    2 * J ≤ 30 * Δ * (5 / 3) ^ ⌊2 * Real.log J + 3⌋₊ := by
  have hLogJNonneg : 0 ≤ Real.log J := Real.log_nonneg hIndexJ
  have hN : 2 * Real.log J + 2 ≤ ⌊2 * Real.log J + 3⌋₊ := by
    linarith [Nat.lt_floor_add_one (2 * Real.log J + 3)]
  have cellsFromWires : Real.exp (1 / 2) ≤ 5 / 3 := by
    refine (sq_le_sq₀ (Real.exp_pos _).le (by norm_num)).1 ?_
    rw [← Real.exp_nat_mul]
    norm_num
    linarith [Real.exp_one_lt_d9]
  have house_pow_le2 : (1 : ℝ) ≤ (5 / 3) ^ ⌊2 * Real.log J + 3⌋₊ := one_le_pow₀ (by norm_num)
  calc 2 * J ≤ Real.exp 1 * J := by gcongr; linarith [Real.exp_one_gt_d9]
    _ = Real.exp (Real.log J + 1) := by rw [Real.exp_add, Real.exp_log (by linarith)]; ring
    _ ≤ Real.exp (⌊2 * Real.log J + 3⌋₊ * (1 / 2)) := by gcongr; linarith
    _ ≤ (5 / 3) ^ ⌊2 * Real.log J + 3⌋₊ := by rw [Real.exp_nat_mul]; gcongr
    _ ≤ 30 * Δ * (5 / 3) ^ ⌊2 * Real.log J + 3⌋₊ := le_mul_of_one_le_left (by positivity) hΔ

private theorem level_induction_scale_bounds [K : logT] {n : ℕ} [ArithmeticCore.Scale3.Control (n : ℝ)]
    [ArithmeticCore.Scale3.Control ((10 : ℕ) : ℝ)]
    {s : Sc} (hs : logT.withinBounds s) : 16 ≤ tOfScale s ∧ tOfScale s ≤ s.lam ∧ 20 ≤ s.logSizeBound n 10 ∧ 0 ≤ residueRatio s ∧
      residueRatio s ≤ s.lam ∧ s.lam ^ 219 + residueRatio s * (n * (s.logSizeBound n 10 + 1)) ≤ s.lam ^ 256 ∧
          (n : ℝ) ≤ s.lam ∧
      s.lam ^ 530 ≤ s.J := by
  have ht := ArithmeticCore.Scale3.eventually_scale_iff.1
      (ArithmeticCore.Scale3.eventually_le_log 16 (ArithmeticCore.Scale3.le_T_of_le_million (by norm_num))) s hs
  obtain ⟨hDelta, hLe3, -⟩ := ArithmeticCore.Scale3.eventually_scale_iff.1 ArithmeticCore.Scale3.eventually_scale_pos s hs
  obtain ⟨hΔ, hScaleBound, -⟩ := ArithmeticCore.Scale3.eventually_scale_iff.1
      (ArithmeticCore.Scale3.eventually_size_and_log_bounds n (C₀ := 10) (by norm_num)) s hs
  obtain ⟨σ₀, σ⟩ := ArithmeticCore.Scale3.eventually_scale_iff.1 ArithmeticCore.Scale3.eventually_scaled_variance_bounds s hs
  change 0 ≤ residueRatio s at σ₀
  change residueRatio s ≤ s.lam at σ
  have hn := ArithmeticCore.Scale3.eventually_scale_iff.1 (ArithmeticCore.Scale3.eventually_mul_log_pow_le_lambda _ 1 (ArithmeticCore.Scale3.n_mul_bound_le_T n 10)
    (ArithmeticCore.Scale3.affineLineGrading (by intro _ _; omega))) s hs
  have hT := ArithmeticCore.Scale3.nat_succ_le_T n
  have hl : 2 ≤ s.lam := by linarith
  have hLogSizeMulLeLam : (n : ℝ) * (s.logSizeBound n 10 + 1) ≤ s.lam := by
    refine le_trans ?_ hn
    push_cast at hScaleBound ⊢
    rw [pow_one]
    have h₀ : (0 : ℝ) ≤ n := n.cast_nonneg
    nlinarith [mul_le_mul_of_nonneg_left hScaleBound h₀]
  have h₂ : s.lam ^ 2 ≤ s.lam ^ 219 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h₃ : 2 * s.lam ^ 219 ≤ s.lam ^ 256 := by
    calc 2 * s.lam ^ 219 ≤ s.lam * s.lam ^ 219 := by gcongr
      _ = s.lam ^ 220 := by ring
      _ ≤ s.lam ^ 256 := pow_le_pow_right₀ (by linarith) (by norm_num)
  refine ⟨ht, hLe3, hΔ, σ₀, σ, ?_, by linarith [hs.1], hs.lam_pow_le_J K.be_lower_bound⟩
  have := mul_le_mul σ hLogSizeMulLeLam (by positivity) (by linarith)
  nlinarith [sq s.lam]

private theorem degree_budget_le_half_sq {J lam σ n i w h : ℝ} (hl : 2 ≤ lam) (hIndexJ : lam ^ 530 ≤ J)
    (hσ : σ ≤ lam) (hn : n ≤ lam) (hi₀ : 0 ≤ i) (hi : i ≤ n) (hw₀ : 0 ≤ w) (hw : w ≤ 2 * J)
    (hh : h ≤ lam ^ 257) : σ * i * w + h ≤ J ^ 2 / 2 := by
  have hFourLamPowLeJ : 4 * lam ^ 258 ≤ J := by
    calc 4 * lam ^ 258 ≤ lam ^ 272 * lam ^ 258 := by
          gcongr
          calc (4 : ℝ) = 2 ^ 2 := by norm_num
            _ ≤ lam ^ 2 := by gcongr
            _ ≤ lam ^ 272 := pow_le_pow_right₀ (by linarith) (by norm_num)
      _ = lam ^ 530 := by ring
      _ ≤ J := hIndexJ
  have h₁ : σ * i * w ≤ lam * lam * (2 * J) := by
    gcongr
    linarith
  have h₂ : 2 * lam ^ 2 ≤ lam ^ 258 := by
    calc 2 * lam ^ 2 ≤ lam ^ 256 * lam ^ 2 := by
          gcongr
          exact (show (2 : ℝ) ≤ lam ^ 1 by simpa using hl).trans
              (pow_le_pow_right₀ (by linarith) (by norm_num))
      _ = lam ^ 258 := by ring
  have h₃ : lam ^ 257 ≤ lam ^ 258 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h₄ : 0 ≤ lam ^ 258 := by positivity
  have hJ1 : 1 ≤ J := le_trans (by nlinarith) hFourLamPowLeJ
  nlinarith [mul_le_mul_of_nonneg_left hFourLamPowLeJ (show 0 ≤ J by linarith)]

theorem induct_on_size : allLevelsOfInitialAndDoubling := by
  intro least hLeastAux K A d C n s _ _ _ 𝒮 hA adm hF hR
  have hs := adm.ok
  obtain ⟨ht, hLe3, hΔ, σ₀, σ, hσ, hnl, hSigmaAux⟩ := level_induction_scale_bounds (n := n) hs
  have wide : WideScaleParameters n s := ⟨adm.order, by have := adm.exponent; omega, hs⟩
  have hl : 2 ≤ s.lam := by linarith
  have hIndexJ : 1 ≤ s.J := le_trans (one_le_pow₀ (by linarith)) hSigmaAux
  set L := s.lam ^ 256 with hL
  have hLNonneg : 0 ≤ L := by positivity
  set R := 2 * Real.log s.J + 4
  have hR1 : 1 ≤ R := by linarith [Real.log_nonneg hIndexJ]
  set N := ⌊2 * Real.log s.J + 3⌋₊
  have hNLeRSubOne : (N : ℝ) ≤ R - 1 := by
    have := Nat.floor_le (show 0 ≤ 2 * Real.log s.J + 3 by linarith [Real.log_nonneg hIndexJ])
    linarith
  set u := inductionError (tOfScale s) with hu
  set v := √(tOfScale s) with hWitness
  have hFourLeV : 4 ≤ v := Real.le_sqrt_of_sq_le (by linarith)
  have hVMulSelf : v * v = tOfScale s := Real.mul_self_sqrt (by linarith)
  have hVPos : 0 < v := by linarith
  have hUNonneg : 0 ≤ u := by
    rw [hu, inductionError, ← hWitness]
    exact div_nonneg (pow_nonneg (inv_nonneg.2 (by linarith)) _) hVPos.le
  have hInvLogFiveEqVU : invLogPow s 5 = v * u := by
    rw [hu, inductionError, invLogPow, ← hWitness]
    field_simp
  have hTwiceInvLogSixLeU : 2 * invLogPow s 6 ≤ u := by
    have hInvLogSixEq : invLogPow s 6 = invLogPow s 5 * (v⁻¹ * v⁻¹) := by
      rw [invLogPow, invLogPow, ← hVMulSelf]
      ring
    have h5 : u = invLogPow s 5 * v⁻¹ := by rw [hInvLogFiveEqVU]; field_simp
    have hb : v⁻¹ ≤ 1 / 4 := by rw [← one_div]; gcongr
    have hb₀ : 0 ≤ v⁻¹ := by positivity
    have he₀ : 0 ≤ invLogPow s 5 := by rw [invLogPow]; positivity
    rw [hInvLogSixEq, h5]
    nlinarith [mul_nonneg (mul_nonneg he₀ hb₀) (show 0 ≤ 1 - 2 * v⁻¹ by linarith)]
  have hInvLogSixNonneg : 0 ≤ invLogPow s 6 := by rw [invLogPow]; positivity
  have house_pow_le2 : ∀ i ≤ n, 5 * R ^ i * u ≤ invLogPow s 5 := fun i hi => by
    rw [hInvLogFiveEqVU]
    have h₁ : R ^ i ≤ R ^ n := pow_le_pow_right₀ hR1 hi
    have h₂ : 5 * R ^ n ≤ v := hR
    nlinarith [mul_le_mul_of_nonneg_right h₁ hUNonneg]
  have hRPowBound : ∀ i ≤ n, 2 * R ^ i * L ≤ s.lam ^ 257 := fun i hi => by
    have h₁ : R ^ i ≤ R ^ n := pow_le_pow_right₀ hR1 hi
    have h₂ : 5 * R ^ n ≤ v := hR
    have h₃ : v ≤ tOfScale s := by nlinarith
    have : 2 * R ^ i ≤ s.lam := by linarith
    calc 2 * R ^ i * L ≤ s.lam * L := by gcongr
      _ = s.lam ^ 257 := by rw [hL]; ring
  have cellsFromWires : ∀ (i w h : ℝ), 0 ≤ i → i ≤ n → 0 ≤ w → w ≤ 2 * s.J → h ≤ s.lam ^ 257 →
      residueRatio s * i * w + h ≤ s.J ^ 2 / 2 := fun i w h hi₀ hi hw₀ hw hh =>
    degree_budget_le_half_sq hl hSigmaAux σ hnl hi₀ hi hw₀ hw hh
  have main : ∀ j ≤ n, ∀ z : ℝ, 10 * s.logSizeBound n 10 ≤ z → z ≤ 2 * s.J →
      ArithmeticCore.Scale3.HasBoxLawLifts d 𝒮 (fun p => (𝒮 p).T.G j) z ((5 * R ^ j - 4) * u)
          (residueRatio s * j * z + (2 * R ^ j - 1) * L) := by
    intro j
    induction j with
    | zero =>
      intro _ z hz₁ hz₂
      have h0 := ArithmeticCore.Scale3.eventually_scale_iff.1
          (ArithmeticCore.Scale3.graded_approximation_zero (n := n) hA le_rfl 2 6) s hs 𝒮 z hz₁ hz₂
      refine ArithmeticCore.Scale3.approximable_mono h0 (by simp; linarith) ?_
      simp only [pow_zero, Nat.cast_zero, mul_zero, zero_mul, zero_add]
      linarith [one_le_pow₀ (M₀ := ℝ) (n := 256) (by linarith : (1 : ℝ) ≤ s.lam)]
    | succ j ih =>
      intro hj z hz₁ hz₂
      have hx : 1 ≤ R ^ j := one_le_pow₀ hR1
      have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
      let P : ℕ → ℝ → ℝ → Prop := fun r _ w => ArithmeticCore.Scale3.HasBoxLawLifts d 𝒮 (fun p => (𝒮 p).T.G (j + 1)) w
        (2 * invLogPow s 6 + r * ((5 * R ^ j - 4) * u + 4 * u))
        (residueRatio s * ((j : ℝ) + 1) * w + L + r * ((2 * R ^ j - 1) * L + L))
      have hE : ∀ r : ℕ, r ≤ N → 2 * invLogPow s 6 + r * ((5 * R ^ j - 4) * u + 4 * u) ≤
          (5 * R ^ (j + 1) - 4) * u :=
        fun r hr => by
          rw [pow_succ, mul_comm _ R]
          exact five_mul_sub_four_step_le hx hUNonneg (by linarith) ((Nat.cast_le.2 hr).trans hNLeRSubOne)
      have hH : ∀ r : ℕ, r ≤ N → L + r * ((2 * R ^ j - 1) * L + L) ≤ (2 * R ^ (j + 1) - 1) * L :=
        fun r hr => by
          rw [pow_succ, mul_comm _ R]
          exact two_mul_sub_one_step_le hx hLNonneg ((Nat.cast_le.2 hr).trans hNLeRSubOne)
      have base : ∀ (r : ℕ) (w : ℝ), 10 * s.logSizeBound n 10 ≤ w → w ≤ 30 * s.logSizeBound n 10 → P r 1 w :=
          fun r w h₁ h₂ => by
        refine ArithmeticCore.Scale3.approximable_mono (least 𝒮 hA adm hF (j + 1) hj w (by linarith) h₂) ?_ ?_
        · have : 0 ≤ (r : ℝ) * ((5 * R ^ j - 4) * u + 4 * u) :=
            mul_nonneg r.cast_nonneg (by nlinarith)
          linarith
        · have : 0 ≤ (r : ℝ) * ((2 * R ^ j - 1) * L + L) := mul_nonneg r.cast_nonneg (by nlinarith)
          have : 0 ≤ residueRatio s * ((j : ℝ) + 1) * w := mul_nonneg (by positivity) (by linarith)
          linarith
      have step : ∀ r < N, ∀ (α w : ℝ), 30 * s.logSizeBound n 10 ≤ w → w ≤ 2 * s.J → 1 - r * 0 ≤ α → α ≤ 1 →
          P r α (w / 2 + s.logSizeBound n 10) → P (r + 1) (α - 0) w := fun r hr α w h₁ h₂ _ _ H => by
        obtain ⟨-, q₁, q₂⟩ := LevelStepLifting.floor_exp_half_log_bounds (show 0 ≤ w by linarith)
        have hr' : (r : ℝ) ≤ R - 1 := (Nat.cast_le.2 hr.le).trans hNLeRSubOne
        have H₂ := ih (by omega) (w - Real.log (halfExpFloor w)) (by linarith) (by linarith)
        have e₁ := hE r hr.le
        have d₁ := hH r hr.le
        have p₁ := house_pow_le2 (j + 1) hj
        have p₀ := house_pow_le2 j (by omega)
        have g₁ := hRPowBound (j + 1) hj
        have g₀ := hRPowBound j (by omega)
        have i₀ : (5 * R ^ j - 4) * u = 5 * R ^ j * u - 4 * u := by ring
        have i₁ : (5 * R ^ (j + 1) - 4) * u = 5 * R ^ (j + 1) * u - 4 * u := by ring
        have i₂ : (2 * R ^ j - 1) * L = 2 * R ^ j * L - L := by ring
        have i₃ : (2 * R ^ (j + 1) - 1) * L = 2 * R ^ (j + 1) * L - L := by ring
        have hε₂ : (5 * R ^ j - 4) * u ≤ invLogPow s 5 := by linarith
        have hLevelSumLe : residueRatio s * ((j : ℝ) + 1) * (w / 2 + s.logSizeBound n 10) + L + r *
            ((2 * R ^ j - 1) * L + L) ≤
            s.J ^ 2 / 2 := by
          have := cellsFromWires ((j : ℝ) + 1) (w / 2 + s.logSizeBound n 10) (L + r * ((2 * R ^ j - 1) * L + L))
              (by positivity) hj'
            (by linarith) (by linarith) (by linarith)
          linarith
        have hStepBound := cellsFromWires j (w - Real.log (halfExpFloor w)) ((2 * R ^ j - 1) * L) j.cast_nonneg (by linarith)
            (by linarith)
          (by linarith) (by linarith)
        have D := hLeastAux (j := j) 𝒮 w (2 * invLogPow s 6 + r * ((5 * R ^ j - 4) * u + 4 * u))
            ((5 * R ^ j - 4) * u)
          (residueRatio s * ((j : ℝ) + 1) * (w / 2 + s.logSizeBound n 10) + L + r * ((2 * R ^ j - 1) * L + L))
          (residueRatio s * j * (w - Real.log (halfExpFloor w)) + (2 * R ^ j - 1) * L) hA wide hF (by omega) h₁ h₂
          (by linarith) hε₂ hLevelSumLe hStepBound H H₂
        refine ArithmeticCore.Scale3.approximable_mono D (le_of_eq (by push_cast; ring)) ?_
        have hScaledBound := mul_le_mul_of_nonneg_left (LevelStepLifting.halving_cost_le (Δ := s.logSizeBound n 10) j.cast_nonneg hj'
          (by linarith) q₁ q₂) σ₀
        push_cast
        linear_combination hScaledBound + hσ
      obtain ⟨α, -, -, HP⟩ := LevelStepLifting.induction_by_halving_with_error (P := P) (Z := 2 * s.J) (h := 0) (N := N)
          (by linarith) le_rfl
        base step N le_rfl z hz₁ hz₂ (hz₂.trans (two_mul_le_geometric_radius hIndexJ (by linarith)))
      refine ArithmeticCore.Scale3.approximable_mono HP (hE N le_rfl) ?_
      push_cast
      linarith [hH N le_rfl]
  exact main

end ArithmeticCore.E.Lifting6

end
