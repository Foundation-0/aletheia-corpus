/- Reading edition
Combines lifts at adjacent levels, applies a scaled row transformation and controls the
resulting costs using logarithmic estimates for an integer multiplier.
-/

import P.NumberFields.P.ProofStepStatementRegistryPart2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory NumberField

variable {A : LocalExpansionData} {n : ℕ} {L : LiftParameters A n}

private theorem kappa_nonneg_le_half_lam_sq (hN : L.ParameterConditions) : 0 ≤ L.κ₁ ∧ L.κ₁ ≤ (L.S.lam : ℝ) ^ 2 / 2 := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hN.sizes2.1
  have hl : 0 ≤ (L.S.lam : ℝ) ^ 2 := by positivity
  have hk := hN.lam.2.2
  have h1 : (L.S.lam : ℝ) ^ 2 / L.U ≤ (L.S.lam : ℝ) ^ 2 / 100 :=
    div_le_div_of_nonneg_left hl (by norm_num) hU
  unfold LiftParameters.κ₁
  exact ⟨add_nonneg L.S.kappa_nonneg3 (by positivity), by linarith⟩

private theorem h_bounds (hN : L.ParameterConditions) :
    0 ≤ L.h ∧ n * L.κ₁ * (3 * L.x + 1) ≤ L.h ∧ 2 * (n * L.κ₁ * (2 * L.J) + L.h) ≤ L.top := by
  obtain ⟨hkReal, hBound⟩ := kappa_nonneg_le_half_lam_sq hN
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hN.sizes2.1
  have hn : (10 : ℝ) * n ≤ L.U := by exact_mod_cast hN.sizes2.2.2
  have hx : (L.U : ℝ) ≤ L.x := hN.size.2.2.2
  have hH : 1 ≤ L.H := hN.size.2.2.1
  have hUOne : (1 : ℝ) ≤ L.U := by linarith
  have hl : 0 ≤ (L.S.lam : ℝ) ^ 2 := by positivity
  have hUCube : (0 : ℝ) < (L.U : ℝ) ^ 3 := by positivity
  have hxJ : (L.U : ℝ) ^ 4 * L.x ≤ L.J :=
    calc (L.U : ℝ) ^ 4 * L.x ≤ (L.U : ℝ) ^ 36 * (L.H + L.x) :=
          mul_le_mul (pow_le_pow_right₀ hUOne (by norm_num)) (by linarith) (by linarith)
            (by positivity)
      _ ≤ L.J := hN.size.1
  have hJNonneg : 0 ≤ L.J := le_trans (mul_nonneg (by positivity) (by linarith)) hxJ
  have hx0 : 0 ≤ L.x := by linarith
  have hhNonneg2 : 0 ≤ L.h := by
    unfold LiftParameters.h
    exact div_nonneg (mul_nonneg hl hJNonneg) (by positivity)
  refine ⟨hhNonneg2, ?_, ?_⟩
  · unfold LiftParameters.h
    rw [le_div_iff₀ hUCube]
    calc n * L.κ₁ * (3 * L.x + 1) * (L.U : ℝ) ^ 3
        ≤ (L.U / 10) * ((L.S.lam : ℝ) ^ 2 / 2) * (4 * L.x) * (L.U : ℝ) ^ 3 := by
          gcongr <;> linarith
      _ = (L.S.lam : ℝ) ^ 2 * ((L.U : ℝ) ^ 4 * L.x) / 5 := by ring
      _ ≤ (L.S.lam : ℝ) ^ 2 * ((L.U : ℝ) ^ 4 * L.x) :=
          div_le_self (mul_nonneg hl (mul_nonneg (by positivity) hx0)) (by norm_num)
      _ ≤ (L.S.lam : ℝ) ^ 2 * L.J := mul_le_mul_of_nonneg_left hxJ hl
  · have hHLe10 : L.h ≤ (L.S.lam : ℝ) ^ 2 * L.J := by
      unfold LiftParameters.h
      exact div_le_self (by positivity) (one_le_pow₀ hUOne)
    have h2 : n * L.κ₁ * (2 * L.J) ≤ L.U * (L.S.lam : ℝ) ^ 2 * L.J / 10 :=
      calc n * L.κ₁ * (2 * L.J) ≤ (L.U / 10) * ((L.S.lam : ℝ) ^ 2 / 2) * (2 * L.J) := by
            gcongr
            linarith
        _ = L.U * (L.S.lam : ℝ) ^ 2 * L.J / 10 := by ring
    have h3 : 0 ≤ (L.S.lam : ℝ) ^ 2 * L.J * (4 / 5 * L.U - 2) :=
      mul_nonneg (mul_nonneg hl hJNonneg) (by linarith)
    unfold LiftParameters.top
    nlinarith

private theorem convolve_matrix_log_bounds {z : ℝ} (hz : 0 ≤ z) :
    1 ≤ LiftParameters.floorExpHalf z ∧ Real.log (LiftParameters.floorExpHalf z) ≤ z / 2 ∧
      z / 2 ≤ Real.log (LiftParameters.floorExpHalf z) + 1 ∧ 0 ≤ Real.log (LiftParameters.floorExpHalf z) ∧
      (LiftParameters.floorExpHalf z : ℝ) ≤ Real.exp (z / 2) := by
  have hy : (1 : ℝ) ≤ Real.exp (z / 2) := Real.one_le_exp (by linarith)
  have hu : 1 ≤ LiftParameters.floorExpHalf z := Nat.le_floor (by simpa using hy)
  have hu' : (1 : ℝ) ≤ LiftParameters.floorExpHalf z := by exact_mod_cast hu
  have hle : (LiftParameters.floorExpHalf z : ℝ) ≤ Real.exp (z / 2) := Nat.floor_le (Real.exp_pos _).le
  have hlt : Real.exp (z / 2) < LiftParameters.floorExpHalf z + 1 := Nat.lt_floor_add_one _
  refine ⟨hu, ?_, ?_, Real.log_nonneg hu', hle⟩
  · calc Real.log (LiftParameters.floorExpHalf z) ≤ Real.log (Real.exp (z / 2)) :=
          Real.log_le_log (by linarith) hle
      _ = z / 2 := Real.log_exp _
  · have h2 : Real.exp (z / 2) ≤ 2 * LiftParameters.floorExpHalf z := by linarith
    have h3 := Real.log_le_log (Real.exp_pos _) h2
    rw [Real.log_exp, Real.log_mul (by norm_num) (by positivity)] at h3
    linarith [Real.log_two_lt_d9]

private theorem unit_weights_frame (P : A.pairConsistencyIndicator) : IsFrameAtPrime P (fun _ _ : Unit => (1 : A.CoordPolynomial)) := by
  unfold IsFrameAtPrime IsFrame2
  rw [linearIndependent_unique_iff]
  intro h
  have := congrFun h ()
  simp at this

private theorem within_bounds_of_small_data (hN : L.ParameterConditions) {𝒜 σ : Type} [Fintype 𝒜] [Fintype σ]
    (z : 𝒜 → ℝ) (a : σ × Fin n → ℝ≥0) (D : ℝ) (c : ℕ) (hcard : Fintype.card 𝒜 ≤ L.N)
    (hEventually17 : ∀ α, L.x ≤ z α) (ha : ∀ q, a q ≤ 1) (hσ : Fintype.card σ ≤ 2) (hD : 2 * D ≤ L.top)
    (hc : c ≤ L.U) : L.withinBounds z a D c := by
  have hn : (10 : ℝ) * n ≤ L.U := by exact_mod_cast hN.sizes2.2.2
  have hσ' : (Fintype.card σ : ℝ) ≤ 2 := by exact_mod_cast hσ
  refine ⟨hcard, hEventually17, ?_, hD, hc⟩
  calc ∑ q, (a q : ℝ) ≤ ∑ _q : σ × Fin n, (1 : ℝ) :=
        Finset.sum_le_sum fun q _ => by exact_mod_cast ha q
    _ = Fintype.card σ * n := by simp [Fintype.card_prod]
    _ ≤ 2 * n := by gcongr
    _ ≤ L.U := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

private theorem adjacent_level_weights_le_one {j : Fin n} (q : Bool × Fin n) : adjacentLevelWeights j q ≤ 1 := by
  unfold adjacentLevelWeights
  split_ifs <;> simp

private theorem step_weight_le_and_le_top {κ x z l h N top J j : ℝ} (hk : 0 ≤ κ) (hj : 0 ≤ j) (hJLt6 : j + 1 ≤ N)
    (hx : 0 ≤ x) (hl₁ : l ≤ z / 2) (hl₂ : z / 2 ≤ l + 1) (hz : 0 ≤ z) (hzJ : z ≤ 2 * J)
    (hh : N * κ * (3 * x + 1) ≤ h) (htop : 2 * (N * κ * (2 * J) + h) ≤ top) :
    (j + 1) * κ * (z / 2 + 3 * x) + j * κ * (z - l) + κ * l ≤ (j + 1) * κ * z + h ∧
      2 * ((j + 1) * κ * (z / 2 + 3 * x) + j * κ * (z - l) + κ * l) ≤ top := by
  have ht : -j ≤ (1 - j) * (z / 2 - l) := by
    nlinarith [mul_nonneg hj (show 0 ≤ 1 - (z / 2 - l) by linarith)]
  have h4 : κ * ((j + 1) * (3 * x + 1)) ≤ N * κ * (3 * x + 1) := by
    have := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hJLt6 (by linarith : (0 : ℝ) ≤ 3 * x + 1)) hk
    linarith
  have h5 := mul_le_mul_of_nonneg_left (show -j - 3 * x * (j + 1) ≤
    (1 - j) * (z / 2 - l) - 3 * x * (j + 1) by linarith) hk
  have hProdLe : (j + 1) * κ * z ≤ N * κ * (2 * J) := by
    have := mul_le_mul hJLt6 hzJ hz (by linarith)
    nlinarith
  constructor <;> nlinarith

private theorem lift_adjacent_combine (hBasicLift : BasicLiftProperties) (hScaleAssembly : ScaleAssembly) (hN : L.ParameterConditions) {𝒜 : Type}
    [Fintype 𝒜] [DecidableEq 𝒜] (hXAux hYAux10 : 𝒜 → ℝ) (w : 𝒜 → A.CoordPolynomial) (j : Fin n) (D D' : ℝ) (c c' : ℕ)
    (hD : 0 ≤ D) (hD' : 0 ≤ D') (hPoly8 : L.withinBounds (Sum.elim hXAux hYAux10) (sumWeightVector (Pi.single ((), j) 1)
      fun q : Unit × Fin n => if (q.2 : ℕ) + 1 = j then 1 else 0) (D + D') (c + c'))
    (hX : L.Lift hXAux (fun _ : Unit => w) (Pi.single ((), j) 1) D c)
    (hY : L.Lift hYAux10 (fun _ : Unit => w) (fun q => if (q.2 : ℕ) + 1 = j then 1 else 0) D' c') :
    L.Lift (Sum.elim hXAux hYAux10) (fun b => cond b (Sum.elim 0 w) (Sum.elim w 0)) (adjacentLevelWeights j)
      (D + D') (c + c' + 1) := by
  have hS := hScaleAssembly L hN hXAux hYAux10 (fun _ : Unit => w) (fun _ : Unit => w) _ _ D D' c c' hD hD' hPoly8 hX hY
  have h1 := (((hBasicLift L hN).2 (Sum.elim hXAux hYAux10) _).2 _ _ _ hS).2.1
    (fun b : Bool => cond b (Sum.inr ()) (Sum.inl ()))
    (by intro a b h; cases a <;> cases b <;> simp_all)
    (by rintro ⟨(⟨⟩ | ⟨⟩), k⟩ h; exacts [(h ⟨false, rfl⟩).elim, (h ⟨true, rfl⟩).elim])
  convert h1 using 1
  · funext b l
    cases b <;> cases l <;> rfl
  · funext ⟨b, k⟩
    cases b <;> simp [sumWeightVector, adjacentLevelWeights, Pi.single_apply]

private theorem lift_drop_scaled_copy (hBasicLift : BasicLiftProperties) (hLiftStep4 : LiftDistance) (hN : L.ParameterConditions)
    {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] (hXAux hYAux10 : 𝒜 → ℝ) (w : 𝒜 → A.CoordPolynomial) (i₀ : 𝒜)
    (hw : w i₀ = 1) (j : Fin n) (u : ℕ) (D : ℝ) (c : ℕ) (hPoly8 : L.withinBounds (Sum.elim hXAux hYAux10)
      (fun q : (Unit ⊕ Unit) × Fin n =>
        adjacentLevelWeights j (Sum.elim (fun _ => false) (fun _ => true) q.1, q.2)) D c)
    (hX : (u : ℝ) * Real.exp (3 * L.x) ≤ Real.exp (hXAux i₀))
    (hY : Real.exp (3 * L.x) ≤ Real.exp (hYAux10 i₀))
    (h : L.Lift (Sum.elim hXAux hYAux10)
      (fun b => cond b (Sum.elim 0 w) (Sum.elim w fun l => (u : A.CoordPolynomial) * w l)) (adjacentLevelWeights j) D c) :
    L.Lift (Sum.elim hXAux hYAux10) (fun _ : Unit => Sum.elim w fun l => (u : A.CoordPolynomial) * w l)
      (fun q => adjacentLevelWeights j (false, q.2)) D (c + 1) := by
  have h1 := (((hBasicLift L hN).2 (Sum.elim hXAux hYAux10) _).2 _ _ _ h).2.1
    (Sum.elim (fun _ => false) (fun _ => true) : Unit ⊕ Unit → Bool)
    (by rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) h <;> simp_all)
    (by rintro ⟨b, k⟩ h; cases b; exacts [(h ⟨.inl (), rfl⟩).elim, (h ⟨.inr (), rfl⟩).elim])
  have e1 : ((fun b => cond b (Sum.elim (0 : 𝒜 → A.CoordPolynomial) w) (Sum.elim w fun l => (u : A.CoordPolynomial) * w l)) ∘
      (Sum.elim (fun _ => false) (fun _ => true) : Unit ⊕ Unit → Bool)) =
      Sum.elim (fun _ : Unit => Sum.elim w fun l => (u : A.CoordPolynomial) * w l)
        (fun _ : Unit => Sum.elim (0 : 𝒜 → A.CoordPolynomial) w) := by
    funext q
    rcases q with ⟨⟩ | ⟨⟩ <;> rfl
  rw [e1] at h1
  have hDet : (Matrix.of fun β β' : Unit => tripleForm (fun _ : Unit => Sum.elim (0 : 𝒜 → A.CoordPolynomial) w) β
      (Sum.elim (Pi.single i₀ (-(u : ℤ))) (Pi.single i₀ 1))).det = 1 := by
    rw [Matrix.det_unique]
    simp [tripleForm, Fintype.sum_sum_type, Pi.single_apply, hw]
  refine hLiftStep4 L hN (Sum.elim hXAux hYAux10) (fun _ : Unit => Sum.elim w fun l => (u : A.CoordPolynomial) * w l)
    (fun _ : Unit => Sum.elim 0 w) (fun q : (Unit ⊕ Unit) × Fin n =>
      adjacentLevelWeights j (Sum.elim (fun _ => false) (fun _ => true) q.1, q.2))
    (fun _ => Sum.elim (Pi.single i₀ (-(u : ℤ))) (Pi.single i₀ 1))
    D c hPoly8 ?_ ?_ (by rw [hDet]; exact one_ne_zero) ?_ ?_ h1
  · simpa using le_trans (by norm_num) hN.sizes2.1
  · intro α β
    simp [tripleForm, Fintype.sum_sum_type, Pi.single_apply, hw]
  · rw [hDet]
    simp only [logNorm2, integerLogHeight, map_one, Int.cast_one, abs_one, max_self, Real.log_one, zero_div]
    positivity
  · rintro - (l | l) <;> by_cases hl : l = i₀
    · subst hl
      simpa using hX
    · simp [hl, (Real.exp_pos _).le]
    · subst hl
      simpa using hY
    · simp [hl, (Real.exp_pos _).le]

theorem lift_doubling_step_holds : liftDoublingStep := by
  intro hBasicLift hScaleAssembly hLiftBound hLiftStep4 hLiftAux A n L hN z j c c' hN2 hz hzJ hcc hX hY
  have hx : (100 : ℝ) ≤ L.x := le_trans (by exact_mod_cast hN.sizes2.1) hN.size.2.2.2
  have hzNonneg : 0 ≤ z := by linarith
  obtain ⟨hu1, hCoord, hCoordAux, hLogNonneg, huAux⟩ := convolve_matrix_log_bounds hzNonneg
  generalize LiftParameters.floorExpHalf z = u at hY hu1 hCoord hCoordAux hLogNonneg huAux
  obtain ⟨hkReal, -⟩ := kappa_nonneg_le_half_lam_sq hN
  obtain ⟨hhNonneg2, hHLe10, hSpec⟩ := h_bounds hN
  have hcard : Fintype.card (Unit ⊕ Unit) ≤ L.N := by simpa using hN2
  have hjn : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  have hj0 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
  obtain ⟨hLow, htop⟩ := step_weight_le_and_le_top hkReal hj0 hjn (by linarith) hCoord hCoordAux hzNonneg hzJ hHLe10 hSpec
  have hD0 : 0 ≤ (((j : ℕ) : ℝ) + 1) * L.κ₁ * (z / 2 + 3 * L.x) := by positivity
  have hProdNonneg : 0 ≤ ((j : ℕ) : ℝ) * L.κ₁ * (z - Real.log u) :=
    mul_nonneg (mul_nonneg hj0 hkReal) (by linarith)
  have hlk : 0 ≤ L.κ₁ * Real.log u := mul_nonneg hkReal hLogNonneg
  have hLift : L.Lift (fun _ : Unit => z - Real.log u) (fun _ _ : Unit => (1 : A.CoordPolynomial))
      (fun q => if (q.2 : ℕ) + 1 = j then 1 else 0) (((j : ℕ) : ℝ) * L.κ₁ * (z - Real.log u))
      c' := by
    rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
    · have h0 := ((hBasicLift L hN).2 (fun _ : Unit => z - Real.log u)
        (fun _ _ : Unit => (1 : A.CoordPolynomial))).1 unit_weights_frame
      have ha : (fun q : Unit × Fin n => if (q.2 : ℕ) + 1 = j then (1 : ℝ≥0) else 0) = 0 := by
        funext q
        simp [hj]
      rw [ha]
      refine (((hBasicLift L hN).2 _ _).2 0 0 0 h0).1 _ c' ?_ (Nat.zero_le _)
      simp only [hj]
      push_cast
      nlinarith
    · obtain ⟨i, hi⟩ : ∃ i : Fin n, (i : ℕ) + 1 = j := ⟨⟨j - 1, by omega⟩, by simp; omega⟩
      have h1 := hY i hi
      convert h1 using 1
      · funext ⟨_, k⟩
        rw [← hi]
        simp [Pi.single_apply, Fin.ext_iff]
      · rw [← hi]
        push_cast
        ring
  have hEventually17 : ∀ α, L.x ≤ Sum.elim (fun _ : Unit => z / 2 + 3 * L.x)
      (fun _ : Unit => z - Real.log u) α := by
    rintro (_ | _) <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> linarith
  have hB := lift_adjacent_combine hBasicLift hScaleAssembly hN _ _ (fun _ : Unit => (1 : A.CoordPolynomial)) j _ _ c c' hD0 hProdNonneg
    (within_bounds_of_small_data hN _ _ _ _ hcard hEventually17 (by
      rintro ⟨(_ | _), k⟩ <;> simp only [sumWeightVector, Pi.single_apply] <;> split_ifs <;> simp)
      (by simp) (by linarith) (by omega)) hX hLift
  have hLiftApp := hLiftBound L hN _ _ (fun _ : Unit => (1 : A.CoordPolynomial)) j u _ (c + c' + 1)
    (within_bounds_of_small_data hN _ _ _ _ hcard hEventually17 adjacent_level_weights_le_one (by simp) (by linarith) (by omega))
    (fun _ => by linarith) (by omega) (by linarith) hB
  have hApply := lift_drop_scaled_copy hBasicLift hLiftStep4 hN _ _ (fun _ : Unit => (1 : A.CoordPolynomial)) () rfl j u _
    (c + c' + 1 + 1) (within_bounds_of_small_data hN _ _ _ _ hcard hEventually17 (fun q => adjacent_level_weights_le_one _) (by simp)
      (by linarith) (by omega))
    (calc (u : ℝ) * Real.exp (3 * L.x) ≤ Real.exp (z / 2) * Real.exp (3 * L.x) := by gcongr
      _ = Real.exp (z / 2 + 3 * L.x) := (Real.exp_add _ _).symm)
    (Real.exp_le_exp.2 (by linarith)) hLiftApp
  have hApplyAux := hLiftAux L hN (fun _ : Unit => z) _ (fun _ : Unit => (1 : A.CoordPolynomial)) _ u _
    (c + c' + 1 + 1 + 1)
    (within_bounds_of_small_data hN _ _ _ _ hcard hEventually17 (fun q => adjacent_level_weights_le_one _) (by simp) (by linarith) (by omega))
    (by omega) (fun _ => ⟨by linarith, by linarith⟩) hApply
  have hfin := (((hBasicLift L hN).2 _ _).2 _ _ _ hApplyAux).1 (((j : ℕ) + 1) * L.κ₁ * z) (c + c' + 5)
    (by push_cast; linarith) (by omega)
  convert hfin using 1
  funext ⟨_, k⟩
  simp [adjacentLevelWeights, Pi.single_apply]

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
