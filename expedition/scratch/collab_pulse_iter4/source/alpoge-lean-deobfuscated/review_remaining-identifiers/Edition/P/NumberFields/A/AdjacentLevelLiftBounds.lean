/- Reading edition
Combine lifts at adjacent levels and control the logarithm of ⌊exp(z/2)⌋
to prove the doubling step. The second part establishes the shear
identities for frames by computing the action on coordinate rows.
-/

import P.NumberFields.P.ProofStepStatementRegistryCopy
import P.NumberFields.A.AdmissibleValueContextInequalitiesPart2

section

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
  obtain ⟨hkPos24, hBound⟩ := kappa_nonneg_le_half_lam_sq hN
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
    (hD : 0 ≤ D) (hD' : 0 ≤ D') (hLinear17 : L.withinBounds (Sum.elim hXAux hYAux10) (sumWeightVector (Pi.single ((), j) 1)
      fun q : Unit × Fin n => if (q.2 : ℕ) + 1 = j then 1 else 0) (D + D') (c + c'))
    (hX : L.Lift hXAux (fun _ : Unit => w) (Pi.single ((), j) 1) D c)
    (hY : L.Lift hYAux10 (fun _ : Unit => w) (fun q => if (q.2 : ℕ) + 1 = j then 1 else 0) D' c') :
    L.Lift (Sum.elim hXAux hYAux10) (fun b => cond b (Sum.elim 0 w) (Sum.elim w 0)) (adjacentLevelWeights j)
      (D + D') (c + c' + 1) := by
  have hS := hScaleAssembly L hN hXAux hYAux10 (fun _ : Unit => w) (fun _ : Unit => w) _ _ D D' c c' hD hD' hLinear17 hX hY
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
    (hw : w i₀ = 1) (j : Fin n) (u : ℕ) (D : ℝ) (c : ℕ) (hLinear17 : L.withinBounds (Sum.elim hXAux hYAux10)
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
    D c hLinear17 ?_ ?_ (by rw [hDet]; exact one_ne_zero) ?_ ?_ h1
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
  obtain ⟨hkPos24, -⟩ := kappa_nonneg_le_half_lam_sq hN
  obtain ⟨hhNonneg2, hHLe10, hSpec⟩ := h_bounds hN
  have hcard : Fintype.card (Unit ⊕ Unit) ≤ L.N := by simpa using hN2
  have hjn : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  have hj0 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
  obtain ⟨hLow, htop⟩ := step_weight_le_and_le_top hkPos24 hj0 hjn (by linarith) hCoord hCoordAux hzNonneg hzJ hHLe10 hSpec
  have hD0 : 0 ≤ (((j : ℕ) : ℝ) + 1) * L.κ₁ * (z / 2 + 3 * L.x) := by positivity
  have hProdNonneg : 0 ≤ ((j : ℕ) : ℝ) * L.κ₁ * (z - Real.log u) :=
    mul_nonneg (mul_nonneg hj0 hkPos24) (by linarith)
  have hlk : 0 ≤ L.κ₁ * Real.log u := mul_nonneg hkPos24 hLogNonneg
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

end

end

section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open ArithmeticCore.E.InfiniteDepthScaling (SeparatedByPoints)
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

namespace ShearFrameLaws
variable {A : LocalExpansionData} {n : ℕ} (K : ValueContext A n)

theorem row_empty_eq_one (b : Bool) : K.row b ∅ = 1 := by
  cases b <;> simp [ValueContext.row, K.monEmptyEq]

theorem jump_matrix_empty_column {σ : Type} [DecidableEq σ] [IndexIntegrality σ] (α γ : σ) :
    K.indexedBlockRow σ α (γ, ∅) = if γ = α then 1 else 0 := by
  simp only [ValueContext.indexedBlockRow]
  split_ifs <;> simp [row_empty_eq_one]

theorem triple_form_jump_matrix {σ : Type} [Fintype σ] [DecidableEq σ] [IndexIntegrality σ] (α : σ) (v : σ × K.C → ℤ) :
    tripleForm (K.indexedBlockRow σ) α v = ∑ I, K.row (IndexIntegrality.int α) I * (v (α, I) : A.CoordPolynomial) := by
  simp only [tripleForm, ValueContext.indexedBlockRow, Fintype.sum_prod_type, ite_mul, zero_mul]
  rw [Finset.sum_eq_single α (fun γ _ h => by simp [h]) (by simp)]
  simp

theorem triple_form_jump_of_int {σ : Type} [Fintype σ] [DecidableEq σ] [IndexIntegrality σ] {α : σ}
    (h : IndexIntegrality.int α = true) (v : σ × K.C → ℤ) : tripleForm (K.indexedBlockRow σ) α v = v (α, ∅) := by
  simp [triple_form_jump_matrix, ValueContext.row, h]

theorem triple_form_shear_matrix {R 𝒜 σ B : Type} [CommRing R] [Fintype 𝒜] [Fintype B] [DecidableEq σ]
    (top bot : B → σ) (e : B → R) (w : σ → 𝒜 → R) (α : σ) (v : 𝒜 → ℤ) :
    tripleForm (addRowsWithCoefficients top bot e w) α v = tripleForm w α v + ∑ β with top β = α, e β * tripleForm w (bot β) v := by
  simp only [tripleForm, addRowsWithCoefficients, add_mul, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem shear_vector_apply_of_ne_top {B σ : Type} {r : ℕ} [Fintype B] [DecidableEq σ] (top bot : B → σ)
    (c : B → Finset (Fin r) → ℤ) (v : σ × Finset (Fin r) → ℤ) {l : σ × Finset (Fin r)}
    (h : ∀ β, top β ≠ l.1) : addEmptyColumnMultiples top bot c v l = v l := by
  simp [addEmptyColumnMultiples, h]

theorem shear_vector_comp {B σ : Type} {r : ℕ} [Fintype B] [DecidableEq σ] {top bot : B → σ}
    (h : ∀ β β', top β ≠ bot β') (c c' : B → Finset (Fin r) → ℤ) (v : σ × Finset (Fin r) → ℤ) :
    addEmptyColumnMultiples top bot c' (addEmptyColumnMultiples top bot c v) = addEmptyColumnMultiples top bot (c + c') v := by
  funext l
  simp only [addEmptyColumnMultiples, h, ite_false, Finset.sum_const_zero, add_zero]
  simp only [← Finset.sum_filter, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

theorem shear_vector_zero {B σ : Type} {r : ℕ} [Fintype B] [DecidableEq σ] (top bot : B → σ)
    (v : σ × Finset (Fin r) → ℤ) : addEmptyColumnMultiples top bot 0 v = v := by
  funext l
  simp [addEmptyColumnMultiples]

theorem shear_vector_right_invertible {B σ : Type} {r : ℕ} [Fintype B] [DecidableEq σ] {top bot : B → σ}
    (h : ∀ β β', top β ≠ bot β') (c : B → Finset (Fin r) → ℤ) : IsRightInvertible (addEmptyColumnMultiples top bot c) := by
  refine ⟨fun v v' => ?_, fun u => ⟨addEmptyColumnMultiples top bot (-c) u, ?_⟩⟩
  · funext l
    simp only [addEmptyColumnMultiples, ← Finset.sum_filter, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  · rw [shear_vector_comp h, neg_add_cancel, shear_vector_zero]

theorem top_ne_bot_of_int_flags {σ B : Type} [IndexIntegrality σ] {top bot : B → σ}
    (hk : ∀ β, IndexIntegrality.int (top β) = false ∧ IndexIntegrality.int (bot β) = true)
    (β β' : B) : top β ≠ bot β' := fun e => by
  have h := (hk β).1
  rw [e, (hk β').2] at h
  exact Bool.noConfusion h

variable {σ : Type} [Fintype σ] [DecidableEq σ] [IndexIntegrality σ] {B : Type} [Fintype B]

theorem triple_form_jump_shear_vector {top bot : B → σ}
    (hk : ∀ β, IndexIntegrality.int (top β) = false ∧ IndexIntegrality.int (bot β) = true) (c : B → K.C → ℤ) (α : σ)
    (v : σ × K.C → ℤ) : tripleForm (K.indexedBlockRow σ) α (addEmptyColumnMultiples top bot c v) =
      tripleForm (K.indexedBlockRow σ) α v + ∑ β with top β = α, K.val (c β) * (v (bot β, ∅) : A.CoordPolynomial) := by
  rw [triple_form_jump_matrix, triple_form_jump_matrix]
  simp only [addEmptyColumnMultiples, ← Finset.sum_filter, Int.cast_add, Int.cast_sum, Int.cast_mul, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β hβ => ?_
  obtain rfl := (Finset.mem_filter.1 hβ).2
  simp only [ValueContext.val, Finset.sum_mul, ValueContext.row, (hk β).1]
  refine Finset.sum_congr rfl fun I _ => ?_
  simp only [Bool.false_eq_true, ite_false]
  ring

theorem shear_vector_equivariant {top bot : B → σ}
    (hk : ∀ β, IndexIntegrality.int (top β) = false ∧ IndexIntegrality.int (bot β) = true) (c : B → K.C → ℤ)
    (e : B → A.CoordPolynomial) : IsRowFormPullback (addEmptyColumnMultiples top bot c) (addRowsWithCoefficients top bot e (K.indexedBlockRow σ))
      (addRowsWithCoefficients top bot (fun β => e β + K.val (c β)) (K.indexedBlockRow σ)) := by
  refine ⟨shear_vector_right_invertible (top_ne_bot_of_int_flags hk) c, fun α v => ?_⟩
  have hb : ∀ (β : B) (u : σ × K.C → ℤ), tripleForm (K.indexedBlockRow σ) (bot β) u = u (bot β, ∅) :=
    fun β u => triple_form_jump_of_int K (hk β).2 u
  have hs : ∀ β, addEmptyColumnMultiples top bot c v (bot β, ∅) = v (bot β, ∅) := fun β =>
    shear_vector_apply_of_ne_top top bot c v fun β' => top_ne_bot_of_int_flags hk β' β
  rw [triple_form_shear_matrix, triple_form_shear_matrix, triple_form_jump_shear_vector K hk]
  simp only [hb, hs, add_mul, Finset.sum_add_distrib]
  ring

omit [DecidableEq σ] [IndexIntegrality σ] in
theorem frame_of_coeff_independent {𝒜 : Type} (P : A.pairConsistencyIndicator) (w : σ → 𝒜 → A.CoordPolynomial)
    (h : ∀ g : σ → AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure P.1,
      (∀ l, ∑ α, g α * (P.2 (w α l)).coeff 0 = 0) → ∀ α, g α = 0) :
    IsFrameAtPrime P w := by
  refine Fintype.linearIndependent_iff.2 fun g hg => h g fun l => ?_
  simpa using congrFun hg l

theorem compatible_row_add_of_int_flags {σ : Type} [Finite σ] [DecidableEq σ] [IndexIntegrality σ] {top bot : B → σ}
    (hk : ∀ β, IndexIntegrality.int (top β) = false ∧ IndexIntegrality.int (bot β) = true) (e : B → A.CoordPolynomial) (P : A.pairConsistencyIndicator) :
    IsFrameAtPrime P (addRowsWithCoefficients top bot e (K.indexedBlockRow σ)) := by
  have hbot : ∀ (β : B) (γ : σ), IndexIntegrality.int γ = false → bot β ≠ γ := fun β γ hγ e' => by
    have h := (hk β).2
    rw [e', hγ] at h
    exact Bool.noConfusion h
  have htop : ∀ (β : B) (γ : σ), IndexIntegrality.int γ = true → top β ≠ γ := fun β γ hγ e' => by
    have h := (hk β).1
    rw [e', hγ] at h
    exact Bool.noConfusion h
  have := Fintype.ofFinite σ
  refine frame_of_coeff_independent P _ fun g hg => ?_
  have h1 : ∀ γ, IndexIntegrality.int γ = false → g γ = 0 := by
    intro γ hγ
    have := hg (γ, ∅)
    simp only [addRowsWithCoefficients, jump_matrix_empty_column, fun β => (hbot β γ hγ).symm, ite_false,
      mul_zero] at this
    rw [Finset.sum_eq_single γ (fun α _ hα => by simp [Ne.symm hα]) (by simp)] at this
    simpa using this
  intro γ
  cases hγ : IndexIntegrality.int γ
  · exact h1 γ hγ
  have := hg (γ, ∅)
  rw [Finset.sum_eq_single γ] at this
  · simpa [addRowsWithCoefficients, jump_matrix_empty_column, htop _ γ hγ] using this
  · intro α _ hα
    cases hα' : IndexIntegrality.int α
    · simp [h1 α hα']
    · simp [addRowsWithCoefficients, jump_matrix_empty_column, Ne.symm hα, htop _ α hα']
  · simp

theorem jump_matrix_frame_laws : FrameRowFormCompatibility K σ where
  frame P := by
    refine frame_of_coeff_independent P _ fun g hg γ => ?_
    have := hg (γ, ∅)
    rw [Finset.sum_eq_single γ (fun α _ hα => by simp [jump_matrix_empty_column, Ne.symm hα]) (by simp)] at this
    simpa [jump_matrix_empty_column] using this
  comp {τ} _ _ _ f hf hk := by
    refine ⟨⟨fun _ _ => rfl, fun u => ⟨Function.extend (Prod.map f id) u 0,
      Function.extend_comp (hf.prodMap Function.injective_id) u 0⟩⟩, fun β v => ?_⟩
    change tripleForm (K.indexedBlockRow σ) (f β) v = _
    rw [triple_form_jump_matrix, triple_form_jump_matrix, hk]
    rfl
  add α γ u hNonzero hk := by
    refine ⟨⟨fun v v' => ?_, fun w => ⟨hSumEstimate4 (addCoordinateMultiple α γ (-u)) w, ?_⟩⟩, fun β v => ?_⟩
    · funext l
      simp only [hSumEstimate4, addCoordinateMultiple, Function.update_apply, Pi.add_apply]
      split_ifs <;> ring
    · funext ⟨a, I⟩
      by_cases h1 : a = α
      · subst h1
        simp [hSumEstimate4, addCoordinateMultiple, Function.update_apply, hNonzero.symm]
      · simp [hSumEstimate4, addCoordinateMultiple, Function.update_apply, h1]
    · simp only [triple_form_shear_matrix, triple_form_jump_matrix]
      by_cases hβ : β = α
      · subst hβ
        simp only [hk, Finset.filter_true, Finset.univ_unique, PUnit.default_eq_unit,
          Finset.mul_sum, Finset.sum_const, Finset.card_singleton, one_smul, hSumEstimate4, addCoordinateMultiple,
          Function.update_self, Int.cast_add, Int.cast_mul, mul_add, Finset.sum_add_distrib,
          add_right_inj]
        refine Finset.sum_congr rfl fun I _ => ?_
        ring
      · simp [hSumEstimate4, addCoordinateMultiple, hβ, Ne.symm hβ]
  shearMatrix top bot c hsep := by
    refine ⟨fun v => ?_, shear_vector_right_invertible (fun β β' => hsep.2 β β') c, fun hk e => shear_vector_equivariant K hk c e⟩
    rw [shear_vector_comp (fun β β' => hsep.2 β β'), add_neg_cancel, shear_vector_zero]

variable {ι : Type} [Finite ι] [DecidableEq ι] (dep : ι → ℕ)

theorem copy_matrix_eq_shear (z : ι → K.C → ℤ) : shearedCoordinateRows K dep z = addRowsWithCoefficients (fun β : SignedDigitExpansion dep => ((β, false) : IsPlaneNorm dep))
    (fun β => (β, true)) (fun β => K.val (z (ArithmeticCore.G.SignedDigitExpansion.slot β))) (K.indexedBlockRow (IsPlaneNorm dep)) := by
  funext x l
  rcases x with ⟨β, b⟩
  cases b <;> simp [shearedCoordinateRows, ArithmeticCore.G.survives, addRowsWithCoefficients]

theorem mem_and_val_add (c c' : K.C → ℤ) : K.val (c + c') = K.val c + K.val c' := by
  simp [ValueContext.val, add_mul, Finset.sum_add_distrib]

end ShearFrameLaws

open ShearFrameLaws in
theorem shear_frame_laws_holds : auxiliaryStatement := by
  intro A n K
  refine ⟨fun σ _ _ _ => jump_matrix_frame_laws K, fun {ι} _ _ dep z z' => ?_⟩
  have hk : ∀ β : SignedDigitExpansion dep, IndexIntegrality.int (((β, false) : IsPlaneNorm dep)) = false ∧
      IndexIntegrality.int (((β, true) : IsPlaneNorm dep)) = true := fun _ => ⟨rfl, rfl⟩
  have hsep := top_ne_bot_of_int_flags hk
  refine ⟨?_, ?_, fun v => ?_, ?_, fun P => ?_, copy_matrix_eq_shear K dep z⟩
  · funext x l
    rcases x with ⟨β, b⟩
    cases b <;> simp [shearedCoordinateRows, ArithmeticCore.G.survives, ValueContext.val]
  · funext v l
    simp [pairedCoordinateShear, addEmptyColumnMultiples]
  · simp only [pairedCoordinateShear]
    rw [shear_vector_comp hsep]
    have h0 : ((fun β : SignedDigitExpansion dep => z (ArithmeticCore.G.SignedDigitExpansion.slot β)) + fun β => (-z) (ArithmeticCore.G.SignedDigitExpansion.slot β)) = 0 := by
      funext β I
      simp
    rw [h0, shear_vector_zero]
  · have he : (fun β : SignedDigitExpansion dep => K.val ((z' + z) (ArithmeticCore.G.SignedDigitExpansion.slot β))) =
        fun β => K.val (z' (ArithmeticCore.G.SignedDigitExpansion.slot β)) + K.val (z (ArithmeticCore.G.SignedDigitExpansion.slot β)) := by
      funext β
      rw [Pi.add_apply, mem_and_val_add]
    rw [copy_matrix_eq_shear, copy_matrix_eq_shear, he]
    exact shear_vector_equivariant K hk _ _
  · rw [copy_matrix_eq_shear]
    exact compatible_row_add_of_int_flags K hk _ P

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

end

end
