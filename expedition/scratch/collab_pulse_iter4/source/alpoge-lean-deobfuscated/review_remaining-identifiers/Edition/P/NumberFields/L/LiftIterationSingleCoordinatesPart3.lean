/- Reading edition
Proves nonnegativity and budget bounds for scale parameters, monotonicity of lifts in
error and count, and iterates base lifts along single coordinate weights to prove the lift
iteration step.
-/

import P.NumberFields.P.ProofStepStatementRegistryPart2

namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

variable {A : LocalExpansionData} {n : ℕ} (L : LiftParameters A n)

private theorem log_size_nonneg (hU : L.ParameterConditions) : 0 ≤ L.x :=
  le_trans (Nat.cast_nonneg _) hU.size.2.2.2

private theorem J_nonneg (hU : L.ParameterConditions) : 0 ≤ L.J := by
  have hx := log_size_nonneg L hU
  have hH := hU.size.2.2.1
  have hpos : (0 : ℝ) ≤ (L.U : ℝ) ^ 36 := by positivity
  have := mul_nonneg hpos (by linarith : (0 : ℝ) ≤ L.H + L.x)
  linarith [hU.size.1]

private theorem three_log_size_le_budget (hU : L.ParameterConditions) : 3 * L.x ≤ L.J := by
  have hx := log_size_nonneg L hU
  have hH := hU.size.2.2.1
  have hHundredLeU : (100 : ℝ) ≤ L.U := by exact_mod_cast hU.sizes2.1
  have h3 : (3 : ℝ) ≤ (L.U : ℝ) ^ 36 :=
    le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
  have := mul_le_mul_of_nonneg_right h3 (by linarith : (0 : ℝ) ≤ L.H + L.x)
  linarith [hU.size.1]

private theorem kappa_one_nonneg (hU : L.ParameterConditions) : 0 ≤ L.κ₁ := by
  have h := hU.lam.2.1
  have h3 : 0 ≤ (L.S.lam : ℝ) ^ 2 / 3 := by positivity
  have : 0 ≤ (L.S.lam : ℝ) ^ 2 / L.U := by positivity
  unfold LiftParameters.κ₁
  linarith

private theorem transfer_cost_nonneg (hU : L.ParameterConditions) : 0 ≤ L.transferCost := by
  have := J_nonneg L hU
  unfold LiftParameters.transferCost
  positivity

private theorem unit_lift_mono (hB : BasicLiftProperties) (hU : L.ParameterConditions) {z : ℝ} {a : Unit × Fin n → NNReal}
    {D D' : ℝ} {c c' : ℕ} (hD : D ≤ D') (hc : c ≤ c')
    (h : L.Lift (fun _ : Unit => z) (fun _ _ : Unit => (1 : A.CoordPolynomial)) a D c) :
    L.Lift (fun _ : Unit => z) (fun _ _ : Unit => (1 : A.CoordPolynomial)) a D' c' := by
  have hh : 0 ≤ L.h := by
    have := J_nonneg L hU
    unfold LiftParameters.h
    positivity
  have hcast : (c : ℝ) * L.h ≤ (c' : ℝ) * L.h :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hh
  exact (((hB L hU).2 _ _).2 _ _ _ h).1 D' c' (by linarith) hc

private theorem is_frame_unit_one (P : A.pairConsistencyIndicator) : IsFrameAtPrime P fun _ _ : Unit => (1 : A.CoordPolynomial) := by
  unfold IsFrameAtPrime IsFrame2
  rw [linearIndependent_unique_iff]
  intro h
  have := congrFun h ()
  simp at this

private theorem mul_sub_five_add_mul_sub_five_le (K a b a' : ℕ) (hK : 5 ≤ K) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : a + b ≤ a') :
    K * a - 5 + (K * b - 5) + 5 ≤ K * a' - 5 := by
  have h1 : K * a + K * b ≤ K * a' := by rw [← mul_add]; exact Nat.mul_le_mul_left _ h
  have h2 : 5 ≤ K * b := le_trans hK (Nat.le_mul_of_pos_right _ hb)
  have h3 : 5 ≤ K * a := le_trans hK (Nat.le_mul_of_pos_right _ ha)
  omega

private theorem succ_pow_succ_add_pow_le_succ_succ_pow (p j : ℕ) :
    (p + 1) ^ (j + 1) + (p + 1) ^ j ≤ (p + 1 + 1) ^ (j + 1) := by
  have : (p + 1) ^ j ≤ (p + 1 + 1) ^ j := Nat.pow_le_pow_left (by omega) _
  calc (p + 1) ^ (j + 1) + (p + 1) ^ j = (p + 1 + 1) * (p + 1) ^ j := by ring
    _ ≤ (p + 1 + 1) * (p + 1 + 1) ^ j := Nat.mul_le_mul_left _ this
    _ = (p + 1 + 1) ^ (j + 1) := by ring

private theorem six_mul_pow_sub_five_le_six_mul_n_mul_pow (p : ℕ) (j : Fin n) :
    6 * (p + 1) ^ ((j : ℕ) + 1) - 5 ≤ 6 * n * (p + 1) ^ n := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have hj : (p + 1) ^ ((j : ℕ) + 1) ≤ (p + 1) ^ n := Nat.pow_le_pow_right (by omega) j.isLt
  calc 6 * (p + 1) ^ ((j : ℕ) + 1) - 5 ≤ 6 * (p + 1) ^ ((j : ℕ) + 1) := Nat.sub_le _ _
    _ ≤ 6 * (p + 1) ^ n := Nat.mul_le_mul_left _ hj
    _ ≤ 6 * (n * (p + 1) ^ n) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hn)
    _ = 6 * n * (p + 1) ^ n := by ring

private theorem lift_single_of_base_interval (hB : BasicLiftProperties) (hD : SingleCoordHalvingStep) (hU : L.ParameterConditions) (hN : 2 ≤ L.N)
    (p : ℕ) : 6 * n * (p + 1) ^ n ≤ L.U → ∀ (z : ℝ) (j : Fin n), 2 ^ p * (10 * L.x) ≤ z →
    z ≤ 2 * L.J → (∀ z' ∈ LiftParameters.preliminary_hypotheses L.x p z, L.Base z') →
    L.Lift (fun _ : Unit => z) (fun _ _ : Unit => (1 : A.CoordPolynomial)) (Pi.single ((), j) 1)
      (((j : ℕ) + 1) * L.κ₁ * z) (6 * (p + 1) ^ ((j : ℕ) + 1) - 5) := by
  have hx := log_size_nonneg L hU
  have hκ := kappa_one_nonneg L hU
  induction p with
  | zero =>
    intro _ z j hz _ hzBound10
    have hz' : 10 * L.x ≤ z := by simpa using hz
    have hmem : z ∈ LiftParameters.preliminary_hypotheses L.x 0 z := by simp [LiftParameters.preliminary_hypotheses]
    have hb := (hB L hU).1 z (by linarith) (hzBound10 z hmem) j
    rw [show 6 * (0 + 1) ^ ((j : ℕ) + 1) - 5 = 1 by simp]
    exact unit_lift_mono L hB hU (mul_nonneg (mul_nonneg (by positivity) hκ) (by linarith)) le_rfl hb
  | succ p ih =>
    intro hp z j hz hzJ hzBound10
    have hp' : 6 * n * (p + 1) ^ n ≤ L.U :=
      le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) hp
    have hUEstimate := three_log_size_le_budget L hU
    have hOneLeTwoPow : (1 : ℝ) ≤ 2 ^ p := one_le_pow₀ (by norm_num)
    have hq : 10 * L.x ≤ 2 ^ p * (10 * L.x) := le_mul_of_one_le_left (by linarith) hOneLeTwoPow
    have hz2 : 2 ^ p * (10 * L.x) ≤ z / 2 := by rw [pow_succ] at hz; linarith
    have hm : ((LiftParameters.floorExpHalf z : ℕ) : ℝ) ≤ Real.exp (z / 2) :=
      Nat.floor_le (Real.exp_pos _).le
    have hLogLeHalf : Real.log (LiftParameters.floorExpHalf z) ≤ z / 2 := by
      rcases Nat.eq_zero_or_pos (LiftParameters.floorExpHalf z) with h | h
      · rw [h, Nat.cast_zero, Real.log_zero]; linarith
      · calc Real.log (LiftParameters.floorExpHalf z) ≤ Real.log (Real.exp (z / 2)) :=
            Real.log_le_log (by exact_mod_cast h) hm
          _ = z / 2 := Real.log_exp _
    have hLogNonneg : 0 ≤ Real.log (LiftParameters.floorExpHalf z) := Real.log_natCast_nonneg _
    have ih₁ := ih hp' (z / 2 + 3 * L.x) j (by linarith) (by linarith) fun z' hz' =>
      hzBound10 z' (by simp only [LiftParameters.preliminary_hypotheses, Finset.mem_union]; exact Or.inl hz')
    have ih₂ : ∀ i : Fin n, (i : ℕ) + 1 = j →
        L.Lift (fun _ : Unit => z - Real.log (LiftParameters.floorExpHalf z)) (fun _ _ : Unit => (1 : A.CoordPolynomial))
          (Pi.single ((), i) 1) (((i : ℕ) + 1) * L.κ₁ * (z - Real.log (LiftParameters.floorExpHalf z)))
          (6 * (p + 1) ^ (j : ℕ) - 5) := by
      intro i hi
      have := ih hp' (z - Real.log (LiftParameters.floorExpHalf z)) i (by linarith) (by linarith)
        fun z' hz' =>
          hzBound10 z' (by simp only [LiftParameters.preliminary_hypotheses, Finset.mem_union]; exact Or.inr hz')
      rwa [hi] at this
    have hPowEstimate := mul_sub_five_add_mul_sub_five_le 6 _ _ _ (by omega)
      (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ (by omega)) (succ_pow_succ_add_pow_le_succ_succ_pow p j)
    have hUc := le_trans (six_mul_pow_sub_five_le_six_mul_n_mul_pow (p + 1) j) hp
    have hd := hD L hU z j _ _ hN (by linarith) hzJ (le_trans hPowEstimate hUc) ih₁ ih₂
    exact unit_lift_mono L hB hU le_rfl hPowEstimate hd

private theorem weight_vector_zero : orderIndicator (n := n) (fun _ : Unit => (0 : ℕ)) = 0 := by
  funext q
  simp [orderIndicator]

private theorem weight_vector_succ_eq_single (k : ℕ) (hk : k < n) :
    orderIndicator (n := n) (fun _ : Unit => k + 1) = Pi.single ((), (⟨k, hk⟩ : Fin n)) 1 := by
  funext q
  rcases q with ⟨u, i⟩
  simp [orderIndicator, Pi.single_apply, Fin.ext_iff]

theorem lift_iteration_step : liftIterationStep := by
  intro hB hD A n L hU p z hN hp hz hzJ hzBound10 j hj
  have hx := log_size_nonneg L hU
  have hUBound := J_nonneg L hU
  have hzNonneg : 0 ≤ z := le_trans (by positivity) hz
  have hUAux := transfer_cost_nonneg L hU
  unfold LiftParameters.AbcCriteria
  rcases Nat.eq_zero_or_pos j with rfl | hjNonneg
  · rw [weight_vector_zero]
    have h0 := ((hB L hU).2 (fun _ : Unit => z) (fun _ _ : Unit => (1 : A.CoordPolynomial))).1
      fun P => is_frame_unit_one P
    refine unit_lift_mono L hB hU ?_ (Nat.zero_le _) h0
    push_cast
    have : (0 : ℝ) ≤ ((6 * n * (p + 1) ^ n : ℕ) : ℝ) * L.transferCost := by positivity
    push_cast at this
    linarith
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have hk : k < n := by omega
    rw [weight_vector_succ_eq_single k hk]
    have h := lift_single_of_base_interval L hB hD hU hN p hp z ⟨k, hk⟩ hz hzJ hzBound10
    refine unit_lift_mono L hB hU ?_ (six_mul_pow_sub_five_le_six_mul_n_mul_pow p ⟨k, hk⟩) h
    have hkAddOneLeN : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
    have hTwoMulNLe : 2 * n ≤ 6 * n * (p + 1) ^ n :=
      calc 2 * n ≤ 6 * n * 1 := by omega
        _ ≤ 6 * n * (p + 1) ^ n := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by omega))
    have hC : (2 * n : ℝ) ≤ ((6 * n * (p + 1) ^ n : ℕ) : ℝ) := by exact_mod_cast hTwoMulNLe
    have key : ((k : ℝ) + 1) * z ≤ ((6 * n * (p + 1) ^ n : ℕ) : ℝ) * L.J :=
      calc ((k : ℝ) + 1) * z ≤ n * (2 * L.J) := mul_le_mul hkAddOneLeN hzJ hzNonneg (Nat.cast_nonneg _)
        _ = (2 * n) * L.J := by ring
        _ ≤ ((6 * n * (p + 1) ^ n : ℕ) : ℝ) * L.J := mul_le_mul_of_nonneg_right hC hUBound
    have hl : 0 ≤ (L.S.lam : ℝ) ^ 2 / L.U := by positivity
    have hKeyMulLe := mul_le_mul_of_nonneg_right key hl
    have e1 : (((⟨k, hk⟩ : Fin n) : ℕ) + 1 : ℝ) * L.κ₁ * z =
        L.S.κ * (((k + 1 : ℕ) : ℝ) * z) + ((k : ℝ) + 1) * z * ((L.S.lam : ℝ) ^ 2 / L.U) := by
      unfold LiftParameters.κ₁
      push_cast
      ring
    have e2 : ((6 * n * (p + 1) ^ n : ℕ) : ℝ) * L.transferCost =
        ((6 * n * (p + 1) ^ n : ℕ) : ℝ) * L.J * ((L.S.lam : ℝ) ^ 2 / L.U) := by
      unfold LiftParameters.transferCost
      ring
    rw [e1, e2]
    linarith

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
