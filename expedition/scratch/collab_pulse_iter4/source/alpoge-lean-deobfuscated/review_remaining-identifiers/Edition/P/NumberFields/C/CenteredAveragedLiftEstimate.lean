/- Reading edition
Verifies the averaged lift parameter condition at 8U⁵ and combines pointwise, movement and
slope estimates to obtain the centered lift estimate.
-/

import P.NumberFields.P.ProofStepStatementRegistryCopy
import P.NumberFields.A.AveragedLiftDistanceBound

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone CompleteCATZeroSpace ArithmeticCore.NumberFields.SlopeEstimates.AveragedLift
open ArithmeticCore.E (IntegerObservable JointLawApproximation IsAdapted renameFamily2 ModApprox)
open ArithmeticCore.E.InfiniteDepthScaling (map_mem2)

set_option maxHeartbeats 1000000 in
theorem averaged_lift_params_eight_mul_pow_five {A : LocalExpansionData} {n : ℕ} {L : LiftParameters A n} (h : L.ParameterConditions) :
    AveragedLift.ParameterConditions L (8 * L.U ^ 5) := by
  obtain ⟨⟨u, -, hUSpec⟩, ⟨lam, k₁, k₂⟩, ⟨low, -, tr, pm⟩, hLowAux, ⟨-, l₂, l₃, l₄⟩, ⟨-, -, pr, logP2, -, -⟩,
      ⟨sz, -, H1, x⟩, -, -⟩ := h
  have U : (100 : ℝ) ≤ L.U := by exact_mod_cast u
  have hOneLeU : (1 : ℝ) ≤ L.U := by linarith
  have hHundredMulPowLe : ∀ {i j : ℕ}, i < j → 100 * (L.U : ℝ) ^ i ≤ (L.U : ℝ) ^ j := fun {i j} hij =>
    (mul_le_mul_of_nonneg_right U (by positivity)).trans
        ((pow_succ' _ _).symm.trans_le (pow_le_pow_right₀ hOneLeU hij))
  have one : ∀ i : ℕ, (1 : ℝ) ≤ (L.U : ℝ) ^ i := fun i => one_le_pow₀ hOneLeU
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 8 * L.U ^ 5 + 2 := ⟨_, rfl⟩
  have em : (m : ℝ) = 8 * (L.U : ℝ) ^ 5 + 2 := by rw [hm]; push_cast; ring
  have eK : ((8 * L.U ^ 5 : ℕ) : ℝ) = 8 * (L.U : ℝ) ^ 5 := by push_cast; ring
  have hTwoMAddOneLeUPowSix : 2 * (m : ℝ) + 1 ≤ (L.U : ℝ) ^ 6 := by linarith [hHundredMulPowLe (show 5 < 6 by norm_num), one 5]
  have m0 : (2 : ℝ) ≤ m := by linarith [one 5]
  have mU : ∀ {i : ℕ}, 6 ≤ i → m ≤ L.U ^ i := fun hi => by
    exact_mod_cast (show (m : ℝ) ≤ _ by linarith).trans (hTwoMAddOneLeUPowSix.trans (pow_le_pow_right₀ hOneLeU hi))
  have hLamPos25 : (0 : ℝ) < L.S.lam := by linarith [one 30]
  have hOneLeLam : (1 : ℝ) ≤ L.S.lam := by linarith [one 30]
  have J : (L.U : ℝ) ^ 36 ≤ L.J := le_trans
      (le_mul_of_one_le_right (by positivity) (by linarith)) sz
  have hOneLeJ : 1 ≤ L.J := (one 36).trans J
  have hMRhoLeWidth : m * L.ρ ≤ L.S.depth5 := (Nat.mul_le_mul_right _ (mU (by norm_num))).trans low
  have hMRhoLeWidthReal : (m : ℝ) * L.ρ ≤ L.S.depth5 := by exact_mod_cast hMRhoLeWidth
  have hFourLeRho : (4 : ℝ) ≤ L.ρ := le_trans (by nlinarith [hHundredMulPowLe (show 0 < 9 by norm_num)]) (Nat.le_ceil _)
  have hOneLeWidth : (1 : ℝ) ≤ L.S.depth5 := by exact_mod_cast L.S.one_le
  have c0 := L.S.additionLawsExistIff.nonneg
  have sq : ((m : ℝ) * L.ρ) ^ 2 ≤ (L.S.depth5 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hMRhoLeWidthReal 2
  have term : ∀ {a : ℝ} {i : ℕ}, 0 ≤ a → a ≤ (L.U : ℝ) ^ i * L.S.depth5 →
      L.S.c₀ * ((m : ℝ) * L.ρ) ^ 2 * a ≤
      (L.U : ℝ) ^ i * (L.S.c₀ * (L.S.depth5 : ℝ) ^ 3) := fun {a i} a0 ha =>
    (mul_le_mul (mul_le_mul_of_nonneg_left sq c0) ha a0 (by positivity)).trans_eq (by ring)
  have hCoeffMulWidthCubeNonneg : 0 ≤ L.S.c₀ * (L.S.depth5 : ℝ) ^ 3 := by positivity
  have hLogBounds : ∀ {a : ℝ}, 1 ≤ a → 0 ≤ Real.log a ∧ Real.log a ≤ a := fun ha =>
    ⟨Real.log_nonneg ha, Real.log_le_self (zero_le_one.trans ha)⟩
  have hOneLeMRho : (1 : ℝ) ≤ m * L.ρ := by nlinarith
  have hJLeH : L.J ≤ L.h := by
    rw [LiftParameters.h, le_div_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right (by nlinarith [pow_le_pow_right₀ hOneLeU (show 3 ≤ 30 by norm_num)])
        (by linarith)
  have top : L.top = (L.U : ℝ) ^ 4 * L.h := by rw [LiftParameters.top, LiftParameters.h]; field_simp
  have hMuOneNonneg : 0 ≤ L.μ₁ := le_trans (by positivity) l₃
  obtain ⟨ε, hε⟩ : ∃ ε, ε = L.ε := ⟨_, rfl⟩
  have hLamEqPowMulEps : (L.S.lam : ℝ) = (L.U : ℝ) ^ 5 * ε := by rw [hε, LiftParameters.ε]; field_simp
  have hPowLeEps : (L.U : ℝ) ^ 25 ≤ ε := le_of_mul_le_mul_left (by rw [← hLamEqPowMulEps, ← pow_add]; exact lam)
      (pow_pos (by linarith) 5)
  have ε0 : 0 < ε := by linarith [one 25]
  refine ⟨⟨hm ▸ hMRhoLeWidth, ?_, ?_, by exact_mod_cast hFourLeRho⟩, ?_, ⟨by linarith, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, hMuOneNonneg⟩,
      ⟨hε ▸ ε0, ?_, ?_⟩, ?_⟩
  · exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 (hm ▸ mU (by norm_num))) pm
  · have e := Real.pow_div_factorial_le_exp L.U (by positivity) 10
    rw [← hm]
    refine le_trans ?_ (e.trans (Real.exp_le_exp.2 x))
    norm_num [Nat.factorial]
    linarith [hHundredMulPowLe (show 6 < 7 by norm_num), hHundredMulPowLe (show 7 < 8 by norm_num), hHundredMulPowLe (show 8 < 9 by norm_num),
        hHundredMulPowLe (show 9 < 10 by norm_num)]
  · have p₁ : 2 * L.N * Real.exp (n * L.S.logP2 - L.x) ≤ L.π := le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith [hHundredMulPowLe (show 0 < 20 by norm_num)]) (Nat.cast_nonneg _))
          (Real.exp_pos _).le) pr
    exact ⟨p₁, le_trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (by linarith [mul_nonneg (Nat.cast_nonneg n) logP2]))
      (by positivity)) p₁⟩
  · rw [top]
    nlinarith [hHundredMulPowLe (show 1 < 4 by norm_num)]
  · rw [← hm, evaluationError]
    have t₁ := term (a := m * Real.log (2 * m)) (i := 12)
        (mul_nonneg (by linarith) (hLogBounds (by linarith)).1) (by
      refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hOneLeWidth)
      rw [show 12 = 6 + 6 from rfl, pow_add]
      exact mul_le_mul (by linarith) ((hLogBounds (by linarith)).2.trans (by linarith)) (hLogBounds (by linarith)).1
          (by positivity))
    have t₂ := term (a := Real.log (2 * m * L.ρ)) (i := 12) (hLogBounds (by linarith)).1
        ((hLogBounds (by linarith)).2.trans (by
      rw [mul_assoc]
      exact mul_le_mul (by linarith [hHundredMulPowLe (show 0 < 12 by norm_num)]) hMRhoLeWidthReal (by positivity)
          (by positivity)))
    have t₃ := mul_le_mul_of_nonneg_right (hHundredMulPowLe (show 18 < 60 by norm_num)) hCoeffMulWidthCubeNonneg
    calc _ ≤ (L.U : ℝ) ^ 6 * (2 * ((L.U : ℝ) ^ 12 * (L.S.c₀ * (L.S.depth5 : ℝ) ^ 3))) := by
          refine (mul_le_mul_of_nonneg_left
              (show _ ≤ 2 * ((L.U : ℝ) ^ 12 * (L.S.c₀ * (L.S.depth5 : ℝ) ^ 3)) by linarith)
            (by linarith)).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      _ = 2 * ((L.U : ℝ) ^ 18 * (L.S.c₀ * (L.S.depth5 : ℝ) ^ 3)) := by ring
      _ ≤ L.h := by linarith
  · rw [← hm, boxErrorTerm, eK]
    have one' : (1 : ℝ) ≤ 2 * m * (m * L.ρ) := one_le_mul_of_one_le_of_one_le (by linarith) hOneLeMRho
    have t := term (i := 60) (hLogBounds one').1 ((hLogBounds one').2.trans (mul_le_mul
      (by linarith [pow_le_pow_right₀ hOneLeU (show 6 ≤ 60 by norm_num)]) hMRhoLeWidthReal (by positivity)
          (by positivity)))
    have hT : L.J ≤ L.top := hJLeH.trans (top ▸ le_mul_of_one_le_left (by linarith) (one 4))
    have := mul_le_mul_of_nonneg_right (show 2 + 8 * (L.U : ℝ) ^ 5 / 2 + 1 ≤ (L.U : ℝ) ^ 14 by
      linarith [hHundredMulPowLe (show 5 < 14 by norm_num), one 5]) (show 0 ≤ L.top by linarith)
    linarith
  · rw [← hm]
    have hTopDivEtaNonneg : 0 ≤ (L.U : ℝ) ^ 14 * L.top / L.S.η := div_nonneg (mul_nonneg (by positivity)
      (top ▸ mul_nonneg (by positivity) (by linarith))) L.S.inv_sq_pos.le
    have a₁ := mul_le_mul_of_nonneg_right hMRhoLeWidthReal hTopDivEtaNonneg
    have a₂ : 100 * (m * L.J) ≤ (L.U : ℝ) ^ 15 * L.J ^ 2 := by
      rw [← mul_assoc]
      exact mul_le_mul (by linarith [hHundredMulPowLe (show 6 < 15 by norm_num)]) (by nlinarith) (by linarith)
          (by positivity)
    rw [mul_div_assoc] at l₂ ⊢
    linarith
  · rw [← hm]
    linarith [pow_le_pow_right₀ hOneLeU (show 6 ≤ 36 by norm_num)]
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by nlinarith) hMuOneNonneg) l₄
  · rw [← hm]
    exact le_trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by linarith) L.S.inv_sq_pos.le)) tr
  · have s : √(2 * L.S.κ) ≤ L.S.lam := Real.sqrt_le_iff.2 ⟨hLamPos25.le, by nlinarith⟩
    rw [eK, ← hε]
    linarith [pow_le_pow_right₀ hOneLeU (show 6 ≤ 30 by norm_num)]
  · intro r e hLowerPos e0 he r₁ r₂
    rw [eK, LiftParameters.κ₁, ← hε] at *
    have hNLeU : (n : ℝ) ≤ L.U := by exact_mod_cast (show n ≤ L.U by omega)
    have lo : L.S.lam / 2 ≤ r := (pow_le_pow_iff_left₀ (by positivity) hLowerPos two_ne_zero).1
        (by nlinarith)
    have hi : r ≤ (L.U : ℝ) ^ 7 * ε := by
      refine (pow_le_pow_iff_left₀ hLowerPos (by positivity) two_ne_zero).1 (r₂.trans ?_)
      calc _ ≤ (L.U : ℝ) ^ 2 * (L.S.lam : ℝ) ^ 2 * (L.U : ℝ) ^ 2 := mul_le_mul_of_nonneg_right
            (mul_le_mul (by nlinarith) (by nlinarith) L.S.kappa_nonneg3 (by positivity)) (by positivity)
        _ = _ := by rw [hLamEqPowMulEps]; ring
    have q : (L.S.lam : ℝ) ^ 2 / L.U = (L.U : ℝ) ^ 9 * ε ^ 2 := by rw [hLamEqPowMulEps]; field_simp
    have q' : (L.S.lam : ℝ) ^ 2 = (L.U : ℝ) ^ 10 * ε ^ 2 := by rw [hLamEqPowMulEps]; ring
    have hEpsLeUMulEps : ε ≤ L.U * ε := le_mul_of_one_le_left ε0.le hOneLeU
    have b₁ : 8 * (L.U : ℝ) ^ 5 * e ^ 2 ≤ 8 * ((L.U : ℝ) ^ 7 * ε ^ 2) :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ e0 he 2) (by positivity)).trans_eq (by ring)
    have b₂ : r * (4 * e + 4 * (8 * (L.U : ℝ) ^ 5 + 2) + 1) ≤ 5 * ((L.U : ℝ) ^ 8 * ε ^ 2) :=
      (mul_le_mul hi (show _ ≤ 5 * (L.U * ε) by linarith [hHundredMulPowLe (show 5 < 25 by norm_num), one 5])
          (by positivity)
        (by positivity)).trans_eq (by ring)
    have b₃ : (e + ε / 2) * L.S.lam ≤ 2 * ((L.U : ℝ) ^ 6 * ε ^ 2) :=
      (mul_le_mul_of_nonneg_right (show _ ≤ 2 * (L.U * ε) by linarith) hLamPos25.le).trans_eq
          (by rw [hLamEqPowMulEps]; ring)
    have w : ∀ {i j : ℕ}, i < j → 100 * ((L.U : ℝ) ^ i * ε ^ 2) ≤ (L.U : ℝ) ^ j * ε ^ 2 :=
        fun hij =>
      (mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right (hHundredMulPowLe hij) (sq_nonneg ε))
    have hSixLtNine := w (show 6 < 9 by norm_num)
    have hSevenLtNine := w (show 7 < 9 by norm_num)
    have hEightLtNine := w (show 8 < 9 by norm_num)
    have hNineLtTen := w (show 9 < 10 by norm_num)
    have hUPowMulEpsSqNonneg : 0 ≤ (L.U : ℝ) ^ 9 * ε ^ 2 := by positivity
    have v := mul_le_mul_of_nonneg_right (hHundredMulPowLe (show 1 < 5 by norm_num)) ε0.le
    rw [pow_one, mul_assoc] at v
    exact ⟨hLamPos25, lo, by linarith, by linarith, by linarith⟩

theorem centered_lift_estimate : CenteredLiftEstimateReduction := by
  intro primeDensityFilter house point move hBoxOfIntervalBounds hSlopeIntermediate cellsFromWires finish A n L hN 𝒜 _ _ z z' w j u D c ok hHeightGap u0 hu
      lift Z hCoordFamily
  have zero : (fun b => cond b (Sum.elim 0 w) (Sum.elim w 0) : Bool → 𝒜 ⊕ 𝒜 → A.CoordPolynomial) = shearedRowWeights w 0 := by
    funext b l
    cases b <;> cases l <;> simp [shearedRowWeights]
  rw [zero] at lift
  obtain ⟨y, ⟨fin, hLiftSpec, hD⟩, rep⟩ := lift Z hCoordFamily
  obtain ⟨K, un⟩ : ∃ K, AveragedLift.ParameterConditions L K := ⟨_, averaged_lift_params_eight_mul_pow_five hN⟩
  have M := primeDensityFilter L.S
  have card : (Fintype.card (𝒜 ⊕ 𝒜) : ℝ) ≤ L.N := by exact_mod_cast ok.card
  have hCLe : (c : ℝ) ≤ L.U := by exact_mod_cast ok.left_independent_input_proof
  have hNProp := hN.piBound2.1
  have K0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hBoxAtPi : L.S.StructuralData Z L.π := fun P hP => ((hBoxOfIntervalBounds Z _ L.x hCoordFamily).1 L.S ok.hundred_le_lam P hP).imp fun E h =>
      ⟨h.1, h.2.trans
    ((mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le).trans un.piBound2.1)⟩
  obtain ⟨N, hNEqNegSucc⟩ : ∃ N : Fin (K + 2) → ℤ, ∀ v : Fin (K + 2), N v = -(((v : ℕ) : ℤ) + 1) :=
      ⟨_, fun _ => rfl⟩
  have neg : ∀ v, N v < 0 := fun v => by rw [hNEqNegSucc]; omega
  have le : ∀ v, |N v| ≤ (K + 2 : ℕ) := fun v => by
    have := v.2
    rw [abs_of_neg (neg v), hNEqNegSucc]
    omega
  have hShiftExists : ∀ v, ∃ g : finiteRenamingGroup, IsAdapted (renameFamily2 g Z) (map_mem2 (fun x => x + shift (N v) x) Z) L.π := fun v => by
    refine ((hBoxOfIntervalBounds Z _ L.x hCoordFamily).2 (Set.range Sum.inl) (shift (N v)) ?_ ?_ ?_).imp fun g h =>
        le_trans h
      ((mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le).trans un.piBound2.2)
    · rintro (α | α) x x' h
      · exact congrArg (N v * ·) (h (.inr α) (by simp))
      · rfl
    · rintro x (α | α) h
      · simp at h
      · rfl
    · rintro x hx (α | α)
      · have h₁ : |(N v : ℝ)| ≤ Real.exp L.x := le_trans (by exact_mod_cast le v) un.range.2.2.1
        simp only [shift, Sum.elim_inl, Int.cast_mul, abs_mul]
        refine (mul_le_mul h₁ (hx (.inr α)) (abs_nonneg _) (Real.exp_pos _).le).trans ?_
        rw [← Real.exp_add, Real.exp_le_exp, Sum.elim_inr]
        linarith [hHeightGap α]
      · simpa [shift] using (Real.exp_pos _).le
  choose g off using hShiftExists
  have hExistsNearSmul : ∀ v : Fin (K + 2), ∃ y', A.AdmissibleData L.ρ (exists_rounded_average v * A.D y) y' ∧ dist y' (exists_rounded_average v • y) ≤
      2 := fun v => by
    unfold exists_rounded_average
    split_ifs
    · exact ⟨y, ⟨fin, hLiftSpec, by simp⟩, by simp⟩
    · obtain ⟨y', f, l, d, hYPrimeSpec⟩ := A.exists_scaled_step_approx fin hLiftSpec.bounded2 2⁻¹
      refine ⟨y', ⟨f, l.mono (Nat.succ_le_of_lt
          (Nat.lt_of_le_of_lt (Nat.ceil_le.2 ?_) (Nat.sub_one_lt (n := L.ρ) ?_))), d⟩, hYPrimeSpec⟩
      · have : (4 : ℝ) ≤ L.ρ := by exact_mod_cast un.range.2.2.2
        rw [Nat.cast_sub (by have := un.range.2.2.2; omega)]
        push_cast
        linarith
      · have := un.range.2.2.2
        omega
  choose p obj hYPrimeSpec using hExistsNearSmul
  obtain ⟨C⟩ := L.S.additionLawsExistIff.saturated_of_lift_base.exists_of_lt_card (K + 2) L.ρ (K + 2) N (fun v => g v • p v)
    (fun v v' h => Fin.ext (by rw [hNEqNegSucc, hNEqNegSucc] at h; omega)) le (by omega)
    fun v => ⟨(obj v).1.modularAction _, FiltrationApproximation.isIntegerStep_actOn (obj v).2.1 _⟩
  have hSumD : ∑ v, A.D (g v • p v) ≤ (2 + K / 2) * (D + c * L.h) := by
    refine (Finset.sum_le_sum fun v _ => (A.D_modularAction (g v) (obj v).1).trans_le (obj v).2.2).trans ?_
    rw [← Finset.sum_mul, sum_weights_eq_two_add_half]
    exact mul_le_mul_of_nonneg_left hD (by positivity)
  have ne : ∀ v, (u : A.CoordPolynomial) ≠ N v := fun v h => by
    have : (u : ℤ) = N v := by exact_mod_cast h
    have := neg v
    omega
  have u1 : (0 : ℝ) < u := by exact_mod_cast u0
  have hHouse : HeightElimination.logHouse (u : A.CoordPolynomial) ≤ L.J := by
    have := (house (0 : A.CoordPolynomial) 0).2.2.2.2.2.2.1 u L.J ((Real.log_natCast_nonneg u).trans hu)
      (by simpa using (Real.log_le_iff_le_exp u1).1 hu)
    rwa [Int.cast_natCast] at this
  have ch := mul_le_mul_of_nonneg_right hCLe un.height.1
  have red := hSlopeIntermediate L.S C u _ (2 * L.J) ne un.range.2.1
      (le_trans (add_le_add (hSumD.trans (mul_le_mul_of_nonneg_left
    (show _ ≤ L.top by linarith [ok.ht, un.height.2.1]) (by positivity))) le_rfl) un.height.2.2.2)
        (by linarith [un.levelBounds3.2.1])
  have good := M.mono (M.and rep red) (m' := ((c + 1 : ℕ) : ℝ) * L.μ₁)
      (by rw [Nat.cast_succ c]; linarith [un.levelBounds3.1]) fun _ _ h => h
  have hAdjacentLevelEstimate : ∀ P ∈ L.S.W, L.S.IsFrameApproximationAtPrime P Z (shearedRowWeights w 0) (adjacentLevelWeights j) y (c * L.ε)
      (100 * L.π) → ∀ E,
      ModApprox ((P.1 : ℕ) ^ n) Z E (90 * L.π) →
      (∀ v, dist (A.reduceFiltration P (g v • y)) (L.S.point2 (shearedRowWeights w (N v)) (adjacentLevelWeights j) P E) ≤ c * L.ε) ∧
      ∀ v, dist (A.reduceFiltration P (g v • p v)) (exists_rounded_average v • A.reduceFiltration P (g v • y)) ≤ 2 := fun P hP h E hE =>
    ⟨fun v => ((move L.S P Z _ _ y _ _ hP h).carry Z _ _ (g v) _ hCoordFamily.1 (off v)
        (shift_relates_planeHeight w (N v))).2 E
      ⟨hE.1, hE.2.trans (by linarith)⟩, fun v => by
      rw [← LocalExpansionData.reduce_smul, show (exists_rounded_average v • g v • y : A.M.F) =
          g v • exists_rounded_average v • y from (A.toEquivariantModel.actOn_smul _ _ _).symm]
      refine ((LocalExpansionData.lipschitz_reduce P).dist_le_mul _ _).trans ?_
      rw [NNReal.coe_one, one_mul, _root_.dist_smul]
      exact hYPrimeSpec v⟩
  have frames : ∀ P ∈ L.S.W, IsFrameAtPrime P (shearedRowWeights w 0) → ∀ t, IsFrameAtPrime P (shearedRowWeights w t) :=
      fun P hP f t => by
    obtain ⟨E, hE⟩ := hBoxAtPi P hP
    have := ((point L.S P _ E hP f hE.1).shearMatrix (fun _ : Unit => false) (fun _ => true) (fun _ => t)
      ⟨fun _ _ _ => rfl, by simp⟩).1
    rwa [show addRowsWithCoefficients (fun _ : Unit => false) (fun _ => true) (fun _ => t) (shearedRowWeights w 0) = shearedRowWeights w t by
      funext b l; cases b <;> cases l <;> simp [shearedRowWeights, addRowsWithCoefficients]] at this
  obtain ⟨k, hk⟩ : ∃ k : ℝ≥0, k = ∑ v : Fin (K + 2), exists_rounded_average v := ⟨_, rfl⟩
  have hK : (k : ℝ) = 2 + K / 2 := by rw [hk, NNReal.coe_sum, sum_weights_eq_two_add_half]
  have hPointwiseEstimate4 : ∀ P ∈ L.S.W, L.S.IsFrameApproximationAtPrime P Z (shearedRowWeights w 0) (adjacentLevelWeights j) y (c * L.ε) (100 * L.π) ∧
      Function.Injective (fun v => (N v : ZMod P.1)) ∧ (∀ v, IsUnit (P.2 u - (N v : ResidueClosureWittVectors P.1))) ∧
          dist (A.reduceFiltration P (C.eval2 u))
        (perfectFieldFiltration P.1 (fun v => residueProjectivePoint (N v : ZMod P.1)) (fun v => A.reduceFiltration P (g v • p v))
                 (wittResiduePoint (P.2 u))) ≤ 1 → ∀ E, ModApprox ((P.1 : ℕ) ^ n) Z E (90 * L.π) →
      dist (A.reduceFiltration P (C.eval2 u)) (k • L.S.point2 (shearedRowWeights w u) (adjacentLevelWeights j) P E) ≤
          k * (c * L.ε + L.ε / 2) :=
    fun P hP h E hE => by
      have := dist_averaged_lift_le (x := A.reduceFiltration P (C.eval2 u)) (s := (u : A.CoordPolynomial)) hP hE.1 h.1.1 h.2.1 h.2.2.1
        (hAdjacentLevelEstimate P hP h.1 E hE).1 (hAdjacentLevelEstimate P hP h.1 E hE).2 h.2.2.2
      rw [hK, hk]
      linarith [un.hPointwiseEstimate4.2.2]
  have height : A.D (C.eval2 u) ≤ k * (D + L.κ₁ * Real.log u + (c + 1 : ℕ) * L.h) := by
    obtain ⟨P, hP, h, inj, unit, hx⟩ := M.exists_of_lt_card good
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by push_cast; linarith) un.levelBounds3.2.2.2)
          un.levelBounds3.2.2.1)
    obtain ⟨E, hEBound⟩ := hBoxAtPi P hP
    have hE : ModApprox ((P.1 : ℕ) ^ n) Z E (90 * L.π) := ⟨hEBound.1, hEBound.2.trans (by linarith)⟩
    have hx := hx.trans un.hPointwiseEstimate4.2.1
    have hm : AuxiliaryTheory.mass2 (A.M.Sub Unit) = 1 := A.mass2
    have e0 : 0 ≤ c * L.ε := mul_nonneg (Nat.cast_nonneg _) un.hPointwiseEstimate4.1.le
    have hLevelAux := weighted_bound_adjacent_bounds j L.S
    obtain ⟨hLamPos25, lo, small, G₁, G₂⟩ := un.auxiliary_structure_of_components (weightDist L.S (adjacentLevelWeights j) 0) _ (Real.sqrt_nonneg _) e0
        (mul_le_mul_of_nonneg_right hCLe un.hPointwiseEstimate4.1.le)
      hLevelAux.1 (hLevelAux.2.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) ok.sum 2)
        (mul_nonneg (Nat.cast_nonneg _) L.S.kappa_nonneg3)))
    have hr := fun t => ((point L.S P _ E hP (frames P hP h.1 t) hE.1).metric (adjacentLevelWeights j)
        (adjacentLevelWeights j)).2
    have hNormSmul : ∀ (a : finiteRenamingGroup) (x : A.M.F), norm2 (a • x) = norm2 x := fun a x =>
      (pow_left_inj₀ (normOf_nonneg _) (normOf_nonneg _) two_ne_zero).1
          (by rw [← inner_self, ← inner_self]; exact A.toEquivariantModel.inner_actOn a x x)
    have hLowerPos := (half_pos hLamPos25).trans_le lo
    have low := centered_norm_mul_radius_lower_bound hP hE.1 h.1 inj unit (hAdjacentLevelEstimate P hP h E hE).1
        (hAdjacentLevelEstimate P hP h E hE).2 hx cellsFromWires hLowerPos small
      (fun v => (LocalExpansionData.norm_reduce P _).trans (hNormSmul _ y)) fun t => ⟨(hr t).1, (hr t).2.1⟩
    have hCenteredNormEq : norm2 (A.reduceFiltration P (C.eval2 u)).centerByFirstMoment = norm2 (C.eval2 u).centerByFirstMoment := by
      rw [Filtration2.centerByFirstMoment, LocalExpansionData.degree_reduce, ← LocalExpansionData.reduce_translate, LocalExpansionData.norm_reduce, Filtration2.centerByFirstMoment]
    have up : norm2 (C.eval2 u).centerByFirstMoment ≤ k * (weightDist L.S (adjacentLevelWeights j) 0 + (c * L.ε + L.ε / 2)) := by
      have degree_blockSum_ge : norm2 (A.reduceFiltration P (C.eval2 u)) ≤ _ + MetricCone.norm2
          (k • L.S.point2 (shearedRowWeights w u) (adjacentLevelWeights j) P E) :=
        dist_triangle (A.reduceFiltration P (C.eval2 u)) (k • L.S.point2 (shearedRowWeights w u) (adjacentLevelWeights j) P E) 0
      rw [LocalExpansionData.norm_reduce, normOf_smul, (hr u).1] at degree_blockSum_ge
      linarith [Filtration2.norm_centerByFirstMoment_le hm (C.eval2 u), hPointwiseEstimate4 P hP ⟨h, inj, unit, hx⟩ E hE]
    have hSumNormLe : ∑ v, norm2 (g v • p v).centerByFirstMoment ≤ (2 + K / 2) * norm2 y + 2 * (K + 2) := by
      refine (Finset.sum_le_sum (g := fun v : Fin (K + 2) => (exists_rounded_average v : ℝ) * norm2 y + 2) fun v _ =>
          ?_).trans_eq ?_
      · have degree_blockSum_ge : norm2 (p v) ≤ _ + MetricCone.norm2 (exists_rounded_average v • y) := dist_triangle (p v) (exists_rounded_average v • y) 0
        rw [normOf_smul] at degree_blockSum_ge
        linarith [Filtration2.norm_centerByFirstMoment_le hm (g v • p v), hNormSmul (g v) (p v), hYPrimeSpec v]
      · rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_weights_eq_two_add_half]
        simp
        ring
    rw [hCenteredNormEq] at low
    have hSystemSpec := L.S.kappa_nonneg3
    have auxiliary_structure_of_components := mul_sub_le_of_radius_bounds (S := ∑ v, norm2 (g v • p v).centerByFirstMoment) (normOf_nonneg _) k.coe_nonneg
        (by linarith [un.hPointwiseEstimate4.1]) hLamPos25 lo up
      (by linarith [mul_le_mul_of_nonneg_right hSumNormLe hLowerPos.le]) (by positivity) G₁ G₂
    have law := L.S.additionLawsExistIff.saturated_of_lift_base.auxiliary_structure_of_components C u u0 neg
    have := mul_le_mul_of_nonneg_left auxiliary_structure_of_components (Real.log_natCast_nonneg u)
    have one := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 2 + K / 2 by linarith) un.height.1
    rw [hK] at this ⊢
    push_cast at law ⊢
    have err := un.height.2.2.1
    push_cast at err
    linarith
  obtain ⟨y', obj', hFinishY⟩ := finish L hN Z Z id (shearedRowWeights w u) (shearedRowWeights w u) (adjacentLevelWeights j)
      (C.eval2 u) 1 k _ (c * L.ε + L.ε / 2) _
    (by rw [← NNReal.coe_pos, hK]; positivity) (L.S.additionLawsExistIff.saturated_of_lift_base.height C u ne).1 height
    (M.mono good le_rfl fun P hP h => ⟨frames P hP h.1.1 u, fun E hE => by
      rw [IntervalDimensionModel.point2, (L.S.cont P hP).spanningFamily.smul E _ k _ hE.1 (frames P hP h.1.1 u)]
      exact hPointwiseEstimate4 P hP ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans un.hPointwiseEstimate4.2.1⟩ E hE⟩) hBoxAtPi hCoordFamily.1
    (le_trans (show prob (fun ω => ∃ α, Z α ω ≠ Z α ω) ≤ 0 by simp [PrimeCoordinates.prob]) hNProp.le)
    ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩ ok.card ok.sum
  refine ⟨y', obj', ?_⟩
  rwa [show c * L.ε + L.ε / 2 + L.ε / 2 = ((c + 1 : ℕ) : ℝ) * L.ε by push_cast; ring] at hFinishY

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
