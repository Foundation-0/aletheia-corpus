/- Reading edition
Combines scaling and merging stability of filtration steps, indicator-sum bounds, floor
rounding errors and combined local factor networks to prove the rectangle threshold
reduction for layered weight data.
-/

import P.NumberFields.P.ProofStepStatementRegistryPart2
import P.NumberFields.A.AdmissibleValueContextInequalitiesPart4

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone NumberField HeightElimination
open ArithmeticCore.E (IntegerObservable)
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

private theorem le_smul_step_zero {L : Type*} [CompleteValuedLattice L] (c : ℝ≥0) (x : Filtration2 L) {S : L}
    (h : S ≤ x.step 0) :
    S ≤ (c • x).step 0 := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [MetricCone.zero_smul2, Filtration2.zero_step]
    simp
  · rw [Filtration2.smul_step_of_ne_zero hc, zero_div]
    exact h

private theorem le_box_add_step_zero {L : Type*} [CompleteValuedLattice L] (x y : Filtration2 L) {S : L} (hx : S ≤ x.step 0)
    (hy : S ≤ y.step 0) : S ≤ (x ⊞₂ y).step 0 := by
  have h := Filtration2.inf_steps_le_add_step x y 0 0
  rw [add_zero] at h
  exact (le_inf hx hy).trans h

private theorem sum_fin_indicator_le_one (n c : ℕ) :
    ∑ j : Fin n, (if (j : ℕ) = c then (1 : ℝ) else 0) ≤ 1 := by
  rw [Finset.sum_boole]
  have h : (Finset.univ.filter fun j : Fin n => (j : ℕ) = c).card ≤ 1 :=
    Finset.card_le_one.2 fun i hi j hj =>
      Fin.ext ((Finset.mem_filter.1 hi).2.trans (Finset.mem_filter.1 hj).2.symm)
  exact_mod_cast h

private theorem weight_insert_of_not_mem {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {n : ℕ}
    (r : SignedDigitExpansion dep → ℝ≥0) (c : SignedDigitExpansion dep) (s : Finset (SignedDigitExpansion dep)) (hc : c ∉ s) :
    G.wt (n := n) dep 0 (fun b => if b ∈ insert c s then r b else 0) =
      r c • G.wt (n := n) dep 0 (Pi.single c 1) +
        G.wt (n := n) dep 0 (fun b => if b ∈ s then r b else 0) := by
  funext q
  obtain ⟨⟨β, hBeta21⟩, j⟩ := q
  by_cases hβ : β = c
  · subst hβ
    simp only [G.wt, Finset.mem_insert, true_or, ite_true, hc, ite_false, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, Pi.zero_apply]
    split_ifs <;> simp
  · simp only [G.wt, Finset.mem_insert, hβ, false_or, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply, ite_false, Pi.zero_apply]
    split_ifs <;> simp

private theorem exists_combined_factor_network {A : LocalExpansionData} {n : ℕ} {ι : Type} [Finite ι] [DecidableEq ι]
    {K : ValueContext A n} {dep : ι → ℕ} {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] {F : 𝒜 → IntegerObservable}
    {w : IsPlaneNorm dep → 𝒜 → A.CoordPolynomial} (hR : LocalFactorNetworkLaws K F w) (hfr : ∀ P, IsFrameAtPrime P w) (x : SignedDigitExpansion dep → A.M.F)
    (r : SignedDigitExpansion dep → ℕ) (N : ℕ) (e : ℝ) (he : 0 ≤ e)
    (hx : ∀ b, K.WittRepresentable F w (G.wt dep 0 (Pi.single b 1)) (x b) e 100 1) (hr : ∀ b, r b ≤ N)
    (s : Finset (SignedDigitExpansion dep)) (hc : s.card * (N + 2) ≤ K.Q ^ 60) :
    ∃ y : A.M.F, K.WittRepresentable F w (G.wt dep 0 fun b => if b ∈ s then (r b : ℝ≥0) else 0) y
        (s.card * (N * e + 1)) 100 (s.card * (N + 2)) ∧
      ∀ S : A.M.Sub Unit, (∀ b ∈ s, S ≤ (x b).step 0) → S ≤ y.step 0 := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, ?_, fun S _ => ?_⟩
    · have hw : (G.wt (n := n) dep 0 fun b =>
          if b ∈ (∅ : Finset (SignedDigitExpansion dep)) then (r b : ℝ≥0) else 0) = 0 := by
        funext q
        simp [G.wt]
      rw [hw, Finset.card_empty]
      simpa using hR.zero 100 hfr
    · rw [Filtration2.zero_step]
      simp
  | @insert c s hcs ih =>
    rw [Finset.card_insert_of_notMem hcs] at hc
    obtain ⟨y, hy, hS⟩ := ih (by nlinarith)
    have h₁ : K.WittRepresentable F w ((r c : ℝ≥0) • G.wt dep 0 (Pi.single c 1)) ((r c : ℝ≥0) • x c) (N * e) 100
        (N + 1) :=
      hR.mono _ _ _ _ _ _ _ _ (hR.smul _ _ _ _ _ (r c) (hx c))
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hr c) he) le_rfl (by simpa using hr c)
    have hle : N + 1 + s.card * (N + 2) ≤ K.Q ^ 60 := by nlinarith
    have h₂ := hR.box _ _ _ _ _ _ 100 _ _ h₁ hy hle
    refine ⟨(r c : ℝ≥0) • x c ⊞₂ y, ?_, fun S hS' => ?_⟩
    · rw [weight_insert_of_not_mem (fun b => (r b : ℝ≥0)) c s hcs, Finset.card_insert_of_notMem hcs]
      refine hR.mono _ _ _ _ _ _ _ _ h₂ (le_of_eq ?_) le_rfl (le_of_eq ?_)
      · push_cast
        ring
      · ring
    · exact le_box_add_step_zero _ _ (le_smul_step_zero _ _ (hS' c (Finset.mem_insert_self c s)))
        (hS S fun b hb => hS' b (Finset.mem_insert_of_mem hb))

private theorem sum_abs_scaled_weight_sub_floor_le_one {ι : Type} {dep : ι → ℕ} {n : ℕ} (N : ℕ)
    (t : SignedDigitExpansion dep → ℝ≥0) (α : IsPlaneNorm dep) :
    ∑ j : Fin n, |((((N : ℝ≥0) • G.wt dep 0 t) (α, j) : ℝ≥0) : ℝ) -
      (G.wt dep 0 (fun b => ((⌊(N : ℝ) * t b⌋₊ : ℕ) : ℝ≥0)) (α, j) : ℝ)| ≤ 1 := by
  classical
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) (sum_fin_indicator_le_one n (G.SignedDigitExpansion.depth3 α.1))
  obtain ⟨β, hBeta21⟩ := α
  simp only [G.wt, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  split_ifs with hj hb
  · have h₀ : 0 ≤ (N : ℝ) * t β := by positivity
    have h₁ := Nat.floor_le h₀
    have h₂ := Nat.lt_floor_add_one ((N : ℝ) * t β)
    push_cast
    rw [abs_le]
    constructor <;> linarith
  · simp
  · simp

theorem rectangle_threshold_reduction : RectangleThresholdReduction := by
  intro hSlopeAux hInitialInput hFirstConsequence hStageInput hStageReduction hSecondConsequence A n ι _ _ K dep τ a hN hS V t ht
  have hInit := hInitialInput K dep τ hN hS
  have hR : LocalFactorNetworkLaws K a.F (K.indexedBlockRow (IsPlaneNorm dep)) := hFirstConsequence K hN a.F (K.indexedBlockRow (IsPlaneNorm dep))
  have hw : ∀ P, IsFrameAtPrime P (K.indexedBlockRow (IsPlaneNorm dep)) := ((hStageInput K).1 (IsPlaneNorm dep)).frame
  have hCardLe : Fintype.card (IsPlaneNorm dep) ≤ K.Q ^ 15 := hInit.card.2.2
  have hCardSignedLe : Fintype.card (SignedDigitExpansion dep) ≤ K.Q ^ 15 := by
    have h := hCardLe
    rw [Fintype.card_prod, Fintype.card_bool] at h
    omega
  set N : ℕ := K.Q ^ 20 with hNDef4
  have hN1 : 1 ≤ N := hN.one_le_Q_pow 20
  have hNPos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hNAddTwoLe : N + 2 ≤ K.Q ^ 21 := by
    have h₁ := hN.hundred_mul_pow_le_pow_nat (i := 20) (j := 21) (by norm_num)
    omega
  have hCardMulLe2 : (Fintype.card (SignedDigitExpansion dep) + 1) * (N + 2) ≤ K.Q ^ 59 := by
    have h₁ : Fintype.card (SignedDigitExpansion dep) + 1 ≤ K.Q ^ 16 := by
      have := hN.hundred_mul_pow_le_pow_nat (i := 15) (j := 16) (by norm_num)
      have := hN.one_le_Q_pow 15
      omega
    calc (Fintype.card (SignedDigitExpansion dep) + 1) * (N + 2) ≤ K.Q ^ 16 * K.Q ^ 21 := Nat.mul_le_mul h₁ hNAddTwoLe
      _ = K.Q ^ 37 := by rw [← pow_add]
      _ ≤ K.Q ^ 59 := Nat.pow_le_pow_right (by have := hN.Q_lower_bound; omega) (by norm_num)
  have hCardMulLePow : Fintype.card (SignedDigitExpansion dep) * (N + 2) ≤ K.Q ^ 60 :=
    (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans
      (hCardMulLe2.trans (Nat.pow_le_pow_right (by have := hN.Q_lower_bound; omega) (by norm_num)))
  let r : SignedDigitExpansion dep → ℕ := fun b => ⌊(N : ℝ) * t b⌋₊
  have hr : ∀ b, r b ≤ N := fun b => by
    have h : ((r b : ℕ) : ℝ) ≤ N :=
      (Nat.floor_le (by positivity)).trans
        (mul_le_of_le_one_right hNPos.le (by exact_mod_cast ht b))
    exact_mod_cast h
  have hx : ∀ b, K.WittRepresentable a.F (K.indexedBlockRow (IsPlaneNorm dep)) (G.wt dep 0 (Pi.single b 1)) (V.x 0 (Pi.single b 1))
      (K.invLogPow 60) 100 1 := fun b =>
    (V.rep 0 (Pi.single b 1) fun β => ⟨by simp, by by_cases h : β = b <;> simp [h]⟩).2.1
  obtain ⟨y, hy, hYDist⟩ := exists_combined_factor_network hR hw (fun b => V.x 0 (Pi.single b 1)) r N
    (K.invLogPow 60) (hN.errorBound_pos 60).le hx hr Finset.univ (by rw [Finset.card_univ]; exact hCardMulLePow)
  refine ⟨(N : ℝ≥0)⁻¹ • y, ?_, fun S hS' => ?_⟩
  ·
    have hxt : K.WittRepresentable a.F (K.indexedBlockRow (IsPlaneNorm dep)) (G.wt dep 0 t) (V.x 0 t) (K.invLogPow 60) 100 1 :=
      (V.rep 0 t fun β => ⟨by simp, ht β⟩).2.1
    have hSmul := hR.smul _ _ _ _ _ N hxt
    have hScaled : K.S.StructuralData a.F ((10 : ℕ) * K.π) :=
      ((hStageReduction K hN).2 a.F a.finiteBlockFiltration a.hCoordFamily hCardLe).1 (fun α => (a.size α).2) 10 (by norm_num)
    have hd := (hSecondConsequence K hN a.F _ _ _ _ _ _ _ _ _ _ _ hScaled hSmul hy (by norm_num) (by norm_num)
      (by rw [Finset.card_univ]; nlinarith)).1
    have hdist := (abs_sub_le_iff.1 hd).1
    have hgd := (hSlopeAux K.S ((N : ℝ≥0) • G.wt dep 0 t)
      (G.wt dep 0 fun b => if b ∈ Finset.univ then (r b : ℝ≥0) else 0)).1
    simp only [Finset.mem_univ, ite_true] at hgd
    have hsum : ∑ α : IsPlaneNorm dep, (∑ j : Fin n, |((((N : ℝ≥0) • G.wt dep 0 t) (α, j) : ℝ≥0) : ℝ) -
        (G.wt dep 0 (fun b => ((⌊(N : ℝ) * t b⌋₊ : ℕ) : ℝ≥0)) (α, j) : ℝ)|) ^ 2 ≤ K.Q ^ 15 := by
      refine le_trans (Finset.sum_le_sum fun α _ =>
        pow_le_one₀ (Finset.sum_nonneg fun j _ => abs_nonneg _)
        (sum_abs_scaled_weight_sub_floor_le_one N t α)) ?_
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      exact_mod_cast hCardLe
    set u := K.invLogPow 10 with hu
    have hu1 : 1 ≤ u := hN.one_le_invLogPow (by norm_num)
    have hLamEq : K.lam = (K.Q : ℝ) ^ 10 * u := by
      rw [hN.Q_pow_mul_invLogPow (a := 10) (i := 0) (j := 10) rfl, ValueContext.Admissible6.invLogPow_zero]
    have hWeightLe : hRelation3 K.S ((N : ℝ≥0) • G.wt dep 0 t) (G.wt dep 0 fun b => (r b : ℝ≥0)) ≤
        (K.Q : ℝ) ^ 18 * u := by
      have hM : 0 ≤ (K.Q : ℝ) ^ 18 * u := by positivity
      have hsq : hRelation3 K.S ((N : ℝ≥0) • G.wt dep 0 t) (G.wt dep 0 fun b => (r b : ℝ≥0)) ^ 2 ≤
          ((K.Q : ℝ) ^ 18 * u) ^ 2 := by
        refine hgd.trans ?_
        have hk := hN.n_mul_kappa_le2
        have h₁ : (n : ℝ) * K.S.κ * ∑ α : IsPlaneNorm dep,
            (∑ j : Fin n, |((((N : ℝ≥0) • G.wt dep 0 t) (α, j) : ℝ≥0) : ℝ) -
            (G.wt dep 0 (fun b => ((⌊(N : ℝ) * t b⌋₊ : ℕ) : ℝ≥0)) (α, j) : ℝ)|) ^ 2 ≤
            2 / 5 * K.Q * K.lam ^ 2 * (K.Q : ℝ) ^ 15 :=
          mul_le_mul hk hsum (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        refine h₁.trans ?_
        rw [hLamEq]
        have hQ := hN.qpow_pos
        have : 2 / 5 * (K.Q : ℝ) * ((K.Q : ℝ) ^ 10 * u) ^ 2 * (K.Q : ℝ) ^ 15 =
            2 / 5 * ((K.Q : ℝ) ^ 36 * u ^ 2) := by ring
        rw [this]
        have : ((K.Q : ℝ) ^ 18 * u) ^ 2 = (K.Q : ℝ) ^ 36 * u ^ 2 := by ring
        rw [this]
        have : 0 ≤ (K.Q : ℝ) ^ 36 * u ^ 2 := by positivity
        linarith
      exact (le_abs_self _).trans ((sq_le_sq.1 hsq).trans_eq (abs_of_nonneg hM))
    have hNMulInv : (N : ℝ) * K.invLogPow 60 = K.invLogPow 40 := by
      rw [hNDef4, Nat.cast_pow]
      exact hN.Q_pow_mul_invLogPow (a := 20) rfl
    have hQPowMul : (K.Q : ℝ) ^ 15 * K.invLogPow 40 = K.invLogPow 25 := hN.Q_pow_mul_invLogPow (a := 15) rfl
    have hCardReal : (Fintype.card (SignedDigitExpansion dep) : ℝ) ≤ (K.Q : ℝ) ^ 15 := by exact_mod_cast hCardSignedLe
    have hE : ((Finset.univ : Finset (SignedDigitExpansion dep)).card : ℝ) * (N * K.invLogPow 60 + 1) ≤
        K.invLogPow 25 + (K.Q : ℝ) ^ 15 := by
      rw [Finset.card_univ, hNMulInv, ← hQPowMul]
      have := mul_le_mul_of_nonneg_right hCardReal (by linarith [hN.errorBound_pos 40] : (0 : ℝ) ≤ K.invLogPow 40 + 1)
      linarith
    have hInvFortyLe : K.invLogPow 40 ≤ u := hN.errorBound_antitone (by norm_num)
    have hInvTwentyFiveLe : K.invLogPow 25 ≤ u := hN.errorBound_antitone (by norm_num)
    have hOneLeQPow : 1 ≤ (K.Q : ℝ) ^ 15 := hN.one_le_lam_pow 15
    have hA : 100 * ((K.Q : ℝ) ^ 18 * u) ≤ (K.Q : ℝ) ^ 20 * u := by
      have := hN.hundred_mul_pow_le_pow (i := 18) (j := 20) (by norm_num)
      nlinarith
    have hB : 100 * ((K.Q : ℝ) ^ 15 * u) ≤ (K.Q : ℝ) ^ 20 * u := by
      have := hN.hundred_mul_pow_le_pow (i := 15) (j := 20) (by norm_num)
      nlinarith
    have hC : (K.Q : ℝ) ^ 15 ≤ (K.Q : ℝ) ^ 15 * u := le_mul_of_one_le_right (by linarith) hu1
    have hDistLe : dist ((N : ℝ≥0) • V.x 0 t) y ≤ (K.Q : ℝ) ^ 20 * u := by
      have hD : u ≤ (K.Q : ℝ) ^ 15 * u := le_mul_of_one_le_left (by linarith) hOneLeQPow
      have hDistTri : dist ((N : ℝ≥0) • V.x 0 t) y ≤
          hRelation3 K.S ((N : ℝ≥0) • G.wt dep 0 t) (G.wt dep 0 fun b => (r b : ℝ≥0)) +
          ((N : ℝ) * K.invLogPow 60 + ((Finset.univ : Finset (SignedDigitExpansion dep)).card : ℝ) * (N * K.invLogPow 60 + 1) +
            1) := by
        simp only [Finset.mem_univ, ite_true] at hdist
        linarith
      rw [hNMulInv] at hDistTri
      rw [hNMulInv] at hE
      linarith
    have hx0 : V.x 0 t = (N : ℝ≥0)⁻¹ • ((N : ℝ≥0) • V.x 0 t) := by
      rw [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (by omega) : (N : ℝ≥0) ≠ 0), one_smul]
    rw [hx0, MetricCone.dist_smul_smul, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ hNPos]
    have hNEq : (N : ℝ) = (K.Q : ℝ) ^ 20 := by rw [hNDef4, Nat.cast_pow]
    rw [hNEq]
    exact hDistLe
  ·
    refine le_smul_step_zero _ _ (hYDist S fun b _ => ?_)
    have h := hS' b
    have hValStep : V.val ⟨0, 0, Pi.single b 1, 0⟩ =
        (V.x 0 (Pi.single b 1)).step (V.level2 0 (Pi.single b 1) 0) := by
      change A.actOnSub (a.mv 0) _ = _
      rw [a.actOn_zero]
      exact A.act2.one Unit _
    rw [hValStep] at h
    have hl : (0 : ℝ) ≤ (V.level2 0 (Pi.single b 1) 0 : ℝ) := by
      have := (V.joinShiftedUnit 0 (Pi.single b 1) 0).1
      simpa using this
    exact h.trans ((V.x 0 (Pi.single b 1)).anti hl)

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
