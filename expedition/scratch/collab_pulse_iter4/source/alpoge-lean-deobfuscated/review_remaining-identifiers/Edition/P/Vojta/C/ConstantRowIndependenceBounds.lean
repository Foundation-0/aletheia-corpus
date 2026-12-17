/- Reading edition
Proves linear independence of derivative rows for derivation-constant elements and
combines level, height and logarithmic real inequalities to obtain the final denominator
and height comparison.
-/

module
public import P.Vojta.D.DerivationConstantsAlgebraicClosure
public import P.Vojta.P.PolynomialEvaluationHeights
public import P.Vojta.P.ProjectiveLevelUnderPlaceRescaling
public import P.Vojta.P.PlaceScalingForTransferLift

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly
open Matrix Height ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.AbcCriteria
open Fintype (card)

namespace FirstIntegralVolumeAssembly
open CutWeightBasics

theorem level_add_cut_le_cut_eleven_mul {a a' k L : ℕ} (ha : a ≤ a') (hk : k ≤ 10) (hL : 1 ≤ L) :
    L + 2 * endpointCutWeight a k ≤ endpointCutWeight a' 11 * L := by
  have h1 : endpointCutWeight a k ≤ endpointCutWeight a' 10 := endpoint_cut_weight_mono ha hk
  have h2 : endpointCutWeight a' 11 = 1000 * (a' + 1) * endpointCutWeight a' 10 := endpoint_cut_weight_succ a' 10
  have h3 : 1 ≤ endpointCutWeight a' 10 := one_le_endpoint_cut_weight a' 10
  have h4 : 3 * endpointCutWeight a' 10 ≤ endpointCutWeight a' 11 := by rw [h2]; nlinarith
  nlinarith

theorem cut_nine_mul_le_cut_eleven {a' L : ℕ} (hL : 1 ≤ L) : endpointCutWeight a' 9 * (L + endpointCutWeight a' 1) ≤ endpointCutWeight a' 11 * L := by
  have h1 : endpointCutWeight a' 9 * endpointCutWeight a' 1 = endpointCutWeight a' 10 := (endpoint_cut_weight_add a' 9 1).symm
  have h2 : endpointCutWeight a' 11 = 1000 * (a' + 1) * endpointCutWeight a' 10 := endpoint_cut_weight_succ a' 10
  have h3 : endpointCutWeight a' 9 ≤ endpointCutWeight a' 10 := endpoint_cut_weight_mono_right3 a' (by norm_num)
  have h4 : 2 * endpointCutWeight a' 10 ≤ endpointCutWeight a' 11 := by rw [h2]; nlinarith [one_le_endpoint_cut_weight a' 10]
  nlinarith

theorem degree_factor_le_exp_log_sq {a' L : ℕ} (h1 : 1 ≤ a') (h : a' ≤ L) :
    a' ^ 2 * (a' + 2) * (2 * size (L + endpointCutWeight a' 6) + 4 * a') ≤ 2 ^ size (endpointCutWeight a' 11 * L) := by
  set P := L + endpointCutWeight a' 6 with hPEq
  have hP2 : 2 ≤ P := by have := one_le_endpoint_cut_weight a' 6; omega
  have hPL : P + 1 ≤ endpointCutWeight a' 11 * L := by
    have := level_add_cut_le_cut_eleven_mul (a := a') (k := 6) le_rfl (by norm_num) (by omega : 1 ≤ L)
    have := one_le_endpoint_cut_weight a' 6
    omega
  set Q := 2 ^ P with hQDef
  have hFourLe : 4 ≤ Q := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ P := Nat.pow_le_pow_right (by norm_num) hP2
  have hS : size P = 2 ^ Q := rfl
  have hPQ : P < Q := Nat.lt_two_pow_self
  have hLtPow : Q < 2 ^ Q := Nat.lt_two_pow_self
  have haS : a' ≤ 2 ^ Q := by omega
  have hbound : a' ^ 2 * (a' + 2) * (2 * size P + 4 * a') ≤ 2 ^ 5 * (2 ^ Q) ^ 4 := by
    rw [hS]
    have hS1 : 1 ≤ 2 ^ Q := Nat.one_le_two_pow
    have e1 : a' ^ 2 ≤ (2 ^ Q) ^ 2 := Nat.pow_le_pow_left haS 2
    have e2 : a' + 2 ≤ 3 * 2 ^ Q := by omega
    have hArith4 : 2 * 2 ^ Q + 4 * a' ≤ 6 * 2 ^ Q := by omega
    calc a' ^ 2 * (a' + 2) * (2 * 2 ^ Q + 4 * a') ≤ (2 ^ Q) ^ 2 * (3 * 2 ^ Q) * (6 * 2 ^ Q) :=
          Nat.mul_le_mul (Nat.mul_le_mul e1 e2) hArith4
      _ = 18 * (2 ^ Q) ^ 4 := by ring
      _ ≤ 2 ^ 5 * (2 ^ Q) ^ 4 := by norm_num; exact Nat.mul_le_mul_right _ (by norm_num)
  have hLinLePow : 4 * Q + 5 ≤ 2 ^ (2 * Q) := by
    have : Q + 1 ≤ 2 ^ Q := hLtPow
    calc 4 * Q + 5 ≤ (Q + 1) ^ 2 := by nlinarith
      _ ≤ (2 ^ Q) ^ 2 := Nat.pow_le_pow_left this 2
      _ = 2 ^ (2 * Q) := by rw [← pow_mul, mul_comm]
  have hsize : 2 ^ (2 * Q) ≤ size (endpointCutWeight a' 11 * L) := by
    have : size (P + 1) = 2 ^ (2 * Q) := by
      simp only [size, hQDef, pow_succ]; ring_nf
    rw [← this]; exact size_mono12 hPL
  calc a' ^ 2 * (a' + 2) * (2 * size P + 4 * a') ≤ 2 ^ 5 * (2 ^ Q) ^ 4 := hbound
    _ = 2 ^ (4 * Q + 5) := by rw [← pow_mul, ← pow_add, mul_comm Q 4, add_comm]
    _ ≤ 2 ^ 2 ^ (2 * Q) := Nat.pow_le_pow_right (by norm_num) hLinLePow
    _ ≤ 2 ^ size (endpointCutWeight a' 11 * L) := Nat.pow_le_pow_right (by norm_num) hsize

theorem six_le_towerBound (r a : ℕ) : 6 ≤ elimSizeBound r a := by
  have h3 : 3 ≤ 32 ^ (r + 2) * (Nat.log 2 a + 6) :=
    (by omega : 3 ≤ Nat.log 2 a + 6).trans (Nat.le_mul_of_pos_left _ (by positivity))
  calc 6 ≤ 2 ^ 3 := by norm_num
    _ ≤ elimSizeBound r a     := Nat.pow_le_pow_right (by norm_num) h3


variable {𝒢 : Germ ℚ}

theorem ne_zero_of_val_ne_zero2 {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) {x : K} (h : z.val x ≠ 0) :
    x ≠ 0 := by
  rintro rfl
  apply h
  unfold RationalPoint2.val
  simp only [z.A.zero_mem, dite_true]
  exact map_zero z.φ

theorem sum_derivation_apply10 {K α : Type} [Field K] [CharZero K] (s : Finset α) (g : α → Derivation ℚ K K) (x : K) :
    (∑ b ∈ s, g b) x = ∑ b ∈ s, g b x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, Derivation.add_apply, ih]

theorem derivation_aeval_eq_zero_of_eq_zero {K γ : Type} [Field K] [CharZero K] (D : Derivation ℚ K K) (y : γ → K)
    (hy : ∀ k, D (y k) = 0) (P : MvPolynomial γ ℤ) : D (MvPolynomial.aeval y P) = 0 := by
  induction P using MvPolynomial.induction_on with
  | C z => rw [MvPolynomial.aeval_C, eq_intCast (algebraMap ℤ K) z, D.map_intCast]
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p k hp => rw [map_mul, MvPolynomial.aeval_X, D.leibniz, hp, hy, smul_zero, smul_zero, add_zero]

theorem linearIndependent_deriv_rows (hR : GermBasicProperties) (chainRule2 : PerturbationStabilityStatement) {a X L : ℕ} {ι : Type} [Fintype ι]
    (f : ι → 𝒢.K) (hX : 2 ≤ X) (h2 : 𝒢.Admissible4 a X L 2) (h2' : 𝒢.Admissible4 a X (L + endpointCutWeight a 2) 2)
    (hf : 𝒢.NonexceptionalSUnitValuationBound a X L f) (hD : LinearIndependent ℚ (𝒢.derivationEvalMatrix 𝒢.D f).row) :
    LinearIndependent 𝒢.K (Matrix.of fun i l => 𝒢.D i (f l)).row := by
  have hreg : ∀ i l, 𝒢.weightedSimplex X (L + endpointCutWeight a 2) ((Matrix.of fun i l => 𝒢.D i (f l)) i l) := fun i l =>
    (hR ℚ 𝒢 a X L).2.2.2.2.2.1 (f l) (𝒢.D i) h2 (hf.2 l).1 (fun j => (basis_derivations_bounded hR 𝒢 hX).2 i j)
  have hrank := (chainRule2 ℚ 𝒢 a X (L + endpointCutWeight a 2) h2').1 (Fin 𝒢.s) ι _ hf.1 hreg
  rw [linearIndependent_iff_card_eq_finrank_span] at hD ⊢
  rw [Set.finrank] at hD ⊢
  rw [← Matrix.rank_eq_finrank_span_row] at hD ⊢
  rw [← hrank]
  exact hD

theorem linearIndependent_constant_rows (hR : GermBasicProperties) (chainRule2 : PerturbationStabilityStatement) (hExistsPoly4 : DualFrameNormalization)
    (hC : DualDerivationAlgIndepStatement) {a X L r n : ℕ} {ι β : Type} [Fintype ι] [Fintype β] [DecidableEq β]
    (f : ι → 𝒢.K) (v : Fin r → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K) (I : Fin r → ι)
    (y : Fin n → 𝒢.K) (hX : 2 ≤ X) (h2 : 𝒢.Admissible4 a X L 2) (h2' : 𝒢.Admissible4 a X (L + endpointCutWeight a 2) 2)
    (h3 : 𝒢.Admissible4 a X L 3) (hf : 𝒢.NonexceptionalSUnitValuationBound a X L f) (hD : LinearIndependent ℚ (𝒢.derivationEvalMatrix 𝒢.D f).row)
    (hb : 𝒢.CompleteDerivationFrame X L v u) (hr : r ≤ a) (hn : n ≤ a) (hNonzero47 : logJacobianDet v (f ∘ I) ≠ 0)
    (hy : ∀ k, 𝒢.weightedSimplex X L (y k) ∧ ∀ i, v i (y k) = 0) (halg : BoundedAlgebraicRelation a y (f ∘ I) f) :
    LinearIndependent ℚ (𝒢.derivationEvalMatrix u y).row := by
  have ht : 𝒢.NonexceptionalSUnitValuationBound a X L (f ∘ I) := ⟨by simpa using hr, fun k => hf.2 (I k)⟩
  have hRealizable : 𝒢.GridBoundary X L v := grid_boundary_comp_injective hb.1 Sum.inl Sum.inl_injective
  obtain ⟨P, hP⟩ := hExistsPoly4 ℚ 𝒢 a X L (Fin r) (f ∘ I) v h3 ht hRealizable hNonzero47
  dsimp only at hP
  have hAlg := hP.2.2.2.2.1
  have hNeZero : ∀ k, f (I k) ≠ 0 := fun k => ne_zero_of_val_ne_zero2 _ (ht.2 k).2
  have hEvalZeroIff : ∀ i k, (∑ b, P i b • v b) (f (I k)) = 0 ↔ i ≠ k := by
    intro i k
    have := hAlg i k
    simp only [Function.comp_apply] at this
    rw [this]
    split_ifs with h <;> simp [h, hNeZero]
  have hEvalYZero : ∀ i k, (∑ b, P i b • v b) (y k) = 0 := by
    intro i k
    rw [sum_derivation_apply10]
    simp [(hy k).2]
  have hDerivZero : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, (∀ k, d (y k) = 0) → (∀ i, d (f (I i)) = 0) → d = 0 := by
    intro d hdy hdt
    have hDf : ∀ l, d (f l) = 0 := by
      intro l
      obtain ⟨G, -, hG, hRoot⟩ := halg l
      exact derivation_kills_algebraic_point hC y (f ∘ I) (fun i => ∑ b, P i b • v b) hEvalZeroIff hEvalYZero G hG (f l) hRoot d hdy hdt
    have hIndep := (Fintype.linearIndependent_iff.1 (linearIndependent_deriv_rows hR chainRule2 f hX h2 h2' hf hD))
      (fun i => d (𝒢.T i)) (by
        funext l
        have := congrArg (fun e : Derivation ℚ 𝒢.K 𝒢.K => e (f l)) ((hR ℚ 𝒢 0 0 0).2.2.1 d)
        simp only [sum_derivation_apply10, Derivation.smul_apply, smul_eq_mul, hDf l] at this
        simp [Finset.sum_apply, Matrix.row, this])
    exact derivation_eq_zero_of_vanishes_on_basis hR 𝒢 d hIndep
  have hN : LinearIndependent 𝒢.K (Matrix.of fun b k => u b (y k)).row := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hVanish : ∀ k, (∑ b, c b • u b) (y k) = 0 := by
      intro k
      have := congrFun hc k
      simpa [sum_derivation_apply10, Finset.sum_apply, Matrix.row] using this
    have hd := hDerivZero ((∑ b, c b • u b) - ∑ i, ((∑ b, c b • u b) (f (I i)) / f (I i)) • ∑ b, P i b • v b)
      (fun k => by simp [hVanish k, hEvalYZero])
      (fun k => by
        have hk := fun i => hAlg i k
        simp only [Function.comp_apply] at hk
        rw [Derivation.sub_apply, sum_derivation_apply10 Finset.univ
          (fun i => ((∑ b, c b • u b) (f (I i)) / f (I i)) • ∑ b, P i b • v b) (f (I k))]
        simp only [Derivation.smul_apply, smul_eq_mul, hk, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          ite_true]
        rw [div_mul_cancel₀ _ (hNeZero k), sub_self])
    have he := sub_eq_zero.1 hd
    have hA : ∑ b' : Fin r, (-∑ i : Fin r, ((∑ b, c b • u b) (f (I i)) / f (I i)) * P i b') • v b' =
        -∑ i : Fin r, ((∑ b, c b • u b) (f (I i)) / f (I i)) • ∑ b, P i b • v b := by
      simp only [neg_smul, Finset.sum_neg_distrib, Finset.sum_smul, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
    have hsum : ∑ j, (Sum.elim (fun b' : Fin r => -∑ i : Fin r, ((∑ b, c b • u b) (f (I i)) / f (I i)) * P i b') c j) •
        Sum.elim v u j = 0 := by
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [hA, neg_add_eq_zero]
      exact he.symm
    have hCoeffZero := Fintype.linearIndependent_iff.1 hb.1.1 _ hsum
    intro b
    exact hCoeffZero (Sum.inr b)
  have hBound2 : ∀ b k, 𝒢.weightedSimplex X (L + endpointCutWeight a 2) ((Matrix.of fun b k => u b (y k)) b k) := fun b k =>
    (hR ℚ 𝒢 a X L).2.2.2.2.2.1 (y k) (u b) h2 (hy k).1 (fun i => hb.1.2 (Sum.inr b) i)
  have hrank := (chainRule2 ℚ 𝒢 a X (L + endpointCutWeight a 2) h2').1 β (Fin n) _ (by simpa using hn) hBound2
  rw [linearIndependent_iff_card_eq_finrank_span] at hN ⊢
  rw [Set.finrank] at hN ⊢
  rw [← Matrix.rank_eq_finrank_span_row] at hN ⊢
  change _ = (Matrix.map (Matrix.of fun b k => u b (y k)) 𝒢.z.val).rank
  rw [hrank]
  exact hN

theorem one_le_of_log_mul_le {J T : ℝ} {X : ℕ} (hX : 2 ≤ X) (hT : 2 ≤ T) (hIndexJ : T * Real.log X ≤ J) : 1 ≤ J := by
  have hLogTwoLeLogX : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by exact_mod_cast hX)
  have hLogTwo : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  nlinarith

theorem height_le_three_sq_mul {g a J h s : ℝ} (hh : h ≤ g * Real.log 2 + 2 * g * s) (hs : s ≤ a * J) (hALe16 : a ≤ g)
    (hg : 1 ≤ g) (hIndexJ : 1 ≤ J) : h ≤ 3 * g ^ 2 * J := by
  have hLogTwoLeOne : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have h1 : g * Real.log 2 ≤ g ^ 2 * J := by nlinarith
  have h2 : 2 * g * s ≤ 2 * g ^ 2 * J := by
    have e1 : 2 * g * s ≤ 2 * g * (a * J) := mul_le_mul_of_nonneg_left hs (by linarith)
    have e2 : 2 * g * (a * J) ≤ 2 * g * (g * J) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hALe16 (by linarith)) (by linarith)
    have hArith4 : 2 * g * (g * J) = 2 * g ^ 2 * J := by ring
    linarith
  linarith

theorem count_mul_le {N g a' J : ℝ} (hN : N ≤ 2 * g) (hg : 6 ≤ g) (hPowFourLe3 : g ^ 4 ≤ a') (hIndexJ : 0 ≤ J) :
    N * (3 * g ^ 2 * J) ≤ a' * J := by
  have h1 : N * (3 * g ^ 2 * J) ≤ 2 * g * (3 * g ^ 2 * J) :=
    mul_le_mul_of_nonneg_right hN (by positivity)
  have h2 : 6 * g ^ 3 ≤ g ^ 4 := by
    have : 0 ≤ g ^ 3 := by positivity
    nlinarith
  have h3 : 2 * g * (3 * g ^ 2 * J) = 6 * g ^ 3 * J := by ring
  have h4 : 6 * g ^ 3 * J ≤ a' * J := mul_le_mul_of_nonneg_right (h2.trans hPowFourLe3) hIndexJ
  linarith

theorem div_le_two_div_add {J k a' nβ S B : ℝ} (hk : 0 < k) (hka : k ≤ a') (hNBetaNonneg : 0 ≤ nβ) (hβ : nβ ≤ a') (hS : -B ≤ S)
    (hB : 0 ≤ B) (hSqMulLe2 : a' ^ 2 * B ≤ J) : J / a' ≤ 2 * J / k + nβ * S := by
  have ha' : 0 < a' := hk.trans_le hka
  have hIndexJ : 0 ≤ J := le_trans (by positivity) hSqMulLe2
  have h1 : nβ * (-B) ≤ nβ * S := mul_le_mul_of_nonneg_left hS hNBetaNonneg
  have h2 : -(a' * B) ≤ nβ * (-B) := by nlinarith
  have h3 : 2 * J / a' ≤ 2 * J / k := div_le_div_of_nonneg_left (by linarith) hk hka
  have h4 : a' * B ≤ J / a' := by
    rw [le_div_iff₀ ha']; nlinarith
  have h5 : 2 * J / a' = J / a' + J / a' := by ring
  linarith

theorem weighted_log_bound_le2 {a' : ℕ} {J lx sizeFactor3 T : ℝ} (hLogTwoLe13 : Real.log 2 ≤ lx) (ha' : 1 ≤ (a' : ℝ))
    (hT : (a' : ℝ) ^ 2 * (a' + 2) * (2 * sizeFactor3 + 4 * a') ≤ T) (hIndexJ : T * lx ≤ J) :
    (a' : ℝ) ^ 2 * ((a' + 2) * (2 * (sizeFactor3 * lx) + 2 * Real.log (a' + 1))) ≤ J := by
  have hLogTwo : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hLxNonneg : 0 ≤ lx := by linarith
  have hLogLe : Real.log (a' + 1) ≤ 2 * a' * lx := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < a' + 1)
    nlinarith
  have hB : (a' + 2) * (2 * (sizeFactor3 * lx) + 2 * Real.log (a' + 1)) ≤ (a' + 2) * (2 * sizeFactor3 + 4 * a') * lx := by
    have : (0 : ℝ) ≤ a' + 2 := by positivity
    nlinarith
  calc (a' : ℝ) ^ 2 * ((a' + 2) * (2 * (sizeFactor3 * lx) + 2 * Real.log (a' + 1)))
      ≤ (a' : ℝ) ^ 2 * ((a' + 2) * (2 * sizeFactor3 + 4 * a') * lx) := mul_le_mul_of_nonneg_left hB (by positivity)
    _ = (a' : ℝ) ^ 2 * (a' + 2) * (2 * sizeFactor3 + 4 * a') * lx := by ring
    _ ≤ T * lx := mul_le_mul_of_nonneg_right hT hLxNonneg
    _ ≤ J := hIndexJ

theorem mul_sum_logs_nonneg {M : ℕ} (hM : 1 ≤ M) (a' : ℕ) :
    0 ≤ ((a' : ℝ) + 2) * (2 * Real.log M + 2 * Real.log (a' + 1)) := by
  have h1 : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM)
  have h2 : 0 ≤ Real.log ((a' : ℝ) + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg a' : (0 : ℝ) ≤ a')])
  positivity

end FirstIntegralVolumeAssembly

theorem constant_row_independence_bound : FirstIntegralVolumeAssembly := by
  intro hP hB hR chainRule2 hExistsPoly4 hC hM hPairNondeg hTransfer 𝒢 a a' k X L r J ι β _ _ _ f v u hk hka hRankLe hEvent hInputAux2 halg hAux
  obtain ⟨hComp, hFiberSpec, hb, -⟩ := hInputAux2
  obtain ⟨I, n, y, hNonzero47, hna, hy, hyh, hAlgebraic⟩ := halg
  have hSLeA : 𝒢.s ≤ a' := hEvent.1
  have hALeL : a' ≤ L := hEvent.2.1
  have hLPos : 0 < L := hEvent.2.2.1
  have hX : 2 ≤ X := hEvent.2.2.2.1
  have hReady := (hR ℚ 𝒢 a' X L).2.2.2.2.2.2 _ J hEvent
  have hSLeCard : 𝒢.s ≤ card ι := by
    have := hFiberSpec.fintype_card_le_finrank
    simpa [Module.finrank_fintype_fun_eq_card] using this
  have hsa : 𝒢.s ≤ a := hSLeCard.trans hComp.1.1
  have hALe16 : a ≤ elimSizeBound r a := (hM.1 r r a a le_rfl le_rfl).2.2.1
  have hSixLe : 6 ≤ elimSizeBound r a := FirstIntegralVolumeAssembly.six_le_towerBound r a
  have hg2 : elimSizeBound r a ^ 2 ≤ a' := (Nat.pow_le_pow_right (by omega) (by norm_num)).trans hRankLe
  have hSizeLe : elimSizeBound r a ≤ a' := (Nat.le_self_pow (by norm_num) _).trans hRankLe
  have h2g : 2 * elimSizeBound r a ≤ a' := by
    have : 2 * elimSizeBound r a ≤ elimSizeBound r a ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  have hALe : a ≤ a' := hALe16.trans hSizeLe
  have hOneLe : 1 ≤ a' := by omega
  have hβ : card β ≤ a' := by have := hb.2; simp only [Fintype.card_fin] at this; omega
  have hr : r ≤ a := by have := hb.2; simp only [Fintype.card_fin] at this; omega
  have hReal2 : 𝒢.Admissible4 a X L 2 := (hReady.2 a L 0 hsa (hALe.trans hALeL) hLPos).2.1 2
    (by have := FirstIntegralVolumeAssembly.level_add_cut_le_cut_eleven_mul (k := 2) hALe (by norm_num) hLPos; omega)
  have hRealShift : 𝒢.Admissible4 a X (L + endpointCutWeight a 2) 2 := (hReady.2 a (L + endpointCutWeight a 2) 0 hsa (by omega) (by omega)).2.1 2
    (by have := FirstIntegralVolumeAssembly.level_add_cut_le_cut_eleven_mul (k := 2) hALe (by norm_num) hLPos; omega)
  have hReal3 : 𝒢.Admissible4 a X L 3 := (hReady.2 a L 0 hsa (hALe.trans hALeL) hLPos).2.1 3
    (by have := FirstIntegralVolumeAssembly.level_add_cut_le_cut_eleven_mul (k := 3) hALe (by norm_num) hLPos; omega)
  have hReal6 : 𝒢.Admissible4 a' X L 6 := (hReady.2 a' L 0 hSLeA hALeL hLPos).2.1 6
    (by have := FirstIntegralVolumeAssembly.level_add_cut_le_cut_eleven_mul (k := 6) (le_refl a') (by norm_num) hLPos; omega)
  have hrows := FirstIntegralVolumeAssembly.linearIndependent_constant_rows hR chainRule2 hExistsPoly4 hC f v u I y hX hReal2 hRealShift hReal3 hComp.1 hFiberSpec hb hr hna
    hNonzero47 hy hAlgebraic
  obtain ⟨N, τ, hTau⟩ := hPairNondeg ℚ 𝒢 a a' X L r ι (Fin n) β f y I v u hg2 hsa hReal6 hComp.1 hb (by simpa using hna)
    (fun k => ⟨(hy k).1, _, rfl⟩) (fun k => ⟨_, rfl⟩) (fun i k => (hy k).2 i) hNonzero47 hrows hAlgebraic
  dsimp only at hTau
  obtain ⟨hτ, hHeight, hLiftAux11, hlifts⟩ := hTau
  have hM1 : 1 ≤ X ^ size (L + endpointCutWeight a' 6) := Nat.one_le_pow _ _ (by omega)
  have hBound := FirstIntegralVolumeAssembly.projective_level_of_scaled_lift (𝒢.z.val ∘ f)
    (𝒢.z.val ∘ fun l => MvPolynomial.aeval y (τ l)) (𝒢.derivationEvalMatrix v f) (𝒢.derivationEvalMatrix u f)
    (𝒢.derivationEvalMatrix u fun l => MvPolynomial.aeval y (τ l)) (2 * J / k) (FirstIntegralVolumeAssembly.placeScale a' (X ^ size (L + endpointCutWeight a' 6)))
    (FirstIntegralVolumeAssembly.placeScale_ne_zero a' _ hM1) (FirstIntegralVolumeAssembly.placeScale_support_finite a' _)
    (fun w c hc => FirstIntegralVolumeAssembly.transfer_witness_lift_scaled hP hB hM1 f _ v u (fun l => (hComp.1.2 l).2)
      (fun l => (hHeight.2 l).2) hlifts w c hc) hAux
  have hJ1 : 1 ≤ J := by
    refine FirstIntegralVolumeAssembly.one_le_of_log_mul_le hX ?_ hReady.1
    have : 2 ≤ 2 ^ size (endpointCutWeight a' 11 * L) :=
      Nat.le_self_pow (by have := CutWeightBasics.two_le_size5 (endpointCutWeight a' 11 * L); omega) 2
    exact_mod_cast this
  have hSumLe : ∑ l, logHeight₁ (𝒢.z.val (MvPolynomial.aeval y (τ l))) ≤ a' * J := by
    have hyA : ∀ k, y k ∈ 𝒢.z.A := fun k => (hy k).1.1
    have hEachLe : ∀ l, logHeight₁ (𝒢.z.val (MvPolynomial.aeval y (τ l))) ≤ 3 * (elimSizeBound r a : ℝ) ^ 2 * J := by
      intro l
      rw [(FirstIntegralVolumeAssembly.aeval_mem_and_val_aeval14 𝒢.z y hyA (τ l)).2]
      exact FirstIntegralVolumeAssembly.height_le_three_sq_mul (FirstIntegralVolumeAssembly.log_height_aeval_le_of_bounded3 (hτ l) _) hyh (by exact_mod_cast hALe16)
        (by exact_mod_cast (by omega : 1 ≤ elimSizeBound r a)) hJ1
    calc ∑ l, logHeight₁ (𝒢.z.val (MvPolynomial.aeval y (τ l)))
        ≤ ∑ _l : Fin N, 3 * (elimSizeBound r a : ℝ) ^ 2 * J := Finset.sum_le_sum fun l _ => hEachLe l
      _ = N * (3 * (elimSizeBound r a : ℝ) ^ 2 * J) := by simp
      _ ≤ a' * J := FirstIntegralVolumeAssembly.count_mul_le (by exact_mod_cast (by simpa using hHeight.1 : N ≤ 2 * elimSizeBound r a))
          (by exact_mod_cast hSixLe) (by exact_mod_cast hRankLe) (by linarith only [hJ1])
  have hgate := hTransfer 𝒢 a' X (L + endpointCutWeight a' 1) J (Fin N) (Fin r) β (fun l => MvPolynomial.aeval y (τ l)) v u
    (by omega) ((hReady.2 a' (L + endpointCutWeight a' 1) _ hSLeA (by omega) (by omega)).1 (FirstIntegralVolumeAssembly.cut_nine_mul_le_cut_eleven hLPos))
    ⟨CutWeightBasics.nonexceptional_s_unit_valuation_bound_mono (by omega) h2g le_rfl le_rfl hHeight, hSumLe⟩
    ⟨CutWeightBasics.grid_boundary_mono (by omega) le_rfl (by omega) hb.1, hb.2⟩
    (fun i l => FirstIntegralVolumeAssembly.derivation_aeval_eq_zero_of_eq_zero (v i) y (fun k => (hy k).2 i) (τ l)) hLiftAux11
  apply hgate
  refine FirstIntegralVolumeAssembly.matrix_bound_antitone3 ?_ hBound
  have hSqMulLe2 := FirstIntegralVolumeAssembly.weighted_log_bound_le2 (a' := a') (J := J) (lx := Real.log X) (sizeFactor3 := size (L + endpointCutWeight a' 6))
    (T := ((2 ^ size (endpointCutWeight a' 11 * L) : ℕ) : ℝ)) (Real.log_le_log (by norm_num) (by exact_mod_cast hX))
    (by exact_mod_cast hOneLe) (by exact_mod_cast FirstIntegralVolumeAssembly.degree_factor_le_exp_log_sq hOneLe hALeL) hReady.1
  have hLogPow : Real.log ((X ^ size (L + endpointCutWeight a' 6) : ℕ) : ℝ) = size (L + endpointCutWeight a' 6) * Real.log X := by
    rw [Nat.cast_pow, Real.log_pow]
  rw [← hLogPow] at hSqMulLe2
  have hB0 := FirstIntegralVolumeAssembly.mul_sum_logs_nonneg hM1 a'
  exact FirstIntegralVolumeAssembly.div_le_two_div_add (by exact_mod_cast hk) (by exact_mod_cast hka.trans hALe) (Nat.cast_nonneg _)
    (by exact_mod_cast hβ) (FirstIntegralVolumeAssembly.sum_log_placeNorm_placeScale_ge a' _ hM1) hB0 hSqMulLe2

end ArithmeticCore.V.AtlasAssembly
