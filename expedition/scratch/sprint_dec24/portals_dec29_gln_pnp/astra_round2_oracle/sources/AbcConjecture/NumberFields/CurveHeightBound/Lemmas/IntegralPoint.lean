import AbcConjecture.NumberFields.CurveHeightBound.Lemmas.IntegralPointSizes
import AbcConjecture.NumberFields.FieldSide.Representative
import AbcConjecture.NumberFields.FieldSide.MinkowskiIdealLattice
import AbcConjecture.NumberFields.FieldSide.FractionHeight

noncomputable section
namespace AbcNumberFields.D
open NumberField Polynomial Module AbcNumberFields.D.IntegralPoint

def integralPointConst (a N d : ℕ) : ℕ := 100 * (a * N + d + 2) ^ 3

theorem integralPointConst_bounds (a N d : ℕ) (ha : 1 ≤ a) :
    (2 : ℝ) * (a * N + d + 2) + 3 ≤ integralPointConst a N d ∧
    ((d : ℝ) + 2) ^ 2 + 2 * d + 4 ≤ integralPointConst a N d ∧
    (d : ℝ) + 2 ≤ integralPointConst a N d ∧ (N : ℝ) + 1 ≤ integralPointConst a N d ∧
    (2 : ℝ) ≤ integralPointConst a N d := by
  have hK : (integralPointConst a N d : ℝ) = 100 * ((a : ℝ) * N + d + 2) ^ 3 := by
    unfold integralPointConst; push_cast; ring
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have haN : (N : ℝ) ≤ a * N := le_mul_of_one_le_left (by positivity) ha'
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  set S : ℝ := (a : ℝ) * N + d + 2 with hS
  have hS2 : 2 ≤ S := by have : (0 : ℝ) ≤ a * N := by positivity
                         linarith
  have hSd : (d : ℝ) + 2 ≤ S := by have : (0 : ℝ) ≤ a * N := by positivity
                                   linarith
  have hSN : (N : ℝ) + 1 ≤ S := by linarith
  have hS3 : 4 * S ^ 2 ≤ 100 * S ^ 3 := by nlinarith
  rw [hK]
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

theorem le_weight_one {v h c K Y : ℝ} (hY : 0 ≤ Y) (hc : c ≤ K) (hv : v ≤ h + c * Y) : v ≤ 1 * (h + K * Y) := by
  have := mul_le_mul_of_nonneg_right hc hY
  linarith

theorem le_weight_a {a N Λ Y S K h : ℝ} (ha : 1 ≤ a) (hY : 1 ≤ Y) (hΛY : Λ ≤ Y) (hNS : N + a * N ≤ 2 * S)
    (hS : 0 ≤ S) (hK : 2 * S + 3 ≤ K) : N + a * N + Λ + a * (h + 2 * Y) ≤ a * (h + K * Y) := by
  have hY0 : 1 ≤ a * Y := one_le_mul_of_one_le_of_one_le ha hY
  have hA : S ≤ a * Y * S := le_mul_of_one_le_left hS hY0
  have hB : Y ≤ a * Y := le_mul_of_one_le_left (by linarith) ha
  have hC : a * Y * (2 * S + 3) ≤ a * Y * K := mul_le_mul_of_nonneg_left hK (by linarith)
  nlinarith

theorem pointStage : PointStage integralPointConst := by
  intro a N d F _ _ hd Gi s' t' Λ hΛ ha hN hFR hcG h01 h1t hpt ht2
  subst hd
  have hd1 : 1 ≤ finrank ℚ F := Module.finrank_pos
  have hd0 : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hl : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg hD
  have hLY' : 1 + Real.log |(discr F : ℝ)| ≤ 1 + Λ + Real.log |(discr F : ℝ)| := by linarith
  have hLY : AbcNumberFields.UniformInequality.lD F ≤ 1 + Λ + Real.log |(discr F : ℝ)| := by unfold AbcNumberFields.UniformInequality.lD; linarith
  have hΛY : Λ ≤ 1 + Λ + Real.log |(discr F : ℝ)| := by linarith
  generalize hYdef : 1 + Λ + Real.log |(discr F : ℝ)| = Y at hLY hLY' hΛY ⊢
  have hY1 : 1 ≤ Y := by rw [← hYdef]; linarith
  have hY0 : 0 ≤ Y := by linarith
  obtain ⟨kS, kd, kd2, kN, k2⟩ := integralPointConst_bounds a N (finrank ℚ F) ha
  generalize hKdef : (integralPointConst a N (finrank ℚ F) : ℝ) = K at kS kd kd2 kN k2 ⊢
  have hKY : 2 * Y ≤ K * Y := mul_le_mul_of_nonneg_right k2 hY0
  have hh : 0 ≤ AbcVojtaHyperbolicity.ht t' := div_nonneg (Height.zero_le_logHeight₁ t') (Nat.cast_nonneg _)
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have hlog2' : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  obtain ⟨z₀, x₀, hx0, hzx, hlx, hlz, -, hNx, hm⟩ :=
    AbcNumberFields.F.representativeOf AbcNumberFields.F.minkowskiUpper AbcNumberFields.F.heightFraction AbcNumberFields.F.houseCalculus F t' (Real.log 2)
      hlog2' (fun w => by rw [Real.exp_log two_pos]; exact ht2 w)
  generalize hHdef : AbcVojtaHyperbolicity.ht t' = h at hh hlx hlz hNx ⊢
  have hxF : (x₀ : F) ≠ 0 := by exact_mod_cast hx0
  have hxh : house (x₀ : F) ≤ Real.exp (h + Y) :=
    (house_le_exp_logHouse₃ x₀).trans (Real.exp_le_exp.2 (by linarith))
  have hzh : house (z₀ : F) ≤ Real.exp (h + 2 * Y) :=
    (house_le_exp_logHouse₃ z₀).trans (Real.exp_le_exp.2 (by linarith))
  set I := Ideal.span {z₀, x₀} with hIdef
  have hI : I ≠ ⊥ := by
    intro hbot
    have : x₀ ∈ I := Ideal.subset_span (by simp)
    rw [hbot, Ideal.mem_bot] at this
    exact hx0 this
  have hk1 : 1 ≤ Ideal.absNorm I := Nat.one_le_iff_ne_zero.2 (fun h0 => hI (Ideal.absNorm_eq_zero_iff.1 h0))
  set m₀ : 𝓞 F := (Ideal.absNorm I : 𝓞 F) with hm₀def
  have hm₀F : ((m₀ : 𝓞 F) : F) = (Ideal.absNorm I : F) := by simp [hm₀def]
  have hm₀h : house ((m₀ : 𝓞 F) : F) = Ideal.absNorm I := by
    rw [hm₀F]
    have := house_intCast (K := F) (Ideal.absNorm I : ℤ)
    simpa using this
  have hdY : (finrank ℚ F : ℝ) * AbcNumberFields.UniformInequality.lD F ≤ finrank ℚ F * Y := mul_le_mul_of_nonneg_left hLY hd0
  have hmh : house ((m₀ : 𝓞 F) : F) ≤ Real.exp (finrank ℚ F * Y) := by
    rw [hm₀h]
    have hpos : (0 : ℝ) < Ideal.absNorm I := by exact_mod_cast hk1
    rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.2 (hm.trans hdY)
  have hm₀0 : m₀ ≠ 0 := by
    intro h0
    have := congrArg (fun w : 𝓞 F => (w : F)) h0
    simp only [hm₀F, map_zero] at this
    have hne : (Ideal.absNorm I : F) ≠ 0 := by exact_mod_cast (show Ideal.absNorm I ≠ 0 by omega)
    exact hne (by simpa using this)
  have hN1 := AbcNumberFields.F.HouseCalculusAux.one_le_absNorm x₀ hx0
  have hNx' : Real.exp (finrank ℚ F * h - finrank ℚ F) ≤ |((Algebra.norm ℤ x₀ : ℤ) : ℝ)| := by
    rw [← Real.exp_log (lt_of_lt_of_le one_pos hN1)]
    refine Real.exp_le_exp.2 (le_trans ?_ hNx)
    have e : (finrank ℚ F : ℝ) * (h - Real.log 2) = finrank ℚ F * h - finrank ℚ F * Real.log 2 := by ring
    have := mul_le_mul_of_nonneg_left hlog2 hd0
    linarith
  obtain ⟨u₁, u₂, hrel, hu₂, hu₁⟩ := exists_bezout_small x₀ z₀ m₀ hx0 hh hLY' hxh hzh hmh hNx'
    (Ideal.absNorm_mem I)
  have hM : (1 : ℝ) ≤ Real.exp (h + 2 * Y) := Real.one_le_exp (by linarith)
  obtain ⟨y, hyF, hy0, hyh⟩ := exists_integral_point hFR (by omega) hcG hpt x₀ z₀ hzx hM
    (hxh.trans (Real.exp_le_exp.2 (by linarith))) hzh
  have hkP : a * N ≤ kP a N := by
    have h1 : a * N ≤ a * N * (a * N ^ 3) := Nat.le_mul_of_pos_right _ (by positivity)
    have h2 : a * N * (a * N ^ 3) = a ^ 2 * N ^ 4 := by ring
    show a * N ≤ n0 a N + 100 * a ^ 2 * N ^ 4 + 5
    nlinarith [Nat.zero_le (n0 a N)]
  have hkD : kP a N ≤ kD a N (finrank ℚ F) := by
    unfold kD
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have hkD2 : 2 ≤ kD a N (finrank ℚ F) := by
    have : 2 ≤ a * N := by nlinarith
    omega
  have hlp : AbcNumberFields.lp (Algebra.norm ℤ x₀) = AbcNumberFields.F.logNorm x₀ := by
    unfold AbcNumberFields.lp AbcNumberFields.F.logNorm
    rw [max_eq_right hN1]
  have hlogK : Real.log 2 ≤ K * Y := by linarith
  refine ⟨m₀, ![x₀, y, z₀, u₁, u₂], fun i => ?_, ?_, fun l => ?_, ?_, ?_, hm₀0, hx0, ?_⟩
  · fin_cases i
    · refine ⟨(totalDegree_toRel_le ha hFR).trans (hkP.trans hkD), fun m => ?_, ?_⟩
      · have hc : ∀ i m, house (((Gi.coeff i).coeff m : 𝓞 F) : F) ≤ Real.exp Λ := by
          intro i m
          have h1 := hcG i m
          rw [Real.log_le_iff_le_exp (by positivity)] at h1
          exact (le_max_right _ _).trans h1
        have hb := house_coeff_toRel_le hFR (Real.exp_pos Λ).le hc m
        have hb' : house (((toRel Gi).coeff m : 𝓞 F) : F) ≤ Real.exp (N + Λ) := by
          refine hb.trans ?_
          rw [Real.exp_add]
          gcongr
          linarith [Real.add_one_le_exp (N : ℝ)]
        refine (logHouse_le_of_house_le₂ _ (by positivity) hb').trans ?_
        have hNY : (N : ℝ) ≤ N * Y := le_mul_of_one_le_right (by positivity) hY1
        have hNK : ((N : ℝ) + 1) * Y ≤ K * Y := mul_le_mul_of_nonneg_right kN hY0
        have e : ((N : ℝ) + 1) * Y = N * Y + Y := by ring
        linarith
      · show MvPolynomial.eval _ (toRel Gi) = 0
        rw [eval_toRel]
        exact hy0
    · refine ⟨?_, fun m => ?_, ?_⟩
      · show (MvPolynomial.C m₀ - MvPolynomial.X 3 * MvPolynomial.X 0 - MvPolynomial.X 4 * MvPolynomial.X 2 :
          MvPolynomial (Fin 5) (𝓞 F)).totalDegree ≤ _
        refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ((MvPolynomial.totalDegree_sub _ _).trans
          (max_le ?_ ?_)) ?_)
        · rw [MvPolynomial.totalDegree_C]; omega
        · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]; omega
        · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]; omega
      · have h1F : house (1 : F) = 1 := by simpa using house_intCast (K := F) 1
        have hXX : ∀ i j : Fin 5, house ((((MvPolynomial.X i * MvPolynomial.X j : MvPolynomial (Fin 5) (𝓞 F)).coeff m :
            𝓞 F)) : F) ≤ 1 := by
          intro i j
          classical
          rw [MvPolynomial.coeff_X_mul']
          split_ifs
          · rw [MvPolynomial.coeff_X']
            split_ifs
            · simpa using h1F.le
            · simp [NumberField.house]
          · simp [NumberField.house]
        have hC : house ((((MvPolynomial.C m₀ : MvPolynomial (Fin 5) (𝓞 F)).coeff m : 𝓞 F)) : F) ≤
            house ((m₀ : 𝓞 F) : F) := by
          classical
          rw [MvPolynomial.coeff_C]
          split_ifs
          · exact le_rfl
          · simp [NumberField.house, house_nonneg]
        have hb : house ((((MvPolynomial.C m₀ - MvPolynomial.X 3 * MvPolynomial.X 0 - MvPolynomial.X 4 *
            MvPolynomial.X 2 : MvPolynomial (Fin 5) (𝓞 F)).coeff m : 𝓞 F)) : F) ≤
            Real.exp (finrank ℚ F * Y + 2) := by
          rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_sub]
          push_cast
          have e3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
          have e0 : 1 ≤ Real.exp (finrank ℚ F * Y) := Real.one_le_exp (by positivity)
          have e4 : 3 * Real.exp (finrank ℚ F * Y) ≤ Real.exp 2 * Real.exp (finrank ℚ F * Y) :=
            mul_le_mul_of_nonneg_right e3 (Real.exp_pos _).le
          calc _ ≤ house _ + house _ + house _ := by
                refine (house_sub_le_add _ _).trans ?_
                gcongr
                exact house_sub_le_add _ _
            _ ≤ house ((m₀ : 𝓞 F) : F) + 1 + 1 := by linarith [hC, hXX 3 0, hXX 4 2]
            _ ≤ Real.exp 2 * Real.exp (finrank ℚ F * Y) := by linarith
            _ = Real.exp (finrank ℚ F * Y + 2) := by rw [← Real.exp_add, add_comm]
        show AbcNumberFields.UniformInequality.lh _ ≤ _
        refine (logHouse_le_of_house_le₂ _ (by positivity) hb).trans ?_
        have := mul_le_mul_of_nonneg_right kd2 hY0
        have e : ((finrank ℚ F : ℝ) + 2) * Y = finrank ℚ F * Y + 2 * Y := by ring
        linarith
      · show MvPolynomial.eval _ (MvPolynomial.C m₀ - MvPolynomial.X 3 * MvPolynomial.X 0 - MvPolynomial.X 4 *
          MvPolynomial.X 2) = 0
        simp only [map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
        simp only [Matrix.cons_val]
        linear_combination -hrel
  · refine (logHouse_le_of_house_le₂ _ (by positivity) hmh).trans ?_
    have := mul_le_mul_of_nonneg_right kd2 hY0
    have e : ((finrank ℚ F : ℝ) + 2) * Y = finrank ℚ F * Y + 2 * Y := by ring
    linarith
  · fin_cases l
    · show AbcNumberFields.UniformInequality.lh x₀ ≤ 1 * _
      linarith
    · show AbcNumberFields.UniformInequality.lh y ≤ (a : ℝ) * _
      have hb : house ((y : 𝓞 F) : F) ≤ Real.exp (N + a * N + Λ + a * (h + 2 * Y)) := by
        refine hyh.trans ?_
        have e1 : (N : ℝ) ≤ Real.exp N := by linarith [Real.add_one_le_exp (N : ℝ)]
        have e2 : (a : ℝ) * N + 1 ≤ Real.exp (a * N) := Real.add_one_le_exp _
        have e3 : Real.exp (h + 2 * Y) ^ a = Real.exp (a * (h + 2 * Y)) := (Real.exp_nat_mul _ _).symm
        rw [e3]
        calc (N : ℝ) * (((a : ℝ) * N + 1) * Real.exp Λ * Real.exp (a * (h + 2 * Y)))
            ≤ Real.exp N * (Real.exp (a * N) * Real.exp Λ * Real.exp (a * (h + 2 * Y))) := by gcongr
          _ = _ := by rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
      refine (logHouse_le_of_house_le₂ _ (by positivity) hb).trans ?_
      have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
      have haN : (N : ℝ) ≤ a * N := le_mul_of_one_le_left (by positivity) ha'
      exact le_weight_a ha' hY1 hΛY (S := (a : ℝ) * N + finrank ℚ F + 2) (by linarith) (by positivity) kS
    · show AbcNumberFields.UniformInequality.lh z₀ ≤ 1 * _
      linarith
    · show AbcNumberFields.UniformInequality.lh u₁ ≤ 1 * _
      exact le_weight_one hY0 kd (logHouse_le_of_house_le₂ _ (by positivity) hu₁)
    · show AbcNumberFields.UniformInequality.lh u₂ ≤ 1 * _
      exact le_weight_one hY0 (by linarith) (logHouse_le_of_house_le₂ _ (by positivity) hu₂)
  · show _ ≤ AbcNumberFields.lp (Algebra.norm ℤ x₀)
    rw [hlp]
    refine le_trans ?_ hNx
    exact mul_le_mul_of_nonneg_left (by linarith) hd0
  · show AbcNumberFields.lp (Algebra.norm ℤ x₀) ≤ _
    rw [hlp]
    refine (AbcNumberFields.F.HouseCalculusAux.lNm_bounds x₀ hx0).2.trans ?_
    exact mul_le_mul_of_nonneg_left (by linarith) hd0
  · have hΔ := eval_res_mul_ne_zero (form_toFieldPoly hFR) hxF h1t
    have hz : (x₀ : F) * t' = (z₀ : F) := by rw [hzx, mul_comm]
    rw [hz] at hΔ
    exact hΔ

end AbcNumberFields.D
