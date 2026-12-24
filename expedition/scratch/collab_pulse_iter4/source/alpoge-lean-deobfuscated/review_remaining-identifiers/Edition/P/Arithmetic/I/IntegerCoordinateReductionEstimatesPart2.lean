/- Reading edition
Combines logarithmic height estimates, polynomial scaling identities and explicit degree
bounds to verify the integer coordinate conditions for number field reduction.
-/

module
public import P.Arithmetic.I.IntegralGeneratorsAndWittEmbeddingsPart2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField

namespace IntegerCoordinateEstimates

theorem integerLogHeight_zero4 : integerLogHeight 0 = 0 := by simp [integerLogHeight]

theorem integerLogHeight_mul_le3 (x y : ℤ) : integerLogHeight (x * y) ≤ integerLogHeight x + integerLogHeight y := by
  unfold integerLogHeight
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · rw [Int.cast_mul, abs_mul]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity)

theorem integerLogHeight_le_of_abs_le {x y : ℤ} (h : |x| ≤ |y|) : integerLogHeight x ≤ integerLogHeight y := by
  unfold integerLogHeight
  refine Real.log_le_log (by positivity) (max_le_max le_rfl ?_)
  exact_mod_cast h

theorem integerLogHeight_abs (x : ℤ) : integerLogHeight |x| = integerLogHeight x := by
  unfold integerLogHeight
  rw [Int.cast_abs, abs_abs]

theorem integerLogHeight_pow_le (x : ℤ) (n : ℕ) : integerLogHeight (x ^ n) ≤ n * integerLogHeight x := by
  induction n with
  | zero => simp [integerLogHeight]
  | succ n ih =>
    rw [pow_succ]
    have := integerLogHeight_mul_le3 (x ^ n) x
    push_cast
    linarith

theorem integerLogHeight_sign_mul (b : Prop) [Decidable b] (r : ℤ) : integerLogHeight ((if b then 1 else -1) * r) = integerLogHeight r := by
  split_ifs
  · rw [one_mul]
  · unfold integerLogHeight
    rw [neg_one_mul, Int.cast_neg, abs_neg]

theorem one_le_generator_height_factor (k : ℕ) : 1 ≤ importedPrimitiveElementConstant k := Nat.succ_le_of_lt (by unfold importedPrimitiveElementConstant; positivity)

theorem generator_height_factor_mono {d k : ℕ} (h : d ≤ k) : importedPrimitiveElementConstant d ≤ importedPrimitiveElementConstant k := by
  unfold importedPrimitiveElementConstant
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

theorem norm_form_height_factor_mono {d k : ℕ} (h : d ≤ k) : importedNormFormConstant d ≤ importedNormFormConstant k := by
  unfold importedNormFormConstant
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

theorem coordinate_height_factor_le_diagonal {d k : ℕ} (h : d ≤ k) : importedCRel d k ≤ importedCRel k k := by
  unfold importedCRel
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

theorem scaled_generator_factor_le_bound (k : ℕ) : 32 * (k + 1) ^ 2 * importedPrimitiveElementConstant k ≤ importedBlockSize k := by
  unfold importedBlockSize
  exact Nat.mul_le_mul_left _ (by omega)

theorem coordinate_add_generator_le_bound (k : ℕ) : importedCRel k k + importedPrimitiveElementConstant k ≤ importedBlockSize k := by
  unfold importedBlockSize
  have h1 : 1 ≤ 32 * (k + 1) ^ 2 := Nat.succ_le_of_lt (by positivity)
  calc importedCRel k k + importedPrimitiveElementConstant k ≤ 1 * (importedCRel k k + importedNormFormConstant k + importedPrimitiveElementConstant k) := by omega
    _ ≤ 32 * (k + 1) ^ 2 * (importedCRel k k + importedNormFormConstant k + importedPrimitiveElementConstant k) := Nat.mul_le_mul_right _ h1

theorem norm_form_factor_le_bound (k : ℕ) : importedNormFormConstant k ≤ importedBlockSize k := by
  unfold importedBlockSize
  have h1 : 1 ≤ 32 * (k + 1) ^ 2 := Nat.succ_le_of_lt (by positivity)
  calc importedNormFormConstant k ≤ 1 * (importedCRel k k + importedNormFormConstant k + importedPrimitiveElementConstant k) := by omega
    _ ≤ 32 * (k + 1) ^ 2 * (importedCRel k k + importedNormFormConstant k + importedPrimitiveElementConstant k)    := Nat.mul_le_mul_right _ h1

theorem number_field_reduction_inequalities {d k : ℕ} (hdk : d ≤ k) (hk : 1 ≤ k) :
    20 * k ^ 2 * importedPrimitiveElementConstant d ≤ importedBlockSize k ∧ importedCRel d k + 1 ≤ importedBlockSize k ∧ importedNormFormConstant d ≤ importedBlockSize k ∧ 20 * d * importedPrimitiveElementConstant d ≤ importedBlockSize k ∧
      2 * k + 2 ≤ importedBlockSize k ∧ importedPrimitiveElementConstant d ≤ importedBlockSize k := by
  have b := scaled_generator_factor_le_bound k
  have c1 := generator_height_factor_mono hdk
  have t1 := one_le_generator_height_factor k
  have hKLeSq : k ≤ k ^ 2 := Nat.le_self_pow (by norm_num) k
  have e1 : 20 * k ^ 2 * importedPrimitiveElementConstant d ≤ 32 * (k + 1) ^ 2 * importedPrimitiveElementConstant k :=
    Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left (by omega) 2)) c1
  refine ⟨e1.trans b, ?_, (norm_form_height_factor_mono hdk).trans (norm_form_factor_le_bound k), ?_, ?_, ?_⟩
  · have := coordinate_height_factor_le_diagonal (k := k) hdk
    have := coordinate_add_generator_le_bound k
    omega
  · exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 20 (hdk.trans hKLeSq))) (e1.trans b)
  · have e2 : 32 * (k + 1) ^ 2 * 1 ≤ 32 * (k + 1) ^ 2 * importedPrimitiveElementConstant k := Nat.mul_le_mul_left _ t1
    have hExpEqPow2 : 2 * k + 2 ≤ 32 * (k + 1) ^ 2 := by nlinarith
    omega
  · have : importedPrimitiveElementConstant d ≤ 20 * k ^ 2 * importedPrimitiveElementConstant d := Nat.le_mul_of_pos_left _ (by positivity)
    exact this.trans (e1.trans b)

theorem intCast_eval_eq_eval_map {σ R : Type} [CommRing R] (g : σ → ℤ) (P : MvPolynomial σ ℤ) :
    ((eval g P : ℤ) : R) = eval (fun s => (g s : R)) (map (Int.castRingHom R) P) := by
  induction P using MvPolynomial.induction_on <;> simp_all

theorem eval_aeval_eq_eval_comp {σ τ R : Type} [CommRing R] (g : τ → R) (h : σ → MvPolynomial τ R)
    (P : MvPolynomial σ R) : eval g (aeval h P) = eval (fun l => eval g (h l)) P := by
  induction P using MvPolynomial.induction_on <;> simp_all

theorem eval_scaled_polynomial_at_scaled_point {σ R : Type} [CommRing R] (Δ : R) (e : ℕ) (P : MvPolynomial σ R) (x : σ → R)
    (hP : P.totalDegree ≤ e) : eval (fun l => Δ * x l) (scaleByComplementaryDegree Δ e P) = Δ ^ e * eval x P := by
  unfold scaleByComplementaryDegree
  rw [map_sum, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [eval_monomial]
  have hSumLe : ∑ i ∈ m.support, m i ≤ e := (le_totalDegree hm).trans hP
  simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have : Δ ^ e = Δ ^ (e - ∑ i ∈ m.support, m i) * Δ ^ (∑ i ∈ m.support, m i) := by
    rw [← pow_add, Nat.sub_add_cancel hSumLe]
  rw [this]
  ring

theorem norm_int_cast_eq_pow_finrank2 {F : Type} [Field F] [NumberField F] (Δ : ℤ) :
    Algebra.norm ℤ ((Δ : 𝓞 F)) = Δ ^ Module.finrank ℚ F := by
  have h1 := Algebra.coe_norm_int ((Δ : 𝓞 F))
  have h2 : (((Δ : 𝓞 F)) : F) = algebraMap ℚ F (Δ : ℚ) := by simp
  rw [h2, Algebra.norm_algebraMap] at h1
  exact_mod_cast h1

end IntegerCoordinateEstimates

open IntegerCoordinateEstimates in
theorem integer_coordinate_conditions : ExistsGoodPrimeIntegerVanishing := by
  intro F _ _ d ι κ _ _ _ n s k J₀ Q θ f Δ co Nf ρ' J z ρ u g τ γ M
    hT _ _ hdk hnNonneg hnk _ hNatDeg hApply9 hEqvScaled hRhoDegree hParamBound10 hPolyEq3 hC hJ₀ hIndexJ hz hρ hst hM hLeJ
  have hk : 1 ≤ k := by omega
  obtain ⟨f1, f2, hFactorialBound, hReductionConstraint, hReductionSpec, hWeightBound⟩ := number_field_reduction_inequalities hdk hk
  have hD : 1 ≤ logDiscriminantScale F := one_le_log_discriminant_scale F
  have hD0 : 0 ≤ logDiscriminantScale F := by linarith only [hD]
  have hOneLeKReal : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hS1 : (1 : ℝ) ≤ (importedBlockSize k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (number_field_reduction_bound_pos k)
  have hCastSuccMulBlock : (((Q + 1) * importedBlockSize k : ℕ) : ℝ) = ((Q : ℝ) + 1) * (importedBlockSize k : ℝ) := by push_cast; ring
  have hQNonneg : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hSuccBlockScaleLeJ : (((Q + 1) * importedBlockSize k : ℕ) : ℝ) * logDiscriminantScale F ≤ J := hIndexJ
  have hBlockScaleLeJ : (importedBlockSize k : ℝ) * logDiscriminantScale F ≤ J := by
    have : (importedBlockSize k : ℝ) ≤ (((Q + 1) * importedBlockSize k : ℕ) : ℝ) := by
      rw [hCastSuccMulBlock]
      exact le_mul_of_one_le_left (by linarith only [hS1]) (by linarith only [hQNonneg])
    exact (mul_le_mul_of_nonneg_right this hD0).trans hSuccBlockScaleLeJ
  have hJPos : 0 < J := by nlinarith only [hBlockScaleLeJ, hS1, hD]
  have hA : ∀ c : ℕ, c ≤ importedBlockSize k → (c : ℝ) * logDiscriminantScale F ≤ J := fun c hc =>
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hD0).trans hBlockScaleLeJ
  have hQ : ∀ y : ℝ, y ≤ (importedBlockSize k : ℝ) * logDiscriminantScale F → (Q : ℝ) * y ≤ J := by
    intro y hy
    have h1 : (Q : ℝ) * y ≤ Q * ((importedBlockSize k : ℝ) * logDiscriminantScale F) := mul_le_mul_of_nonneg_left hy hQNonneg
    have h2 : 0 ≤ (importedBlockSize k : ℝ) * logDiscriminantScale F := mul_nonneg (by positivity) hD0
    rw [hCastSuccMulBlock] at hSuccBlockScaleLeJ
    linarith only [h1, h2, hSuccBlockScaleLeJ]
  generalize hDegLe21 : (((Q + 1) * importedBlockSize k : ℕ) : ℝ) = W at hCastSuccMulBlock hSuccBlockScaleLeJ hParamBound10
  have hWeightMulJEq : inverseQuadraticExponent k * J = J / (20 * (k : ℝ) ^ 2) := by unfold inverseQuadraticExponent; ring
  have hErrorLe8 : inverseQuadraticExponent k ≤ 1 / 20 := by
    unfold inverseQuadraticExponent
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hOneLeKReal]
  have hNonneg : 0 ≤ inverseQuadraticExponent k := by unfold inverseQuadraticExponent; positivity
  have hzC : ∀ q : ι × Fin d, integerLogHeight (co (z q.1) q.2) ≤ (τ q.1 + inverseQuadraticExponent k) * J ∧ τ q.1 + inverseQuadraticExponent k ≤ 1 / 4 := by
    intro q
    have h1 := hT.heightBound3 (z q.1) q.2
    have h2 := (hz q.1).1
    have h3 : (importedPrimitiveElementConstant d : ℝ) * logDiscriminantScale F ≤ inverseQuadraticExponent k * J := by
      rw [hWeightMulJEq, le_div_iff₀ (by positivity)]
      have := hA _ f1
      push_cast at this
      linarith only [this]
    exact ⟨by linarith only [h1, h2, h3], by linarith only [(hz q.1).2, hErrorLe8]⟩
  have hRhoSpec : ∀ q : κ × Fin d, SmallHeight (importedBlockSize k) Q J (ρ' q) := by
    intro q
    refine ⟨(hRhoDegree q).trans (by omega), fun m => ?_⟩
    have h1 := hParamBound10 q m
    have hWPos : 0 < W := by rw [hCastSuccMulBlock]; exact mul_pos (by positivity) (by linarith only [hS1])
    have hx0 : 0 ≤ J / W := div_nonneg hJPos.le hWPos.le
    have hxW : W * (J / W) = J := mul_div_cancel₀ J hWPos.ne'
    have hScaleLeDiv : logDiscriminantScale F ≤ J / W := by rw [le_div_iff₀ hWPos]; linarith only [hSuccBlockScaleLeJ]
    have c2 : (1 : ℝ) + importedCRel d k ≤ importedBlockSize k := by exact_mod_cast (by omega : 1 + importedCRel d k ≤ importedBlockSize k)
    have h2 : (importedCRel d k : ℝ) * logDiscriminantScale F ≤ importedCRel d k * (J / W) :=
      mul_le_mul_of_nonneg_left hScaleLeDiv (Nat.cast_nonneg _)
    have h3 : ((1 : ℝ) + importedCRel d k) * (J / W) ≤ importedBlockSize k * (J / W) := mul_le_mul_of_nonneg_right c2 hx0
    have h4 : integerLogHeight ((ρ' q).coeff m) ≤ importedBlockSize k * (J / W) := by linarith only [h1, h2, h3]
    have h5 : (Q : ℝ) * integerLogHeight ((ρ' q).coeff m) ≤ Q * (importedBlockSize k * (J / W)) := mul_le_mul_of_nonneg_left h4 hQNonneg
    have hSuccBlockMulDivEqJ : ((Q : ℝ) + 1) * importedBlockSize k * (J / W) = J := by rw [← hCastSuccMulBlock]; exact hxW
    have hBlockMulDivNonneg : 0 ≤ (importedBlockSize k : ℝ) * (J / W) := mul_nonneg (Nat.cast_nonneg _) hx0
    linarith only [h5, hSuccBlockMulDivEqJ, hBlockMulDivNonneg]
  have hRhoEvalZero : ∀ q : κ × Fin d, eval (fun q : ι × Fin d => co (z q.1) q.2) (ρ' q) = 0 := by
    rintro ⟨i, b⟩
    have H := congrArg (eval (fun q : ι × Fin d => ((co (z q.1) q.2 : ℤ) : 𝓞 F))) (hPolyEq3 i)
    rw [eval_aeval_eq_eval_comp] at H
    have hl : (fun l : ι => eval (fun q : ι × Fin d => ((co (z q.1) q.2 : ℤ) : 𝓞 F))
        (∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a))) = fun l => (Δ : 𝓞 F) * z l := by
      funext l
      rw [hT.coord (z l), map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_mul, eval_C, eval_X, zsmul_eq_mul]
      exact mul_comm _ _
    rw [hl, eval_scaled_polynomial_at_scaled_point _ _ _ _ (by have := (hρ i).1; omega), (hρ i).2.2, mul_zero, map_sum] at H
    have H' : ∑ c : Fin d, (eval (fun q : ι × Fin d => co (z q.1) q.2) (ρ' (i, c))) • θ ^ (c : ℕ) = 0 := by
      refine Eq.trans ?_ H
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [map_mul, eval_C, zsmul_eq_mul, intCast_eval_eq_eval_map]
      exact mul_comm _ _
    exact Fintype.linearIndependent_iff.1 hT.indep _ H' b
  have hnorm : ∀ x : 𝓞 F, eval (co x) Nf = Δ ^ d * Algebra.norm ℤ x := by
    intro x
    rw [hEqvScaled, ← hT.coord x, map_mul, norm_int_cast_eq_pow_finrank2, hT.rank]
  have hSignedNormEval : ∀ j, eval (fun q : ι × Fin d => co (z q.1) q.2) (signedNormForm co Nf z u j) =
      |Δ ^ d * Algebra.norm ℤ (z (u j))| := by
    intro j
    unfold signedNormForm
    rw [map_mul, eval_C, eval_rename]
    have : (fun q : ι × Fin d => co (z q.1) q.2) ∘ (fun a => (u j, a)) = co (z (u j)) := by
      funext a
      rfl
    rw [this, hnorm]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [abs_of_neg (not_le.1 h)]
      ring
  have hSignedNormSpec : ∀ j < s, (∀ _f : Unit, SmallHeight (importedBlockSize k) Q J (signedNormForm co Nf z u j) ∧ g j ≤ importedBlockSize k ∧
        0 < eval (fun q : ι × Fin d => co (z q.1) q.2) (signedNormForm co Nf z u j) ∧
        integerLogHeight (eval (fun q : ι × Fin d => co (z q.1) q.2) (signedNormForm co Nf z u j)) ≤ J / 4) ∧
      Pairwise (fun _f _f' : Unit => IsCoprime (eval (fun q : ι × Fin d => co (z q.1) q.2) (signedNormForm co Nf z u j))
        (eval (fun q : ι × Fin d => co (z q.1) q.2) (signedNormForm co Nf z u j))) ∧
      0 ≤ γ j + inverseQuadraticExponent k * k ∧
      γ j + inverseQuadraticExponent k * k + 1 / (importedBlockSize k : ℝ) ≤ ∑ _f : Unit, (g j : ℝ) *
        (integerLogHeight (eval (fun q : ι × Fin d => co (z q.1) q.2) (signedNormForm co Nf z u j)) / J) := by
    intro j hj
    obtain ⟨hgk, hStageCondition, hStageBound, hGapLe⟩ := hst j hj
    have hNormNe : Algebra.norm ℤ (z (u j)) ≠ 0 := by
      intro h0
      rw [h0, integerLogHeight_zero4, zero_div, mul_zero] at hGapLe
      have : (0 : ℝ) < 1 / k := by positivity
      linarith only [hGapLe, hStageBound, this]
    have hScaledNormNeZero : Δ ^ d * Algebra.norm ℤ (z (u j)) ≠ 0 := mul_ne_zero (pow_ne_zero _ hT.ne) hNormNe
    have hNormHeightLeScaled : integerLogHeight (Algebra.norm ℤ (z (u j))) ≤ integerLogHeight (Δ ^ d * Algebra.norm ℤ (z (u j))) := by
      apply integerLogHeight_le_of_abs_le
      rw [abs_mul, abs_pow]
      exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (Int.one_le_abs hT.ne))
    have hScaledNormHeightLe : integerLogHeight (Δ ^ d * Algebra.norm ℤ (z (u j))) ≤ J / 4 := by
      have e1 := integerLogHeight_mul_le3 (Δ ^ d) (Algebra.norm ℤ (z (u j)))
      have e2 := integerLogHeight_pow_le Δ d
      have hExpEqPow2 : (d : ℝ) * integerLogHeight Δ ≤ d * (importedPrimitiveElementConstant d * logDiscriminantScale F) :=
        mul_le_mul_of_nonneg_left hT.discHeight3 (Nat.cast_nonneg _)
      have hPenaltyBound := hA _ hReductionConstraint
      push_cast at hPenaltyBound
      linarith only [e1, e2, hExpEqPow2, hPenaltyBound, hStageCondition]
    refine ⟨fun _ => ⟨⟨?_, fun m => ?_⟩, by omega, ?_, ?_⟩, fun a b h => (h (Subsingleton.elim a b)).elim,
      add_nonneg hStageBound (mul_nonneg hNonneg (Nat.cast_nonneg _)), ?_⟩
    · unfold signedNormForm
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      exact (totalDegree_rename_le _ _).trans (by omega)
    · apply hQ
      unfold signedNormForm
      rw [coeff_C_mul, integerLogHeight_sign_mul]
      have hinj : Function.Injective (fun a : Fin d => (u j, a)) := fun a b h => congrArg Prod.snd h
      have hb : integerLogHeight ((rename (fun a : Fin d => (u j, a)) Nf).coeff m) ≤ importedNormFormConstant d * logDiscriminantScale F := by
        by_cases h : ∃ b : Fin d →₀ ℕ, b.mapDomain (fun a : Fin d => (u j, a)) = m
        · obtain ⟨b, rfl⟩ := h
          rw [coeff_rename_mapDomain _ hinj]
          exact hApply9 b
        · rw [coeff_rename_eq_zero _ Nf m (fun b hb => (h ⟨b, hb⟩).elim), integerLogHeight_zero4]
          exact mul_nonneg (Nat.cast_nonneg _) hD0
      have : (importedNormFormConstant d : ℝ) ≤ importedBlockSize k := by exact_mod_cast hFactorialBound
      exact hb.trans (mul_le_mul_of_nonneg_right this hD0)
    · rw [hSignedNormEval]
      exact abs_pos.mpr hScaledNormNeZero
    · rw [hSignedNormEval, integerLogHeight_abs]
      exact hScaledNormHeightLe
    · rw [Fintype.sum_unique, hSignedNormEval, integerLogHeight_abs]
      have hKCastNeZero : (k : ℝ) ≠ 0 := by positivity
      have e1 : inverseQuadraticExponent k * k = 1 / 20 * (1 / k) := by
        unfold inverseQuadraticExponent
        field_simp
      have hTwoKLeBlock : (2 * k : ℝ) ≤ importedBlockSize k := by exact_mod_cast (by omega : 2 * k ≤ importedBlockSize k)
      have e2 : 1 / (importedBlockSize k : ℝ) ≤ 1 / (2 * k) := one_div_le_one_div_of_le (by positivity) hTwoKLeBlock
      have hExpEqPow2 : 1 / (2 * (k : ℝ)) = 1 / 2 * (1 / k) := by ring
      have hmono : (g j : ℝ) * (integerLogHeight (Algebra.norm ℤ (z (u j))) / J) ≤
          (g j : ℝ) * (integerLogHeight (Δ ^ d * Algebra.norm ℤ (z (u j))) / J) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hNormHeightLeScaled hJPos.le) (Nat.cast_nonneg _)
      have hOneDivKPos : (0 : ℝ) < 1 / k := by positivity
      linarith only [hGapLe, e1, e2, hExpEqPow2, hmono, hOneDivKPos]
  have hProductHeightLe : integerLogHeight (M * Δ) ≤ (importedBlockSize k : ℝ) * J := by
    have e1 := integerLogHeight_mul_le3 M Δ
    have e2 := hT.discHeight3
    have hExpEqPow2 := hA _ hWeightBound
    have hPenaltyBound : ((k : ℝ) + 1) * J ≤ importedBlockSize k * J :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k + 1 ≤ importedBlockSize k)) hJPos.le
    linarith only [e1, e2, hExpEqPow2, hPenaltyBound, hLeJ]
  obtain ⟨p, hp, hPCondition, hpk, hPConclusion⟩ := hC J (fun q => co (z q.1) q.2) ρ' (fun j _ => signedNormForm co Nf z u j)
    (fun j _ => g j) (fun q => τ q.1 + inverseQuadraticExponent k) (fun j => γ j + inverseQuadraticExponent k * k) (M * Δ) hJ₀ hzC
    (fun q => ⟨hRhoSpec q, hRhoEvalZero q⟩) hSignedNormSpec (mul_ne_zero hM hT.ne) hProductHeightLe
  exact ⟨p, hp, hPCondition, hpk, fun G hG => hPConclusion G hG⟩

end ArithmeticCore
