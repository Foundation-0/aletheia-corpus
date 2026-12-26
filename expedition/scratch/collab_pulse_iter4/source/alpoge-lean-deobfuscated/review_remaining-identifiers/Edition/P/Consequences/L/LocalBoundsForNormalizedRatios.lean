/- Reading edition
Develops logarithmic absolute value estimates and nonarchimedean determinant bounds, then
expresses specialized derivatives of normalized evaluation ratios using values and inverse
evaluation matrix entries.
-/

module
public import P.Consequences.L.LocalRestrictionAndPointHeightInputs
public import P.Consequences.L.LocalBoundsPipelineStatements
public import P.Arithmetic.N.NormalizedEvaluationDerivatives
public import P.Arithmetic.W.WeightedNumberFieldPlaces
public import P.Arithmetic.W.WeightedHeightInequalities

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2.NormalizedRatioEstimates
open NumberField Module Polynomial IntermediateField ArithmeticCore.V ArithmeticCore.V.Vojta StatementData ArithmeticResults.Curves2 Finset

theorem log_abs_mul {F : Type} [Field F] (w : AbsoluteValue F ℝ) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    Real.log (w (x * y)) = Real.log (w x) + Real.log (w y) := by
  rw [map_mul, Real.log_mul ((w.ne_zero_iff).2 hx) ((w.ne_zero_iff).2 hy)]

theorem log_abs_div {F : Type} [Field F] (w : AbsoluteValue F ℝ) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    Real.log (w (x / y)) = Real.log (w x) - Real.log (w y) := by
  rw [map_div₀, Real.log_div ((w.ne_zero_iff).2 hx) ((w.ne_zero_iff).2 hy)]

theorem log_abs_pow {F : Type} [Field F] (w : AbsoluteValue F ℝ) (x : F) (n : ℕ) :
    Real.log (w (x ^ n)) = n * Real.log (w x) := by
  rw [map_pow, Real.log_pow]

theorem exists_summand_abs_ge_sum {F : Type} [Field F] (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w)
    {A : Type} [Fintype A] [Nonempty A] (f : A → F) : ∃ b, w (∑ a, f a) ≤ w (f b) := by
  classical
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ (fun a => w (f a)) Finset.univ_nonempty
  refine ⟨b, ?_⟩
  have key : ∀ t : Finset A, w (∑ a ∈ t, f a) ≤ w (f b) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert i t hi ih =>
      rw [Finset.sum_insert hi]
      exact (hw _ _).trans (max_le (hb i (Finset.mem_univ i)) ih)
  exact key Finset.univ

theorem nonarch_scaled_dot_pow_le {F : Type} [Field F] (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w) {A : Type}
    [Fintype A] [Nonempty A] (coeff16 : F) (coeffs34 vec : A → F) (m : ℕ) (P μ : ℝ) (hμ : 0 ≤ μ)
    (hc : ∀ b, w (coeff16 * coeffs34 b ^ m) ≤ P) (hEntries7 : ∀ b, w (vec b) ≤ μ) :
    w (coeff16 * (∑ b, coeffs34 b * vec b) ^ m) ≤ P * μ ^ m := by
  obtain ⟨b, hb⟩ := exists_summand_abs_ge_sum w hw fun b => coeffs34 b * vec b
  have h1 : w (∑ b, coeffs34 b * vec b) ≤ w (coeffs34 b) * μ :=
    hb.trans (by rw [map_mul]; exact mul_le_mul_of_nonneg_left (hEntries7 b) (by positivity))
  calc w (coeff16 * (∑ b, coeffs34 b * vec b) ^ m) = w coeff16 * w (∑ b, coeffs34 b * vec b) ^ m := by rw [map_mul, map_pow]
    _ ≤ w coeff16 * (w (coeffs34 b) * μ) ^ m := by gcongr
    _ = w (coeff16 * coeffs34 b ^ m) * μ ^ m := by rw [map_mul, map_pow, mul_pow, mul_assoc]
    _ ≤ P * μ ^ m := by gcongr; exact hc b

theorem abs_le_exp_of_scaled_pow_bound {F : Type} [Field F] (w : AbsoluteValue F ℝ) {coeff16 x : F} (hc : coeff16 ≠ 0) {m : ℕ}
    (hm : 0 < m) {P R : ℝ} (h : w (coeff16 * x ^ m) ≤ P) (hPR : Real.log P ≤ R) :
    w x ≤ Real.exp ((R - Real.log (w coeff16)) / m) := by
  by_cases hx : x = 0
  · rw [hx, map_zero]; exact (Real.exp_pos _).le
  have hpos : 0 < w (coeff16 * x ^ m) := (AbsoluteValue.pos_iff w).2 (mul_ne_zero hc (pow_ne_zero _ hx))
  have hl := (Real.log_le_log hpos h).trans hPR
  rw [log_abs_mul w hc (pow_ne_zero _ hx), log_abs_pow] at hl
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [← Real.exp_log ((AbsoluteValue.pos_iff w).2 hx)]
  refine Real.exp_le_exp.2 ?_
  rw [le_div_iff₀ hm']
  linarith

theorem log_abs_scaled_ratio_le {F : Type} [Field F] (w : AbsoluteValue F ℝ) {s q uVal vVal uPrime3 vPrime : F} {lam : ℝ}
    (hs : s = q * (uVal / vVal / (uPrime3 / vPrime)) / uPrime3) (hs0 : s ≠ 0) (hUValNeZero : uVal ≠ 0) (hOrder9 : vVal ≠ 0) (hZeroBound2 : uPrime3 ≠ 0)
    (hWeightA0 : vPrime ≠ 0) (hq : w q ≤ Real.exp lam) :
    Real.log (w s) ≤ lam + Real.log (w uVal) - Real.log (w vVal) - 2 * Real.log (w uPrime3) + Real.log (w vPrime) := by
  have hqNeZero : q ≠ 0 := by rintro rfl; simp at hs; exact hs0 hs
  have hlq : Real.log (w q) ≤ lam := by
    rw [← Real.log_exp lam]; exact Real.log_le_log ((AbsoluteValue.pos_iff w).2 hqNeZero) hq
  rw [hs, log_abs_div w (by positivity) hZeroBound2, log_abs_mul w hqNeZero (by positivity), log_abs_div w (by positivity)
    (by positivity), log_abs_div w hUValNeZero hOrder9, log_abs_div w hZeroBound2 hWeightA0]
  linarith

theorem log_abs_scaled_determinant_le {F : Type} [Field F] (w : AbsoluteValue F ℝ)
    (hValBound10 : ArithmeticCore.HankelDeterminantsAndCurves.heightBound29.NonarchimedeanDeterminantBound) (hw : IsNonarchimedean w) {A : Type} [Fintype A]
    (σ σ' α β : A → F) {s integerShift κ₁ d : F} {lam ε₀ ε₁ : ℝ}
    (hs : s = integerShift / κ₁ * ((∑ a, α a * σ a) * (∑ b, β b * σ' b) - (∑ b, β b * σ b) * (∑ a, α a * σ' a)) / d ^ 3)
    (hs0 : s ≠ 0) (hNumNeZero4 : integerShift ≠ 0) (hκ₁ : κ₁ ≠ 0) (hd : d ≠ 0)
    (hW : ∀ a b, w (σ a * σ' b - σ' a * σ b) ≤ Real.exp lam ^ 3) (hα : ∀ a, w (α a) ≤ Real.exp ε₀)
    (hβ : ∀ b, w (β b) ≤ Real.exp ε₁) :
    Real.log (w s) ≤ Real.log (w integerShift) - Real.log (w κ₁) + ε₀ + ε₁ + 3 * lam - 3 * Real.log (w d) := by
  set crossTerm := (∑ a, α a * σ a) * (∑ b, β b * σ' b) - (∑ b, β b * σ b) * (∑ a, α a * σ' a)
  have hUniformNeZero : crossTerm ≠ 0 := by rintro h; rw [h] at hs; simp at hs; exact hs0 hs
  have hBoundApp := hValBound10 F w hw A σ σ' α β (Real.exp lam ^ 3) (Real.exp ε₀) (Real.exp ε₁) (by positivity)
    (by positivity) (by positivity) hW hα hβ
  have hLogBound : Real.log (w crossTerm) ≤ ε₀ + ε₁ + 3 * lam := by
    have := Real.log_le_log ((AbsoluteValue.pos_iff w).2 hUniformNeZero) hBoundApp
    rwa [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_exp, Real.log_exp, Real.log_exp] at this
  rw [hs, log_abs_div w (by positivity) (pow_ne_zero _ hd), log_abs_mul w (div_ne_zero hNumNeZero4 hκ₁) hUniformNeZero,
    log_abs_div w hNumNeZero4 hκ₁, log_abs_pow]
  push_cast
  linarith

theorem exists_common_finite_place_support {F : Type} [Field F] [NumberField F]
    (hpf : ArithmeticCore.ReciprocalDifferenceHeights.Frame.Local2.LogProductFormula2) (X : Finset F) {ι : Type} [Finite ι]
    (ν : ι → FinitePlace F → ℝ) (hν : ∀ i, (Function.mulSupport (ν i)).Finite) :
    ∃ T : Finset (FinitePlace F), (∀ x ∈ X, x ≠ 0 → ∀ w : FinitePlace F, Real.log (w x) ≠ 0 → w ∈ T) ∧
      ∀ i w, ν i w ≠ 1 → w ∈ T := by
  classical
  have h1 : (⋃ x ∈ X.filter (· ≠ 0), Function.support fun w : FinitePlace F => Real.log (w x)).Finite :=
    Set.Finite.biUnion (X.filter (· ≠ 0)).finite_toSet fun x hx =>
      (hpf F x (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2).1
  have h2 : (⋃ i, Function.mulSupport (ν i)).Finite := Set.finite_iUnion hν
  refine ⟨(h1.union h2).toFinset, fun x hx h0 w hw => ?_, fun i w hw => ?_⟩
  · rw [Set.Finite.mem_toFinset]
    left
    simp only [Set.mem_iUnion]
    exact ⟨x, Finset.mem_filter.2 ⟨hx, h0⟩, hw⟩
  · rw [Set.Finite.mem_toFinset]
    right
    exact Set.mem_iUnion.2 ⟨i, hw⟩

theorem log_min_of_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log (min x y) = min (Real.log x) (Real.log y) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, min_eq_left (Real.log_le_log hx h)]
  · rw [min_eq_right h, min_eq_right (Real.log_le_log hy h)]

theorem log_max_of_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log (max x y) = max (Real.log x) (Real.log y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (Real.log_le_log hx h)]
  · rw [max_eq_left h, max_eq_left (Real.log_le_log hy h)]

theorem log_mul_inv_inv_mul {x y u v : ℝ} (hx : 0 < x) (hy : 0 < y) (hu : 0 < u) (hWitness : 0 < v) :
    Real.log (x * y⁻¹ * u⁻¹ * v) = Real.log x - Real.log y - Real.log u + Real.log v := by
  rw [Real.log_mul (by positivity) hWitness.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_mul hx.ne' (by positivity), Real.log_inv, Real.log_inv]
  ring

theorem finite_place_nat_cast_le_one11 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (n : ℕ) :
    w (n : F) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (FinitePlace.add_le w _ _).trans (max_le ih (by simp))

theorem infinite_place_nat_cast4 {F : Type} [Field F] (v : InfinitePlace F) (n : ℕ) :
    v (n : F) = n := by
  rw [← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]


theorem log_prod_pow_mul_pow_mul_rpow {A : Type} [Fintype A] (μ : A → ℝ) (e : A → ℕ) (hMuInjective ν x : ℝ) (m : ℕ)
    (hμ : ∀ b, 0 < μ b) (hMuPos5 : 0 < hMuInjective) (hν : 0 < ν) :
    Real.log ((∏ b, μ b ^ e b) * hMuInjective ^ m * ν ^ x) =
      ∑ b, (e b : ℝ) * Real.log (μ b) + m * Real.log hMuInjective + x * Real.log ν := by
  have hp : (∏ b, μ b ^ e b) ≠ 0 := Finset.prod_ne_zero_iff.2 fun b _ => pow_ne_zero _ (hμ b).ne'
  rw [Real.log_mul (mul_ne_zero hp (pow_ne_zero _ hMuPos5.ne')) (Real.rpow_pos_of_pos hν _).ne',
    Real.log_mul hp (pow_ne_zero _ hMuPos5.ne'), Real.log_prod (fun b _ => pow_ne_zero _ (hμ b).ne'),
    Real.log_rpow hν, Real.log_pow]
  simp only [Real.log_pow]

theorem combined_error_bounds {mCard g₂ E rhoMax lo ρ etaV U Q : ℝ} (hCardNonneg9 : 0 ≤ mCard) (hg : 0 ≤ g₂) (hE : 0 ≤ E)
    (hLoNonneg : 0 ≤ lo) (hlo : lo ≤ rhoMax) (hRhoNonneg20 : 0 ≤ ρ) (hρ : ρ ≤ rhoMax) (hEtaVNonneg : 0 ≤ etaV) (hEtaVLe2 : etaV ≤ rhoMax)
    (hU : U = 2 * E + (2 * mCard + 1) * lo) (hQ : Q = ρ + g₂ * U + etaV) :
    2 * Q + 2 * U ≤ 100 * (1 + g₂) * (mCard + 1) * (E + rhoMax) ∧
      8 * (Q + U) + U ≤ 100 * (1 + g₂) * (mCard + 1) * (E + rhoMax) := by
  have hNonnegAux : 0 ≤ rhoMax := hLoNonneg.trans hlo
  have hUNonneg : 0 ≤ U := by rw [hU]; positivity
  have hULe : U ≤ (2 * mCard + 2) * (E + rhoMax) := by
    rw [hU]; nlinarith [mul_le_mul_of_nonneg_left hlo (by positivity : (0 : ℝ) ≤ 2 * mCard + 1)]
  have hgU := mul_le_mul_of_nonneg_left hULe hg
  have hQNonneg : 0 ≤ Q := by rw [hQ]; positivity
  have h1 := mul_nonneg hCardNonneg9 hE
  have h2 := mul_nonneg hCardNonneg9 hNonnegAux
  have h3 := mul_nonneg hg hE
  have h4 := mul_nonneg hg hNonnegAux
  have h5 := mul_nonneg (mul_nonneg hg hCardNonneg9) hE
  have hProdNonneg := mul_nonneg (mul_nonneg hg hCardNonneg9) hNonnegAux
  have hSumLe : 8 * (Q + U) + U ≤ 100 * (1 + g₂) * (mCard + 1) * (E + rhoMax) := by
    rw [hQ]; nlinarith
  exact ⟨by linarith, hSumLe⟩

open ArithmeticCore.HankelDeterminantsAndCurves.heightBound29.NumberFieldPlaces in
theorem ratio_derivative_via_log_derivative {F K : Type} [Field F] [Field K] [Algebra F K] {𝓑 : IntegralBasisData F K} {M : Type}
    [DecidableEq M] (P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ M)) (j : 𝓑.Index2 ↪ M) (o : M) (a₀ a₁ : 𝓑.Index2) (i : M)
    (z : RationalPoint2 P.L F) (hr0 : relativeEvalRatio P j o a₀ a₁ i ≠ 0)
    (m1 : P.pd (.inr i) (relativeEvalRatio P j o a₀ a₁ i) / relativeEvalRatio P j o a₀ a₁ i ∈ z.A) (hRatioMem12 : relativeEvalRatio P j o a₀ a₁ i ∈ z.A)
    (d0 : normalizedEvaluation P j a₀ i ∈ z.A) (hInvMem55 : (normalizedEvaluation P j a₀ i)⁻¹ ∈ z.A)
    (hValRatio2 : z.val (relativeEvalRatio P j o a₀ a₁ i) = z.val (normalizedEvaluation P j a₁ i) * (z.val (normalizedEvaluation P j a₁ o))⁻¹ *
      (z.val (normalizedEvaluation P j a₀ i))⁻¹ * z.val (normalizedEvaluation P j a₀ o)) :
    z.val (normalizedFactor2 P j o a₀ a₁ i) =
      z.val (P.pd (.inr i) (relativeEvalRatio P j o a₀ a₁ i) / relativeEvalRatio P j o a₀ a₁ i) *
        (z.val (normalizedEvaluation P j a₁ i) / z.val (normalizedEvaluation P j a₁ o) /
          (z.val (normalizedEvaluation P j a₀ i) / z.val (normalizedEvaluation P j a₀ o))) / z.val (normalizedEvaluation P j a₀ i) := by
  have hsl' : normalizedFactor2 P j o a₀ a₁ i = P.pd (.inr i) (relativeEvalRatio P j o a₀ a₁ i) / relativeEvalRatio P j o a₀ a₁ i *
      relativeEvalRatio P j o a₀ a₁ i * (normalizedEvaluation P j a₀ i)⁻¹ := by
    rw [div_mul_cancel₀ _ hr0, ← div_eq_mul_inv]
    rfl
  rw [hsl', mem_and_val_mul z (z.A.mul_mem m1 hRatioMem12) hInvMem55, mem_and_val_mul z m1 hRatioMem12, val_inv21 z d0 hInvMem55, hValRatio2]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring

open ArithmeticCore.HankelDeterminantsAndCurves.heightBound29.NumberFieldPlaces ArithmeticCore.HankelDeterminantsAndCurves.heightBound29.EvaluationDerivatives in
theorem ratio_derivative_determinant_formula {F K : Type} [Field F] [Field K] [Algebra F K] {𝓑 : IntegralBasisData F K} {M : Type}
    [DecidableEq M] (P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ M)) (j : 𝓑.Index2 ↪ M) {o i : M} (a₀ a₁ : 𝓑.Index2)
    (z : RationalPoint2 P.L F) (hi : i ∉ Set.range j) (hiNeO : o ≠ i)
    (d0 : normalizedEvaluation P j a₀ i ∈ z.A) (hInvMem53 : (normalizedEvaluation P j a₀ i)⁻¹ ∈ z.A) (d1 : normalizedEvaluation P j a₁ i ∈ z.A)
    (e0 : normalizedEvaluation P j a₀ o ∈ z.A) (e1 : normalizedEvaluation P j a₁ o ∈ z.A) (hInvMem54 : (normalizedEvaluation P j a₁ o)⁻¹ ∈ z.A)
    (hdc : ∀ a b, inverseEvaluationEntry P j a b ∈ z.A)
    (hEntries7 : ∀ b, coordinateValue P (.inr i) b ∈ z.A ∧ P.x (.inr i) (𝓑.D (𝓑.s b)) ∈ z.A)
    (hZeroBound2 : normalizedEvaluation P j a₀ i ≠ 0) (hWeightA0 : normalizedEvaluation P j a₀ o ≠ 0) (hOrder9 : normalizedEvaluation P j a₁ o ≠ 0) :
    z.val (normalizedFactor2 P j o a₀ a₁ i) = z.val (normalizedEvaluation P j a₀ o) / z.val (normalizedEvaluation P j a₁ o) *
      ((∑ b, z.val (inverseEvaluationEntry P j a₀ b) * z.val (coordinateValue P (.inr i) b)) *
          (∑ b, z.val (inverseEvaluationEntry P j a₁ b) * z.val (P.x (.inr i) (𝓑.D (𝓑.s b)))) -
        (∑ b, z.val (inverseEvaluationEntry P j a₁ b) * z.val (coordinateValue P (.inr i) b)) *
          (∑ b, z.val (inverseEvaluationEntry P j a₀ b) * z.val (P.x (.inr i) (𝓑.D (𝓑.s b))))) /
      z.val (normalizedEvaluation P j a₀ i) ^ 3 := by
  have hEvalSum : ∀ a, z.val (normalizedEvaluation P j a i) =
      ∑ b, z.val (inverseEvaluationEntry P j a b) * z.val (coordinateValue P (.inr i) b) := fun a => by
    unfold normalizedEvaluation
    rw [val_sum9 z _ _ (fun b _ => z.A.mul_mem (hdc a b) (hEntries7 b).1)]
    exact Finset.sum_congr rfl fun b _ => mem_and_val_mul z (hdc a b) (hEntries7 b).1
  have hSumMem12 : ∀ a, (∑ b, inverseEvaluationEntry P j a b * P.x (.inr i) (𝓑.D (𝓑.s b))) ∈ z.A := fun a =>
    z.A.sum_mem fun b _ => z.A.mul_mem (hdc a b) (hEntries7 b).2
  have hValSum3 : ∀ a, z.val (∑ b, inverseEvaluationEntry P j a b * P.x (.inr i) (𝓑.D (𝓑.s b))) =
      ∑ b, z.val (inverseEvaluationEntry P j a b) * z.val (P.x (.inr i) (𝓑.D (𝓑.s b))) := fun a => by
    rw [val_sum9 z _ _ (fun b _ => z.A.mul_mem (hdc a b) (hEntries7 b).2)]
    exact Finset.sum_congr rfl fun b _ => mem_and_val_mul z (hdc a b) (hEntries7 b).2
  have hPairApp := residue_ratio_eq_derivative_quotient P j a₀ a₁ hi hiNeO hZeroBound2 hWeightA0 hOrder9
  rw [pd_normalized_evaluation P j hi, pd_normalized_evaluation P j hi] at hPairApp
  set W : P.L := normalizedEvaluation P j a₀ i * (∑ b, inverseEvaluationEntry P j a₁ b * P.x (.inr i) (𝓑.D (𝓑.s b))) -
    normalizedEvaluation P j a₁ i * (∑ b, inverseEvaluationEntry P j a₀ b * P.x (.inr i) (𝓑.D (𝓑.s b))) with hCast2
  have hWMem : W ∈ z.A := z.A.sub_mem (z.A.mul_mem d0 (hSumMem12 a₁)) (z.A.mul_mem d1 (hSumMem12 a₀))
  have hWVal : z.val W = (∑ b, z.val (inverseEvaluationEntry P j a₀ b) * z.val (coordinateValue P (.inr i) b)) *
        (∑ b, z.val (inverseEvaluationEntry P j a₁ b) * z.val (P.x (.inr i) (𝓑.D (𝓑.s b)))) -
      (∑ b, z.val (inverseEvaluationEntry P j a₁ b) * z.val (coordinateValue P (.inr i) b)) *
        (∑ b, z.val (inverseEvaluationEntry P j a₀ b) * z.val (P.x (.inr i) (𝓑.D (𝓑.s b)))) := by
    rw [hCast2, val_sub17 z (z.A.mul_mem d0 (hSumMem12 a₁)) (z.A.mul_mem d1 (hSumMem12 a₀)),
      mem_and_val_mul z d0 (hSumMem12 a₁), mem_and_val_mul z d1 (hSumMem12 a₀), hEvalSum, hEvalSum, hValSum3, hValSum3]
  have hsl' : normalizedFactor2 P j o a₀ a₁ i = normalizedEvaluation P j a₀ o * (normalizedEvaluation P j a₁ o)⁻¹ * W *
      (normalizedEvaluation P j a₀ i)⁻¹ ^ 3 := by
    rw [hPairApp]
    simp only [div_eq_mul_inv, inv_pow]
  rw [hsl', mem_and_val_mul z (z.A.mul_mem (z.A.mul_mem e0 hInvMem54) hWMem) (z.A.pow_mem hInvMem53 3),
    mem_and_val_mul z (z.A.mul_mem e0 hInvMem54) hWMem, mem_and_val_mul z e0 hInvMem54, val_inv21 z e1 hInvMem54, val_pow2 z hInvMem53,
    val_inv21 z d0 hInvMem53, hWVal]
  simp only [div_eq_mul_inv, inv_pow]

end ArithmeticResults.Curves2.NormalizedRatioEstimates
