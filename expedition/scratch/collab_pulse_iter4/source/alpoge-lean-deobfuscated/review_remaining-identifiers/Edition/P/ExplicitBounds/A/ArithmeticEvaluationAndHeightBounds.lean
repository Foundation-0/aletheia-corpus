/- Reading edition
Extends place data to finite indices, assigns algebraic integers to the auxiliary
variables, verifies the defining relations and bounds the heights of the assigned values.
-/

import P.ExplicitBounds.R.RelationCoefficientHouseBounds

noncomputable section
namespace ArithBounds.SubspaceTheorem2.AuxiliaryPolynomial
open ArithmeticCore ArithmeticCore.Roth2 ArithmeticCore.Roth2.Subspace2
open _root_.NumberField ArithmeticCore MvPolynomial WeightBudget SubspaceTheorem2.WeightBudget

section Field
variable {F : Type} [Field F] [NumberField F]

def indexedPlaceChoice {d q : ℕ} (num : InfinitePlace F → Fin d) (matrixIndex2 : InfinitePlace F → Fin q)
    (ρ : Fin d) : Fin q :=
  matrixIndex2 (Function.invFun num ρ)

open Classical in
def indexedPlaceWeight {d N : ℕ} (num : InfinitePlace F → Fin d) (c : InfinitePlace F → Fin N → ℝ)
    (ρ : Fin d) (i : Fin N) :
    ℝ :=
  if ρ ∈ Set.range num then c (Function.invFun num ρ) i else 0

theorem indexed_place_choice_at_num {d q : ℕ} {num : InfinitePlace F → Fin d}
    (hnum : Function.Injective num)
    (matrixIndex2 : InfinitePlace F → Fin q) (w : InfinitePlace F) : indexedPlaceChoice num matrixIndex2 (num w) = matrixIndex2 w := by
  unfold indexedPlaceChoice
  rw [Function.leftInverse_invFun hnum w]

theorem indexed_place_weight_at_num {d N : ℕ} {num : InfinitePlace F → Fin d} (hnum : Function.Injective num)
    (c : InfinitePlace F → Fin N → ℝ) (w : InfinitePlace F) (i : Fin N) : indexedPlaceWeight num c (num w) i =
        c w i := by
  unfold indexedPlaceWeight
  rw [if_pos ⟨w, rfl⟩, Function.leftInverse_invFun hnum w]

theorem indexed_place_weight_off_range {d N : ℕ} {num : InfinitePlace F → Fin d}
    (c : InfinitePlace F → Fin N → ℝ) {ρ : Fin d}
    (hρ : ρ ∉ Set.range num) (i : Fin N) : indexedPlaceWeight num c ρ i = 0 := by
  unfold indexedPlaceWeight
  rw [if_neg hρ]

theorem indexed_place_weight_bounds {d N : ℕ} (num : InfinitePlace F → Fin d) {c : InfinitePlace F → Fin N → ℝ}
    (hc1 : ∀ w i, c w i ≤ 1) (hcLower4 : ∀ w i, -(2 * (d : ℝ) * N) ≤ c w i) (ρ : Fin d) (i : Fin N) :
    -(2 * d * N : ℝ) ≤ indexedPlaceWeight num c ρ i ∧ indexedPlaceWeight num c ρ i ≤ 1 := by
  unfold indexedPlaceWeight
  split_ifs
  · exact ⟨hcLower4 _ _, hc1 _ _⟩
  · exact ⟨neg_nonpos.2 (by positivity), zero_le_one⟩

def arithmeticAssignment {N q d t : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (matrixIndex : Fin d → Fin q)
    (y : Fin (N - 1) → Fin N → 𝓞 F) (ε : Fin d → 𝓞 F) (θ : 𝓞 F) (upperUnit : Fin q × Fin N → 𝓞 F)
    (y' : Fin q × Fin N × Fin (N - 1) → 𝓞 F) (A : Fin q → 𝓞 F)
    (a cc gg s₀ t₀ : 𝓞 F) : PresentationVariable N q d → 𝓞 F
  | .inl (b, i) => y b i
  | .inr (.inl ρ) => ε ρ
  | .inr (.inr (.inl (ρ, i, b))) => ε ρ * ∑ j, B (matrixIndex ρ) i j * y b j
  | .inr (.inr (.inr (.inl ρ))) => ε ρ * θ
  | .inr (.inr (.inr (.inr (.inl g)))) => upperUnit g
  | .inr (.inr (.inr (.inr (.inr (.inl x))))) => y' x
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl g)))))) => A g
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr k)))))) =>
    ![θ, (∑ ρ, ε ρ) ^ weightDenominator N q d t * θ, (∑ ρ, ε ρ) ^ weightDenominator N q d t * θ * ∏ g, upperUnit g ^ complementProductExponent N q t,
      a, cc, gg, s₀, t₀] k

theorem eval_signed_minor {N q d : ℕ} (z : PresentationVariable N q d → 𝓞 F) (j : Fin N) :
    eval z (signedMaximalMinor2 (𝓞 F) j) = signedMaximalMinor (fun b i => z (PresentationVariable.y b i)) j := by
  unfold signedMaximalMinor2 signedMaximalMinor
  rw [map_mul, map_pow, map_neg, map_one, RingHom.map_det]
  congr 2
  ext b i
  simp [RingHom.mapMatrix_apply]

theorem arithmetic_assignment_satisfies_rel {N q d t : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F))
    (matrixIndex : Fin d → Fin q)
    (y : Fin (N - 1) → Fin N → 𝓞 F) (ε : Fin d → 𝓞 F) (θ : 𝓞 F) (upperUnit : Fin q × Fin N → 𝓞 F)
    (y' : Fin q × Fin N × Fin (N - 1) → 𝓞 F) (A : Fin q → 𝓞 F)
    (a cc gg s₀ t₀ : 𝓞 F) (M M₀ : ℤ) (shiftCoeff2 : ℕ) (j₁ j₂ : Fin N)
    (hy' : ∀ g i b, (M : 𝓞 F) ^ substitutionPower N q t * ∑ j, B g i j * y b j =
        upperUnit (g, i) ^ substitutionPower N q t * y' (g, i, b))
    (hA : ∑ g, A g * ∏ g' ∈ Finset.univ.erase g, ∏ i, upperUnit (g', i) ^ complementProductExponent N q t = (M : 𝓞 F) ^ scalarExponent N q t)
    (h₁ : (M₀ : 𝓞 F) * signedMaximalMinor y j₁ = gg * a) (h₂ : (M₀ : 𝓞 F) * (signedMaximalMinor y j₂ + (shiftCoeff2 :
        𝓞 F) * signedMaximalMinor y j₁) =
        gg * cc)
    (hb : s₀ * a + t₀ * cc = (M₀ : 𝓞 F)) (x : PresentationEquation N q d) :
    eval (arithmeticAssignment (t := t) B matrixIndex y ε θ upperUnit y' A a cc gg s₀ t₀)
        (auxiliaryRelations N q d t (𝓞 F) B matrixIndex M M₀ shiftCoeff2 j₁ j₂ x) = 0 := by
  rcases x with ⟨ρ, i, b⟩ | ρ | k | ⟨g, i, b⟩ | k
  · simp [auxiliaryRelations, presentationEquationPolynomial, matrixRowLinearForm, arithmeticAssignment]
  · simp [auxiliaryRelations, presentationEquationPolynomial, arithmeticAssignment]
  · fin_cases k
    · simp [auxiliaryRelations, presentationEquationPolynomial, arithmeticAssignment]
    · simp [auxiliaryRelations, presentationEquationPolynomial, arithmeticAssignment, poweredRowProduct, Fintype.prod_prod_type]
  · simp only [auxiliaryRelations, presentationEquationPolynomial, matrixRowLinearForm, map_sub, map_mul,
      map_pow, map_sum, eval_C, eval_X, arithmeticAssignment]
    exact sub_eq_zero.2 (hy' g i b)
  · fin_cases k
    · simp only [auxiliaryRelations, presentationEquationPolynomial, poweredProductExcept, poweredRowProduct,
        Fin.zero_eta, Matrix.cons_val_zero, map_sub, map_mul,
          map_pow, map_sum,
        map_prod, eval_C, eval_X, arithmeticAssignment]
      exact sub_eq_zero.2 hA
    · simp [auxiliaryRelations, presentationEquationPolynomial, arithmeticAssignment, eval_signed_minor, h₁]
    · simp [auxiliaryRelations, presentationEquationPolynomial, arithmeticAssignment, eval_signed_minor, h₂]
    · simp [auxiliaryRelations, presentationEquationPolynomial, arithmeticAssignment, hb]

end Field

theorem half_reciprocal_exponent_bounds (N q d t : ℕ) :
    0 ≤ 1 / (2 * (weightDenominator N q d t : ℝ)) ∧ 1 / (2 * (weightDenominator N q d t : ℝ)) ≤ 1 ∧
      1 / (2 * (weightDenominator N q d t : ℝ)) * weightDenominator N q d t ≤ 1 := by
  rcases Nat.eq_zero_or_pos (weightDenominator N q d t) with h | h
  · simp [h]
  · have he : (1 : ℝ) ≤ weightDenominator N q d t := by exact_mod_cast h
    refine ⟨by positivity, ?_, ?_⟩
    · rw [div_le_one (by positivity)]
      linarith
    · rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
      linarith

theorem dim_mul_kappa8_le_kappa11 {N q d t : ℕ} (hd : 1 ≤ d) : N * importedKappa8 N q ≤ importedKappa11 N q d t := by
  have h0 : N ≤ N ^ 2 := Nat.le_self_pow (by norm_num) N
  have h1 : N ≤ 2 * d * N ^ 2 := by nlinarith
  calc N * importedKappa8 N q ≤ 2 * d * N ^ 2 * importedKappa8 N q := Nat.mul_le_mul_right _ h1
    _ ≤ 2 * d * N ^ 2 * (importedKappa9 N q t + importedKappa8 N q) := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    _ ≤ importedKappa11 N q d t := Nat.le_succ _

theorem twice_d_dim_sq_mul_kappa9_le_kappa11 (N q d t : ℕ) : 2 * d * N ^ 2 * importedKappa9 N q t ≤ importedKappa11 N q d t :=
  le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) (Nat.le_succ _)

theorem twice_d_dim_le_kappa11 {N q d t : ℕ} : 2 * d * N ≤ importedKappa11 N q d t := by
  have hs : 1 ≤ importedKappa9 N q t + importedKappa8 N q := by unfold importedKappa8; omega
  have h1 : N ≤ N ^ 2 * (importedKappa9 N q t + importedKappa8 N q) := by
    rcases Nat.eq_zero_or_pos N with h | h
    · simp [h]
    · nlinarith
  calc 2 * d * N ≤ 2 * d * (N ^ 2 * (importedKappa9 N q t + importedKappa8 N q)) := Nat.mul_le_mul_left _ h1
    _ = 2 * d * N ^ 2 * (importedKappa9 N q t + importedKappa8 N q) := by ring
    _ ≤ importedKappa11 N q d t := Nat.le_succ _

theorem eight_d_dim_add_eight_le_height_bound {N q d t : ℕ} (hN : 1 ≤ N) : 8 * d * N + 8 ≤ defaultVariableWeight N q d t := by
  have hA : 2 * d * N ≤ importedKappa11 N q d t := twice_d_dim_le_kappa11
  unfold defaultVariableWeight
  nlinarith [Nat.zero_le (importedKappa11 N q d t * weightDenominator N q d t),
    Nat.zero_le (scalarExponent N q t * typeCount N q t * (8 * d * N + 8))]

theorem matrix_terms_le_sum_exponent {N q t : ℕ} (hN : 1 ≤ N) : N * N + importedKappa6 N q + N * substitutionPower N q t ≤
    scalarExponent N q t := by
  have hs : importedKappa6 N q + 4 ≤ importedKappa8 N q := by unfold importedKappa8; omega
  have hr : 0 < substitutionPower N q t := by unfold substitutionPower; positivity
  have hs1 : 0 < importedKappa8 N q := by omega
  have hNN : 0 < N * N := Nat.mul_pos hN hN
  have e1 : N * N ≤ N * N * (importedKappa8 N q * substitutionPower N q t) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hs1 hr)
  have e2 : importedKappa6 N q ≤ N * N * (importedKappa8 N q * substitutionPower N q t) :=
    le_trans (by omega : importedKappa6 N q ≤ importedKappa8 N q) (le_trans (Nat.le_mul_of_pos_right _ hr)
      (Nat.le_mul_of_pos_left _ hNN))
  have hNMul : N * substitutionPower N q t ≤ N * N * (importedKappa8 N q * substitutionPower N q t) :=
    calc N * substitutionPower N q t ≤ N * substitutionPower N q t * (N * importedKappa8 N q) :=
          Nat.le_mul_of_pos_right _ (Nat.mul_pos hN hs1)
      _ = N * N * (importedKappa8 N q * substitutionPower N q t) := by ring
  unfold scalarExponent importedKappa9
  calc N * N + importedKappa6 N q + N * substitutionPower N q t ≤ 3 * (N * N * (importedKappa8 N q * substitutionPower N q t)) := by omega
    _ ≤ (16 * (t + 1)) * (N * N * (importedKappa8 N q * substitutionPower N q t)) := Nat.mul_le_mul_right _          (by omega)
    _ = 16 * N * importedKappa8 N q * (t + 1) * N * substitutionPower N q t := by ring

theorem relation_log_bound_le_threshold (parameterBound2 cN growthBound3 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) {N q d t u : ℕ} (hN : 1 ≤ N)
    {L hh x₀ x₁ : ℝ}
    (hOneLeH5 : 1 ≤ hh) (hL : L ≤ hh - 1) (h₀ : x₀ ≤ cN N q d t u * hh) (h₁ : x₁ ≤ growthBound3 N q d t u * hh) :
    1 + (N : ℝ) * N + ((weightDenominator N q d t + 1 : ℕ) : ℝ) * d +
        (((importedKappa6 N q : ℕ) : ℝ) * 1 + (N : ℝ) * substitutionPower N q t) + L +
      ((substitutionPower N q t + scalarExponent N q t : ℕ) : ℝ) * x₀ + x₁ ≤
          combinedHeightThreshold parameterBound2 cN growthBound3 N q d t u * hh := by
  have hg := matrix_terms_le_sum_exponent (q := q) (t := t) hN
  have hSumBound : N * N + (weightDenominator N q d t + 1) * d + importedKappa6 N q + N * substitutionPower N q t + 1 +
      (substitutionPower N q t + scalarExponent N q t) * cN N q d t u + growthBound3 N q d t u ≤
          combinedHeightThreshold parameterBound2 cN growthBound3 N q d t u := by
    unfold combinedHeightThreshold
    nlinarith [Nat.zero_le (weightDenominator N q d t * d * cN N q d t u), Nat.zero_le (d * cN N q d t u),
      Nat.zero_le ((scalarExponent N q t + substitutionPower N q t + weightDenominator N q d t * d + d) * growthBound3 N q d t u),
      Nat.zero_le ((scalarExponent N q t + substitutionPower N q t + weightDenominator N q d t * d + d + 4) * parameterBound2 N q d t u)]
  have hCastBound : ((N * N + (weightDenominator N q d t + 1) * d + importedKappa6 N q + N * substitutionPower N q t + 1 +
      (substitutionPower N q t + scalarExponent N q t) * cN N q d t u + growthBound3 N q d t u : ℕ) : ℝ) ≤
               combinedHeightThreshold parameterBound2 cN growthBound3 N q d t u := by
    exact_mod_cast hSumBound
  push_cast at hCastBound ⊢
  have hC : (0 : ℝ) ≤ (N : ℝ) * N + ((weightDenominator N q d t : ℝ) + 1) * d + importedKappa6 N q + N * substitutionPower N q t := by
    positivity
  have hScaledLe6 := le_mul_of_one_le_right hC hOneLeH5
  have hMulLe := mul_le_mul_of_nonneg_left h₀ (by positivity : (0 : ℝ) ≤ (substitutionPower N q t : ℝ) + scalarExponent N q t)
  have hMulHeightBound := mul_le_mul_of_nonneg_right hCastBound (by linarith : (0 : ℝ) ≤ hh)
  nlinarith

theorem factorial_le_exp_mul_self (N : ℕ) : (N.factorial : ℝ) ≤ Real.exp ((N : ℝ) * N) := by
  have hNe : (N : ℝ) ≤ Real.exp N := by linarith [Real.add_one_le_exp (N : ℝ)]
  calc (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
    _ ≤ Real.exp N ^ N := pow_le_pow_left₀ (Nat.cast_nonneg _) hNe N
    _ = Real.exp ((N : ℝ) * N) := (Real.exp_nat_mul _ N).symm

theorem variable_weight_le_five_mul_sq {N q d t : ℕ} (hN : 2 ≤ N) (hOneLeD7 : 1 ≤ d) {c' : Fin d → Fin N → ℝ}
    (hc : ∀ ρ i, -(2 * d * N : ℝ) ≤ c' ρ i ∧ c' ρ i ≤ 1) {h' : ℝ} (h0 : 0 ≤ h') (hle : h' ≤ N)
    {bound11 : ℝ} (hNLeBound2 : (N : ℝ) ≤ bound11) (hKappaLe8 : (importedKappa11 N q d t : ℝ) ≤ bound11) (heR :
        (weightDenominator N q d t : ℝ) ≤ bound11)
    (hKappaLeBound : (defaultVariableWeight N q d t : ℝ) ≤ bound11) (hTenLe : 10 ≤ bound11) (l : PresentationVariable N q d) :
    variableWeight N q d t c' h' l ≤ 5 * bound11 ^ 2 := by
  have hKappaNonneg5 : (0 : ℝ) ≤ importedKappa11 N q d t := Nat.cast_nonneg _
  have he0 : (0 : ℝ) ≤ weightDenominator N q d t := Nat.cast_nonneg _
  obtain ⟨t0, t1, t2⟩ := half_reciprocal_exponent_bounds N q d t
  have hdOne : (1 : ℝ) ≤ d := by exact_mod_cast hOneLeD7
  have hq4 : 1 / (4 * (d : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hqNonneg : 0 ≤ 1 / (4 * (d : ℝ)) := by positivity
  have hProdLe : (importedKappa11 N q d t : ℝ) * weightDenominator N q d t ≤ bound11 ^ 2 := by
    rw [sq]; exact mul_le_mul hKappaLe8 heR he0 (by linarith)
  have hLeSq : bound11 ≤ bound11 ^ 2 := by nlinarith
  have hcc : (1 + 1 / (4 * (d : ℝ))) * h' ≤ 2 * N := by nlinarith
  rcases l with ⟨b, i⟩ | ρ | ⟨ρ, i, b⟩ | ρ | g | x | g | k
  · show (2 : ℝ) ≤ _
    nlinarith
  · show 2 * (importedKappa11 N q d t : ℝ) + 1 / (2 * weightDenominator N q d t) ≤ _
    nlinarith
  · show 2 * (importedKappa11 N q d t : ℝ) + c' ρ i + 1 / (2 * weightDenominator N q d t) ≤ _
    nlinarith [(hc ρ i).2]
  · show 3 * (importedKappa11 N q d t : ℝ) - (importedKappa9 N q t * ∑ i, c' ρ i + N * importedKappa8 N q) + 1 / (2 * weightDenominator N q d t) ≤ _
    have hs : -((N : ℝ) * (2 * d * N)) ≤ ∑ i, c' ρ i := by
      have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => (hc ρ i).1)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      linarith
    have hl : (0 : ℝ) ≤ importedKappa9 N q t := Nat.cast_nonneg _
    have hLeKappaEleven : ((2 * d * N ^ 2 * importedKappa9 N q t : ℕ) : ℝ) ≤ importedKappa11 N q d t := by
      exact_mod_cast twice_d_dim_sq_mul_kappa9_le_kappa11 N q d t
    push_cast at hLeKappaEleven
    have hScaledLe6 := mul_le_mul_of_nonneg_left hs hl
    have hNKappaEightNonneg : (0 : ℝ) ≤ (N : ℝ) * importedKappa8 N q := by positivity
    nlinarith
  · show (defaultVariableWeight N q d t : ℝ) ≤ _
    nlinarith
  · show (defaultVariableWeight N q d t : ℝ) ≤ _
    nlinarith
  · show (defaultVariableWeight N q d t : ℝ) ≤ _
    nlinarith
  · fin_cases k
    · show 2 * (importedKappa11 N q d t : ℝ) ≤ _
      nlinarith
    · show (2 * (importedKappa11 N q d t : ℝ) + 1 / (2 * weightDenominator N q d t)) * weightDenominator N q d t + 2 * importedKappa11 N q d t ≤ _
      nlinarith
    · show (defaultVariableWeight N q d t : ℝ) ≤ _
      nlinarith
    · show (1 + 1 / (4 * (d : ℝ))) * h' ≤ _
      nlinarith
    · show (1 + 1 / (4 * (d : ℝ))) * h' ≤ _
      nlinarith
    · show (N : ℝ) ≤ _
      nlinarith
    · show (defaultVariableWeight N q d t : ℝ) ≤ _
      nlinarith
    · show (defaultVariableWeight N q d t : ℝ) ≤ _
      nlinarith

theorem variable_weight_le_budget {N q d t u : ℕ} (hN : 2 ≤ N) (hOneLeD7 : 1 ≤ d) {c' : Fin d → Fin N → ℝ}
    (hc : ∀ ρ i, -(2 * d * N : ℝ) ≤ c' ρ i ∧ c' ρ i ≤ 1) {h' : ℝ} (h0 : 0 ≤ h') (hle : h' ≤ N)
    (l : PresentationVariable N q d) : variableWeight N q d t c' h' l ≤ complexityBound N q d t u := by
  obtain ⟨hNB, -, -, hAB, heB, hwB, hPowerLowerBound⟩ := weight_budget_base_bounds N q d t u
  have hFiveSq : 5 * weightBudgetBase N q d t u ^ 2 ≤ 20 * weightBudgetBase N q d t u ^ 4 := by
    have : weightBudgetBase N q d t u ^ 2 ≤ weightBudgetBase N q d t u ^ 4 :=
        Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have hFiveLe : 5 * (weightBudgetBase N q d t u : ℝ) ^ 2 ≤ complexityBound N q d t u := by
    exact_mod_cast hFiveSq.trans (twenty_base_pow_four_le_budget N q d t u)
  exact (variable_weight_le_five_mul_sq hN hOneLeD7 hc h0 hle (by exact_mod_cast hNB) (by exact_mod_cast hAB)
      (by exact_mod_cast heB)
    (by exact_mod_cast hwB) (by exact_mod_cast hPowerLowerBound) l).trans hFiveLe

theorem auxiliary_expression_le_twenty_mul_pow_four {N q d A e B : ℕ} (hN : N ≤ B) (hq : q ≤ B) (hd : d ≤ B) (hA : A ≤ B)
    (he : e ≤ B)
    (hPowerLowerBound : 10 ≤ B) : d * (2 * A * e + 1 + 2 * A) + 3 * d * N + 2 + q * d * (N * N + N) ≤
        20 * B ^ 4 := by
  have hB1 : 1 ≤ B := by omega
  have hb2 : B ≤ B * B := Nat.le_mul_of_pos_right _ hB1
  have hBSqLeCube : B * B ≤ B * B * B := Nat.le_mul_of_pos_right _ hB1
  have hBCubeLeFourth : B * B * B ≤ B * B * B * B := Nat.le_mul_of_pos_right _ hB1
  calc d * (2 * A * e + 1 + 2 * A) + 3 * d * N + 2 + q * d * (N * N + N)
      ≤ B * (2 * B * B + 1 + 2 * B) + 3 * B * B + 2 + B * B * (B * B + B) := by gcongr
    _ ≤ 20 * B ^ 4 := by nlinarith

theorem aggregate_exponent_le_budget (N q d t u : ℕ) :
    d * (2 * importedKappa11 N q d t * weightDenominator N q d t + 1 + 2 * importedKappa11 N q d t) + 3 * d * N + 2 + q * d * (N * N + N) ≤
      complexityBound N q d t u := by
  obtain ⟨hN, hq, hd, hA, he, -, hPowerLowerBound⟩ := weight_budget_base_bounds N q d t u
  exact (auxiliary_expression_le_twenty_mul_pow_four hN hq hd hA he hPowerLowerBound).trans (twenty_base_pow_four_le_budget N q d t u)

section Field
variable {F : Type} [Field F] [NumberField F]

theorem log_house_mul_prod_upper_unit_pow_le {N q d t : ℕ} (hN : 1 ≤ N) {J : ℝ} (hIndexJ : 0 ≤ J) {ψ : 𝓞 F}
    {upperUnit : Fin q × Fin N → 𝓞 F}
    (hψ : HeightElimination.logHouse ψ ≤ ((2 * importedKappa11 N q d t + 1 / (2 * weightDenominator N q d t)) * weightDenominator N q d t +
        2 * importedKappa11 N q d t) * J)
    (hu : ∀ g, HeightElimination.logHouse (upperUnit g) ≤ (8 * d * N + 8) * J) :
    HeightElimination.logHouse (ψ * ∏ g, upperUnit g ^ complementProductExponent N q t) ≤ (defaultVariableWeight N q d t : ℝ) * J := by
  have hsum : ∑ g, HeightElimination.logHouse (upperUnit g ^ complementProductExponent N q t) ≤
      (typeCount N q t : ℝ) * scalarExponent N q t * ((8 * d * N + 8) * J) := by
    calc ∑ g, HeightElimination.logHouse (upperUnit g ^ complementProductExponent N q t)
        ≤ ∑ _g : Fin q × Fin N, (scalarExponent N q t : ℝ) * ((8 * d * N + 8) * J) :=
          Finset.sum_le_sum fun g _ => (log_house_pow_le _ _).trans
              (mul_le_mul (by exact_mod_cast uProductExponent_le_scalarExponent q t hN)
            (hu g) (SubspaceTheorem2.WeightBudget.log_house_nonneg2 _) (Nat.cast_nonneg _))
      _ = (typeCount N q t : ℝ) * scalarExponent N q t * ((8 * d * N + 8) * J) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          simp only [Fintype.card_prod, Fintype.card_fin, typeCount]
          push_cast
          ring
  have hle := (log_house_mul_le ψ _).trans (add_le_add hψ ((log_house_prod_le_sum _ _).trans hsum))
  obtain ⟨-, -, t2⟩ := half_reciprocal_exponent_bounds N q d t
  have hw : ((2 * importedKappa11 N q d t + 1 / (2 * weightDenominator N q d t)) * weightDenominator N q d t + 2 * importedKappa11 N q d t : ℝ) +
      (typeCount N q t : ℝ) * scalarExponent N q t * (8 * d * N + 8) ≤ defaultVariableWeight N q d t := by
    unfold defaultVariableWeight
    push_cast
    have hKappaNonneg5 : (0 : ℝ) ≤ importedKappa11 N q d t := Nat.cast_nonneg _
    have he0 : (0 : ℝ) ≤ weightDenominator N q d t := Nat.cast_nonneg _
    have hProdLe : (0 : ℝ) ≤ importedKappa11 N q d t * weightDenominator N q d t := mul_nonneg hKappaNonneg5 he0
    have hNNonneg : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    nlinarith
  calc HeightElimination.logHouse (ψ * ∏ g, upperUnit g ^ complementProductExponent N q t)
      ≤ ((2 * importedKappa11 N q d t + 1 / (2 * weightDenominator N q d t)) * weightDenominator N q d t + 2 * importedKappa11 N q d t) * J +
        (typeCount N q t : ℝ) * scalarExponent N q t * ((8 * d * N + 8) * J) := hle
    _ = (((2 * importedKappa11 N q d t + 1 / (2 * weightDenominator N q d t)) * weightDenominator N q d t + 2 * importedKappa11 N q d t : ℝ) +
        (typeCount N q t : ℝ) * scalarExponent N q t * (8 * d * N + 8)) * J := by ring
    _ ≤ (defaultVariableWeight N q d t : ℝ) * J := mul_le_mul_of_nonneg_right hw hIndexJ

theorem arithmetic_assignment_log_house_le {N q d t u : ℕ} (hN : 2 ≤ N) (hOneLeD7 : 1 ≤ d)
    {B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)} {matrixIndex2 : InfinitePlace F → Fin q}
    {y : Fin (N - 1) → Fin N → 𝓞 F}
    {c : InfinitePlace F → Fin N → ℝ} {J : ℝ} {num : InfinitePlace F → Fin d} {ε : Fin d → 𝓞 F}
    {θ : 𝓞 F}
    (hIndexJ : 0 ≤ J) (hI : InfinitePlaceData N q d t B matrixIndex2 y c J num ε θ)
    {T : Finset (FinitePlace F)} {a : FinitePlace F → Fin N → ℕ} {o : ℝ} {upperUnit : Fin q × Fin N → 𝓞 F}
    {y' : Fin q × Fin N × Fin (N - 1) → 𝓞 F} {A : Fin q → 𝓞 F} {M : ℤ}
    (hF : FinitePlaceData N q d t B T a y o J upperUnit y' A M)
    {o' : ℝ} {j₁ j₂ : Fin N} {shiftCoeff2 : ℕ} {M₀ : ℤ} {a' cc gg s₀ t₀ : 𝓞 F} {h' : ℝ}
    (hP : MinorPairData N q d t u y o' J j₁ j₂ shiftCoeff2 M₀ a' cc gg s₀ t₀ h') (l : PresentationVariable N q d) :
    HeightElimination.logHouse (arithmeticAssignment (t :=
        t) B (indexedPlaceChoice num matrixIndex2) y ε θ upperUnit y' A a' cc gg s₀ t₀ l) ≤
      variableWeight N q d t (indexedPlaceWeight num c) h' l * J := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hLinBound : ((8 * d * N + 8 : ℕ) : ℝ) ≤ defaultVariableWeight N q d t := by
    exact_mod_cast eight_d_dim_add_eight_le_height_bound (q := q) (t := t) (by omega)
  push_cast at hLinBound
  rcases l with ⟨b, i⟩ | ρ | ⟨ρ, i, b⟩ | ρ | g | x | g | k
  · show HeightElimination.logHouse (y b i) ≤ 2 * J
    have hInvEightNLeOne : 1 / (8 * (N : ℝ)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    nlinarith [hI.hYHeight b i]
  · exact hI.epsilonHeightLe ρ
  · show HeightElimination.logHouse (ε ρ * ∑ j, B (indexedPlaceChoice num matrixIndex2 ρ) i j * y b j) ≤
      (2 * importedKappa11 N q d t + indexedPlaceWeight num c ρ i + 1 / (2 * weightDenominator N q d t)) * J
    by_cases hρ : ρ ∈ Set.range num
    · obtain ⟨w, rfl⟩ := hρ
      rw [indexed_place_choice_at_num hI.inj, indexed_place_weight_at_num hI.inj]
      exact hI.hEpsCombHeight w i b
    · rw [hI.zero ρ hρ, zero_mul, log_house_zero, indexed_place_weight_off_range c hρ, add_zero]
      exact mul_nonneg (by positivity) hIndexJ
  · show HeightElimination.logHouse (ε ρ * θ) ≤
      (3 * importedKappa11 N q d t - (importedKappa9 N q t * ∑ i, indexedPlaceWeight num c ρ i + N * importedKappa8 N q) +
          1 / (2 * weightDenominator N q d t)) * J
    by_cases hρ : ρ ∈ Set.range num
    · obtain ⟨w, rfl⟩ := hρ
      simp only [indexed_place_weight_at_num hI.inj]
      exact hI.hEpsThetaHeight w
    · rw [hI.zero ρ hρ, zero_mul, log_house_zero]
      simp only [indexed_place_weight_off_range c hρ, Finset.sum_const_zero, mul_zero, zero_add]
      have hA : ((N * importedKappa8 N q : ℕ) : ℝ) ≤ importedKappa11 N q d t := by
        exact_mod_cast dim_mul_kappa8_le_kappa11 (t := t) hOneLeD7
      push_cast at hA
      have t0 := (half_reciprocal_exponent_bounds N q d t).1
      have hKappaNonneg5 : (0 : ℝ) ≤ importedKappa11 N q d t := Nat.cast_nonneg _
      exact mul_nonneg (by nlinarith) hIndexJ
  · show HeightElimination.logHouse (upperUnit g) ≤ (defaultVariableWeight N q d t : ℝ) * J
    exact (hF.huHeight g).trans (mul_le_mul_of_nonneg_right hLinBound hIndexJ)
  · exact hF.yPrimeHeightLe x
  · exact hF.hAHeight g
  · fin_cases k
    · exact hI.hThetaHeight
    · exact hI.scaledThetaHeightLe
    · exact log_house_mul_prod_upper_unit_pow_le (by omega) hIndexJ hI.scaledThetaHeightLe hF.huHeight
    · exact hP.haHeight
    · exact hP.ccHeightLe
    · exact hP.hgHeight
    · exact hP.sZeroHeightLe
    · exact hP.tZeroHeightLe

theorem log_house_det_le {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (f : Fin q) :
    HeightElimination.logHouse (B f).det ≤ (N : ℝ) * N + N * Real.log (matrixFamilyHouse B) := by
  have hScalePos : 0 < matrixFamilyHouse B := lt_of_lt_of_le one_pos (one_le_matrix_house B)
  have hLogScaleNonneg : 0 ≤ Real.log (matrixFamilyHouse B) := Real.log_nonneg (one_le_matrix_house B)
  refine log_house_le_of_house_le_exp _ (by positivity) ?_
  have h := house_det_le_factorial_mul_pow3 (B f) (fun i j => entry_house_le_matrix_house B f i j)
  rw [Fintype.card_fin] at h
  refine h.trans ?_
  rw [Real.exp_add, Real.exp_nat_mul (Real.log (matrixFamilyHouse B)) N, Real.exp_log hScalePos]
  exact mul_le_mul_of_nonneg_right (factorial_le_exp_mul_self N) (pow_nonneg hScalePos.le _)

end Field

end ArithBounds.SubspaceTheorem2.AuxiliaryPolynomial
