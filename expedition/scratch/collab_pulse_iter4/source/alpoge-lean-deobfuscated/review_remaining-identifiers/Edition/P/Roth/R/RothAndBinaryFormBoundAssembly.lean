/- Reading edition
Combines prime selection, parameter choices and binary form estimates to derive
approximation bounds and their explicit and computable variants.
-/

module
public import P.Roth.B.BinaryFormGrowthBoundFramework
public import P.Roth.W.WeightedLowerBoundsCubicConsequences
public import P.Arithmetic.C.ComputableBoundsFromUniformExposure

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2

theorem step_gap_lower_bounds (n d t : ℕ) : n ≤ rothIndexBound n d t ∧ 3 ≤ rothIndexBound n d t ∧ 4 * (d + 2) ≤ rothIndexBound n d t := by
  unfold rothIndexBound hTwoBound
  generalize certificateDegreeBound (2 * (n - 1)) (rothBaseParameter n d t) = a
  generalize rothDegreeCorrection n d t = b
  generalize rothBaseParameter n d t = c
  omega

theorem vanishing_order_bound_of_add_beta {d : ℕ} {κ β C : ℝ} {F : MvPolynomial (Fin 2) ℤ} (h : BinaryFormValueLowerBound2 d (κ + β) 0 C F) :
    BinaryFormValueLowerBound2 d κ β C F := by
  intro x y hxy hm hH
  have e : (d : ℝ) - κ - β = d - (κ + β) - 0 := by ring
  rw [e]
  exact h x y hxy hm hH

theorem vanishingOrderBound_mono {d : ℕ} {κ β β' C : ℝ} {F : MvPolynomial (Fin 2) ℤ} (hC : 0 ≤ C) (hβ : β' ≤ β)
    (h : BinaryFormValueLowerBound2 d κ β' C F) : BinaryFormValueLowerBound2 d κ β C F := by
  intro x y hxy hm hH
  have hL := log_padded_tensor_nonneg2 F
  have h0 : 0 ≤ Real.log (pairHeight x y) := le_trans (mul_nonneg hC (by linarith)) hH
  have h1 := h x y hxy hm hH
  nlinarith [mul_nonneg (sub_nonneg.2 hβ) h0]

theorem binary_form_growth_of_prime_selection {adm : ℕ → ℕ → ℝ → Prop} {J₀ Q : ℕ → ℕ → ℕ}
    (hC : ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d →
      PrimeSelectionBound (Fin 3) Unit (Fin 2) n 2 (rothIndexBound n d t) (J₀ n (rothIndexBound n d t)) (Q n (rothIndexBound n d t)))
    (hP : RothParametersExist adm) (hL : SelectionImpliesRestrictedRangeBound) (hS : RestrictedRangeImpliesFullBound) :
    CoprimeFormValueLogBoundFamily adm fun n d t => fullRangeConstant (logHeightThresholdConstant (J₀ n (rothIndexBound n d t)) (Q n (rothIndexBound n d t)) (rothIndexBound n d t)) d := by
  intro n d t hn hd κ hκ hβ F hF
  obtain ⟨K, h, e, t₀, hG, hN⟩ := hP n d t hn hd κ hκ hβ
  exact vanishing_order_bound_of_add_beta (hS d _ _ hd
    (fun F' hF' ha => hL n d _ K h e t₀ _ _ _ hd hG hN (hC n d t hn hd) F' hF' ha) F hF)

theorem prime_selection_of_uniform_vanishing {B : ℕ → ℕ} (hB : uniformIntegerVanishing B) (n d t : ℕ) (hn : 2 ≤ n) :
    PrimeSelectionBound (Fin 3) Unit (Fin 2) n 2 (rothIndexBound n d t) (B (rothIndexBound n d t)) (B (rothIndexBound n d t)) :=
  hB (Fin 3) Unit (Fin 2) n 2 (rothIndexBound n d t)
    (by rw [Fintype.card_fin]; exact (step_gap_lower_bounds n d t).2.1)
    (by rw [Fintype.card_unit]; have := (step_gap_lower_bounds n d t).2.1; omega)
    (by rw [Fintype.card_fin]; have := (step_gap_lower_bounds n d t).2.1; omega)
    (by omega) (step_gap_lower_bounds n d t).1 (by have := (step_gap_lower_bounds n d t).2.1; omega)

theorem coprime_form_log_bound_of_bound_with {C : ℕ → ℕ → ℕ → ℕ} (h : CoprimeFormValueBoundWithConstant C) : EffectiveCoprimeFormValueBound := by
  intro n d hn hd β hβ _
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hβ
  exact ⟨C n d t, fun κ hκ hKappaBound F hF =>
    vanishingOrderBound_mono (Nat.cast_nonneg _) ht.le (h n d t hn hd κ hκ (by linarith) F hF)⟩

theorem rothTypeBound_of_seq {C : ℕ → ℕ → ℕ} (h : RothTypeApproximationWithConstant C) : EffectiveRothTypeApproximation := by
  intro d hd ε hε _
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hε
  refine ⟨C d t, fun f hf hirr α hα x y hy hY => ?_⟩
  have h1 : (1 : ℝ) ≤ y := by exact_mod_cast hy
  exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le h1 (by linarith)) (h d t hd f hf hirr α hα x y hy hY)

theorem exists_prime_selection_bounds2 {integerSizeBound : ℕ → ℕ} (hM : gradeExposedConj) (hC : IntegerVanishingReduction integerSizeBound) (n k : ℕ) (hn : 0 < n) (hnk : n ≤ k)
    (hk : 3 ≤ k) : ∃ J₀ Q : ℕ, PrimeSelectionBound (Fin 3) Unit (Fin 2) n 2 k J₀ Q := by
  obtain ⟨𝒯, hT, h⟩ := hC (Fin 3) Unit (Fin 2) n 2 k (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_unit]; omega) (by rw [Fintype.card_fin]; omega) hn hnk (by omega)
  obtain ⟨J₀, Q, hH⟩ := exists_common_grade_exposure hM 𝒯 fun T hT' => (hT T hT').1
  exact ⟨_, _, h J₀ Q hH⟩

theorem exists_step_prime_selection_functions {integerSizeBound : ℕ → ℕ} (hM : gradeExposedConj) (hC : IntegerVanishingReduction integerSizeBound) :
    ∃ J₀ Q : ℕ → ℕ → ℕ, ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d →
      PrimeSelectionBound (Fin 3) Unit (Fin 2) n 2 (rothIndexBound n d t) (J₀ n (rothIndexBound n d t)) (Q n (rothIndexBound n d t)) := by
  choose! J₀ Q hJSpec18 using exists_prime_selection_bounds2 hM hC
  exact ⟨J₀, Q, fun n d t hn _ => hJSpec18 n _ (by omega) (step_gap_lower_bounds n d t).1 (step_gap_lower_bounds n d t).2.1⟩

theorem roth_of_prime_selection_reduction {integerSizeBound : ℕ → ℕ} (hM : gradeExposedConj) (hC : IntegerVanishingReduction integerSizeBound) (hBinaryAux : RothParametersExist ThueSiegelAdmissibleChernoff)
    (hL : SelectionImpliesRestrictedRangeBound) (hS : RestrictedRangeImpliesFullBound) (hR : ChernoffImpliesRothApproximation) : EffectiveRothTypeApproximation := by
  obtain ⟨J₀, Q, hk⟩ := exists_step_prime_selection_functions hM hC
  exact rothTypeBound_of_seq (hR _ (binary_form_growth_of_prime_selection hk hBinaryAux hL hS))

theorem form_bound_of_prime_selection_reduction {integerSizeBound : ℕ → ℕ} (hM : gradeExposedConj) (hC : IntegerVanishingReduction integerSizeBound) (hP : ThueSiegelRothParametersExist) (hL : SelectionImpliesRestrictedRangeBound)
    (hS : RestrictedRangeImpliesFullBound) : EffectiveCoprimeFormValueBound := by
  obtain ⟨J₀, Q, hk⟩ := exists_step_prime_selection_functions hM hC
  exact coprime_form_log_bound_of_bound_with (binary_form_growth_of_prime_selection hk hP hL hS)

theorem explicit_form_bound_of_vanishing {B : ℕ → ℕ} (hB : uniformIntegerVanishing B) (hP : ThueSiegelRothParametersExist) (hL : SelectionImpliesRestrictedRangeBound) (hS : RestrictedRangeImpliesFullBound) :
    CoprimeFormValueBoundWithConstant (rothConstantFromSelection B) :=
  binary_form_growth_of_prime_selection (J₀ := fun _ k => B k) (Q := fun _ k => B k) (fun n d t hn _ => prime_selection_of_uniform_vanishing hB n d t hn)
    hP hL hS

theorem explicit_roth_of_vanishing {B : ℕ → ℕ} (hB : uniformIntegerVanishing B) (hBinaryAux : RothParametersExist ThueSiegelAdmissibleChernoff) (hL : SelectionImpliesRestrictedRangeBound)
    (hS : RestrictedRangeImpliesFullBound) (hR : ChernoffImpliesRothApproximation) : RothTypeApproximationWithConstant (rothConstantFromChernoff (rothConstantFromSelection B)) :=
  hR _ (binary_form_growth_of_prime_selection (J₀ := fun _ k => B k) (Q := fun _ k => B k)
    (fun n d t hn _ => prime_selection_of_uniform_vanishing hB n d t hn) hBinaryAux hL hS)

def StepBoundsComputable : Prop := ∀ B : ℕ → ℕ, Computable B →
  Computable (fun a : ℕ × ℕ × ℕ => rothConstantFromSelection B a.1 a.2.1 a.2.2) ∧
    Computable (fun a : ℕ × ℕ => rothConstantFromChernoff (rothConstantFromSelection B) a.1 a.2)

theorem computable_roth_of_vanishing {B : ℕ → ℕ} (hB : uniformIntegerVanishing B) (modelInst : Computable B) (hc : StepBoundsComputable)
    (hBinaryAux : RothParametersExist ThueSiegelAdmissibleChernoff) (hL : SelectionImpliesRestrictedRangeBound) (hS : RestrictedRangeImpliesFullBound) (hR : ChernoffImpliesRothApproximation) : ComputableRothTypeApproximation :=
  ⟨_, (hc B modelInst).2, explicit_roth_of_vanishing hB hBinaryAux hL hS hR⟩

theorem computable_form_bound_of_vanishing2 {B : ℕ → ℕ} (hB : uniformIntegerVanishing B) (modelInst : Computable B) (hc : StepBoundsComputable) (hP : ThueSiegelRothParametersExist)
    (hL : SelectionImpliesRestrictedRangeBound) (hS : RestrictedRangeImpliesFullBound) : ComputableCoprimeFormValueBound :=
  ⟨_, (hc B modelInst).1, explicit_form_bound_of_vanishing hB hP hL hS⟩

end ArithmeticCore.Roth2
