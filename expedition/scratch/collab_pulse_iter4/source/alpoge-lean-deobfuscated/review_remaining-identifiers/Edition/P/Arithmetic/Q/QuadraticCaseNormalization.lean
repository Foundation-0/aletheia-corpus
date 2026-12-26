/- Reading edition
Evaluate a general bivariate quadratic at integer arguments. Use the line and sparsity
hypotheses to reduce a quadratic pairing polynomial to the form 2f = (x + y)² + dx + ey + g.
-/

module
public import P.Arithmetic.L.LinearReductionOfIsotropicQuadratics
public import P.Arithmetic.I.IncompatibleQuadraticCountingBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.Deduction2.BinaryValues2
open MvPolynomial
namespace BinaryQuadraticExpansion

theorem val_normalize_quadric (A B C' D E G : ℚ) (x y : ℤ) :
    val (binaryQuadratic A B C' D E G) (x, y) =
      A * (x : ℚ) ^ 2 + B * x * y + C' * (y : ℚ) ^ 2 + D * x + E * y + G := by
  simp [val, ev, binaryQuadratic]
  ring

end BinaryQuadraticExpansion

open BinaryQuadraticExpansion in
theorem quadratic_case_reduction : QuadraticShapeAssembly := by
  intro hData hScaleCond hExistsOutsideRange f hPairing hQuadratic
  obtain ⟨A, B, C', D, E, G, rfl⟩ := exists_quadratic_expansion f hQuadratic
  obtain ⟨e, he⟩ := hPairing
  have hn : ∀ x y : ℕ,
      A * (x : ℚ) ^ 2 + B * x * y + C' * (y : ℚ) ^ 2 + D * x + E * y + G = (e (x, y) : ℚ) := by
    intro x y
    have := he x y
    rw [val_normalize_quadric] at this
    simpa using this
  have hNotLinearRayFamily : ¬ HasLinearRayFamily (binaryQuadratic A B C' D E G) firstQuadrant := by
    intro hL
    refine hData _ _ hL fun z hz w hw hzw => ?_
    obtain ⟨z₁, z₂⟩ := z
    obtain ⟨w₁, w₂⟩ := w
    simp only [firstQuadrant, Set.mem_ofPred_eq] at hz hw
    lift z₁ to ℕ using by exact_mod_cast hz.1
    lift z₂ to ℕ using by exact_mod_cast hz.2
    lift w₁ to ℕ using by exact_mod_cast hw.1
    lift w₂ to ℕ using by exact_mod_cast hw.2
    rw [he, he] at hzw
    have := e.injective (by exact_mod_cast hzw)
    simp only [Prod.mk.injEq] at this
    rw [this.1, this.2]
  have hNotQuadraticCondition : ¬ IsCompositeOrQuadraticNorm (binaryQuadratic A B C' D E G) := by
    intro hT
    obtain ⟨n, hn'⟩ := hExistsOutsideRange _ (hScaleCond _ hT)
    exact hn' ⟨((e.symm n).1, (e.symm n).2), by rw [he, Prod.mk.eta, Equiv.apply_symm_apply]⟩
  obtain ⟨a, ha⟩ : ∃ a : ℤ, 2 * A = a :=
    ⟨(e (2, 0) : ℤ) - 2 * e (1, 0) + e (0, 0), by
      push_cast
      rw [← hn, ← hn, ← hn]
      push_cast
      ring⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, B = b :=
    ⟨(e (1, 1) : ℤ) - e (1, 0) - e (0, 1) + e (0, 0), by
      push_cast
      rw [← hn, ← hn, ← hn, ← hn]
      push_cast
      ring⟩
  obtain ⟨c, hc⟩ : ∃ c : ℤ, 2 * C' = c :=
    ⟨(e (0, 2) : ℤ) - 2 * e (0, 1) + e (0, 0), by
      push_cast
      rw [← hn, ← hn, ← hn]
      push_cast
      ring⟩
  obtain ⟨K, hK⟩ := exists_nat_ge (max (max |2 * D| |2 * E|) |2 * G|)
  have hAbsTwoDLeK : |2 * D| ≤ K := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hK
  have hAbsTwoELeK : |2 * E| ≤ K := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hK
  have hKG : |2 * G| ≤ K := le_trans (le_max_right _ _) hK
  have hTwoDBounds := abs_le.1 hAbsTwoDLeK
  have hKAuxBounds := abs_le.1 hAbsTwoELeK
  have hKGBounds := abs_le.1 hKG
  have hK0 : (0 : ℚ) ≤ K := by positivity
  have hOneLeA : 1 ≤ a := by
    rcases lt_trichotomy a 0 with h | h | h
    · exfalso
      have h' : (a : ℚ) ≤ -1 := by exact_mod_cast (by omega : a ≤ -1)
      have hWitness := hn (K + 1) 0
      have hpos : (0 : ℚ) ≤ e ((K + 1 : ℕ), 0) := by positivity
      push_cast at hWitness
      have h1 : 2 * D * ((K : ℚ) + 1) ≤ K * ((K : ℚ) + 1) :=
        mul_le_mul_of_nonneg_right hTwoDBounds.2 (by positivity)
      have h2 : 2 * A * ((K : ℚ) + 1) ^ 2 ≤ -1 * ((K : ℚ) + 1) ^ 2 :=
        mul_le_mul_of_nonneg_right (by rw [ha]; exact h') (by positivity)
      nlinarith
    · exfalso
      subst h
      refine hNotLinearRayFamily (quadratic_reduction_of_isotropic A B C' D E G 1 0 0 1 (by norm_num) (by norm_num) le_rfl le_rfl
        (by norm_num) ?_)
      push_cast at ha
      linarith
    · omega
  have hc1 : 1 ≤ c := by
    rcases lt_trichotomy c 0 with h | h | h
    · exfalso
      have h' : (c : ℚ) ≤ -1 := by exact_mod_cast (by omega : c ≤ -1)
      have hWitness := hn 0 (K + 1)
      have hpos : (0 : ℚ) ≤ e (0, (K + 1 : ℕ)) := by positivity
      push_cast at hWitness
      have h1 : 2 * E * ((K : ℚ) + 1) ≤ K * ((K : ℚ) + 1) :=
        mul_le_mul_of_nonneg_right hKAuxBounds.2 (by positivity)
      have h2 : 2 * C' * ((K : ℚ) + 1) ^ 2 ≤ -1 * ((K : ℚ) + 1) ^ 2 :=
        mul_le_mul_of_nonneg_right (by rw [hc]; exact h') (by positivity)
      nlinarith
    · exfalso
      subst h
      refine hNotLinearRayFamily (quadratic_reduction_of_isotropic A B C' D E G 0 1 1 0 (by norm_num) le_rfl (by norm_num)
        (by norm_num) le_rfl ?_)
      push_cast at hc
      linarith
    · omega
  have hOneLeARat : (1 : ℚ) ≤ a := by exact_mod_cast hOneLeA
  have hOneLeCRat : (1 : ℚ) ≤ c := by exact_mod_cast hc1
  have ha0 : (a : ℚ) ≠ 0 := by positivity
  by_cases hsq : IsSquare (b ^ 2 - a * c)
  swap
  · exfalso
    apply hNotQuadraticCondition
    have hΔ : ((b ^ 2 - a * c : ℤ) : ℚ) ≠ 0 := by
      intro h0
      exact hsq ⟨0, by exact_mod_cast (by simpa using h0 : ((b ^ 2 - a * c : ℤ) : ℚ) = 0)⟩
    right
    refine ⟨C (a : ℚ) * X 0 + C (b : ℚ) * X 1 + C D,
      X 1 - C ((a * E - b * D) / ((b ^ 2 - a * c : ℤ) : ℚ)), b ^ 2 - a * c, 1 / (2 * a),
      ((a * E - b * D) ^ 2 / ((b ^ 2 - a * c : ℤ) : ℚ) + 2 * a * G - D ^ 2) / (2 * a), hsq, ?_⟩
    refine MvPolynomial.funext fun x => ?_
    simp only [binaryQuadratic, map_add, map_mul, map_pow, map_sub, eval_C, eval_X]
    push_cast at hΔ ⊢
    rw [hb, show A = a / 2 by linarith, show C' = c / 2 by linarith]
    field_simp
    ring
  obtain ⟨s, hs⟩ := hsq
  have hs' : ((|s| : ℤ) : ℚ) ^ 2 = (b : ℚ) ^ 2 - a * c := by
    have : (|s| : ℤ) ^ 2 = b ^ 2 - a * c := by rw [sq_abs, hs]; ring
    exact_mod_cast this
  rcases lt_trichotomy b 0 with hBSign | hBSign | hBSign
  · exfalso
    have hAbsSLtNegB : |s| < -b := by nlinarith [abs_nonneg s, abs_mul_abs_self s]
    have hAbsSLtNegBRat : ((|s| : ℤ) : ℚ) < -b := by exact_mod_cast hAbsSLtNegB
    set r : ℚ := (-b - ((|s| : ℤ) : ℚ)) / a with hr
    have hMulREq : (a : ℚ) * r = -b - ((|s| : ℤ) : ℚ) := by rw [hr]; field_simp
    have hr0 : 0 ≤ r := by rw [hr]; exact div_nonneg (by linarith) (by linarith)
    refine hNotLinearRayFamily (quadratic_reduction_of_isotropic A B C' D E G r 1 1 0 (by norm_num) hr0 (by norm_num) (by norm_num)
      le_rfl ?_)
    have hz : (a : ℚ) * (A * r ^ 2 + B * r * 1 + C' * 1 ^ 2) = 0 := by
      rw [hb, show A = a / 2 by linarith, show C' = c / 2 by linarith]
      linear_combination ((a * r + b - ((|s| : ℤ) : ℚ)) / 2) * hMulREq + (1 / 2 : ℚ) * hs'
    exact (mul_eq_zero.1 hz).resolve_left ha0
  · exfalso
    subst hBSign
    nlinarith [mul_self_nonneg s]
  rcases (show b = 1 ∨ 2 ≤ b by omega) with hb1 | hb2
  · subst hb1
    have hac : a * c ≤ 1 := by nlinarith [mul_self_nonneg s]
    have ha' : a = 1 := by nlinarith
    have hc' : c = 1 := by nlinarith
    subst ha' hc'
    refine ⟨2 * D, 2 * E, 2 * G, MvPolynomial.funext fun x => ?_⟩
    simp only [binaryQuadratic, map_add, map_mul, map_pow, eval_C, eval_X, map_ofNat]
    push_cast at ha hb hc
    linear_combination x 0 ^ 2 * ha + 2 * x 0 * x 1 * hb + x 1 ^ 2 * hc
  · exfalso
    have hb2' : (2 : ℚ) ≤ b := by exact_mod_cast hb2
    refine false_of_pairing_quadratic_lower_bound (fun x y =>
      A * (x : ℚ) ^ 2 + B * x * y + C' * (y : ℚ) ^ 2 + D * x + E * y + G) e hn K fun x y => ?_
    have hx : (0 : ℚ) ≤ x := by positivity
    have hy : (0 : ℚ) ≤ y := by positivity
    nlinarith [mul_nonneg (mul_nonneg hx hx) (by linarith : (0 : ℚ) ≤ a - 1),
      mul_nonneg (mul_nonneg hx hy) (by linarith : (0 : ℚ) ≤ b - 2),
      mul_nonneg (mul_nonneg hy hy) (by linarith : (0 : ℚ) ≤ c - 1),
      mul_nonneg hx (by linarith : (0 : ℚ) ≤ 2 * D + K),
      mul_nonneg hy (by linarith : (0 : ℚ) ≤ 2 * E + K), hKGBounds.1]

end ArithmeticCore.Deduction2.BinaryValues2
