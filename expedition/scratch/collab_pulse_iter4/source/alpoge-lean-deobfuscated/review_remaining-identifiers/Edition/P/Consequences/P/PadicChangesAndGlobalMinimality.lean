/- Reading edition
Approximates p-adic variable changes modulo p⁶ by integral ones and shows that the
resulting coefficient divisibilities contradict global minimality by reducing the
discriminant.
-/

module

public import P.Consequences.T.TateDiscriminantAndConductorStatements

@[expose] public section

namespace ArithmeticResults

open ArithmeticResults.ConductorCount2 WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private lemma exists_int_approx_mod_pow_six (x : ℤ_[p]) :
    ∃ n : ℤ, x - n ∈ Ideal.span {(p : ℤ_[p]) ^ 6} :=
  ⟨PadicInt.appr x 6, by simpa using PadicInt.appr_spec 6 x⟩

private lemma int_pow_dvd_of_padic_congruence {x : ℤ_[p]} {y : ℤ} {i : ℕ} (hi : i ≤ 6)
    (h : Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ 6}) x = Ideal.Quotient.mk _ (y : ℤ_[p]))
    (hx : (p : ℤ_[p]) ^ i ∣ x) : (p : ℤ) ^ i ∣ y := by
  rw [← PadicInt.pow_p_dvd_int_iff]
  have hxy := (pow_dvd_pow _ hi).trans (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h))
  simpa using dvd_sub hx hxy

private lemma exists_integral_change_of_padic_orders {W : WeierstrassCurve ℤ}
    {r s t : ℤ_[p]} (h : HasCoefficientOrders2
      ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W.baseChange ℤ_[p]) 1 2 3 4 6) :
    ∃ C : VariableChange ℤ, C.u = 1 ∧ (p : ℤ) ∣ (C • W).a₁ ∧ (p : ℤ) ^ 2 ∣ (C • W).a₂ ∧
      (p : ℤ) ^ 3 ∣ (C • W).a₃ ∧ (p : ℤ) ^ 4 ∣ (C • W).a₄ ∧ (p : ℤ) ^ 6 ∣ (C • W).a₆ := by
  obtain ⟨r₀, hr⟩ := exists_int_approx_mod_pow_six r
  obtain ⟨s₀, hs⟩ := exists_int_approx_mod_pow_six s
  obtain ⟨t₀, ht⟩ := exists_int_approx_mod_pow_six t
  have hMapEq :
      ((⟨1, r, s, t⟩ : VariableChange ℤ_[p]) • W.baseChange ℤ_[p]).map
        (Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ 6})) =
      (((⟨1, r₀, s₀, t₀⟩ : VariableChange ℤ) • W).baseChange ℤ_[p]).map
        (Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ 6})) := by
    simp only [baseChange, ← map_variableChange]
    congr 1
    ext
    · simp
    · exact Ideal.Quotient.eq.mpr (by simpa using hr)
    · exact Ideal.Quotient.eq.mpr (by simpa using hs)
    · exact Ideal.Quotient.eq.mpr (by simpa using ht)
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := h
  exact ⟨⟨1, r₀, s₀, t₀⟩, rfl,
    by simpa using int_pow_dvd_of_padic_congruence (by norm_num) (congrArg a₁ hMapEq) h₁,
    int_pow_dvd_of_padic_congruence (by norm_num) (congrArg a₂ hMapEq) h₂,
    int_pow_dvd_of_padic_congruence (by norm_num) (congrArg a₃ hMapEq) h₃,
    int_pow_dvd_of_padic_congruence (by norm_num) (congrArg a₄ hMapEq) h₄,
    int_pow_dvd_of_padic_congruence le_rfl (congrArg a₆ hMapEq) h₆⟩

private lemma exists_model_dividing_delta_by_pow {W : WeierstrassCurve ℤ} (h₁ : (p : ℤ) ∣ W.a₁)
    (h₂ : (p : ℤ) ^ 2 ∣ W.a₂) (h₃ : (p : ℤ) ^ 3 ∣ W.a₃) (h₄ : (p : ℤ) ^ 4 ∣ W.a₄)
    (h₆ : (p : ℤ) ^ 6 ∣ W.a₆) :
    ∃ (W₁ : WeierstrassCurve ℤ) (C : VariableChange ℚ),
      W₁.baseChange ℚ = C • W.baseChange ℚ ∧ W.Δ = (p : ℤ) ^ 12 * W₁.Δ := by
  obtain ⟨c₁, hc₁⟩ := h₁
  obtain ⟨c₂, hc₂⟩ := h₂
  obtain ⟨c₃, hc₃⟩ := h₃
  obtain ⟨c₄, hc₄⟩ := h₄
  obtain ⟨c₆, hc6Eq⟩ := h₆
  have hp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  refine ⟨⟨c₁, c₂, c₃, c₄, c₆⟩, ⟨Units.mk0 (p : ℚ) hp, 0, 0, 0⟩, ?_, ?_⟩
  · ext <;> simp [variableChange_def, baseChange, hc₁, hc₂, hc₃, hc₄, hc6Eq] <;> field_simp
  · simp only [WeierstrassCurve.Δ, b₂, b₄, b₆, b₈, hc₁, hc₂, hc₃, hc₄, hc6Eq]
    ring

private lemma not_minimal_of_coefficient_orders {W : WeierstrassCurve ℤ} (hΔ : W.Δ ≠ 0)
    (C : VariableChange ℤ) (hu : C.u = 1) (h₁ : (p : ℤ) ∣ (C • W).a₁)
    (h₂ : (p : ℤ) ^ 2 ∣ (C • W).a₂) (h₃ : (p : ℤ) ^ 3 ∣ (C • W).a₃)
    (h₄ : (p : ℤ) ^ 4 ∣ (C • W).a₄) (h₆ : (p : ℤ) ^ 6 ∣ (C • W).a₆) : ¬ ImportedIsGloballyMinimal W := by
  obtain ⟨W₁, C₁, hW₁, hΔ₁⟩ := exists_model_dividing_delta_by_pow h₁ h₂ h₃ h₄ h₆
  have hDeltaEq : (C • W).Δ = W.Δ := by simp [variableChange_Δ, hu]
  rw [hDeltaEq] at hΔ₁
  intro hMinimal32
  have hle := hMinimal32 (C₁ * C.baseChange ℚ) W₁ (by
    rw [hW₁, mul_smul, VariableChange.baseChange, baseChange, baseChange, map_variableChange])
  have hDeltaNe : W₁.Δ ≠ 0 := by
    rintro h0
    exact hΔ (by rw [hΔ₁, h0, mul_zero])
  have hp1 : (1 : ℤ) < |(p : ℤ) ^ 12| := by
    rw [abs_of_nonneg (by positivity)]
    exact one_lt_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt) (by norm_num)
  rw [hΔ₁, abs_mul] at hle
  exact absurd hle (not_le.2 (lt_mul_of_one_lt_left (abs_pos.2 hDeltaNe) hp1))

theorem global_minimality_excludes_local_drop : TateFormExistenceImplication := by
  intro hMain W p _ hΔ hMinimal32
  have hDeltaNe2 : (W.baseChange ℤ_[p]).Δ ≠ 0 := by
    simpa [baseChange, map_Δ] using hΔ
  obtain ⟨W', ⟨r, s, t, rfl⟩, ⟨κ, hκ⟩ | hCoeffOrdersForScaling⟩ := hMain p _ hDeltaNe2
  · exact ⟨⟨1, r, s, t⟩, κ, rfl, hκ⟩
  · obtain ⟨C, hu, h₁, h₂, h₃, h₄, h₆⟩ := exists_integral_change_of_padic_orders hCoeffOrdersForScaling
    exact absurd hMinimal32 (not_minimal_of_coefficient_orders hΔ C hu h₁ h₂ h₃ h₄ h₆)

end ArithmeticResults
