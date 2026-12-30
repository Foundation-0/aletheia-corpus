import AbcConjecture.NumberFields.AllDegrees.BinaryForms.PointElements.Statement

noncomputable section
namespace AbcNumberFields.DegreeFree.Form.Data
open NumberField Module AbcNumberFields.DegreeFree
open scoped nonZeroDivisors

namespace BalancedPoint

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
theorem span_ne_bot {a b : 𝓞 F} (hb : b ≠ 0) : Ideal.span {a, b} ≠ ⊥ := by
  rw [Ne, Ideal.span_eq_bot]
  push Not
  exact ⟨b, by simp, hb⟩

theorem absNorm_span_pos {a b : 𝓞 F} (hb : b ≠ 0) : (0 : ℝ) < Ideal.absNorm (Ideal.span {a, b}) := by
  have h := span_ne_bot (a := a) hb
  rw [Ne, ← Ideal.absNorm_eq_zero_iff] at h
  exact_mod_cast Nat.pos_of_ne_zero h

theorem coe_span_ne_zero {a b : 𝓞 F} (hb : b ≠ 0) :
    (Ideal.span {a, b} : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 :=
  FractionalIdeal.coeIdeal_ne_zero.2 (span_ne_bot hb)

theorem absNorm_inv_span (a b : 𝓞 F) :
    ((FractionalIdeal.absNorm ((Ideal.span {a, b} : FractionalIdeal (𝓞 F)⁰ F)⁻¹) : ℚ) : ℝ) =
      ((Ideal.absNorm (Ideal.span {a, b}) : ℕ) : ℝ)⁻¹ := by
  rw [map_inv₀, FractionalIdeal.coeIdeal_absNorm]
  push_cast
  rfl

theorem prod_scale (hP : AbcNumberFields.BinaryForm.PairHeight) {a b : 𝓞 F} (hb : b ≠ 0) :
    ∏ w : InfinitePlace F, Real.exp (AbcVojtaHyperbolicity.ht ((a : F) / b) - Real.log (max (w (a : F)) (w (b : F)))) ^ w.mult =
      ((Ideal.absNorm (Ideal.span {a, b}) : ℕ) : ℝ)⁻¹ := by
  have key := hP F a b hb
  have hm : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by exact_mod_cast InfinitePlace.sum_mult_eq
  have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) *
      (AbcVojtaHyperbolicity.ht ((a : F) / b) - Real.log (max (w (a : F)) (w (b : F)))) =
      -Real.log (Ideal.absNorm (Ideal.span {a, b}) : ℝ) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hm]
    linarith
  calc ∏ w : InfinitePlace F, Real.exp (AbcVojtaHyperbolicity.ht ((a : F) / b) - Real.log (max (w (a : F)) (w (b : F)))) ^ w.mult
      = ∏ w : InfinitePlace F, Real.exp ((w.mult : ℝ) *
          (AbcVojtaHyperbolicity.ht ((a : F) / b) - Real.log (max (w (a : F)) (w (b : F))))) :=
        Finset.prod_congr rfl fun w _ => (Real.exp_nat_mul _ _).symm
    _ = Real.exp (∑ w : InfinitePlace F, (w.mult : ℝ) *
          (AbcVojtaHyperbolicity.ht ((a : F) / b) - Real.log (max (w (a : F)) (w (b : F))))) := (Real.exp_sum _ _).symm
    _ = _ := by rw [hsum, Real.exp_neg, Real.exp_log (absNorm_span_pos hb)]

theorem mem_inv_span {a b : 𝓞 F} (hb : b ≠ 0) {u : F}
    (hu : u ∈ (Ideal.span {a, b} : FractionalIdeal (𝓞 F)⁰ F)⁻¹) :
    (∃ a₁ : 𝓞 F, (a₁ : F) = u * a) ∧ ∃ b₁ : 𝓞 F, (b₁ : F) = u * b := by
  rw [FractionalIdeal.mem_inv_iff (coe_span_ne_zero hb)] at hu
  have ha := hu (a : F) ((FractionalIdeal.mem_coeIdeal _).2 ⟨a, Ideal.subset_span (by simp), rfl⟩)
  have hb' := hu (b : F) ((FractionalIdeal.mem_coeIdeal _).2 ⟨b, Ideal.subset_span (by simp), rfl⟩)
  obtain ⟨a₁, ha₁⟩ := (FractionalIdeal.mem_one_iff _).1 ha
  obtain ⟨b₁, hb₁⟩ := (FractionalIdeal.mem_one_iff _).1 hb'
  exact ⟨⟨a₁, ha₁⟩, b₁, hb₁⟩

end BalancedPoint

open BalancedPoint in
theorem balancedPoint (hB : BalancedElement) (hP : AbcNumberFields.BinaryForm.PairHeight) (hC : CoverFacts) :
    BalancedPoint := by
  intro F _ _ a b hb
  have hμ : 0 < coverRadius F := by linarith [(hC F).2.1]
  have hM : ∀ w : InfinitePlace F, 0 < max (w (a : F)) (w (b : F)) := fun w =>
    lt_max_of_lt_right (w.pos_iff.2 (by exact_mod_cast hb))
  obtain ⟨u, hu, hw⟩ := hB F _ (fun w => Real.exp (AbcVojtaHyperbolicity.ht ((a : F) / b) - Real.log (max (w (a : F)) (w (b : F)))))
    (inv_ne_zero (coe_span_ne_zero hb)) (fun w => Real.exp_pos _)
    (by rw [absNorm_inv_span, prod_scale hP hb])
  obtain ⟨⟨a₁, ha₁⟩, b₁, hb₁⟩ := mem_inv_span hb hu
  obtain ⟨w₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  have hu0 : u ≠ 0 := by
    intro h0
    have := (hw w₀).1
    rw [h0, map_zero] at this
    exact absurd this (not_le.2 (mul_pos hμ (Real.exp_pos _)))
  have hb₁ne : b₁ ≠ 0 := by
    intro h0
    have : (b₁ : F) = 0 := by rw [h0]; rfl
    rw [hb₁] at this
    exact mul_ne_zero hu0 (by exact_mod_cast hb) this
  have hmax : ∀ w : InfinitePlace F, max (w (a₁ : F)) (w (b₁ : F)) = w u * max (w (a : F)) (w (b : F)) := by
    intro w
    rw [ha₁, hb₁, map_mul, map_mul, mul_max_of_nonneg _ _ (apply_nonneg w u)]
  have exists_pow_mul_mem₂ : ∀ w : InfinitePlace F, Real.exp (AbcVojtaHyperbolicity.ht ((a : F) / b) - Real.log (max (w (a : F)) (w (b : F)))) *
      max (w (a : F)) (w (b : F)) = Real.exp (AbcVojtaHyperbolicity.ht ((a : F) / b)) := by
    intro w
    rw [Real.exp_sub, Real.exp_log (hM w), div_mul_cancel₀ _ (hM w).ne']
  have hbounds : ∀ w : InfinitePlace F,
      coverRadius F * Real.exp (AbcVojtaHyperbolicity.ht ((a : F) / b)) ≤ max (w (a₁ : F)) (w (b₁ : F)) ∧
      max (w (a₁ : F)) (w (b₁ : F)) ≤ 3 * coverRadius F * Real.exp (AbcVojtaHyperbolicity.ht ((a : F) / b)) := by
    intro w
    rw [hmax w, ← exists_pow_mul_mem₂ w, ← mul_assoc, ← mul_assoc]
    exact ⟨mul_le_mul_of_nonneg_right (hw w).1 (hM w).le, mul_le_mul_of_nonneg_right (hw w).2 (hM w).le⟩
  have hdiv : (a₁ : F) / b₁ = (a : F) / b := by
    rw [ha₁, hb₁, mul_div_mul_left _ _ hu0]
  refine ⟨a₁, b₁, hb₁ne, ?_, hbounds, ?_⟩
  · exact_mod_cast (show (a₁ : F) * b = b₁ * a by rw [ha₁, hb₁]; ring)
  · have key := hP F a₁ b₁ hb₁ne
    rw [hdiv] at key
    have hm : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by exact_mod_cast InfinitePlace.sum_mult_eq
    have hle : ∀ w : InfinitePlace F, Real.log (max (w (a₁ : F)) (w (b₁ : F))) ≤
        coverLog F + AbcVojtaHyperbolicity.ht ((a : F) / b) := by
      intro w
      have hpos : 0 < coverRadius F * Real.exp (AbcVojtaHyperbolicity.ht ((a : F) / b)) := mul_pos hμ (Real.exp_pos _)
      calc Real.log (max (w (a₁ : F)) (w (b₁ : F)))
          ≤ Real.log (3 * coverRadius F * Real.exp (AbcVojtaHyperbolicity.ht ((a : F) / b))) :=
            Real.log_le_log (lt_of_lt_of_le hpos (hbounds w).1) (hbounds w).2
        _ = coverLog F + AbcVojtaHyperbolicity.ht ((a : F) / b) := by
          rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, coverLog]
    have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w (a₁ : F)) (w (b₁ : F))) ≤
        finrank ℚ F * (coverLog F + AbcVojtaHyperbolicity.ht ((a : F) / b)) := by
      rw [← hm, Finset.sum_mul]
      exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hle w) (Nat.cast_nonneg _)
    nlinarith

end AbcNumberFields.DegreeFree.Form.Data
