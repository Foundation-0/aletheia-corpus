/- Reading edition
Shows primes with trivial inertia on an extension have ramification index one, and proves
the root discriminant of an extension unramified outside S and small primes exceeds the
base by a degree-dependent constant only.
-/

import P.AdditionalResults.E.ExtendedProjectImportCollection
import P.AdditionalResults.R.RelativeDiscriminantRamificationBound

namespace FieldOfDefinitionBounds

open NumberField Module Real AbelianVarietyGalois Finset IsDedekindDomain

variable {K L : ComplexSubfield} [NumberField K] [NumberField L]

theorem sum_log_absNorm_le_finrank_mul_log2 {Q : ℕ} (hQ : Q ≠ 0) (T : Finset (FinitePlace6 L)) (h : ∀ w ∈ T, placeDividesInt w Q) :
    ∑ w ∈ T, log (Ideal.absNorm w.asIdeal) ≤ finrank ℚ L * log Q := by
  have hAbsNormNe (w : FinitePlace6 L) : Ideal.absNorm w.asIdeal ≠ 0 := mt Ideal.absNorm_eq_zero_iff.1 w.ne_bot
  have hd : ∏ w ∈ T, w.asIdeal ∣ Ideal.span {(Q : 𝓞 L)} := prod_dvd_of_coprime
    (fun v _ w _ hvw => v.isCoprime_of_ne w hvw) fun w hw => Ideal.dvd_span_singleton.2 (by simpa [placeDividesInt] using h w hw)
  have := Nat.le_of_dvd (pow_pos hQ.bot_lt _) (Ideal.absNorm_span_natCast (S := 𝓞 L) Q ▸ map_dvd Ideal.absNorm hd)
  rw [map_prod, RingOfIntegers.rank] at this
  rw [← log_prod fun w _ => Nat.cast_ne_zero.2 (hAbsNormNe w), ← log_pow, ← Nat.cast_prod]
  exact log_le_log (Nat.cast_pos.2 (prod_pos fun w _ => (hAbsNormNe w).bot_lt)) (by exact_mod_cast this)

theorem ramificationIdx_eq_one_of_inertia_trivial [Algebra K L] (hKL : ∀ x : K, (algebraMap K L x : AlgNumbers) = x) (v : FinitePlace6 L)
    (h : ∀ g, isInertiaAt (v.under (𝓞 K)) g → ∀ z ∈ L, g.1 z = z) : v.asIdeal.ramificationIdx (𝓞 K) = 1 := by
  obtain ⟨E⟩ := Hypotheses.exists_padic_embedding_above v
  obtain ⟨t, ht⟩ := v.valuation_exists_uniformizer L
  obtain ⟨y, hy⟩ := AbelianVarietyArithmetic.ArithmeticAuxiliaries.norm_descent_of_galois_fixed K E.p E.e t fun g hg =>
    h g ⟨⟨E.p, E.e, fun z => (E.above (algebraMap _ _ z)).trans (by rw [← hKL]; rfl)⟩, hg⟩ t t.2
  rw [← hKL] at hy
  have h0 : t ≠ 0 := fun e => WithZero.exp_ne_zero (by rw [← ht, e, map_zero])
  have le {a b : L} (hb : b ≠ 0) (e : ‖E.e a‖ = ‖E.e b‖) : v.valuation L a ≤ v.valuation L b := by
    rw [← div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 hb)), ← map_div₀, Hypotheses.PlaceValuationNormComparison.valuation_le_one_iff_norm_le_one3 E,
      IntermediateField.coe_div, map_div₀, norm_div, e]
    exact div_self_le_one _
  have e := le_antisymm (le h0 hy.symm) (le (fun e => h0 (by simpa [e] using hy)) hy)
  have : v.asIdeal.LiesOver (v.under (𝓞 K)).asIdeal := ⟨rfl⟩
  rw [ht, ← (v.under (𝓞 K)).valuation_liesOver L v y] at e
  replace e := congrArg WithZero.log e
  rw [WithZero.log_pow, WithZero.log_exp, nsmul_eq_mul,
    Ideal.ramificationIdx'_eq_ramificationIdx _ _ (v.under (𝓞 K)).ne_bot] at e
  simpa using Int.eq_one_or_neg_one_of_mul_eq_neg_one e

theorem exists_root_discr_bound : ∃ Φ : ℕ → ℕ, ∀ (K L : ComplexSubfield) [NumberField K] [NumberField L] (n : ℕ) (S : Finset (FinitePlace6 K)),
    K ≤ L → finrank ℚ L ≤ n → (∀ w ∉ S, ¬ placeDividesInt w n.factorial → ∀ g, isInertiaAt w g → ∀ z ∈ L, g.1 z = z) →
      log |(discr L : ℝ)| / finrank ℚ L ≤
        (∑ w ∈ S, log (Ideal.absNorm w.asIdeal) + log |(discr K : ℝ)|) / finrank ℚ K + Φ n := by
  classical
  obtain ⟨Φ, -, hΦ⟩ := Computable2.exists_discr_bound_of_ramification_set
  refine ⟨fun n => n.factorial + Φ n, fun K L _ _ n S le hn h => ?_⟩
  let _ := (IntermediateField.inclusion le).toRingHom.toAlgebra
  have fin : {w : FinitePlace6 K | placeDividesInt w n.factorial}.Finite :=
    (Ideal.finite_factors (I := Ideal.span {((n.factorial : ℤ) : 𝓞 K)}) (by simpa using n.factorial_ne_zero)).subset
      fun v => Ideal.dvd_span_singleton.2
  have h₁ := hΦ K L n (S ∪ fin.toFinset) hn fun v hv => ramificationIdx_eq_one_of_inertia_trivial (fun _ => rfl) v
    (h _ (mt (mem_union_left _) hv) fun c => hv (mem_union_right _ (fin.mem_toFinset.2 c)))
  have h₂ := (sum_log_absNorm_le_finrank_mul_log2 n.factorial_ne_zero _ fun w => fin.mem_toFinset.1).trans
    (mul_le_mul_of_nonneg_left (log_le_self (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  have h₃ := sum_union_inter (s₁ := S) (s₂ := fin.toFinset) (f := fun w => log (Ideal.absNorm w.asIdeal))
  have h₄ (T : Finset (FinitePlace6 K)) : 0 ≤ ∑ w ∈ T, log (Ideal.absNorm w.asIdeal) := by positivity
  have hK : (1 : ℝ) ≤ finrank ℚ K := Nat.one_le_cast.2 finrank_pos
  have hL : (1 : ℝ) ≤ finrank K L := Nat.one_le_cast.2 finrank_pos
  simp only [Computable2.logAbsDiscr, Computable2.logAbsNorm2] at h₁
  rw [← finrank_mul_finrank ℚ K L, Nat.cast_mul, div_le_iff₀ (by positivity), add_mul, ← mul_assoc,
    div_mul_cancel₀ _ (by positivity), Nat.cast_add]
  nlinarith [h₄ (S ∪ fin.toFinset), mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right (h₄ _)).trans
    (h₃.trans_le (add_le_add_right h₂ _))) (zero_le_one.trans hL),
    mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hK hL) (Φ n).cast_nonneg]

end FieldOfDefinitionBounds
