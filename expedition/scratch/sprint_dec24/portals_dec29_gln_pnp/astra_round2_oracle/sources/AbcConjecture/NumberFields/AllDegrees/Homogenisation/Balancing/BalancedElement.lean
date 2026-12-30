import AbcConjecture.NumberFields.AllDegrees.Homogenisation.Balancing.FieldStatement

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Homog.Balance
open NumberField

private lemma house_le_of_forall {F : Type} [Field F] [NumberField F] (y : F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ φ : F →+* ℂ, ‖φ y‖ ≤ B) : house y ≤ B := by
  rw [house_eq_sup']
  have : Finset.univ.sup' Finset.univ_nonempty (fun φ : F →+* ℂ => ‖φ y‖₊) ≤ ⟨B, hB⟩ :=
    Finset.sup'_le _ _ fun φ _ => (NNReal.coe_le_coe (r₂ := ⟨B, hB⟩)).mp (h φ)
  exact_mod_cast this

private lemma abs_norm_eq_prod {F : Type} [Field F] [NumberField F] (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
  rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int]
  push_cast
  rfl

private lemma abs_norm_bounds {F : Type} [Field F] [NumberField F] (x : 𝓞 F) (c : ℝ) (hc : 1 ≤ placeRadius F * c)
    (hx : IsBalancedAt x c) :
    (placeRadius F * c) ^ Module.finrank ℚ F ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)| ∧
      |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ (3 * placeRadius F * c) ^ Module.finrank ℚ F := by
  rw [abs_norm_eq_prod, ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_pow_eq_pow_sum]
  refine ⟨Finset.prod_le_prod₀ (fun w _ => by positivity) fun w _ => ?_,
    Finset.prod_le_prod₀ (fun w _ => by positivity) fun w _ => ?_⟩
  · exact pow_le_pow_left₀ (by linarith) (hx w).1 _
  · exact pow_le_pow_left₀ (by positivity) (hx w).2 _

theorem balancedLaws : BalancedLaws := by
  intro F _ _ x c hc hx
  have hB : (0 : ℝ) ≤ 3 * placeRadius F * c := by linarith
  have hconj : ∀ φ : F →+* ℂ, ‖φ x‖ ≤ 3 * placeRadius F * c := fun φ => by
    rw [← InfinitePlace.apply]
    exact (hx _).2
  have hhouse : house (x : F) ≤ 3 * placeRadius F * c := house_le_of_forall _ hB hconj
  obtain ⟨hlo, hhi⟩ := abs_norm_bounds x c hc hx
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hN1 : 1 ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)| := le_trans (one_le_pow₀ hc) hlo
  have hlp : AbcNumberFields.lp (Algebra.norm ℤ x) = Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
    simp only [AbcNumberFields.lp, max_eq_right hN1]
  refine ⟨fun φ => ?_, hhouse, ?_, ?_⟩
  · refine hhouse.trans ?_
    have := (hx (InfinitePlace.mk φ)).1
    rw [InfinitePlace.apply] at this
    linarith
  · rw [AbcNumberFields.DegreeFree.logNorm, hlp, le_div_iff₀ hd, mul_comm, ← Real.log_pow]
    exact Real.log_le_log (by positivity) hlo
  · rw [AbcNumberFields.DegreeFree.logNorm, hlp, div_le_iff₀ hd, mul_comm, ← Real.log_pow]
    exact Real.log_le_log (by positivity) hhi

end AbcNumberFields.DegreeFree.Homog.Balance
