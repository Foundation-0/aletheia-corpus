import AbcConjecture.NumberFields.Vojta.RationalFunctions.Statement
import AbcConjecture.NumberFields.FieldSide.HouseCalculus
import AbcConjecture.NumberFields.FieldSide.MinkowskiIdealLattice
import AbcConjecture.NumberFields.FieldSide.ApproximateUnit
import AbcConjecture.NumberFields.FieldSide.FractionHeight

noncomputable section
namespace AbcNumberFields.V.Rational
open NumberField Module AbcNumberFields.UniformInequality AbcNumberFields.F AbcVojtaHyperbolicity

theorem height_le_logHouse {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : ht (x : F) ≤ lh x := by
  have h := heightFraction F x 1 one_ne_zero
  have hspan : Ideal.span ({x, 1} : Set (𝓞 F)) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp)) isUnit_one
  have hN : logNorm (1 : 𝓞 F) = 0 := by simp [logNorm]
  rw [hspan, Ideal.absNorm_top, hN] at h
  have h1 : ((1 : 𝓞 F) : F) = 1 := rfl
  rw [h1, div_one] at h
  simp only [Nat.cast_one, Real.log_one, add_zero, zero_add] at h
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hle : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w (x : F))) ≤
      ∑ w : InfinitePlace F, (w.mult : ℝ) * lh x := by
    refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
    unfold lh
    exact Real.log_le_log (by positivity) (max_le_max le_rfl (nu_place_le_house w _))
  rw [← Finset.sum_mul, nu_sum_mult] at hle
  have : (finrank ℚ F : ℝ) * ht (x : F) ≤ finrank ℚ F * lh x := h ▸ hle
  exact le_of_mul_le_mul_left this hd

theorem lp_norm_eq_logNorm {F : Type} [Field F] [NumberField F] (x : 𝓞 F) (hx : x ≠ 0) :
    lp (Algebra.norm ℤ x) = logNorm x := by
  unfold lp logNorm
  rw [max_eq_right (HouseCalculusAux.one_le_absNorm x hx)]

theorem houseLaws : HouseLaws := by
  intro F _ _
  refine ⟨one_le_lD₂, fun x y => ?_⟩
  obtain ⟨hmul, hadd, hneg, hnn, hdiv, hnorm, -, hint⟩ := houseCalculus F x y
  refine ⟨hmul, hadd, hneg, hnn, hdiv, height_le_logHouse x, ?_, ?_, ?_, fun n => (hint n).1⟩
  · by_cases hx : x = 0
    · subst hx
      have : (0 : ℝ) ≤ finrank ℚ F * lh (0 : 𝓞 F) := mul_nonneg (by positivity) hnn
      simpa [lp] using this
    · rw [lp_norm_eq_logNorm x hx]
      exact (hnorm hx).2
  · intro hx
    rw [lp_norm_eq_logNorm x hx, nu_sum_log x hx]
  · intro L hL
    refine ⟨fun h w => ?_, logHouse_le_of_forall_le_exp hL⟩
    have h1 : w (x : F) ≤ Real.exp (lh x) := by
      unfold lh
      rw [Real.exp_log (by positivity)]
      exact (nu_place_le_house w _).trans (le_max_right _ _)
    exact h1.trans (Real.exp_le_exp.2 h)

theorem minkowskiIdeal : MinkowskiIdeal := minkowskiUpper

end AbcNumberFields.V.Rational
