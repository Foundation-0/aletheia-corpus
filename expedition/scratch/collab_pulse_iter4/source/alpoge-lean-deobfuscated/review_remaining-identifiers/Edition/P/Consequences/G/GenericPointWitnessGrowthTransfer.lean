/- Reading edition
Turn bounds on the degrees and logarithmic heights of cosets into a finite coset cover in the boundary-free case. It covers points of
the locus with a nonzero multiple defined over the number field. Bound its cardinality in terms of the data and field discriminant.
-/

module
public import P.Consequences.C.CosetCoversFromHeightBounds
public import P.Consequences.C.CountingCosetsOfBoundedHeight

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open NumberField Module ArithmeticCore.V.Vojta

theorem division_coset_cover_of_height_bound : DivisionCoverFromHeightBound := by
  intro Γ Γ' hTorusMulJ hL g k _ _ θ r ι ι' _ ρ hρ ω G hHomogSpan hSchemeCrit hΛ hData hGrowth K _ _ o ζ hgen σ hσ hLogHeight F E _ _ _ _ _ _ _ _
  have hΓ : Good Γ := hTorusMulJ.1
  have hr : r + 1 ≤ g := hData.2.2.2.1
  set d := finrank ℚ F with hdDef
  set discAbs := (discr F).natAbs with hAbsCast
  have hd : d ≤ discAbs := finrank_le_natAbs_discr F
  have hOneLeDisc : 1 ≤ discAbs := le_trans (Module.finrank_pos (R := ℚ) (M := F)) hd
  obtain ⟨s, hs, hon, hmem⟩ := exists_finset_bounded_coset_pairs hΓ G σ (a := Γ (g + d))
    (hr.trans ((Nat.le_add_right g d).trans (hΓ.le_growth_iterate 1 (g + d)))) F E
    (Γ (g + d) * d) (3 ^ 0 * (3 * discAbs) ^ Γ (g + d))
  refine ⟨s, hs.trans ?_, hon, fun P n z hzMem hn hzBound => ?_⟩
  · set b := g + discAbs
    have h1 : Γ (g + d) ≤ Γ^[1] b := hΓ.growth_le_step (show g + d ≤ Γ^[0] b by show g + d ≤ b; omega)
    have hIterBound : Γ^[9] (Γ (g + d)) ≤ Γ^[10] b := hΓ.iterate_mono_step 9 h1
    have h3 : 3 ≤ Γ^[2] b := le_trans (by norm_num) (hΓ.thousand_le_iterate b)
    have hD : Γ (g + d) * d ≤ Γ^[2] b :=
      hΓ.val_prod_le_add h1 (hΓ.up (show d ≤ Γ^[0] b by show d ≤ b; omega) (by norm_num))
    have h3D : 3 * discAbs ≤ Γ^[3] b := hΓ.val_prod_le_add h3 (hΓ.up (show discAbs ≤ Γ^[0] b by show discAbs ≤ b; omega) (by norm_num))
    have hp2 : (3 * discAbs) ^ Γ (g + d) ≤ Γ^[4] b := hΓ.twice_pow_le h3D (hΓ.up h1 (by norm_num))
    have hB : 3 ^ 0 * (3 * discAbs) ^ Γ (g + d) ≤ Γ^[4] b := by rw [pow_zero, one_mul]; exact hp2
    have hSumBound : Γ (g + d) * d + 3 ^ 0 * (3 * discAbs) ^ Γ (g + d) ≤ Γ^[5] b :=
      hΓ.val_add_le (hΓ.up hD (by norm_num)) hB
    have hS := hΓ.iterate_mono_step 9 hSumBound
    have hPowBound : Γ^[9] (Γ (g + d) * d + 3 ^ 0 * (3 * discAbs) ^ Γ (g + d)) ^ (r + 1) ≤ Γ^[15] b :=
      hΓ.twice_pow_le hS (hΓ.up (show r + 1 ≤ Γ^[0] b by show r + 1 ≤ b; omega) (by norm_num))
    exact (hTorusMulJ.lift (i := 0)).le (hΓ.val_prod_le_add (hΓ.up hIterBound (by norm_num)) hPowBound) (by norm_num)
  · obtain ⟨H, Q, F', hF', y, hH, hQ, hPQ, hQEvalNeZero, hDegBound, hHeight⟩ :=
      hL g k θ r ι ι' ρ hρ ω G hHomogSpan hSchemeCrit hΛ hData hGrowth K o ζ hgen σ hσ hLogHeight F E P n z hzMem hn hzBound
    refine ⟨(Q, H), hmem H Q F' hF' y hH hQ hQEvalNeZero ?_ ?_, hPQ⟩
    · rw [← Module.finrank_mul_finrank ℚ F F', mul_comm]
      exact Nat.mul_le_mul_right _ hDegBound
    · refine mulHeight_le_of_logHeight_le y hOneLeDisc (x := 0) (by simp) ?_
      have h2 : |(discr F : ℝ)| = (discAbs : ℝ) := by
        rw [hAbsCast, ← Int.cast_abs, Int.abs_eq_natAbs]; rfl
      simpa [h2] using hHeight

end ArithmeticResults.LogCotangent2
