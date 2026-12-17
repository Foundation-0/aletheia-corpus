/- Reading edition
Translates divisibility conditions on Weierstrass b-invariants into p-adic norm bounds and
uses truncated x-size estimates to establish a nonsingularity criterion.
-/

module

public import P.Consequences.L.LocalTamagawaIndexCriteria

@[expose] public section

namespace ArithmeticResults

open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime] {W : WeierstrassCurve ℤ_[p]}

private lemma padic_norm_le_of_dvd {a b : ℤ_[p]} (h : b ∣ a) : ‖a‖ ≤ ‖b‖ := by
  obtain ⟨c, rfl⟩ := h
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one c)

private lemma local_b_conditions_of_dvd (hW : IsMultiplicativeNormalForm W) :
    LocalBInvariantConditions (NormedField.toAbsoluteValue ℚ_[p]) (W.baseChange ℚ_[p]) := by
  obtain ⟨h₂, h₄, h₆, hp, h₈⟩ := hW
  simp only [LocalBInvariantConditions, baseChange, map_b₂, map_b₄, map_b₆, map_b₈]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (PadicInt.isUnit_iff.mp h₂ :)
  · exact padic_norm_le_of_dvd h₄
  · exact padic_norm_le_of_dvd h₆
  · exact (PadicInt.norm_lt_one_iff_dvd _).mpr hp
  · exact fun h => h₈ (PadicInt.coe_eq_zero.mp h)

private lemma truncated_x_size_eq_max_padic (R : (W.baseChange ℚ_[p]).toAffine.Point) :
    truncatedXSize (NormedField.toAbsoluteValue ℚ_[p]) (W.baseChange ℚ_[p]) R =
      max (min ‖R.xRep 0‖ 1) √‖W.b₈‖ := by
  simp [truncatedXSize, baseChange, map_b₈]

private lemma nonsingular_of_truncated_size_one (hSingularXSmall : MultiplicativeSingularXSmall)
    (hW : IsMultiplicativeNormalForm W) {R : (W.baseChange ℚ_[p]).toAffine.Point}
    (hR : truncatedXSize (NormedField.toAbsoluteValue ℚ_[p]) (W.baseChange ℚ_[p]) R = 1) :
    R ∈ importedNonsingularPoints W := by
  rcases R with _ | ⟨x, y, h⟩
  · exact zero_mem_nonsingular_points W
  rw [some_mem_iff_not_singular_reduction W h]
  intro hxy
  have hx := hSingularXSmall p W x y hW h.1 hxy
  have hb : √‖W.b₈‖ < 1 :=
    (Real.sqrt_lt' one_pos).mpr <|
      by simpa using (PadicInt.norm_lt_one_iff_dvd _).mpr hW.2.2.2.1
  rw [truncated_x_size_eq_max_padic] at hR
  simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at hR
  exact (max_lt ((min_le_left _ _).trans_lt hx) hb).ne hR

open Classical in
theorem nonsingularity_of_size_comparison : MultiplicativeCosetImplication := by
  intro hStatement hIntegrality9 p _ W P Q hW
  set v := NormedField.toAbsoluteValue ℚ_[p]
  have hNonarch : IsNonarchimedean v := IsUltrametricDist.norm_add_le_max
  have hl := hStatement ℚ_[p] v _ hNonarch (local_b_conditions_of_dvd hW) P Q _ _ rfl rfl
  have h₈ : 0 < ‖W.b₈‖ := norm_pos_iff.mpr hW.2.2.2.2
  have hr : 0 < √‖W.b₈‖ := Real.sqrt_pos.mpr h₈
  have hpos (R : (W.baseChange ℚ_[p]).toAffine.Point) : 0 < truncatedXSize v _ R :=
    hr.trans_le ((le_max_right _ _).trans_eq (truncated_x_size_eq_max_padic R).symm)
  have hPointBound (R : (W.baseChange ℚ_[p]).toAffine.Point) (hR : ‖R.xRep 0‖ ^ 2 ≤ ‖W.b₈‖) :
      truncatedXSize v _ R = √‖W.b₈‖ := by
    rw [truncated_x_size_eq_max_padic]
    exact max_eq_right ((min_le_left _ _).trans (Real.le_sqrt_of_sq_le hR))
  refine ⟨fun hPQ => ?_, fun hP hQ => ?_⟩
  · have hst : truncatedXSize v _ P = truncatedXSize v _ Q := by
      rw [truncated_x_size_eq_max_padic, truncated_x_size_eq_max_padic, hPQ]
    have h1 : (1 : ℝ) ∈ ({truncatedXSize v _ (P + Q), truncatedXSize v _ (P - Q)} : Multiset ℝ) := by
      rw [hl, hst, min_self, max_self, div_self (hpos Q).ne']
      simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h1
    rcases h1 with h1 | h1
    · exact .inr (nonsingular_of_truncated_size_one hIntegrality9 hW h1.symm)
    · exact .inl (nonsingular_of_truncated_size_one hIntegrality9 hW h1.symm)
  · have hb : v (W.baseChange ℚ_[p]).b₈ = ‖W.b₈‖ := by simp [v, baseChange, map_b₈]
    rw [hPointBound P hP, hPointBound Q hQ, hb, min_self, max_self, div_self hr.ne', Real.mul_self_sqrt h₈.le,
      div_self h₈.ne', max_eq_right (PadicInt.norm_le_one _)] at hl
    have h1 : truncatedXSize v _ (P - Q) ∈ ({1, 1} : Multiset  ℝ) := by
      rw [← hl]
      simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, or_self] at h1
    exact nonsingular_of_truncated_size_one hIntegrality9 hW                            h1

end ArithmeticResults
