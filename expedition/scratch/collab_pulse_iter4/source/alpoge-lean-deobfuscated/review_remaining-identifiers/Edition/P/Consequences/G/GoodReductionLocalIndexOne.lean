/- Reading edition
Shows that when p does not divide the discriminant every p-adic point reduces to a
nonsingular point, so the local component index equals one.
-/

module

public import P.Consequences.L.LocalTamagawaIndexCriteria

@[expose] public section

namespace ArithmeticResults

open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private theorem to_zmod_eq_zero_iff_norm_lt_one (z : ℤ_[p]) : PadicInt.toZMod z = 0 ↔ ‖z‖ < 1 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]

private theorem norm_y_le_one_of_norm_x_le_one (W : WeierstrassCurve ℤ_[p]) {x y : ℚ_[p]}
    (h : (W.baseChange ℚ_[p]).toAffine.Equation x y) (hx : ‖x‖ ≤ 1) : ‖y‖ ≤ 1 := by
  set X : ℤ_[p] := ⟨x, hx⟩
  have hX : x = X := rfl
  by_contra! hy
  have hc : ‖((W.a₁ * X + W.a₃ : ℤ_[p]) : ℚ_[p])‖ < ‖y‖ := (PadicInt.norm_le_one _).trans_lt hy
  have hNormEq : ‖y + ((W.a₁ * X + W.a₃ : ℤ_[p]) : ℚ_[p])‖ = ‖y‖ := by
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hc.ne', max_eq_left hc.le]
  have hr : y * (y + ((W.a₁ * X + W.a₃ : ℤ_[p]) : ℚ_[p])) =
      ((X ^ 3 + W.a₂ * X ^ 2 + W.a₄ * X + W.a₆ : ℤ_[p]) : ℚ_[p]) := by
    rw [Affine.equation_iff, hX] at h
    simp only [baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, PadicInt.algebraMap_apply] at h
    push_cast
    linear_combination h
  have hb : ‖((X ^ 3 + W.a₂ * X ^ 2 + W.a₄ * X + W.a₆ : ℤ_[p]) : ℚ_[p])‖ ≤ 1 :=
    PadicInt.norm_le_one _
  have := congrArg norm hr
  rw [norm_mul, hNormEq] at this
  nlinarith

private theorem p_dvd_disc_of_singular_reduction (W : WeierstrassCurve ℤ_[p]) {x y : ℚ_[p]}
    (h : (W.baseChange ℚ_[p]).toAffine.Equation x y) (hs : HasSingularReduction W x y) :
    (p : ℤ_[p]) ∣ W.Δ := by
  obtain ⟨hx, hPartialYLtOne, hPartialXLtOne⟩ := hs
  set X : ℤ_[p] := ⟨x, hx⟩
  set Y : ℤ_[p] := ⟨y, norm_y_le_one_of_norm_x_le_one W h hx⟩
  have hX : x = algebraMap ℤ_[p] ℚ_[p] X := rfl
  have hY : y = algebraMap ℤ_[p] ℚ_[p] Y := rfl
  rw [hX, hY, baseChange, Affine.map_equation _ (FaithfulSMul.algebraMap_injective _ _)] at h
  have hYDeriv : PadicInt.toZMod (2 * Y + W.a₁ * X + W.a₃) = 0 := by
    rw [to_zmod_eq_zero_iff_norm_lt_one, PadicInt.norm_def]
    push_cast
    exact hPartialYLtOne
  have hPartialZero : PadicInt.toZMod (W.a₁ * Y - (3 * X ^ 2 + 2 * W.a₂ * X + W.a₄)) = 0 := by
    rw [to_zmod_eq_zero_iff_norm_lt_one, PadicInt.norm_def]
    push_cast
    exact hPartialXLtOne
  by_contra hΔ
  have hDiscNe : (W.map PadicInt.toZMod).Δ ≠ 0 := by
    rw [map_Δ, Ne, to_zmod_eq_zero_iff_norm_lt_one, PadicInt.norm_lt_one_iff_dvd]
    exact hΔ
  have hns := ((W.map PadicInt.toZMod).toAffine.equation_iff_nonsingular_of_Δ_ne_zero hDiscNe).1
    (h.map PadicInt.toZMod)
  rw [Affine.nonsingular_iff'] at hns
  simp only [map_a₁, map_a₂, map_a₃, map_a₄] at hns
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat] at hYDeriv hPartialZero
  exact hns.2.elim (· hPartialZero) (· hYDeriv)

open Classical in
theorem local_index_one_of_good_reduction : GoodReductionIndexOne := by
  intro p _ W hΔ
  have huniv : importedNonsingularPoints W = Set.univ :=
    Set.eq_univ_of_forall fun _ _ _ h hP ↦ fun hs ↦ hΔ (p_dvd_disc_of_singular_reduction W h.1 hs)
  rw [importedLocalIndex, huniv, AddSubgroup.closure_univ, AddSubgroup.index_top]

end ArithmeticResults
