/- Reading edition
For the curve (0, −1, 1, −10, −20), use the point (5, 5) and the local index hypotheses
to prove that the index is five at 11 and one elsewhere. Its Tamagawa product is five.
-/

module

public import P.Consequences.L.LocalTamagawaIndexCriteria

@[expose] public section

namespace ArithmeticResults

open ArithmeticResults.ConductorCount2 WeierstrassCurve

private abbrev elevenCurve : WeierstrassCurve ℤ := ⟨0, -1, 1, -10, -20⟩

private theorem elevenCurve_padic_disc (p : ℕ) [Fact p.Prime] :
    (elevenCurve.baseChange ℤ_[p]).Δ = ((-11 ^ 5 : ℤ) : ℤ_[p]) := by
  simp [baseChange, Δ, b₂, b₄, b₆, b₈]
  norm_num

private theorem elevenCurve_padic_c4 (p : ℕ) [Fact p.Prime] :
    (elevenCurve.baseChange ℤ_[p]).c₄ = ((496 : ℤ) : ℤ_[p]) := by
  simp [baseChange, c₄, b₂, b₄]
  norm_num

private theorem elevenCurve_type_I_zero_away (p : ℕ) [hp : Fact p.Prime] (h : p ≠ 11) :
    IsTateForm2 (elevenCurve.baseChange ℤ_[p]) (.importedTypeI 0) := by
  refine ⟨by simp, ?_, Or.inl rfl⟩
  rw [elevenCurve_padic_disc, zero_add, pow_one, ← PadicInt.norm_lt_one_iff_dvd,
    PadicInt.norm_int_lt_one_iff_dvd, dvd_neg]
  intro hd
  exact h ((Nat.prime_dvd_prime_iff_eq hp.out (by norm_num)).1
    (hp.out.dvd_of_dvd_pow (n := 5) (by exact_mod_cast hd)))

private theorem elevenCurve_type_I_five_at_eleven [Fact (Nat.Prime 11)] :
    IsTateForm2 (elevenCurve.baseChange ℤ_[11]) (.importedTypeI 5) := by
  refine ⟨?_, ?_, Or.inr ?_⟩
  · rw [elevenCurve_padic_disc, PadicInt.pow_p_dvd_int_iff]
    exact ⟨-1, by norm_num⟩
  · rw [elevenCurve_padic_disc, PadicInt.pow_p_dvd_int_iff]
    norm_num
  · rw [elevenCurve_padic_c4, ← PadicInt.norm_lt_one_iff_dvd, PadicInt.norm_int_lt_one_iff_dvd]
    norm_num

private theorem elevenCurve_baseChange_padic_eleven [Fact (Nat.Prime 11)] :
    (elevenCurve.baseChange ℤ_[11]).baseChange ℚ_[11] = ⟨0, -1, 1, -10, -20⟩ := by
  ext <;> simp [baseChange] <;> rfl

section Points

variable {F : Type*} [Field F] [CharZero F] {W : WeierstrassCurve F}

private theorem elevenCurve_nonsingular_five_five (hW : W = ⟨0, -1, 1, -10, -20⟩) :
    W.toAffine.Nonsingular 5 5 := by
  subst hW
  rw [Affine.nonsingular_iff, Affine.equation_iff]
  norm_num

variable [DecidableEq F]

private theorem elevenCurve_five_smul_point_eq_zero (hW : W = ⟨0, -1, 1, -10, -20⟩) :
    5 • Affine.Point.some 5 5 (elevenCurve_nonsingular_five_five hW) = 0 := by
  subst hW
  have hQ : (⟨0, -1, 1, -10, -20⟩ : WeierstrassCurve F).toAffine.Nonsingular 16 (-61) := by
    rw [Affine.nonsingular_iff, Affine.equation_iff]
    norm_num
  have hy₁ : (5 : F) ≠ (⟨0, -1, 1, -10, -20⟩ : WeierstrassCurve F).toAffine.negY 5 5 := by
    simp [Affine.negY]
    norm_num
  have hy₂ : (-61 : F) ≠ (⟨0, -1, 1, -10, -20⟩ : WeierstrassCurve F).toAffine.negY 16 (-61) := by
    simp [Affine.negY]
    norm_num
  have h₂ : Affine.Point.some 5 5 (elevenCurve_nonsingular_five_five rfl) +
      Affine.Point.some 5 5 (elevenCurve_nonsingular_five_five rfl) = Affine.Point.some 16 (-61) hQ := by
    rw [Affine.Point.add_self_of_Y_ne hy₁, Affine.Point.some.injEq,
      Affine.slope_of_Y_ne rfl hy₁]
    simp [Affine.addX, Affine.addY, Affine.negAddY, Affine.negY]
    norm_num
  have h₄ : Affine.Point.some 16 (-61) hQ + .some 16 (-61) hQ =
      -Affine.Point.some 5 5 (elevenCurve_nonsingular_five_five rfl) := by
    rw [Affine.Point.add_self_of_Y_ne hy₂, Affine.Point.neg_some, Affine.Point.some.injEq,
      Affine.slope_of_Y_ne rfl hy₂]
    simp [Affine.addX, Affine.addY, Affine.negAddY, Affine.negY]
    norm_num
  set P := Affine.Point.some 5 5 (elevenCurve_nonsingular_five_five (F := F) rfl)
  have h₅ : 5 • P = (P + P) + (P + P) + P := by abel
  rw [h₅, h₂, h₄, neg_add_cancel]

end Points

private theorem elevenCurve_point_singular_reduction [Fact (Nat.Prime 11)] :
    HasSingularReduction (elevenCurve.baseChange ℤ_[11]) 5 5 := by
  have hdvd (n : ℕ) (h : 11 ∣ n) : ‖(n : ℚ_[11])‖ < 1 := Padic.norm_natCast_lt_one_iff.2 h
  have hTenCast : ((10 : ℤ_[11]) : ℚ_[11]) = 10 := PadicInt.coe_natCast 10
  refine ⟨by simpa using Padic.norm_int_le_one (p := 11) 5, ?_, ?_⟩
  · convert hdvd 11 dvd_rfl using 2
    simp [baseChange]
    norm_num
  · rw [← norm_neg]
    convert hdvd 55 (by norm_num) using 2
    simp [baseChange, hTenCast]
    norm_num

private theorem elevenCurve_local_index_eq_five [Fact (Nat.Prime 11)] (hclosed : NonsingularPointsSubgroup)
    (hMultTamagawa : MultiplicativeTamagawaBound) : importedLocalIndex (elevenCurve.baseChange ℤ_[11]) = 5 := by
  classical
  obtain ⟨h₁, h₅⟩ := hMultTamagawa 11 _ 5 elevenCurve_type_I_five_at_eleven
  set W := elevenCurve.baseChange ℤ_[11]
  set H := AddSubgroup.closure (importedNonsingularPoints W)
  have hΔ : W.Δ ≠ 0 := by simp [W, elevenCurve_padic_disc]
  set P := Affine.Point.some 5 5 (elevenCurve_nonsingular_five_five elevenCurve_baseChange_padic_eleven)
  have hP : P ∉ H := by
    rw [← SetLike.mem_coe, hclosed 11 W hΔ,
      some_mem_iff_not_singular_reduction W (elevenCurve_nonsingular_five_five elevenCurve_baseChange_padic_eleven)]
    exact not_not.2 elevenCurve_point_singular_reduction
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hOrderFive : addOrderOf (P : _ ⧸ H) = 5 := by
    apply addOrderOf_eq_prime
    · rw [← QuotientAddGroup.mk_nsmul, elevenCurve_five_smul_point_eq_zero elevenCurve_baseChange_padic_eleven,
        QuotientAddGroup.mk_zero]
    · rwa [Ne, QuotientAddGroup.eq_zero_iff]
  have hdvd : 5 ∣ importedLocalIndex W := hOrderFive ▸ addOrderOf_dvd_natCard _
  have := Nat.le_of_dvd h₁ hdvd
  simp only [le_max_iff] at h₅
  omega

theorem elevenCurve_local_indices : ExampleProductOfLocalCriteria := by
  intro hclosed hReductionData6
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have hTamagawaOne (p : ℕ) [Fact p.Prime] (h : p ≠ 11) :
      importedLocalIndex (elevenCurve.baseChange ℤ_[p]) = 1 := by
    have := hReductionData6 p _ 0 (elevenCurve_type_I_zero_away p h)
    simp only [le_max_iff] at this
    omega
  unfold ExampleTamagawaProductFive importedTamagawaProduct
  rw [finprod_eq_single _ ⟨11, by norm_num⟩]
  · exact elevenCurve_local_index_eq_five hclosed hReductionData6
  · rintro ⟨q, hq⟩ hqNeEleven
    have : Fact q.Prime := ⟨hq⟩
    exact hTamagawaOne q fun h => hqNeEleven (Subtype.ext h)

end ArithmeticResults
