/- Reading edition
Assembles a counting statement for sets of arithmetic elements with bounded level and
log-size parameters, presumably from earlier congruence and orbit bounds.
-/

import P.PureShimura.P.PadicCongruenceNeighborhoods

set_option autoImplicit false
noncomputable section
namespace PureShimura2.PadicLevelBounds.AdelicCongruence
open Matrix L
open Transfer4 (Lower2 queryKey)
open W (reindexRat isIrreducibleDatum)
theorem set : AdmissibleFamilyFromBasis := fun D D₁ F ε q b _ Γ M n R X hn lv hR hBounds hAuxStep hAuxBound hAuxFinal => by
  obtain ⟨s, q0, ⟨⟨d, d0, d1, d2⟩, hTagCapacity, hIndexCardLe, hCostLeSize, hSizeLePow, hFirstBound⟩, -, ce⟩ := b.quarterMin
  refine ⟨s, hn, lv, hBounds, hAuxBound, ?_, _, q, ⟨⟨d, d0, d1.trans q0, d2⟩, hTagCapacity, hIndexCardLe, hCostLeSize, hSizeLePow, hFirstBound⟩, hAuxStep, fun α h => ?_⟩
  · obtain e | e := (b.translateWitt R).card.eq_zero_or_pos
    · rw [e, Nat.cast_zero, Real.log_zero]; exact zero_le_two.trans hBounds
    · exact (Real.log_le_log (Nat.cast_pos.2 e) (Nat.cast_le.2 Finset.card_image_le)).trans hAuxFinal
  obtain ⟨a, h', rfl⟩ := Finset.mem_image.1 h
  obtain ⟨a1, m, -, A, B, p, p'⟩ := hR a h'
  obtain ⟨u, v⟩ := mem_G_iff.1 (inv_mem a1).1
  have hDenDvd : ∀ i j, ((a⁻¹.1 * height_mul2 ℚ b.ι) i j).den ∣ M := fun i j => by
    have : (a⁻¹.1 * height_mul2 ℚ b.ι) i j = Rat.divInt ((B * b.ι) i j) M := by
      have := congrFun₂ ((Matrix.map_mul (f := Int.castRingHom ℚ)).trans ((congrArg (· * height_mul2 ℚ b.ι) p').trans (Matrix.smul_mul _ _ _))) i j
      rw [Rat.divInt_eq_div, eq_div_iff (by positivity), coe_units_inv, mul_comm]
      exact this.symm
    exact_mod_cast this ▸ Rat.den_dvd _ _
  refine ⟨⟨⟨M, m, le_rfl, hDenDvd⟩, (rank_mul_eq_right_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).1 a⁻¹.isUnit)).trans hTagCapacity, fun x => ?_,
    fun y c => reindexRat_mul _ _ y ▸ mapsTo_domain_of_mem_arithmetic (inv_mem a1) (hCostLeSize y c), hSizeLePow, fun x _ => ?_⟩, hDenDvd, fun ω c => ?_, fun x => ?_⟩
  · rw [Matrix.mul_assoc, hIndexCardLe, ← Matrix.mul_assoc, u, Matrix.mul_assoc, mulVec_mulVec]
  · rw [← one_mulVec x, ← a.inv_mul, ← mulVec_mulVec]
    refine Submodule.mem_comap (f := a⁻¹.1.mulVecLin).1 (Submodule.span_le.2 ?_ (hFirstBound trivial))
    rintro _ ⟨ω, y, c, rfl⟩
    exact Submodule.subset_span ⟨ω, y, c, by
      rw [mulVecLin_apply, mulVec_mulVec _ _ ω, ← v ω c, ← mulVec_mulVec, mulVec_mulVec _ a⁻¹.1]⟩
  · obtain ⟨ω', c', e⟩ := ce ω c
    exact ⟨ω', c', by rw [Matrix.mul_assoc, e, ← Matrix.mul_assoc, ← v ω' c', Matrix.mul_assoc], e⟩
  · have z : ∀ {k k'} (A : Matrix (Fin k) (Fin k') ℤ) x, matrixCentralizer (A *ᵥ x) = height_mul2 ℚ A *ᵥ matrixCentralizer x := comp_mulVec_eq_map_mulVec2 (Int.castRingHom ℚ)
    have : (M : ℚ) • matrixCentralizer x = a⁻¹.1 *ᵥ matrixCentralizer ((∑ i, b.O i * b.ι * b.X i) *ᵥ A *ᵥ x) := by
      rw [b.one.1, one_mulVec, z, show height_mul2 ℚ A = _ from p, smul_mulVec, mulVec_smul, mulVec_mulVec, a.inv_mul, one_mulVec]
    rw [this, sum_mulVec, show ∀ f : Fin b.m → Vec2 D₁.n ℤ, matrixCentralizer (∑ i, f i) = ∑ i, matrixCentralizer (f i) from
      fun f => funext fun j => by simp [matrixCentralizer], mulVec_sum]
    refine sum_mem fun i _ => Submodule.subset_span ⟨b.O i, b.X i *ᵥ A *ᵥ x, b.one.2 i, ?_⟩
    have c : height_mul2 ℚ (b.O i) ∈ lieCenter D₁.L ℚ := map_commute_ad (Int.castRingHom ℚ) fun x => matrix_ext_of_dot_mul_vec fun u y => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, (b.one.2 i x trivial).2 y trivial]
    rw [← mulVec_mulVec _ _ (b.X i), ← mulVec_mulVec _ (b.O i), z, z, mulVec_mulVec _ a⁻¹.1, ← v _ c, ← mulVec_mulVec _ _ a⁻¹.1,
      mulVec_mulVec _ a⁻¹.1]
    rfl
end PureShimura2.PadicLevelBounds.AdelicCongruence
