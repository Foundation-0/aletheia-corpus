/- Reading edition
Shows that changing the primitive root of order M² permutes formal theta series up to Mth
roots of unity when four divides the nonzero level M.
-/

import P.Periods.E.EffectiveThetaConstantLocusCriteria
import P.Periods.T.ThetaJetTranslationAndNonvanishing

namespace PeriodLatticeRealization

open Transcendence.K ArithmeticCore.AbelianHeights2 MvPolynomial HeightConstants

variable {g M : ℕ}

theorem map_formal_theta_series {K L : Type} [CommRing K] [CommRing L] (f : K →+* L) (ζ : K) (b : ThetaCharacteristic g M) :
    MvPowerSeries.map f (formalThetaConstant M ζ b) = formalThetaConstant M (f ζ) b := by
  ext d
  rw [MvPowerSeries.coeff_map]
  simp only [MvPowerSeries.coeff_apply, formalThetaConstant, map_sum, map_pow]

theorem isPrimitiveRoot_level_sq_exp (hM : M ≠ 0) : IsPrimitiveRoot (ex (2 / M ^ 2)) (M ^ 2) := by
  convert Complex.isPrimitiveRoot_exp (M ^ 2) (pow_ne_zero 2 hM) using 1
  rw [ex]
  push_cast
  ring_nf

private theorem primitive_root_pow_int_mod {ζ : ℂ} {N : ℕ} (hN : N ≠ 0) (hζ : IsPrimitiveRoot ζ N) (n : ℤ) :
    ζ ^ (n % N).toNat = ζ ^ n := by
  have h0 : (N : ℤ) ≠ 0 := Int.natCast_ne_zero.2 hN
  rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ h0)]
  conv_rhs => rw [← Int.emod_add_mul_ediv n N, zpow_add₀ (hζ.ne_zero hN), zpow_mul, hζ.zpow_eq_one, one_zpow, mul_one]

private def scaleSecondMod (hM : M ≠ 0) (k : ℕ) (c : ThetaCharacteristic g M) : ThetaCharacteristic g M :=
  (c.1, fun i => ⟨k * c.2 i % M, Nat.mod_lt _ (Nat.pos_of_ne_zero hM)⟩)

private theorem scale_second_index_injective (hM : M ≠ 0) {k : ℕ} (hk : k.Coprime M) : Function.Injective (scaleSecondMod (g := g) hM k) := by
  intro c c' h
  refine Prod.ext (congrArg Prod.fst h :) (funext fun i => Fin.ext ?_)
  have h1 : k * c.2 i ≡ k * c'.2 i [MOD M] := congrArg Fin.val (congrFun (congrArg Prod.snd h) i)
  exact Nat.ModEq.eq_of_lt_of_lt (h1.cancel_left_of_coprime hk.symm) (c.2 i).2 (c'.2 i).2

private theorem scaleCharacteristic_coe (hM : M ≠ 0) (k : ℕ) (c : ThetaCharacteristic g M) (i : Fin g) :
    (((scaleSecondMod hM k c).2 i : ℕ) : ℤ) = k * (c.2 i : ℕ) - M * (k * c.2 i / M : ℕ) := by
  rw [eq_sub_iff_add_eq]
  exact_mod_cast Nat.mod_add_div (k * c.2 i) M

private theorem IsCharacteristicCover2.scaleSecondMod (hM : M ≠ 0) {k : ℕ} (hk : Odd k) {χ : LayeredIndex (Fin g) 2 → LayeredIndex (Fin g) M}
    (h : IsCharacteristicCover2 χ) : IsCharacteristicCover2 (scaleSecondMod hM k ∘ χ) := by
  intro q hq
  obtain ⟨c, l, hl⟩ := h q hq
  obtain ⟨n, rfl⟩ := reduces_to_zero_iff.1 hq
  obtain ⟨j, rfl⟩ := hk
  refine ⟨c, (l.1, fun i => j * n.2 i + (2 * j + 1) * l.2 i - 2 * ((2 * j + 1) * (χ c).2 i / M : ℕ)),
    Prod.ext (congrArg Prod.fst hl :) (funext fun i => ?_)⟩
  have h1 := congrFun (congrArg Prod.snd hl) i
  have h2 := congrArg (Int.cast : ℤ → ℝ) (scaleCharacteristic_coe hM (2 * j + 1) (χ c) i)
  have h3 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM
  simp only [point2, scaledShiftPoint, localShiftPoint, Prod.snd_sub, Pi.sub_apply, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
    Function.comp] at h1 ⊢
  generalize (2 * j + 1) * (χ c).2 i / M = m at h2 ⊢
  push_cast at h1 h2 ⊢
  rw [h2, sub_div, mul_div_assoc, mul_div_cancel_left₀ _ h3]
  linear_combination (2 * j + 1) * h1

theorem formal_theta_change_primitive_root (hM : M ≠ 0) (h₄ : 4 ∣ M) {ζ η : ℂ} (hζ : IsPrimitiveRoot ζ (M ^ 2))
    (hη : IsPrimitiveRoot η (M ^ 2)) : ∃ (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M) (ε : ThetaCharacteristic g M → ℂ),
      (∀ c, ε c ^ M = 1) ∧ (∀ χ, IsCharacteristicCover2 χ → IsCharacteristicCover2 (σ ∘ χ)) ∧
        ∀ c, formalThetaConstant M η c = MvPowerSeries.C (ε c) * formalThetaConstant M ζ (σ c) := by
  have hN : M ^ 2 ≠ 0 := pow_ne_zero 2 hM
  have := NeZero.mk hN
  obtain ⟨k, -, hk, rfl⟩ := hζ.isPrimitiveRoot_iff.1 hη
  have hCoprime : k.Coprime M := (Nat.coprime_pow_right_iff two_pos _ _).1 hk
  have hodd : Odd k := Nat.coprime_two_right.1 (hCoprime.coprime_dvd_right (dvd_trans ⟨2, rfl⟩ h₄))
  have h0 := hζ.ne_zero hN
  refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (scale_second_index_injective hM hCoprime)),
    fun c => ζ ^ (M * ∑ i, c.1 i * (k * c.2 i / M)), fun c => ?_, fun χ h => h.scaleSecondMod hM hodd, fun c => ?_⟩
  · rw [← pow_mul, mul_right_comm, ← sq, pow_mul, hζ.pow_eq_one, one_pow]
  · ext d
    rw [MvPowerSeries.coeff_C_mul]
    simp only [MvPowerSeries.coeff_apply, formalThetaConstant, Equiv.ofBijective_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hvMem => ?_
    choose w hw using (show ∀ i, (M : ℤ) ∣ v i - (c.1 i : ℕ) from (Finset.mem_filter.1 hvMem).2.1)
    rw [← Nat.cast_pow, primitive_root_pow_int_mod hN hη, primitive_root_pow_int_mod hN hζ, ← zpow_natCast, ← zpow_natCast, ← zpow_mul,
      ← zpow_add₀ h0]
    have e : (k : ℤ) * ∑ i, v i * (c.2 i : ℕ) = (M * ∑ i, c.1 i * (k * c.2 i / M) : ℕ) +
        ∑ i, v i * ((scaleSecondMod hM k c).2 i : ℕ) + (M ^ 2 : ℕ) * ∑ i, w i * (k * c.2 i / M : ℕ) := by
      simp only [scaleCharacteristic_coe, Nat.cast_mul, Nat.cast_sum, Nat.cast_pow, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by linear_combination (M * (k * c.2 i / M : ℕ)) * hw i
    rw [e, zpow_add₀ h0, zpow_mul, hζ.zpow_eq_one, one_zpow, mul_one]

end PeriodLatticeRealization
