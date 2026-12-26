/- Reading edition
Derives translation and level change formulas for theta characteristics and realizes
coprime twists by permutations and roots of unity for analytic and formal series.
-/

import P.Periods.T.ThetaIdealConjugationAndRationality
import P.Periods.T.TriangularThetaDerivativeTransforms
import P.Periods.F.FormalThetaPrimitiveRootChange

namespace PeriodLatticeRealization

open Transcendence.K Matrix ArithmeticCore.AbelianHeights2 MvPolynomial

variable {g M n k : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}

private noncomputable def thetaWithCharacteristic4 (Ω : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (a : V (Fin g)) : ℂ :=
  ∑' l, ex (characteristicShift a l ⬝ᵥ Ω *ᵥ characteristicShift a l + 2 * (characteristicShift a l ⬝ᵥ (z + hcLe2 a.2)))

private theorem theta_eq_characteristic_series (z : Fin g → ℂ) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    phaseCorrectedThetaValue M Ω z l = thetaWithCharacteristic4 Ω z (scaledShiftPoint M l) := by
  rw [phaseCorrectedThetaValue, weightedThetaSeries4, thetaWithCharacteristic4, ← tsum_mul_left]
  refine tsum_congr fun v => ?_
  generalize scaledShiftPoint M l = a
  have e : 2 * (characteristicShift a v ⬝ᵥ hcLe2 a.2) = hcLe2 a.1 ⬝ᵥ hcLe2 a.2 + (fun i => 2 * (v i : ℂ) + a.1 i) ⬝ᵥ hcLe2 a.2 := by
    simp only [dotProduct, characteristicShift, hcLe2, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [thetaJetWeight, ite_true, one_mul, term, ← ex_add2, dotProduct_add]
  congr 1
  linear_combination -e

private theorem theta_characteristic_add_lattice (z : Fin g → ℂ) (a : V (Fin g)) (m : (Fin g → ℤ) × (Fin g → ℤ)) :
    thetaWithCharacteristic4 Ω z (a + localShiftPoint m) = ex (2 * (hcLe2 a.1 ⬝ᵥ hcLe2 (localShiftPoint m).2)) * thetaWithCharacteristic4 Ω z a := by
  rw [thetaWithCharacteristic4, thetaWithCharacteristic4, ← tsum_mul_left]
  refine .trans ?_ ((Equiv.addRight m.1).tsum_eq _)
  refine tsum_congr fun v => ?_
  have e₁ : characteristicShift (a + localShiftPoint m) v = characteristicShift a (v + m.1) := funext fun i => by simp [characteristicShift, localShiftPoint]; ring
  have e₂ : characteristicShift a (v + m.1) ⬝ᵥ hcLe2 (localShiftPoint m).2 = hcLe2 a.1 ⬝ᵥ hcLe2 (localShiftPoint m).2 + ((v + m.1) ⬝ᵥ m.2 : ℤ) := by
    simp only [dotProduct, characteristicShift, hcLe2, localShiftPoint, Int.cast_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  rw [e₁, Equiv.coe_addRight, ← mul_one (ex _ * _), ← ex_two_mul_int ((v + m.1) ⬝ᵥ m.2), ← ex_add2,
    ← ex_add2, Prod.snd_add, complexify_add]
  simp only [dotProduct_add, e₂]
  congr 1
  ring

private theorem theta_characteristic_translate (h : Ω.IsSymm) (z : Fin g → ℂ) (a b : V (Fin g)) : thetaWithCharacteristic4 Ω (z + remaining_condition Ω a) b =
    ex (-(hcLe2 a.1 ⬝ᵥ (Ω *ᵥ hcLe2 a.1 + 2 • (z + hcLe2 a.2)))) * ex (-(2 * (hcLe2 a.1 ⬝ᵥ hcLe2 b.2))) * thetaWithCharacteristic4 Ω z (b + a) := by
  rw [thetaWithCharacteristic4, thetaWithCharacteristic4, ← tsum_mul_left]
  refine tsum_congr fun v => ?_
  have e₁ : characteristicShift (b + a) v = characteristicShift b v + hcLe2 a.1 := funext fun i => by simp [characteristicShift, hcLe2]; ring
  rw [e₁, ← ex_add2, ← ex_add2, Prod.snd_add, complexify_add]
  simp only [remaining_condition, two_smul, mulVec_add, dotProduct_add, add_dotProduct, dotProduct_mulVec_symm h (hcLe2 a.1) (characteristicShift b v)]
  congr 1
  ring

private theorem ex_zpow (t : ℂ) (n : ℤ) : ex t ^ n = ex (n * t) := by
  rw [ex, ex, ← Complex.exp_int_mul, mul_left_comm]

private theorem scaled_lattice_point_add (l m : (Fin g → ℤ) × (Fin g → ℤ)) : scaledShiftPoint M (l + m) = scaledShiftPoint M l + scaledShiftPoint M m := by
  ext i <;> simp [scaledShiftPoint, localShiftPoint, mul_add]

theorem theta_index_add_level_smul (hM : M ≠ 0) (z : Fin g → ℂ) (l m : (Fin g → ℤ) × (Fin g → ℤ)) :
    phaseCorrectedThetaValue M Ω z (l + (M : ℤ) • m) = ex (2 / M ^ 2) ^ (M * (l.1 ⬝ᵥ m.2)) * phaseCorrectedThetaValue M Ω z l := by
  have h : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM
  have h' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  have e : scaledShiftPoint M (l + (M : ℤ) • m) = scaledShiftPoint M l + localShiftPoint m := by
    ext i <;> simp [scaledShiftPoint, localShiftPoint, mul_add, inv_mul_cancel_left₀ h]
  rw [theta_eq_characteristic_series, theta_eq_characteristic_series, e, theta_characteristic_add_lattice, ex_zpow]
  congr 2
  simp only [dotProduct, hcLe2, scaledShiftPoint, localShiftPoint, Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by field_simp

theorem theta_scale_level_and_index (hk : k ≠ 0) (z : Fin g → ℂ) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    phaseCorrectedThetaValue (M * k) Ω z ((k : ℤ) • l) = phaseCorrectedThetaValue M Ω z l := by
  have h : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk
  have e : scaledShiftPoint (M * k) ((k : ℤ) • l) = scaledShiftPoint M l := by
    ext i <;> simp [scaledShiftPoint, localShiftPoint, mul_comm _ (M : ℝ)⁻¹, mul_assoc, inv_mul_cancel_left₀ h]
  rw [theta_eq_characteristic_series, theta_eq_characteristic_series, e]

theorem theta_translate_scaled_lattice (h : CellAssignment Ω) (z : Fin g → ℂ) (a l : (Fin g → ℤ) × (Fin g → ℤ)) :
    phaseCorrectedThetaValue M Ω (z + remaining_condition Ω (scaledShiftPoint M a)) l =
      ex (-(hcLe2 (scaledShiftPoint M a).1 ⬝ᵥ (Ω *ᵥ hcLe2 (scaledShiftPoint M a).1 + 2 • (z + hcLe2 (scaledShiftPoint M a).2)))) *
        ex (2 / M ^ 2) ^ (-(a.1 ⬝ᵥ l.2)) * phaseCorrectedThetaValue M Ω z (l + a) := by
  rw [theta_eq_characteristic_series, theta_eq_characteristic_series, scaled_lattice_point_add, theta_characteristic_translate h.1, ex_zpow]
  congr 3
  simp only [dotProduct, hcLe2, scaledShiftPoint, localShiftPoint, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul, neg_mul, neg_inj]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem twisted_theta_one_eq_thetaSeries (h : CellAssignment Ω) (z : Fin g → ℂ) : scaledPhaseCorrectedTheta M 1 Ω z = thetaSeries M Ω z := by
  funext c
  have e : scaledShiftPoint M (fun j => ((c.1 j : ℕ) : ℤ), fun j => ((1 * c.2 j : ℕ) : ℤ)) = point2 c := by
    ext i <;> simp [scaledShiftPoint, localShiftPoint, point2, div_eq_inv_mul]
  rw [scaledPhaseCorrectedTheta, phaseCorrectedThetaValue, e]
  exact (congrFun (right_jet_eq_weighted_theta_sum (P := (Ω, z)) h c) (.inl (.inl true))).symm

theorem twisted_theta_congr_mod_level_sq (hM : M ≠ 0) {n' : ℕ} (h : n ≡ n' [MOD M ^ 2]) :
    scaledPhaseCorrectedTheta (g := g) M n = scaledPhaseCorrectedTheta M n' := by
  obtain ⟨t, ht⟩ := h.symm.dvd
  funext Ω z c
  have e : ((fun j => ((c.1 j : ℕ) : ℤ), fun j => ((n * c.2 j : ℕ) : ℤ)) : (Fin g → ℤ) × (Fin g → ℤ)) =
      (fun j => ((c.1 j : ℕ) : ℤ), fun j => ((n' * c.2 j : ℕ) : ℤ)) +
        (M : ℤ) • (0, (M : ℤ) • fun j => t * (c.2 j : ℕ)) := by
    ext i
    · simp
    · push_cast at ht
      simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_mul]
      linear_combination ((c.2 i : ℕ) : ℤ) * ht
  rw [scaledPhaseCorrectedTheta, scaledPhaseCorrectedTheta, e, theta_index_add_level_smul hM, dotProduct_smul, smul_eq_mul, ← mul_assoc, ← sq,
    _root_.zpow_mul, ← Nat.cast_pow (α := ℤ), (isPrimitiveRoot_level_sq_exp hM).zpow_eq_one, _root_.one_zpow, one_mul]

private theorem primitive_root_pow_int_mod {ζ : ℂ} {N : ℕ} (hN : N ≠ 0) (hζ : IsPrimitiveRoot ζ N) (n : ℤ) :
    ζ ^ (n % N).toNat = ζ ^ n := by
  have h0 : (N : ℤ) ≠ 0 := Int.natCast_ne_zero.2 hN
  rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ h0)]
  conv_rhs => rw [← Int.emod_add_mul_ediv n N, zpow_add₀ (hζ.ne_zero hN),
    _root_.zpow_mul, hζ.zpow_eq_one, _root_.one_zpow, mul_one]

private def scaleCharacteristic2 (hM : M ≠ 0) (k : ℕ) (c : ThetaCharacteristic g M) : ThetaCharacteristic g M :=
  (c.1, fun i => ⟨k * c.2 i % M, Nat.mod_lt _ (Nat.pos_of_ne_zero hM)⟩)

private theorem scale_second_index_injective (hM : M ≠ 0) {k : ℕ} (hk : k.Coprime M) : Function.Injective (scaleCharacteristic2 (g := g) hM k) := by
  intro c c' h
  refine Prod.ext (congrArg Prod.fst h :) (funext fun i => Fin.ext ?_)
  have h1 : k * c.2 i ≡ k * c'.2 i [MOD M] := congrArg Fin.val (congrFun (congrArg Prod.snd h) i)
  exact Nat.ModEq.eq_of_lt_of_lt (h1.cancel_left_of_coprime hk.symm) (c.2 i).2 (c'.2 i).2

private theorem scaleCharacteristic_coe (hM : M ≠ 0) (k : ℕ) (c : ThetaCharacteristic g M) (i : Fin g) :
    (((scaleCharacteristic2 hM k c).2 i : ℕ) : ℤ) = k * (c.2 i : ℕ) - M * (k * c.2 i / M : ℕ) := by
  rw [eq_sub_iff_add_eq]
  exact_mod_cast Nat.mod_add_div (k * c.2 i) M

private theorem coverage_scale_second_of_odd (hM : M ≠ 0) {k : ℕ} (hk : Odd k) {χ : LayeredIndex (Fin g) 2 → LayeredIndex (Fin g) M}
    (h : IsCharacteristicCover2 χ) : IsCharacteristicCover2 (scaleCharacteristic2 hM k ∘ χ) := by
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

theorem exists_galois_permutation_thetaConstants (hM : M ≠ 0) (h₄ : 4 ∣ M) (hn : n.Coprime M) :
    ∃ (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M) (ε : ThetaCharacteristic g M → ℂ), (∀ c, ε c ^ M = 1) ∧
      (∀ χ, IsCharacteristicCover2 χ → IsCharacteristicCover2 (σ ∘ χ)) ∧ (∀ c, formalThetaConstant M (ex (2 / M ^ 2) ^ n) c =
        MvPowerSeries.C (ε c) * formalThetaConstant M (ex (2 / M ^ 2)) (σ c)) ∧
      ∀ Ω z c, CellAssignment Ω → scaledPhaseCorrectedTheta M n Ω z c = ε c * thetaSeries M Ω z (σ c) := by
  have hN : M ^ 2 ≠ 0 := pow_ne_zero 2 hM
  have hζ := isPrimitiveRoot_level_sq_exp hM
  have hη := hζ.pow_of_coprime n (hn.pow_right 2)
  have hodd : Odd n := Nat.coprime_two_right.1 (hn.coprime_dvd_right (dvd_trans ⟨2, rfl⟩ h₄))
  have h0 := hζ.ne_zero hN
  refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (scale_second_index_injective hM hn)),
    fun c => ex (2 / M ^ 2) ^ (M * ∑ i, c.1 i * (n * c.2 i / M)), fun c => ?_,
    fun χ h => coverage_scale_second_of_odd hM hodd h, fun c => ?_, fun Ω z c h => ?_⟩
  · rw [← pow_mul, mul_right_comm, ← sq, pow_mul, hζ.pow_eq_one, one_pow]
  · ext d
    rw [MvPowerSeries.coeff_C_mul]
    simp only [MvPowerSeries.coeff_apply, formalThetaConstant, Equiv.ofBijective_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hvMem => ?_
    choose w hw using (show ∀ i, (M : ℤ) ∣ v i - (c.1 i : ℕ) from (Finset.mem_filter.1 hvMem).2.1)
    generalize ex (2 / M ^ 2) = ζ at *
    rw [← Nat.cast_pow, primitive_root_pow_int_mod hN hη, primitive_root_pow_int_mod hN hζ, ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul,
      ← zpow_add₀ h0]
    have e : (n : ℤ) * ∑ i, v i * (c.2 i : ℕ) = (M * ∑ i, c.1 i * (n * c.2 i / M) : ℕ) +
        ∑ i, v i * ((scaleCharacteristic2 hM n c).2 i : ℕ) + (M ^ 2 : ℕ) * ∑ i, w i * (n * c.2 i / M : ℕ) := by
      simp only [scaleCharacteristic_coe, Nat.cast_mul, Nat.cast_sum, Nat.cast_pow, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by linear_combination (M * (n * c.2 i / M : ℕ)) * hw i
    rw [e, zpow_add₀ h0, _root_.zpow_mul, hζ.zpow_eq_one, _root_.one_zpow, mul_one]
  · have e : ((fun j => ((c.1 j : ℕ) : ℤ), fun j => ((n * c.2 j : ℕ) : ℤ)) : (Fin g → ℤ) × (Fin g → ℤ)) =
        (fun j => (((scaleCharacteristic2 hM n c).1 j : ℕ) : ℤ), fun j => ((1 * (scaleCharacteristic2 hM n c).2 j : ℕ) : ℤ)) +
          (M : ℤ) • (0, fun j => ((n * c.2 j / M : ℕ) : ℤ)) := by
      ext i
      · simp [scaleCharacteristic2]
      · simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, scaleCharacteristic_coe,
          Nat.cast_mul, sub_add_cancel]
    rw [← twisted_theta_one_eq_thetaSeries h, scaledPhaseCorrectedTheta, scaledPhaseCorrectedTheta, e, theta_index_add_level_smul hM]
    refine congrArg₂ _ (.trans ?_ (zpow_natCast _ _)) rfl
    simp only [Nat.cast_mul, Nat.cast_sum]
    rfl

end PeriodLatticeRealization
