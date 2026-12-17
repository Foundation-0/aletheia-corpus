/- Reading edition
Constructs evaluation vectors from higher-level theta constants that detect all
homogeneous relations of a fixed positive degree among lower-level twisted theta
functions.
-/

import P.Periods.T.ThetaCharacteristicTwistsAndTranslations
import P.Periods.T.ThetaIdealPrimalityAndDimensionBounds

namespace PeriodLatticeRealization

open Transcendence.K Matrix ArithmeticCore.AbelianHeights2 MvPolynomial

variable {g M n k : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} {K : Type} [Field K] {i s : K →+* ℂ}

private def scaleSecond3 (n : ℕ) (l : (Fin g → ℤ) × (Fin g → ℤ)) : (Fin g → ℤ) × (Fin g → ℤ) := (l.1, (n : ℤ) • l.2)

private theorem scaleSecond_add2 (l m : (Fin g → ℤ) × (Fin g → ℤ)) : scaleSecond3 n (l + m) = scaleSecond3 n l + scaleSecond3 n m :=
  Prod.ext rfl (smul_add _ _ _)

private theorem scale_second_zsmul (e : ℤ) (l : (Fin g → ℤ) × (Fin g → ℤ)) : scaleSecond3 n (e • l) = e • scaleSecond3 n l :=
  Prod.ext rfl (smul_comm (n : ℤ) e l.2)

private theorem twisted_theta_eq_scaled_lift (z : Fin g → ℂ) (c : ThetaCharacteristic g M) :
    scaledPhaseCorrectedTheta M n Ω z c = phaseCorrectedThetaValue M Ω z (scaleSecond3 n (PiIExponential.up c)) :=
  congrArg (phaseCorrectedThetaValue M Ω z) (Prod.ext rfl (funext fun j => Nat.cast_mul n (c.2 j)))

private theorem theta_add_level_integer_period (hM : M ≠ 0) (h : CellAssignment Ω) (z : Fin g → ℂ) (m : Fin g → ℤ)
    (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    phaseCorrectedThetaValue M Ω (z + remaining_condition Ω (scaledShiftPoint M ((M : ℤ) • (0, (M : ℤ) • m)))) l = phaseCorrectedThetaValue M Ω z l := by
  have e : hcLe2 (scaledShiftPoint M ((M : ℤ) • ((0 : Fin g → ℤ), (M : ℤ) • m))).1 = 0 := by
    funext j
    simp [hcLe2, scaledShiftPoint, localShiftPoint]
  rw [theta_translate_scaled_lattice h, theta_index_add_level_smul hM, e, dotProduct_smul, smul_eq_mul, ← mul_assoc (M : ℤ), ← sq,
    _root_.zpow_mul _ _ (l.1 ⬝ᵥ m), ← Nat.cast_pow (α := ℤ), (isPrimitiveRoot_level_sq_exp hM).zpow_eq_one]
  simp [PiIExponential.ex_zero]

private theorem eval_zero_of_scaled_torsion_vanishing (hM : M ≠ 0) (h₄ : 4 ∣ M) (hk : k ≠ 0) (hn : n.Coprime (M * k)) (h : CellAssignment Ω)
    {G : MvPolynomial (ThetaCharacteristic g M) ℂ} (hG : G.IsHomogeneous k)
    (e : ∀ a, eval (scaledPhaseCorrectedTheta M n Ω (remaining_condition Ω (scaledShiftPoint (M * k) (scaleSecond3 n a)))) G = 0) (z : Fin g → ℂ) :
    eval (scaledPhaseCorrectedTheta M n Ω z) G = 0 := by
  have h₂ : Even M := even_iff_two_dvd.2 (dvd_trans ⟨2, rfl⟩ h₄)
  have hn' := hn.coprime_mul_right_right
  obtain ⟨σ, ε, -, -, -, hσ⟩ := exists_galois_permutation_thetaConstants (g := g) hM h₄ hn'
  have key (a) : ∃ d : ℂ, d ≠ 0 ∧ eval (scaledPhaseCorrectedTheta M n Ω (remaining_condition Ω a)) G =
      d * eval (fun c => ε c * thetaCharacteristicPhase (σ c) * trivialAbelianVariety M Ω a (σ c)) G := by
    obtain ⟨d, d₀, hd⟩ := exists_common_theta_series_factor (M := M) h a
    refine ⟨_, pow_ne_zero k d₀, Eq.trans (congrArg (eval · G) (funext fun c => ?_))
      (eval_smul_of_isHomogeneous hG d _)⟩
    rw [hσ _ _ _ h, hd, Pi.smul_apply, smul_eq_mul]
    ring
  have zero : (fun a => eval (fun c => ε c * thetaCharacteristicPhase (σ c) * trivialAbelianVariety M Ω a (σ c)) G) = 0 := by
    by_contra o
    obtain ⟨l, hl⟩ := (IsWeightedAutomorphic.eval (w := 1) (fun c => (IsWeightedAutomorphic.const (ε c * thetaCharacteristicPhase (σ c))).mul
      (isSection_theta_const h h₂ (σ c))) hG).exists_torsion_representation h h₂ (mul_ne_zero hM hk) dvd_rfl o
    obtain ⟨d, d₀, hd⟩ := key (scaledShiftPoint (M * k) l)
    refine mul_ne_zero d₀ hl (hd.symm.trans ?_)
    obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.2 (hn.mul_right hn')
    have M₀ : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM
    have k₀ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk
    have e₁ : scaledShiftPoint (M * k) l =
        scaledShiftPoint (M * k) (scaleSecond3 n (l.1, u • l.2)) + scaledShiftPoint M ((M : ℤ) • (0, (M : ℤ) • v • l.2)) := by
      have e₂ : (u : ℝ) * n + v * (M * k * M) = 1 := by exact_mod_cast huv
      ext j
      · simp [scaledShiftPoint, localShiftPoint, scaleSecond3]
      · simp only [scaledShiftPoint, localShiftPoint, scaleSecond3, Prod.smul_snd, Prod.snd_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        push_cast
        field_simp
        linear_combination -(l.2 j : ℝ) * e₂
    rw [e₁, periodMap_add, ← e (l.1, u • l.2)]
    exact congrArg (eval · G) (funext fun c => theta_add_level_integer_period hM h _ _ _)
  obtain ⟨P, hP⟩ := h.exists_differential_equiv_rat
  obtain ⟨a, rfl⟩ := P.surjective z
  obtain ⟨d, -, hd⟩ := key a
  rw [hP, hd, congrFun zero a, Pi.zero_apply, mul_zero]

theorem exists_theta_relation_test_vectors (hM : M ≠ 0) (h₄ : 4 ∣ M) (hk : k ≠ 0) (ζ : K) (y : ThetaCharacteristic g (M * k) → K) :
    ∃ x : (Fin g → ℤ) × (Fin g → ℤ) → ThetaCharacteristic g M → K, ∀ (s : K →+* ℂ) (n : ℕ) Ω, n.Coprime (M * k) →
      s ζ = ex (2 / (M * k : ℕ) ^ 2) ^ n → CellAssignment Ω → LatticeDescription s y (scaledPhaseCorrectedTheta (M * k) n Ω 0) →
        LatticeDescription s (x 0) (scaledPhaseCorrectedTheta M n Ω 0) ∧ ∀ G : MvPolynomial (ThetaCharacteristic g M) ℂ, G.IsHomogeneous k →
          ((∀ z, eval (scaledPhaseCorrectedTheta M n Ω z) G = 0) ↔ ∀ a, eval (s ∘ x a) G = 0) := by
  have N₀ := mul_ne_zero hM hk
  have := NeZero.mk N₀
  choose r hr using PiIExponential.reduce2 (n := Fin g) (m := M * k)
  choose m hm using fun l => hr l 0
  replace hm (l) : l = PiIExponential.up (r l) + ((M * k : ℕ) : ℤ) • m l := by
    simpa only [show PiIExponential.up (0 : LayeredIndex (Fin g) (M * k)) = 0 from rfl, zero_add] using hm l
  let Y (l) : K := ζ ^ (((M * k : ℕ) : ℤ) * ((PiIExponential.up (r l)).1 ⬝ᵥ (m l).2)) * y (r l)
  refine ⟨fun a c => ζ ^ (-(a.1 ⬝ᵥ (k : ℤ) • (PiIExponential.up c).2)) * Y ((k : ℤ) • PiIExponential.up c + a), ?_⟩
  rintro s n Ω hn hζ h ⟨κ, hKappa, hκ⟩
  have hz (e : ℤ) : s (ζ ^ e) = ex (2 / (M * k : ℕ) ^ 2) ^ (n * e) := by
    rw [map_zpow₀, hζ, _root_.zpow_mul, zpow_natCast]
  have hY (l) : phaseCorrectedThetaValue (M * k) Ω 0 (scaleSecond3 n l) = κ * s (Y l) := by
    rw [hm l, scaleSecond_add2, scale_second_zsmul, theta_index_add_level_smul N₀, ← twisted_theta_eq_scaled_lift, hκ, ← hm l, map_mul, hz,
      mul_left_comm κ]
    simp only [scaleSecond3, dotProduct_smul, smul_eq_mul, mul_left_comm (n : ℤ), Pi.smul_apply, Function.comp_apply]
  have hx (a) : LatticeDescription s (fun c => ζ ^ (-(a.1 ⬝ᵥ (k : ℤ) • (PiIExponential.up c).2)) * Y ((k : ℤ) • PiIExponential.up c + a))
      (scaledPhaseCorrectedTheta M n Ω (remaining_condition Ω (scaledShiftPoint (M * k) (scaleSecond3 n a)))) := by
    obtain ⟨u, hu⟩ : ∃ u, u = scaledShiftPoint (M * k) (scaleSecond3 n a) := ⟨_, rfl⟩
    refine ⟨_, mul_ne_zero (PiIExponential.ex_ne_zero (-(hcLe2 u.1 ⬝ᵥ (Ω *ᵥ hcLe2 u.1 + 2 • (0 + hcLe2 u.2))))) hKappa, funext fun c => ?_⟩
    rw [twisted_theta_eq_scaled_lift, ← theta_scale_level_and_index hk, ← zero_add (remaining_condition Ω _), theta_translate_scaled_lattice h, ← scale_second_zsmul,
      ← scaleSecond_add2, hY, Pi.smul_apply, Function.comp_apply, map_mul s (ζ ^ _) (Y _), hz, ← hu]
    simp only [scaleSecond3, Prod.smul_snd, dotProduct_smul, smul_eq_mul, mul_neg]
    ring
  refine ⟨?_, fun G hG => ⟨fun e a => ?_, fun e => eval_zero_of_scaled_torsion_vanishing hM h₄ hk hn h hG fun a => ?_⟩⟩
  · simpa [scaleSecond3, scaledShiftPoint, Prod.mk_zero_zero, PiIExponential.latticePoint_zero, remaining_condition,
      show hcLe2 (0 : Fin g → ℝ) = 0 from funext fun _ => Complex.ofReal_zero] using hx 0
  · obtain ⟨d, d₀, hd⟩ := hx a
    have := e (remaining_condition Ω (scaledShiftPoint (M * k) (scaleSecond3 n a)))
    rwa [hd, eval_smul_of_isHomogeneous hG, mul_eq_zero_iff_left (pow_ne_zero _ d₀)] at this
  · obtain ⟨d, -, hd⟩ := hx a
    rw [hd, eval_smul_of_isHomogeneous hG, e, mul_zero]

end PeriodLatticeRealization
