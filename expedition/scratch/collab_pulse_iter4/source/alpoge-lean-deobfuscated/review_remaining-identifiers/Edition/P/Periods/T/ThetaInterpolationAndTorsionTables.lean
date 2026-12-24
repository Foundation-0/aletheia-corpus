/- Reading edition
Relates theta interpolation to torsion value tables using congruence representatives, a
lower bound on the certificate denominator and complex embeddings of primitive roots.
-/

import P.Periods.T.ThetaInterpolationCriterionProperties
import P.Periods.T.ThetaTranslationByFiniteSums
import P.Periods.T.ThetaCertificateSearchCriteria

namespace PeriodLatticeRealization.PeriodEncodingEnumeration

open Transcendence.K AbelianVarietyGalois

variable {g N M s k : ℕ}

theorem congr_iff_exists_smul_shift {q : ℕ} {x y : (Fin g → ℤ) × (Fin g → ℤ)} : ModEqPair q x y ↔ ∃ t, x = y + q • t := by
  refine ⟨fun h => ?_, ?_⟩
  · choose t ht using fun i => (h i).1
    choose u hu using fun i => (h i).2
    exact ⟨(t, u), Prod.ext (funext fun i => by simp [← ht]) (funext fun i => by simp [← hu])⟩
  · rintro ⟨t, rfl⟩ i
    simp

theorem theta_level_le_certificate_denom (g : ℕ) (hk : 2 ≤ k) : reductionConstant g ≤ certificateDenominator g k := by
  have h₁ : g.factorial ≤ (g + 1) ^ g := (Nat.factorial_le_pow g).trans (Nat.pow_le_pow_left g.le_succ g)
  have h₂ : g + 2 ≤ 2 * 2 ^ g := by have := @Nat.lt_two_pow_self g; omega
  have h₃ : 2 ^ g * 2 ^ g ≤ ((16 * k) ^ 2) ^ g := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by nlinarith) g
  calc reductionConstant g = 16 * (g + 1) * (g.factorial * (2 ^ g * (g + 2))) := by
        rw [reductionConstant, Nat.factorial_succ, Nat.factorial_succ]
        ring
    _ ≤ 16 * (g + 1) * ((g + 1) ^ g * (k * ((16 * k) ^ 2) ^ g)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul h₁
        ((Nat.mul_le_mul_left _ h₂).trans ((mul_left_comm _ _ _).trans_le (Nat.mul_le_mul hk h₃))))
    _ = _ := by
        rw [certificateDenominator, relationDegree2, mul_pow (g + 1)]
        ring

private theorem isPrimitiveRoot_iff_exists_embedding [NeZero M] {ζ : AlgNumbers} :
    IsPrimitiveRoot ζ (2 * M ^ 2) ↔ ∃ e : AlgNumbers →+* ℂ, e ζ = ex (1 / M ^ 2) := by
  have M₂ : (M : ℂ) ≠ 0 := NeZero.ne _
  have p : IsPrimitiveRoot (ex (1 / M ^ 2)) (2 * M ^ 2) := by
    convert Complex.isPrimitiveRoot_exp _ (NeZero.ne (2 * M ^ 2)) using 1
    rw [ex]
    congr 1
    push_cast
    field_simp
  refine ⟨fun h => ?_, fun ⟨e, h⟩ => (h ▸ p).of_map_of_injective e.injective⟩
  have : Algebra.IsAlgebraic ℚ AlgNumbers := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨e, he⟩ := (Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly (F := ℚ) ℂ ζ).ge (Polynomial.mem_rootSet.2
    ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral ζ), by
      rw [← Polynomial.cyclotomic_eq_minpoly_rat h (NeZero.pos _),
        Polynomial.cyclotomic_eq_minpoly_rat p (NeZero.pos _), minpoly.aeval]⟩)
  exact ⟨e, he⟩

private theorem theta_value_eq_scaled_theta_sum (hM : M ≠ 0) (hN : N ∣ M) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : CellAssignment Ω)
    (l : (Fin g → ℤ) × (Fin g → ℤ)) (b : LayeredIndex (Fin g) N) :
    trivialAbelianVariety N Ω (scaledShiftPoint M l) b = twistedThetaSum (ex (1 / M ^ 2)) (thetaNullValue M Ω) l ((M / N) • PiIExponential.up b) := by
  obtain ⟨j, rfl⟩ := hN
  have N₀ := left_ne_zero_of_mul hM
  have j₀ : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul hM)
  rw [theta_sum_eq_translate_at_torsion _ _ hM h, theta_const_eq_translate h, PiIExponential.torsionPoint_eq_inv_smul, Nat.mul_div_cancel_left _ N₀.bot_lt, ← natCast_zsmul,
    scaledShiftPoint.eq_1 _ (_ • _), PiIExponential.latticePoint_zsmul, smul_smul, Nat.cast_mul, Int.cast_natCast, mul_inv, inv_mul_cancel_right₀ j₀]

theorem IsAlgebraicThetaNull.is_theta_value_table (hL : reductionConstant g ≤ M) (h₄ : 4 ∣ M) (hN : N ∣ M) {R : Type} [CommRing R] [DecidableEq R]
    {φ : R →+* AlgNumbers} (hφ : Function.Injective φ) {ζ : R} {y : LayeredIndex (Fin g) M → R} (h : IsAlgebraicThetaNull ζ y) :
    IsThetaValueTable (N := N) (M := M) (s := s) fun l b => φ (twistedThetaSum ζ y (PiIExponential.up l) ((M / N) • PiIExponential.up b)) := by
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold reductionConstant; positivity) hL).ne'
  have := NeZero.mk hM
  obtain ⟨e, he⟩ := isPrimitiveRoot_iff_exists_embedding.1 ((h.isPrimitiveRoot hM).map_of_injective hφ)
  obtain ⟨Ω, hPos22, κ, hKappaNe6, hκ⟩ := (theta_criterion_iff_proportional_theta hL h₄ (e := e.comp φ) (e.injective.comp hφ) he).1 h
  refine ⟨e, Ω, κ, hPos22, hKappaNe6, fun l b => ?_⟩
  rw [theta_value_eq_scaled_theta_sum hM hN hPos22, hκ, twistedThetaSum_smul, ← he]
  exact congrArg _ (map_twistedThetaSum _ _ (e.comp φ) ζ y).symm

theorem consequence_of_theta_value_table [DecidableEq AlgNumbers] (hL : reductionConstant g ≤ M) (h₄ : 4 ∣ M) (hN : N ∣ M) (hs : M ≤ s)
    {w : LayeredIndex (Fin g) s → LayeredIndex (Fin g) N → AlgNumbers} (h : IsThetaValueTable (M := M) w) : ∃ (ζ : AlgNumbers) (y : LayeredIndex (Fin g) M → AlgNumbers),
      ζ ^ (2 * M ^ 2) = 1 ∧ (∀ r, ∃ l b, y r = w l b) ∧ IsAlgebraicThetaNull ζ y ∧
        ∀ l b, w l b = twistedThetaSum ζ y (PiIExponential.up l) ((M / N) • PiIExponential.up b) := by
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold reductionConstant; positivity) hL).ne'
  have := NeZero.mk hM
  have := NeZero.mk (ne_zero_of_dvd_ne_zero hM hN)
  obtain ⟨e, Ω, κ, hPos22, hKappaNe6, h⟩ := h
  obtain ⟨ζ, hζ⟩ : ∃ ζ, e ζ = ex (1 / M ^ 2) := by
    obtain ⟨η, hη⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot AlgNumbers (2 * M ^ 2)
    obtain ⟨e', hEEq⟩ := isPrimitiveRoot_iff_exists_embedding.1 hη
    obtain ⟨n, -, hn⟩ := (hη.map_of_injective e.injective).eq_pow_of_pow_eq_one
      (hEEq ▸ (hη.map_of_injective e'.injective).pow_eq_one)
    exact ⟨η ^ n, (map_pow _ _ _).trans hn⟩
  let y (r : LayeredIndex (Fin g) M) : AlgNumbers := w (fun i => (r.1 i).castLE hs, fun i => (r.2 i).castLE hs) 0
  have hy : thetaNullValue M Ω = κ • (e ∘ y) := funext fun r => by
    refine Eq.trans ?_ (h _ 0)
    rw [theta_const_eq_translate hPos22, show point2 (0 : LayeredIndex (Fin g) N) = 0 by ext <;> simp [point2], PiIExponential.translate_zero2, thetaNullValue, PiIExponential.torsionPoint_eq_inv_smul]
    rfl
  refine ⟨ζ, y, (isPrimitiveRoot_iff_exists_embedding.2 ⟨e, hζ⟩).pow_eq_one, fun r => ⟨_, _, rfl⟩,
    (theta_criterion_iff_proportional_theta hL h₄ e.injective hζ).2 ⟨Ω, hPos22, κ, hKappaNe6, hy⟩, fun l b => e.injective (mul_left_cancel₀ hKappaNe6 ?_)⟩
  rw [← h, theta_value_eq_scaled_theta_sum hM hN hPos22, hy, twistedThetaSum_smul, map_twistedThetaSum, hζ]

end PeriodLatticeRealization.PeriodEncodingEnumeration
