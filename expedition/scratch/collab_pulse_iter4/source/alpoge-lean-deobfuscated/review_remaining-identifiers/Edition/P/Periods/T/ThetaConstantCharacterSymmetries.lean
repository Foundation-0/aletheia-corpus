/- Reading edition
Relates theta constants at negated characteristics by an exponential factor, constructs
quarter-shifted characteristics, shows theta fields contain i, and deduces Galois elements
fixing 256-torsion fix the primitive eighth root of unity.
-/

import P.Periods.T.ThetaSeriesRatiosSeparatePoints
import P.Periods.G.GaloisCompatiblePeriodRepresentations

namespace PeriodLatticeRealization

open Transcendence.K AbelianVarietyArithmetic diagonalEqualizer.stepFiber

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

open PiIExponential in
theorem theta_constant_of_negated_char (h : CellAssignment Ω) {b b' : LayeredIndex (Fin g) M} {l} (e : point2 b' = -point2 b + localShiftPoint l) :
    ArithmeticCore.AbelianHeights2.thetaConstant M Ω b' = ex (-2 * ((point2 b).1 ⬝ᵥ (localShiftPoint l).2) : ℝ) * ArithmeticCore.AbelianHeights2.thetaConstant M Ω b := by
  have c : ((l.1 ⬝ᵥ l.2 : ℤ) : ℝ) = (localShiftPoint l).1 ⬝ᵥ (localShiftPoint l).2 := by simp [localShiftPoint, dotProduct]
  rw [theta_constant_eq_phase_mul_char h.1, theta_constant_eq_phase_mul_char h.1, thetaCharacteristicPhase, thetaCharacteristicPhase, e, theta_lattice_shift h,
    thetaChar_neg, ← ex_intCast, complexify_dotProduct, complexify_dotProduct, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← ex_add, ← ex_add, ← ex_add,
    ex_eq_of_sub_even (l.1 ⬝ᵥ l.2)]
  rw [← Complex.ofReal_intCast, c]
  simp only [sym, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg, add_dotProduct, dotProduct_add,
    neg_dotProduct, dotProduct_neg, dotProduct_comm (localShiftPoint l).2 (point2 b).1]
  push_cast
  ring

theorem exists_quarter_shifted_char {m : ℕ} (m₀ : m ≠ 0) (o : Fin g) (t : LayeredIndex (Fin g) 2) :
    ∃ b : LayeredIndex (Fin g) (4 * m), point2 b = (Pi.single o (1 / 4), fun _ => 1 / 4) + point2 t := by
  have lt (x : Fin 2) {k : ℕ} (hk : k ≤ m) : k + 2 * m * x < 4 * m := by
    have : 2 * m * x ≤ 2 * m * 1 := Nat.mul_le_mul_left _ (Nat.le_of_lt_succ x.2)
    omega
  have : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 m₀
  refine ⟨(fun j => ⟨(if j = o then m else 0) + 2 * m * t.1 j, lt _ (by split_ifs <;> omega)⟩,
    fun j => ⟨m + 2 * m * t.2 j, lt _ le_rfl⟩), Prod.ext (funext fun j => ?_) (funext fun j => ?_)⟩
  · by_cases hj : j = o <;> simp [point2, hj] <;> field_simp <;> ring
  · simp [point2]; field_simp; ring

open PiIExponential in
theorem exists_sqrt_neg_one_of_theta_point (g₀ : g ≠ 0) (h : CellAssignment Ω) (M₀ : M ≠ 0) (h4 : 4 ∣ M) {L : Type} [Field L] {i : L →+* ℂ} {y}
    (hy : ArithmeticCore.AbelianHeights2.isScaledEmbedding i (ArithmeticCore.AbelianHeights2.thetaConstant M Ω) y) : ∃ x, i x = Complex.I := by
  obtain ⟨m, rfl⟩ := h4
  have m₀ : m ≠ 0 := right_ne_zero_of_mul M₀
  let o : Fin g := ⟨0, Nat.pos_of_ne_zero g₀⟩
  obtain ⟨t, ht⟩ := Function.ne_iff.1 (trivialAbelianVariety_ne_zero h even_two two_ne_zero (Pi.single o (1 / 4), fun _ => 1 / 4))
  obtain ⟨b, hb⟩ := exists_quarter_shifted_char m₀ o t
  obtain ⟨b', hb'⟩ := exists_quarter_shifted_char m₀ o (fun j => if j = o then (t.1 j).rev else t.1 j, fun j => (t.2 j).rev)
  have rev (x : Fin 2) : ((x.rev : ℕ) : ℝ) = 1 - x := by fin_cases x <;> simp
  have e := theta_constant_of_negated_char h (b := b) (b' := b')
    (l := (fun j => if j = o then 1 else (t.1 j : ℕ), fun _ => 1)) (by
      rw [hb, hb']
      refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
      · by_cases hj : j = o <;> simp [point2, localShiftPoint, hj, rev, -Fin.val_rev] <;> ring
      · simp [point2, localShiftPoint, rev, -Fin.val_rev]; ring)
  have n : ArithmeticCore.AbelianHeights2.thetaConstant (4 * m) Ω b ≠ 0 := by
    rw [theta_const_eq_translate h, translateWitt, ← hb] at ht
    rw [theta_constant_eq_phase_mul_char h.1]
    exact mul_ne_zero (ex_ne_zero _) (right_ne_zero_of_mul ht)
  obtain ⟨κ, hκ⟩ := hy
  rw [← div_eq_iff n, hκ] at e
  rw [hκ] at n
  simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul] at e n
  rw [mul_div_mul_left _ _ (left_ne_zero_of_mul n), ← map_div₀] at e
  have sq : i (y b' / y b) ^ 2 = Complex.I ^ 2 := by
    rw [e, Complex.I_sq, pow_two, ← ex_add, ← zpow_one (-1 : ℂ), ← ex_intCast, ex_eq_of_sub_even (-1 - ∑ j, (t.1 j : ℕ))]
    have u : (point2 b).1 ⬝ᵥ (fun _ => 1) = 1 / 4 + (∑ j, ((t.1 j : ℕ) : ℝ)) / 2 := by
      rw [hb, Prod.fst_add, add_dotProduct, single_dotProduct]
      simp [point2, dotProduct, Finset.sum_div]
    simp only [localShiftPoint, Int.cast_one, u]
    push_cast
    ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 sq with k | k
  · exact ⟨_, k⟩
  · exact ⟨-_, by rw [map_neg, k, neg_neg]⟩

theorem eighth_root_fixed_of_torsion_fixed (g₀ : g ≠ 0) {K : ComplexSubfield} [NumberField K] {A : AbelianVariety3 K} {e : AlgNumbers →+* ℂ} {j : V (Fin g) →+ KernelTestBounds A e}
    (t : ExplicitRepresentation A Ω j) (principal : ∀ l, j (localShiftPoint l) = 0) {σ : RingAut ℂ} (hσ : ∀ z ∈ K, σ (e z) = e z)
    (hI : σ Complex.I = Complex.I) (fixed : ∀ P, 256 • P = 0 → conjugateMap A hσ P = P) : σ (ex (1 / 8)) = ex (1 / 8) := by
  obtain ⟨φ, ga, mor, -⟩ := exists_galois_action t
  have fx (a) (ha : j (256 • a) = 0) : φ ⟨σ, Jacobian2.J.GaloisTorsion.smul_up_eq_self hσ⟩ (j a) = j a :=
    (Hypotheses.CoordinateFamily.ext (mor _ _)).trans (fixed _ (by rw [← map_nsmul, ha]))
  have pr := symplectic_consistency_of_fix_eight ga ⟨σ, Jacobian2.J.GaloisTorsion.smul_up_eq_self hσ⟩ (fun a ha => fx a (by
    rw [show 256 • a = 32 • 8 • a from mul_nsmul' a 32 8, map_nsmul, ha, nsmul_zero])) hI
  let o : Fin g := ⟨0, Nat.pos_of_ne_zero g₀⟩
  have tor (l) : j (256 • (256 : ℝ)⁻¹ • localShiftPoint l) = 0 := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat, smul_inv_smul₀ (by norm_num), principal]
  have k := pr 256 _ _ _ _ (by norm_num) (tor (Pi.single o 1, 0)) (tor (0, Pi.single o 1)) ⟨_, fx _ (tor _)⟩
    ⟨_, fx _ (tor _)⟩
  have s : sym ((256 : ℝ)⁻¹ • localShiftPoint (Pi.single o 1, 0)) ((256 : ℝ)⁻¹ • localShiftPoint (0, Pi.single o 1)) = 1 / 65536 := by
    rw [PiIExponential.sym_smul_left, PiIExponential.sym_smul_right, PiIExponential.sym_latticePoint]
    simp
    norm_num
  rw [ThetaArithmetic.T.IntegralBilinearForms.hbStep, LinearMap.mk₂_apply, s, ← ex_nat_mul, ← ex_nat_mul] at k
  convert k using 2 <;> push_cast <;> norm_num

end PeriodLatticeRealization
