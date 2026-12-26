/- Reading edition
Shows exponentials of rational pairings are roots of unity and expresses fourth powers of
level-M theta constants as root-of-unity combinations involving level-eight theta
constants.
-/

import P.Periods.E.ExplicitThetaHeightAndPeriodTransfers
import P.AdditionalResults.C.ComplexThetaAdditionIdentity

namespace PeriodLatticeRealization

open Transcendence.K Transcendence.K.PiIExponential Matrix Torsion5

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem isOfFinOrder_ex_rat (q : ℚ) : IsOfFinOrder (ex q) :=
  isOfFinOrder_iff_pow_eq_one.2 ⟨2 * q.den, by positivity, by
    rw [← zpow_natCast, ← ex_int_mul, ← ex_two_mul_int q.num, ← Rat.cast_intCast (α := ℂ) q.num, ← Rat.den_mul_eq_num]
    push_cast
    rw [mul_assoc]⟩

theorem isOfFinOrder_exp_int_sym_rat {a b : V (Fin g)} (ha : IsRat a) (hb : IsRat b) (k : ℤ) :
    IsOfFinOrder (ex (k * sym a b)) := by
  obtain ⟨i, l, h₁, h₂⟩ := ha
  obtain ⟨j, l', h₃, h₄⟩ := hb
  have e := sym_latticePoint l l'
  rw [← h₂, ← h₄, sym_smul_left, sym_smul_right] at e
  generalize l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1 = z at e
  have e' : (i : ℂ) * (j * sym a b) = z := by exact_mod_cast e
  have i0 : (i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h₁
  have hjNeZero : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h₃
  convert isOfFinOrder_ex_rat (k * z / (i * j)) using 2
  push_cast
  rw [← e']
  field_simp

theorem exists_theta_translate_coefficients (h : CellAssignment Ω) (M₀ : M ≠ 0) (hM : 2 ∣ M) (l : (Fin g → ℤ) × (Fin g → ℤ)) (b : LayeredIndex (Fin g) 2) :
    ∃ (u : ℂ) (r : LayeredIndex (Fin g) M), IsOfFinOrder u ∧ translateWitt 1 (point2 b) (thetaChar Ω) (scaledShiftPoint M l) = u * thetaNullValue M Ω r := by
  obtain ⟨n, r, e⟩ := theta_division_eq_phase_mul_value h M₀ hM l b
  refine ⟨_, r, ?_, (theta_const_eq_translate h _ b).symm.trans e⟩
  rw [← ex_int_mul]
  simpa using isOfFinOrder_ex_rat (n * (1 / M ^ (2 : ℕ)))

theorem theta_level_eight_eq_phase_mul_constant (h : CellAssignment Ω) (c : LayeredIndex (Fin g) 8) :
    thetaNullValue 8 Ω c = ex (-(∑ i, (c.1 i * c.2 i : ℕ)) / 64 : ℚ) * thetaConstantsLevelEight Ω c := by
  have e := theta_const_eq_translate h 0 c
  simp only [translateWitt, sym_zero_right, zero_add, Complex.ofReal_zero, mul_zero, ex_zero, one_mul, trivialAbelianVariety, jetMatrix, of_apply] at e
  simp only [thetaNullValue, ← e, jets, ex, Option.elim, one_mul, ← tsum_mul_left, thetaConstantsLevelEight]
  refine tsum_congr fun l => ?_
  rw [← Complex.exp_add, ← mul_add]
  congr 2
  simp only [point2, dotProduct_add]
  push_cast
  rw [add_left_comm]
  congr 1
  simp only [dotProduct, Finset.sum_div, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [hcLe2]; push_cast; ring

theorem exists_quartic_theta_relation (h : CellAssignment Ω) (M₀ : M ≠ 0) (hM : 2 ∣ M) (r : LayeredIndex (Fin g) M) :
    ∃ (u : LayeredIndex (Fin g) 2 → ℂ) (s : _ → LayeredIndex (Fin g) M) (t : _ → LayeredIndex (Fin g) 8), (∀ d, IsOfFinOrder (u d)) ∧
      (2 ^ g : ℕ) * thetaNullValue M Ω r ^ 4 = ∑ d, u d * (thetaNullValue M Ω (s d) * thetaConstantsLevelEight Ω (t d) ^ 3) := by
  obtain ⟨c, hc⟩ : ∃ c : LayeredIndex (Fin g) 2 → ℚ, ∀ a : Fin 4 → RatCharSpace (Fin g),
      ((2 : ℕ) : ℂ) ^ Fintype.card (Fin g) * ∏ i, thetaChar Ω (withTensor (a i - ((2 : ℕ) : ℚ)⁻¹ • ∑ j, a j)) =
        ∑ b, ex (c b + hyPolar (hpq2 b) (∑ j, a j) : ℚ) * ∏ i, thetaChar Ω (withTensor (a i + hpq2 b)) := (complex_theta_system h two_ne_zero).exists_torsion_shift_prod_norm_le
  have e := hc ![hpq2 r + hpq2 r, 0, 0, 0]
  have hHalfSum : ((2 : ℕ) : ℚ)⁻¹ • (hpq2 r + hpq2 r) = hpq2 r := by
    rw [← two_smul ℚ, Nat.cast_ofNat, inv_smul_smul₀ two_ne_zero]
  have even : thetaChar Ω (withTensor (-hpq2 r)) = thetaChar Ω (withTensor (hpq2 r)) := (complex_theta_system h two_ne_zero).even _
  have real {m : ℕ} (b : LayeredIndex (Fin g) m) : withTensor (hpq2 b) = point2 b := by ext <;> simp [withTensor, hpq2, point2]
  have sum (b : LayeredIndex (Fin g) 2) : withTensor (hpq2 r + hpq2 r + hpq2 b) = scaledShiftPoint M (up r + up r) + point2 b := by
    rw [scaledShiftPoint, latticePoint_add, smul_add, ← torsionPoint_eq_inv_smul]
    ext <;> simp [withTensor, hpq2, point2]
  have zero : scaledShiftPoint (ν := Fin g) 8 0 = 0 := by rw [scaledShiftPoint, latticePoint_zero, smul_zero]
  choose u s hu k using exists_theta_translate_coefficients h M₀ hM (up r + up r)
  choose u' t hu' k' using exists_theta_translate_coefficients h (M := 8) (by decide) (by decide) 0
  simp only [zero, translateWitt, sym_zero_right, zero_add, Complex.ofReal_zero, mul_zero, ex_zero, one_mul,
    theta_level_eight_eq_phase_mul_constant h] at k'
  simp only [Fin.sum_univ_four, Fin.prod_univ_four, cons_val, add_zero, hHalfSum, add_sub_cancel_right, zero_sub, even,
    zero_add, real, sum, k', Fintype.card_fin] at e
  refine ⟨_, s, t, fun d => ((isOfFinOrder_ex_rat (c d + hyPolar (hpq2 d) (hpq2 r + hpq2 r))).mul ((isOfFinOrder_exp_int_sym_rat (isRat_torsionPoint d)
    (b := scaledShiftPoint M (up r + up r)) ⟨M, _, M₀, smul_inv_smul₀ (Nat.cast_ne_zero.2 M₀) _⟩ (-1)).mul (hu d))).mul
      (((hu' d).mul (isOfFinOrder_ex_rat (-(∑ i, ((t d).1 i * (t d).2 i : ℕ)) / 64))).pow (n := 3)), ?_⟩
  rw [thetaNullValue, Nat.cast_pow]
  refine (Eq.trans (by ring) e).trans (Finset.sum_congr rfl fun d _ => ?_)
  have : thetaChar Ω (scaledShiftPoint M (up r + up r) + point2 d) =
      ex ((-1 : ℤ) * sym (point2 d) (scaledShiftPoint M (up r + up r))) * (u d * thetaNullValue M Ω (s d)) := by
    rw [← k, translateWitt, ← mul_assoc, ← ex_add]
    simp [ex_zero]
  rw [this]
  ring

end PeriodLatticeRealization
