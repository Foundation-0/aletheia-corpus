/- Reading edition
Shows that a function with a small homogeneous relation, whose quadratic form is a square
multiple of the symplectic form, takes values that become integral in a local ring after
dividing by a generator power.
-/

import P.Periods.S.SmallHomogeneousRelationClosure
import P.Periods.G.GeneratorCalculusForScaledTheta

namespace PeriodLatticeRealization

open Transcendence.K Transcendence.K.PiIExponential Matrix

variable {g h k j n r s t t' : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} {κ ν ν' : ℂ} {R : Subring ℂ} {x z : V (Fin h)}
  {B B' : V (Fin h) → V (Fin h) → ℝ} {F G : V (Fin h) → ℂ} {v w : V (Fin h) →ₗ[ℝ] V (Fin h)}

theorem IsArithmeticThetaFunction.div_mem_regularSubalgebra [IsLocalRing R] (hF : IsArithmeticThetaFunction W R r t B F) (hW : CellAssignment W) (b : HasIntegralThetaValues r W κ R) (hr : 2 ≤ r)
    (ht : Even (t + r)) (hB : ∀ a c, B a c = ((r ^ j) ^ 2 : ℕ) * sym a c)
    (hz : IsContentGenerator R (scaledThetaTranslate W κ (r ^ 2) z) ν) : F z / ν ^ (r ^ j) ^ 2 ∈ R := by
  have r₀ : r ≠ 0 := by omega
  have r₁ : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r₀
  have r₂ : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 r₀
  have n₁ : ((r ^ j : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ r₀)
  have : NeZero (r ^ 2 * r ^ j) := ⟨by positivity⟩
  obtain ⟨G, hG⟩ : ∃ G : V (Fin h) → ℂ, G = fun x => F (((r ^ j : ℕ) : ℝ)⁻¹ • x) := ⟨_, rfl⟩
  have hHasG : IsHolomorphicAtIdentity W 1 G := by
    obtain ⟨f, f₁, f₂⟩ := hF.holomorphic_of_form_multiple hW hB
    refine ⟨fun w => f (((r ^ j : ℕ) : ℂ)⁻¹ • w), by fun_prop, fun x => ?_⟩
    simp only [hG, f₂, periodMap_smul, Prod.smul_fst, complexify_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      Complex.ofReal_inv, Complex.ofReal_natCast]
    congr 2
    push_cast
    field_simp
  have period : ∀ l, S (((r ^ 2 * r ^ j : ℕ) : ℤ) • l) G = G := fun l => funext fun x => by
    have e : ((r ^ j : ℕ) : ℝ)⁻¹ • localShiftPoint (((r ^ 2 * r ^ j : ℕ) : ℤ) • l) = r ^ 2 • localShiftPoint l := by
      rw [latticePoint_zsmul, Int.cast_natCast, Nat.cast_mul, mul_comm, mul_smul, inv_smul_smul₀ n₁, Nat.cast_smul_eq_nsmul]
    have p := hF.period l (((r ^ j : ℕ) : ℝ)⁻¹ • x)
    have e' : B (r ^ 2 • localShiftPoint l) (((r ^ j : ℕ) : ℝ)⁻¹ • x) = sym (localShiftPoint (((r ^ 2 * r ^ j : ℕ) : ℤ) • l)) x := by
      rw [hB, latticePoint_zsmul, ← Nat.cast_smul_eq_nsmul ℝ, sym_smul_left, sym_smul_left, sym_smul_right]
      push_cast
      field_simp
    obtain ⟨k, hk⟩ : Even (t + (r ^ 2 * r ^ j) ^ 2) := by
      rw [← pow_add, ← pow_mul]
      simpa [Nat.even_add, Nat.even_pow] using ht
    simp only [S, hG, Pi.smul_apply, smul_eq_mul, translateWitt, smul_add, Complex.ofReal_one, one_mul]
    rw [e, ← e', p, ← ex_intCast, ex_pow_eq_ex_mul, ← mul_assoc, ← ex_add, ex_eq_of_sub_even (t := 0) (k * (l.1 ⬝ᵥ l.2)), ex_zero,
      one_mul]
    have hk' : (t : ℂ) + (r ^ 2 * r ^ j) ^ 2 = k + k := by exact_mod_cast hk
    simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    push_cast
    linear_combination (l.1 ⬝ᵥ l.2 : ℤ) * hk'
  have e := congrFun (sum_projections_eq_card_smul (m := r ^ 2 * r ^ j) (F := G)) (r ^ j • z)
  rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← inv_mul_eq_iff_eq_mul₀ (by simp [r₀]),
    show G (r ^ j • z) = F z by rw [hG, ← Nat.cast_smul_eq_nsmul ℝ]; exact congrArg F (inv_smul_smul₀ n₁ z)] at e
  have inv : ((r ^ 2 * r ^ j : ℕ) : ℂ)⁻¹ ∈ R := by
    simpa [← inv_pow] using R.mul_mem (R.pow_mem b.1 j) (R.pow_mem b.1 2)
  rw [← e, mul_div_assoc, Finset.sum_div]
  refine R.mul_mem (by simpa [mul_comm, mul_pow] using R.mul_mem (R.pow_mem inv h) (R.pow_mem inv h))
    (R.sum_mem fun c _ => ?_)
  obtain ⟨a, ha⟩ := projection_eq_smul_theta_translate hW hHasG period c
  obtain ⟨l, y, hy, one⟩ := b.exists_inverse_theta_translate (isRat_torsionPoint c)
  have u : IsRat (scaledShiftPoint r l) := isRat_inv_nat_smul (isRat_latticePoint l) r₀
  have h₁ : P c G (scaledShiftPoint r l) ∈ R := by
    rw [P, Finset.sum_apply]
    refine R.sum_mem fun d _ => R.mul_mem (by simpa using b.ex_int_mul_sym_mem (isRat_torsionPoint c) (isRat_latticePoint _) (-2))
      (R.mul_mem (by simpa using b.2.1 ((up d).1 ⬝ᵥ (up d).2 : ℤ))
        (R.mul_mem (by simpa using b.ex_int_mul_sym_mem (isRat_latticePoint _) u 1) ?_))
    rw [hG]
    convert hF.value (j + 1) (l + (r : ℤ) • up d) using 2
    rw [scaledShiftPoint, scaledShiftPoint, latticePoint_add, latticePoint_zsmul, Int.cast_natCast, pow_succ r j, Nat.cast_mul, mul_inv, mul_smul,
      smul_add (r : ℝ)⁻¹, inv_smul_smul₀ r₁]
  convert R.mul_mem (R.mul_mem (R.mul_mem hy (b.ex_int_mul_sym_mem (isRat_torsionPoint c) u (-1))) h₁)
    (b.scaled_theta_pow_div_mem hW hr hz j (up c)) using 1
  have h₂ : ex ((-1 : ℤ) * sym (point2 c) (scaledShiftPoint r l)) * ex ((1 : ℝ) * sym (point2 c) (scaledShiftPoint r l)) = 1 := by
    simp [← ex_add, ex_zero]
  rw [ha, scaledThetaTranslate, show scaledShiftPoint (r ^ 2 * r ^ j) (up c) = point2 c from (torsionPoint_eq_inv_smul c).symm]
  simp only [Pi.smul_apply, smul_eq_mul]
  generalize translateWitt 1 (point2 c) (thetaChar W) (r ^ j • z) = T
  rw [translateWitt, add_comm _ (point2 c)]
  linear_combination (-a * T / ν ^ (r ^ j) ^ 2) * (one + y * κ * thetaChar W (point2 c + scaledShiftPoint r l) * h₂)

end PeriodLatticeRealization
