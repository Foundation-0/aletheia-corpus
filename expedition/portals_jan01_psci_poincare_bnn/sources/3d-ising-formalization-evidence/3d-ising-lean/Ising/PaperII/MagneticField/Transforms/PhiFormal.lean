import Ising.PaperII.Cubic.FiniteGraphs.Formal
import Ising.PaperII.Cubic.FiniteGraphs.Log

/-!
# Stage ExAI (first part): formal lemmas on logarithms of two-variable integer polynomials

Generic statements about `log P ∈ ℚ[[v, q]]` for a polynomial `P ∈ ℤ[v, q]` with constant term
`1` (variable `0` is `v`, variable `1` is `q`), used for the torus polynomial `P_L(v, q)` of
`cubic_ising_onsager.tex` (tex l.765-786 and l.4000-4005):

* `exAI_fm_coeff_log_zero`: `log P` has constant term `0`;
* `exAI_fm_coeff_log_q0`: the coefficients of `q^0` of `log P(v, q)` are those of `log P(v, 0)`;
* `exAI_fm_coeff_log_qdeg`: if the `q`-degree of every monomial of `P` is at most its
  `v`-degree, the same holds for `log P`;
* `exAI_fm_pderiv_log`: the logarithmic derivative `∂_i log P = P⁻¹ ∂_i P` has integer
  coefficients;
* `exAI_fm_euler_int`: `e_i · [x^e] log P ∈ ℤ` (the Euler derivatives `v ∂_v log P` and
  `q ∂_q log P` are integral);
* `exAI_fm_int_of_coprime_volumes`: a rational `x` with `L³ x ∈ ℤ` and `(L + 1)³ x ∈ ℤ` is an
  integer.
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

/-- The series of `P` over `ℚ` has constant term `1`. -/
theorem exAI_fm_constantCoeff_coe_map (P : MvPolynomial (Fin 2) ℤ)
    (hP : MvPolynomial.constantCoeff P = 1) :
    MvPowerSeries.constantCoeff
      ((MvPolynomial.map (Int.castRingHom ℚ) P : MvPowerSeries (Fin 2) ℚ)) = 1 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe,
    ← MvPolynomial.constantCoeff_eq, MvPolynomial.constantCoeff_map, hP, map_one]

/-- The series `P - 1` over `ℚ` has constant term `0`. -/
theorem exAI_fm_constantCoeff_sub_one (P : MvPolynomial (Fin 2) ℤ)
    (hP : MvPolynomial.constantCoeff P = 1) :
    MvPowerSeries.constantCoeff
      ((MvPolynomial.map (Int.castRingHom ℚ) P : MvPowerSeries (Fin 2) ℚ) - 1) = 0 := by
  rw [map_sub, map_one, exAI_fm_constantCoeff_coe_map P hP, sub_self]

/-- The constant term of `log P` vanishes. -/
theorem exAI_fm_coeff_log_zero (P : MvPolynomial (Fin 2) ℤ)
    (hP : MvPolynomial.constantCoeff P = 1) :
    MvPowerSeries.coeff 0 ((PowerSeries.log ℚ).subst
      ((MvPolynomial.map (Int.castRingHom ℚ) P : MvPowerSeries (Fin 2) ℚ) - 1)) = 0 := by
  rw [cubAA_coeff_log_subst (exAI_fm_constantCoeff_sub_one P hP)]
  simp

/-- Setting `q = 0` in a polynomial of `ℤ[v, q]`: `[v^m] p(v, 0) = [v^m q^0] p`. -/
theorem exAI_fm_coeff_aeval_X_zero (p : MvPolynomial (Fin 2) ℤ) (m : ℕ) :
    (MvPolynomial.aeval ![Polynomial.X, 0] p : Polynomial ℤ).coeff m =
      p.coeff (Finsupp.single 0 m) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial e a =>
    rw [MvPolynomial.aeval_monomial, MvPolynomial.coeff_monomial, Finsupp.prod_fintype _ _
      (fun i ↦ pow_zero _), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    by_cases h1 : e 1 = 0
    · rw [h1, pow_zero, mul_one, ← Polynomial.C_eq_algebraMap, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow]
      have hiff : e = Finsupp.single 0 m ↔ m = e 0 := by
        constructor
        · intro h
          rw [h, Finsupp.single_eq_same]
        · intro h
          ext j
          fin_cases j
          · simp [h]
          · simp [h1]
      simp only [hiff, mul_ite, mul_one, mul_zero]
    · have hne : e ≠ Finsupp.single 0 m := by
        intro h
        apply h1
        rw [h]
        simp
      rw [zero_pow h1, mul_zero, mul_zero, Polynomial.coeff_zero]
      simp [hne]
  | add p q hp hq =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq]

/-- Setting `q = 0` commutes with the logarithm: `[v^m q^0] log P(v, q) = [v^m] log P(v, 0)`. -/
theorem exAI_fm_coeff_log_q0 (P : MvPolynomial (Fin 2) ℤ)
    (hP : MvPolynomial.constantCoeff P = 1) (m : ℕ) :
    MvPowerSeries.coeff (Finsupp.single 0 m) ((PowerSeries.log ℚ).subst
      ((MvPolynomial.map (Int.castRingHom ℚ) P : MvPowerSeries (Fin 2) ℚ) - 1)) =
    PowerSeries.coeff m ((PowerSeries.log ℚ).subst
      (PowerSeries.map (Int.castRingHom ℚ)
        ((MvPolynomial.aeval ![Polynomial.X, 0] P : Polynomial ℤ) : PowerSeries ℤ) - 1)) := by
  have hU : ((MvPolynomial.map (Int.castRingHom ℚ) P : MvPolynomial (Fin 2) ℚ) :
      MvPowerSeries (Fin 2) ℚ) - 1 =
      ((MvPolynomial.map (Int.castRingHom ℚ) (P - 1) : MvPolynomial (Fin 2) ℚ) :
        MvPowerSeries (Fin 2) ℚ) := by
    simp only [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sub, map_one]
  have hW : PowerSeries.map (Int.castRingHom ℚ)
      ((MvPolynomial.aeval ![Polynomial.X, 0] P : Polynomial ℤ) : PowerSeries ℤ) - 1 =
      PowerSeries.map (Int.castRingHom ℚ)
        ((MvPolynomial.aeval ![Polynomial.X, 0] (P - 1) : Polynomial ℤ) : PowerSeries ℤ) := by
    rw [map_sub, map_one, Polynomial.coe_sub, Polynomial.coe_one, map_sub, map_one]
  have hW0 : MvPowerSeries.constantCoeff (PowerSeries.map (Int.castRingHom ℚ)
      ((MvPolynomial.aeval ![Polynomial.X, 0] P : Polynomial ℤ) : PowerSeries ℤ) - 1) = 0 := by
    have h0 := exAI_fm_coeff_aeval_X_zero P 0
    rw [Finsupp.single_zero, ← MvPolynomial.constantCoeff_eq, hP] at h0
    rw [map_sub, map_one]
    change PowerSeries.constantCoeff _ - 1 = 0
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      Polynomial.coeff_coe, h0, map_one, sub_self]
  have hR := cubAA_coeff_log_subst (R := ℚ) hW0 (Finsupp.single () m)
  rw [cubAA_coeff_log_subst (exAI_fm_constantCoeff_sub_one P hP)]
  refine Eq.trans ?_ hR.symm
  rw [Finsupp.degree_single, Finsupp.degree_single]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  rw [hU, hW, ← MvPolynomial.coe_pow, MvPolynomial.coeff_coe, ← map_pow, MvPolynomial.coeff_map,
    ← map_pow, ← Polynomial.coe_pow, ← map_pow]
  change _ = PowerSeries.coeff m _
  rw [PowerSeries.coeff_map, Polynomial.coeff_coe, exAI_fm_coeff_aeval_X_zero]

/-- Products of polynomials of `ℚ[v, q]` whose monomials `v^a q^b` have `b ≤ a` have the same
property. -/
theorem exAI_fm_qdeg_mul {p q : MvPolynomial (Fin 2) ℚ}
    (hp : ∀ e ∈ p.support, e 1 ≤ e 0) (hq : ∀ e ∈ q.support, e 1 ≤ e 0)
    {e : Fin 2 →₀ ℕ} (he : e ∈ (p * q).support) : e 1 ≤ e 0 := by
  classical
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at he
  obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have h1 := hp _ (MvPolynomial.mem_support_iff.2 (left_ne_zero_of_mul hne))
  have h2 := hq _ (MvPolynomial.mem_support_iff.2 (right_ne_zero_of_mul hne))
  rw [← hx, Finsupp.add_apply, Finsupp.add_apply]
  omega

/-- Powers of a polynomial of `ℚ[v, q]` whose monomials `v^a q^b` have `b ≤ a` have the same
property. -/
theorem exAI_fm_qdeg_pow {p : MvPolynomial (Fin 2) ℚ}
    (hp : ∀ e ∈ p.support, e 1 ≤ e 0) (d : ℕ) {e : Fin 2 →₀ ℕ}
    (he : e ∈ (p ^ d).support) : e 1 ≤ e 0 := by
  classical
  induction d generalizing e with
  | zero =>
    rw [pow_zero, MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at he
    split_ifs at he with h
    · rw [← h]
      simp
    · exact absurd rfl he
  | succ d ih =>
    rw [pow_succ] at he
    exact exAI_fm_qdeg_mul (fun _ h ↦ ih h) hp he

/-- If every monomial `v^a q^b` of `P` has `b ≤ a`, then so does every monomial of `log P`. -/
theorem exAI_fm_coeff_log_qdeg (P : MvPolynomial (Fin 2) ℤ)
    (hP : MvPolynomial.constantCoeff P = 1) (hdeg : ∀ e ∈ P.support, e 1 ≤ e 0)
    (e : Fin 2 →₀ ℕ) (he : e 0 < e 1) :
    MvPowerSeries.coeff e ((PowerSeries.log ℚ).subst
      ((MvPolynomial.map (Int.castRingHom ℚ) P : MvPowerSeries (Fin 2) ℚ) - 1)) = 0 := by
  classical
  set p : MvPolynomial (Fin 2) ℚ := MvPolynomial.map (Int.castRingHom ℚ) P - 1
  have hU : ((MvPolynomial.map (Int.castRingHom ℚ) P : MvPolynomial (Fin 2) ℚ) :
      MvPowerSeries (Fin 2) ℚ) - 1 = (p : MvPowerSeries (Fin 2) ℚ) := by
    simp only [p, ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sub, map_one]
  have hp : ∀ m ∈ p.support, m 1 ≤ m 0 := by
    intro m hm
    rcases Finset.mem_union.1 (MvPolynomial.support_sub _ _ _ hm) with h | h
    · exact hdeg m (MvPolynomial.support_map_subset _ _ h)
    · rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at h
      split_ifs at h with h0
      · rw [← h0]
        simp
      · exact absurd rfl h
  rw [cubAA_coeff_log_subst (exAI_fm_constantCoeff_sub_one P hP), hU]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [← MvPolynomial.coe_pow, MvPolynomial.coeff_coe]
  by_cases hk : (p ^ k).coeff e = 0
  · rw [hk, mul_zero]
  · have := exAI_fm_qdeg_pow hp k (MvPolynomial.mem_support_iff.2 hk)
    omega

/-- Base change commutes with the formal partial derivative. -/
theorem exAI_fm_map_pderiv (i : Fin 2) (f : MvPowerSeries (Fin 2) ℤ) :
    MvPowerSeries.map (Int.castRingHom ℚ) (MvPowerSeries.pderiv i f) =
      MvPowerSeries.pderiv i (MvPowerSeries.map (Int.castRingHom ℚ) f) := by
  ext n
  rw [MvPowerSeries.coeff_map, MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_pderiv,
    MvPowerSeries.coeff_map]
  simp

/-- Base change commutes with the inverse of a series with constant term `1`. -/
theorem exAI_fm_map_invOfUnit (f : MvPowerSeries (Fin 2) ℤ)
    (hf : MvPowerSeries.constantCoeff f = 1) :
    MvPowerSeries.map (Int.castRingHom ℚ) (MvPowerSeries.invOfUnit f 1) =
      MvPowerSeries.invOfUnit (MvPowerSeries.map (Int.castRingHom ℚ) f) 1 := by
  have h1 : MvPowerSeries.constantCoeff f = ((1 : ℤˣ) : ℤ) := by rw [hf, Units.val_one]
  have h2 : MvPowerSeries.constantCoeff (MvPowerSeries.map (Int.castRingHom ℚ) f) =
      ((1 : ℚˣ) : ℚ) := by
    rw [MvPowerSeries.constantCoeff_map, hf, map_one, Units.val_one]
  have h3 : MvPowerSeries.map (Int.castRingHom ℚ) (MvPowerSeries.invOfUnit f 1) *
      MvPowerSeries.map (Int.castRingHom ℚ) f = 1 := by
    rw [← map_mul, MvPowerSeries.invOfUnit_mul f 1 h1, map_one]
  have h4 := MvPowerSeries.mul_invOfUnit (MvPowerSeries.map (Int.castRingHom ℚ) f) 1 h2
  calc MvPowerSeries.map (Int.castRingHom ℚ) (MvPowerSeries.invOfUnit f 1)
      = MvPowerSeries.map (Int.castRingHom ℚ) (MvPowerSeries.invOfUnit f 1) *
          (MvPowerSeries.map (Int.castRingHom ℚ) f *
            MvPowerSeries.invOfUnit (MvPowerSeries.map (Int.castRingHom ℚ) f) 1) := by
        rw [h4, mul_one]
    _ = MvPowerSeries.invOfUnit (MvPowerSeries.map (Int.castRingHom ℚ) f) 1 := by
        rw [← mul_assoc, h3, one_mul]

/-- The series of the base change of a polynomial is the base change of its series. -/
theorem exAI_fm_coe_map (P : MvPolynomial (Fin 2) ℤ) :
    ((MvPolynomial.map (Int.castRingHom ℚ) P : MvPolynomial (Fin 2) ℚ) :
      MvPowerSeries (Fin 2) ℚ) =
      MvPowerSeries.map (Int.castRingHom ℚ) (P : MvPowerSeries (Fin 2) ℤ) := by
  ext n
  rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_map, MvPowerSeries.coeff_map,
    MvPolynomial.coeff_coe]

/-- The logarithmic derivative `∂_i log P = P⁻¹ ∂_i P` is the image of an integer series: the
inverse of the unit `P` and the derivative are taken in `ℤ[[v, q]]`. -/
theorem exAI_fm_pderiv_log (P : MvPolynomial (Fin 2) ℤ)
    (hP : MvPolynomial.constantCoeff P = 1) (i : Fin 2) :
    MvPowerSeries.pderiv i ((PowerSeries.log ℚ).subst
      ((MvPolynomial.map (Int.castRingHom ℚ) P : MvPowerSeries (Fin 2) ℚ) - 1)) =
    MvPowerSeries.map (Int.castRingHom ℚ)
      (MvPowerSeries.invOfUnit (P : MvPowerSeries (Fin 2) ℤ) 1 *
        MvPowerSeries.pderiv i (P : MvPowerSeries (Fin 2) ℤ)) := by
  have hc : MvPowerSeries.constantCoeff (P : MvPowerSeries (Fin 2) ℤ) = 1 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe,
      ← MvPolynomial.constantCoeff_eq, hP]
  rw [cubAA_pderiv_log (exAI_fm_constantCoeff_coe_map P hP), map_mul,
    exAI_fm_map_invOfUnit _ hc, exAI_fm_map_pderiv, exAI_fm_coe_map]

/-- The Euler derivative `x_i ∂_i log P` has integer coefficients: `e_i · [x^e] log P ∈ ℤ`. -/
theorem exAI_fm_euler_int (P : MvPolynomial (Fin 2) ℤ)
    (hP : MvPolynomial.constantCoeff P = 1) (i : Fin 2) (e : Fin 2 →₀ ℕ) :
    ∃ z : ℤ, (e i : ℚ) * MvPowerSeries.coeff e ((PowerSeries.log ℚ).subst
      ((MvPolynomial.map (Int.castRingHom ℚ) P : MvPowerSeries (Fin 2) ℚ) - 1)) = z := by
  by_cases hi : e i = 0
  · exact ⟨0, by rw [hi, Nat.cast_zero, zero_mul, Int.cast_zero]⟩
  · have hle : Finsupp.single i 1 ≤ e := Finsupp.single_le_iff.2 (by omega)
    have hn : e - Finsupp.single i 1 + Finsupp.single i 1 = e := tsub_add_cancel_of_le hle
    have hni : ((e - Finsupp.single i 1 : Fin 2 →₀ ℕ) i : ℚ) + 1 = e i := by
      have h := congrArg (fun d : Fin 2 →₀ ℕ ↦ (d i : ℚ)) hn
      simpa using h
    have h := congrArg (MvPowerSeries.coeff (e - Finsupp.single i 1))
      (exAI_fm_pderiv_log P hP i)
    rw [MvPowerSeries.coeff_pderiv, hn, hni, MvPowerSeries.coeff_map] at h
    exact ⟨_, by rw [mul_comm, h]; rfl⟩

/-- Coprime volumes: a rational number `x` with `L³ x ∈ ℤ` and `(L + 1)³ x ∈ ℤ` is an integer,
because `L³` and `(L + 1)³` are coprime. -/
theorem exAI_fm_int_of_coprime_volumes (x : ℚ) (L : ℕ)
    (h1 : ∃ z : ℤ, (L : ℚ) ^ 3 * x = z) (h2 : ∃ z : ℤ, ((L + 1 : ℕ) : ℚ) ^ 3 * x = z) :
    ∃ z : ℤ, x = z := by
  obtain ⟨z1, hz1⟩ := h1
  obtain ⟨z2, hz2⟩ := h2
  have hcop : Nat.Coprime (L ^ 3) ((L + 1) ^ 3) :=
    Nat.Coprime.pow 3 3 (Nat.coprime_self_add_right.2 (Nat.coprime_one_right L))
  obtain ⟨u, w, huw⟩ := Nat.isCoprime_iff_coprime.2 hcop
  have hq : (u : ℚ) * (L : ℚ) ^ 3 + (w : ℚ) * ((L + 1 : ℕ) : ℚ) ^ 3 = 1 := by
    exact_mod_cast huw
  refine ⟨u * z1 + w * z2, ?_⟩
  rw [Int.cast_add, Int.cast_mul, Int.cast_mul, ← hz1, ← hz2]
  linear_combination -x * hq

end

end Ising3D
