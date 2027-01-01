import Ising.PaperII.Arithmetic.FoldedAlgebra.Moment
import Ising.PaperII.Pressure.Truncation.Append

/-!
# Paper II, stage P2M: the zero-field restriction does not determine the polynomials `B_n`

Paper II (`IsingNonDFinite_data/evidence/paper2_2026_12_16/source/`), appendix B.6,
`appendices/B-integer-reconstruction.tex` l.687-706 (audit entries B.70, B.71). For every
`r ≥ 1` the polynomial `Δ𝓕(ξ, y) = ξ^r ((1 - y) - 4ξ)` vanishes at `ξ = 0` and on the zero-field
curve `ξ₀ = (1 - y)/4`.

* `p2M_DeltaF r`: the polynomial `Δ𝓕`, a polynomial in `ξ` with coefficients in `ℚ[y]`;
* `p2M_Balt r n`: the rows `B_n + ΔB_n` of `𝓕 + Δ𝓕`, with `ΔB_r = r(1 - y)`,
  `ΔB_{r+1} = -4(r + 1)`, `ΔB_n = 0` otherwise;
* `p2M_perturbation` (B.70): the two zeros of `Δ𝓕`, the rows of `𝓕 + Δ𝓕` as an identity of
  power series in `ξ`, and that exactly the two rows change;
* `p2M_zero_field_restriction` (B.71): the altered rows are integer polynomials with the degree
  bound of (eq:degree), and they have the same zero-field restriction, as polynomials at every
  truncation order `N ≥ r + 1` and as a convergent series for every `0 < y ≤ 1`;
* `p2M_not_determined` (B.71): hence the zero-field pressure together with integrality and the
  degree bounds does not determine the `B_n`.

The case `r = 1` (with the opposite sign) is the example of section 6.3,
`P2DCounter.p2D_counterexample`.
-/

open Polynomial

set_option autoImplicit false

namespace Ising3D

noncomputable section

/-- The formal polynomial `Δ𝓕(ξ, y) = ξ^r ((1 - y) - 4ξ)` of appendix B.6, l.693: a polynomial in
`ξ` with coefficients in `ℚ[y]`. -/
def p2M_DeltaF (r : ℕ) : (ℚ[X])[X] := X ^ r * (C (1 - X) - 4 * X)

/-- The altered rows `B_n + ΔB_n ∈ ℤ[y]` with `ΔB_r = r(1 - y)`, `ΔB_{r+1} = -4(r + 1)` and
`ΔB_n = 0` for the other `n` (appendix B.6, l.701). -/
def p2M_Balt (r n : ℕ) : ℤ[X] :=
  exAE_B n + (if n = r then C (r : ℤ) * (1 - X) else 0) -
    (if n = r + 1 then C (4 * ((r : ℤ) + 1)) else 0)

end

/-- The row `n = r` changes by `r(1 - y)`. -/
theorem p2M_Balt_self (r : ℕ) : p2M_Balt r r = exAE_B r + C (r : ℤ) * (1 - X) := by
  have h : ¬ r = r + 1 := by omega
  simp only [p2M_Balt, h, ↓reduceIte, sub_zero]

/-- The row `n = r + 1` changes by `-4(r + 1)`. -/
theorem p2M_Balt_succ (r : ℕ) :
    p2M_Balt r (r + 1) = exAE_B (r + 1) - C (4 * ((r : ℤ) + 1)) := by
  have h : ¬ r + 1 = r := by omega
  simp only [p2M_Balt, h, ↓reduceIte, add_zero]

/-- The other rows do not change. -/
theorem p2M_Balt_of_ne (r n : ℕ) (h1 : n ≠ r) (h2 : n ≠ r + 1) :
    p2M_Balt r n = exAE_B n := by
  simp only [p2M_Balt, h1, h2, ↓reduceIte, add_zero, sub_zero]

/-- **Audit B.70** (appendix B.6, l.691-702). For every `r ≥ 1`, with
`Δ𝓕(ξ, y) = ξ^r ((1 - y) - 4ξ)`:
(1) `Δ𝓕(0, y) = 0` and `Δ𝓕(ξ₀, y) = 0`, `ξ₀ = (1 - y)/4`, as identities in `ℚ[y]`;
(2) comparing coefficients of `ξ^n/n` in (eq:Bndef): `𝓕 + Δ𝓕 = Σ_{n ≥ 1} (B_n + ΔB_n) ξ^n/n` as
power series in `ξ` over `ℚ[y]`, with the rows `B_n + ΔB_n = p2M_Balt r n`;
(3) `ΔB_r = r(1 - y) ≠ 0`, `ΔB_{r+1} = -4(r + 1) ≠ 0`, and `ΔB_n = 0` for every other `n`. -/
theorem p2M_perturbation (r : ℕ) (hr : 1 ≤ r) :
    ((p2M_DeltaF r).eval 0 = 0 ∧ (p2M_DeltaF r).eval (C (1 / 4) * (1 - X)) = 0) ∧
    p2C_Fser + ((p2M_DeltaF r : (ℚ[X])[X]) : PowerSeries ℚ[X]) =
      PowerSeries.mk (fun n : ℕ ↦ if n = 0 then 0 else
        (n : ℚ)⁻¹ • (p2M_Balt r n).map (Int.castRingHom ℚ)) ∧
    (p2M_Balt r r - exAE_B r = C (r : ℤ) * (1 - X) ∧ p2M_Balt r r - exAE_B r ≠ 0) ∧
    (p2M_Balt r (r + 1) - exAE_B (r + 1) = -C (4 * ((r : ℤ) + 1)) ∧
      p2M_Balt r (r + 1) - exAE_B (r + 1) ≠ 0) ∧
    ∀ n : ℕ, n ≠ r → n ≠ r + 1 → p2M_Balt r n - exAE_B n = 0 := by
  have h1 : p2M_Balt r r - exAE_B r = C (r : ℤ) * (1 - X) := by
    rw [p2M_Balt_self]
    ring
  have h2 : p2M_Balt r (r + 1) - exAE_B (r + 1) = -C (4 * ((r : ℤ) + 1)) := by
    rw [p2M_Balt_succ]
    ring
  refine ⟨⟨?_, ?_⟩, ?_, ⟨h1, ?_⟩, ⟨h2, ?_⟩, fun n hn1 hn2 ↦ ?_⟩
  · rw [p2M_DeltaF, eval_mul, eval_pow, eval_X, zero_pow (by omega), zero_mul]
  · have h4 : (C (1 / 4 : ℚ) : ℚ[X]) * 4 = 1 := by
      rw [← C_ofNat, ← C_mul]
      norm_num
    rw [p2M_DeltaF, eval_mul, eval_pow, eval_sub, eval_mul, eval_C, eval_X, eval_ofNat]
    linear_combination (-(C (1 / 4) * (1 - X)) ^ r * (1 - X)) * h4
  · have hpoly : p2M_DeltaF r = C (1 - X) * X ^ r - C 4 * X ^ (r + 1) := by
      rw [p2M_DeltaF, C_ofNat]
      ring
    ext1 n
    rw [map_add, p2C_Fser, PowerSeries.coeff_mk, PowerSeries.coeff_mk, Polynomial.coeff_coe, hpoly,
      coeff_sub, coeff_C_mul, coeff_C_mul, coeff_X_pow, coeff_X_pow]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have e1 : ¬ (0 = r) := by omega
      have e2 : ¬ (0 = r + 1) := by omega
      simp only [e1, e2, ↓reduceIte, mul_zero, sub_zero, add_zero]
    have hn0 : n ≠ 0 := by omega
    have hnq : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hn0
    simp only [hn0, ↓reduceIte]
    by_cases e1 : n = r
    · subst e1
      have e2 : ¬ (n = n + 1) := by omega
      simp only [e2, ↓reduceIte, mul_zero, sub_zero, mul_one]
      rw [p2M_Balt_self, Polynomial.map_add, smul_add, Polynomial.map_mul, Polynomial.map_C,
        eq_intCast, Int.cast_natCast, ← smul_eq_C_mul, smul_smul, inv_mul_cancel₀ hnq, one_smul,
        Polynomial.map_sub, Polynomial.map_one, Polynomial.map_X]
    by_cases e2 : n = r + 1
    · subst e2
      simp only [e1, ↓reduceIte, mul_zero, zero_sub, mul_one]
      rw [p2M_Balt_succ, Polynomial.map_sub, smul_sub, Polynomial.map_C, smul_C, sub_eq_add_neg]
      have e3 : ((r + 1 : ℕ) : ℚ)⁻¹ • (Int.castRingHom ℚ) (4 * ((r : ℤ) + 1)) = 4 := by
        rw [eq_intCast, smul_eq_mul]
        push_cast at hnq ⊢
        field_simp
      rw [e3, C_ofNat]
    · simp only [e1, e2, ↓reduceIte, mul_zero, sub_zero, add_zero]
      rw [p2M_Balt_of_ne r n e1 e2]
  · rw [h1]
    intro h
    have h3 := congrArg (Polynomial.eval 0) h
    simp only [eval_mul, eval_C, eval_sub, eval_one, eval_X, sub_zero, mul_one, eval_zero,
      Nat.cast_eq_zero] at h3
    omega
  · rw [h2, neg_ne_zero, Ne, C_eq_zero]
    positivity
  · rw [p2M_Balt_of_ne r n hn1 hn2, sub_self]

/-- The partial sums at zero field of the altered rows, as polynomials in `y`: the two changed
terms cancel. -/
theorem p2M_partial_sum (r : ℕ) (hr : 1 ≤ r) (N : ℕ) (hN : r + 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, C (1 / ((n : ℚ) * 4 ^ n)) * (1 - X) ^ n *
        (p2M_Balt r n).map (Int.castRingHom ℚ) =
      ∑ n ∈ Finset.Icc 1 N, C (1 / ((n : ℚ) * 4 ^ n)) * (1 - X) ^ n *
        (exAE_B n).map (Int.castRingHom ℚ) := by
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  have hne : r ≠ r + 1 := by omega
  rw [Finset.sum_eq_add r (r + 1) hne]
  · rw [p2M_Balt_self, p2M_Balt_succ]
    have hr0 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hr1 : ((r : ℚ) + 1) ≠ 0 := by positivity
    have e1 : (C (1 / ((r : ℚ) * 4 ^ r)) : ℚ[X]) * C (r : ℚ) = C (1 / 4 ^ r) := by
      rw [← C_mul]
      congr 1
      field_simp
    have e2 : (C (1 / (((r + 1 : ℕ) : ℚ) * 4 ^ (r + 1))) : ℚ[X]) * C (4 * ((r : ℚ) + 1)) =
        C (1 / 4 ^ r) := by
      rw [← C_mul]
      congr 1
      push_cast
      field_simp
      ring
    have e3 : (C (r : ℤ) : ℤ[X]).map (Int.castRingHom ℚ) = C (r : ℚ) := by
      rw [Polynomial.map_C, eq_intCast, Int.cast_natCast]
    have e4 : (C (4 * ((r : ℤ) + 1)) : ℤ[X]).map (Int.castRingHom ℚ) = C (4 * ((r : ℚ) + 1)) := by
      rw [Polynomial.map_C, eq_intCast]
      push_cast
      rfl
    rw [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, e3, e4, Polynomial.map_sub,
      Polynomial.map_one, Polynomial.map_X]
    linear_combination (1 - X) ^ (r + 1) * e1 - (1 - X) ^ (r + 1) * e2
  · intro n _ hn
    rw [p2M_Balt_of_ne r n hn.1 hn.2, sub_self]
  · intro h
    exact absurd (Finset.mem_Icc.2 ⟨hr, by omega⟩) h
  · intro h
    exact absurd (Finset.mem_Icc.2 ⟨by omega, hN⟩) h

/-- **Audit B.71, first part** (appendix B.6, l.696-704). For every `r ≥ 1` the altered rows
`B_n + ΔB_n`, which are integer polynomials by definition,
(1) satisfy the degree bound `deg ≤ 2n` of (eq:degree), `n ≥ 1`;
(2) have the same zero-field restriction at every truncation order `N ≥ r + 1`, as polynomials in
`y`: `Σ_{n=1}^N ((1 - y)^n/(n 4^n)) (B_n + ΔB_n) = Σ_{n=1}^N ((1 - y)^n/(n 4^n)) B_n`;
(3) leave the pressure in (eq:zero-free-energy) unchanged: for `0 < y ≤ 1`,
`log 2 - (3/4) log y - Σ_{n ≥ 1} ((1 - y)^n/(n 4^n)) (B_n + ΔB_n)(y) = ψ_{3D}(y, 0)`. -/
theorem p2M_zero_field_restriction (r : ℕ) (hr : 1 ≤ r) :
    (∀ n : ℕ, 1 ≤ n → (p2M_Balt r n).natDegree ≤ 2 * n) ∧
    (∀ N : ℕ, r + 1 ≤ N →
      ∑ n ∈ Finset.Icc 1 N, C (1 / ((n : ℚ) * 4 ^ n)) * (1 - X) ^ n *
          (p2M_Balt r n).map (Int.castRingHom ℚ) =
        ∑ n ∈ Finset.Icc 1 N, C (1 / ((n : ℚ) * 4 ^ n)) * (1 - X) ^ n *
          (exAE_B n).map (Int.castRingHom ℚ)) ∧
    ∀ y ∈ Set.Ioc (0 : ℝ) 1,
      HasSum (fun n : ℕ ↦ (1 - y) ^ (n + 1) / (((n : ℝ) + 1) * 4 ^ (n + 1)) *
          aeval y (p2M_Balt r (n + 1)))
        (Real.log 2 - 3 / 4 * Real.log y - p2F_psi3D y 0) := by
  refine ⟨fun n hn ↦ ?_, p2M_partial_sum r hr, fun y hy ↦ ?_⟩
  · have hB := (exAE_height_divisibility n hn).2
    by_cases e1 : n = r
    · subst e1
      rw [p2M_Balt_self]
      refine natDegree_add_le_of_degree_le hB ?_
      refine (natDegree_C_mul_le _ _).trans ?_
      refine (natDegree_sub_le _ _).trans ?_
      rw [natDegree_one, natDegree_X]
      omega
    by_cases e2 : n = r + 1
    · subst e2
      rw [p2M_Balt_succ]
      refine (natDegree_sub_le _ _).trans ?_
      rw [natDegree_C]
      omega
    · rw [p2M_Balt_of_ne r n e1 e2]
      exact hB
  · have h0 := p2F_field_hasSum_y y hy 0
    simp only [← p2F_zero_term] at h0
    rw [Real.cosh_zero, mul_one] at h0
    have hz : ∀ n ∉ Finset.Icc (r - 1) r, (1 - y) ^ (n + 1) / (((n : ℝ) + 1) * 4 ^ (n + 1)) *
        aeval y (p2M_Balt r (n + 1) - exAE_B (n + 1)) = 0 := by
      intro n hn
      rw [Finset.mem_Icc] at hn
      rw [p2M_Balt_of_ne r (n + 1) (by omega) (by omega), sub_self, map_zero, mul_zero]
    have hg := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ) hz
    have hsum : ∑ n ∈ Finset.Icc (r - 1) r, (1 - y) ^ (n + 1) / (((n : ℝ) + 1) * 4 ^ (n + 1)) *
        aeval y (p2M_Balt r (n + 1) - exAE_B (n + 1)) = 0 := by
      obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
      rw [Nat.add_sub_cancel, Finset.sum_Icc_succ_top (by omega), Finset.Icc_self,
        Finset.sum_singleton, p2M_Balt_self, p2M_Balt_succ]
      have e3 : ∀ a : ℤ, aeval y (C a) = (a : ℝ) := fun a ↦ by
        rw [aeval_C, algebraMap_int_eq, eq_intCast]
      rw [add_sub_cancel_left, sub_sub_cancel_left, map_mul, map_neg, e3, e3, map_sub, map_one,
        aeval_X]
      push_cast
      have hk : (k : ℝ) + 1 ≠ 0 := by positivity
      have hk2 : (k : ℝ) + 1 + 1 ≠ 0 := by positivity
      field_simp
      ring
    rw [hsum] at hg
    have h := h0.add hg
    rw [add_zero] at h
    refine h.congr_fun fun n ↦ ?_
    rw [map_sub]
    ring

/-- **Audit B.71, second part** (appendix B.6, l.703-705): "the zero-field restriction with these
bounds thus admits different formal extensions". The zero-field pressure at all temperatures,
together with `B_n ∈ ℤ[y]` and `deg B_n ≤ 2n`, does not determine the sequence `B_n`, `n ≥ 1`. -/
theorem p2M_not_determined :
    ¬ ∀ B' : ℕ → ℤ[X], (∀ n : ℕ, 1 ≤ n → (B' n).natDegree ≤ 2 * n) →
      (∀ y ∈ Set.Ioc (0 : ℝ) 1,
        HasSum (fun n : ℕ ↦ (1 - y) ^ (n + 1) / (((n : ℝ) + 1) * 4 ^ (n + 1)) *
            aeval y (B' (n + 1)))
          (Real.log 2 - 3 / 4 * Real.log y - p2F_psi3D y 0)) →
      ∀ n : ℕ, 1 ≤ n → B' n = exAE_B n := by
  intro h
  obtain ⟨h1, -, h3⟩ := p2M_zero_field_restriction 1 le_rfl
  have h4 := h (p2M_Balt 1) h1 h3 1 le_rfl
  exact (p2M_perturbation 1 le_rfl).2.2.1.2 (sub_eq_zero.2 h4)

end Ising3D
