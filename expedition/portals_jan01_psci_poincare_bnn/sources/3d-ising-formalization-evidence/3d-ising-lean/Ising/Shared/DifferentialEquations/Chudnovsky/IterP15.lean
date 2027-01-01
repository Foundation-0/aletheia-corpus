import Ising.Shared.DifferentialEquations.Chudnovsky.IterE1

/-!
# Chudnovsky's theorem over `ℚ`: binomial inversion (P15) and its normalised form (P15n)

* `chud_H_mulVec_eq` — `H_s U = Σ_{j ≤ s} (-1)^j C(s,j) Ψ_{a+j,s-j}(Y^{a,U}_j)`;
* `chud_H_mul_Zmat` — `(H_m / m!) Zmat = K_m`, the matrix form with all factorials divided out.
-/

open Polynomial Matrix

namespace Ising3D

/-- **Binomial inversion (P15).** For all `a`, `s` and `U : Fin n → ℚ[X]`,
`(H_s U)_i = Σ_{j ≤ s} (-1)^j C(s,j) Ψ_{a+j,s-j}(Y^{a,U}_{j,i})`.
Proof: induction on `s` for all `a`, `U` simultaneously. By `chud_psi_step` (with `j = 0`),
`H_{s+1} U = T (H_s U)' - (a+s) T' (H_s U) - H_s Y_1`; apply the induction hypothesis to
`(a, U)` and to `(a+1, Y_1)` (with `chudY_shift`), use
`T Ψ_{b,k}(V)' - (b+k) T' Ψ_{b,k}(V) = Ψ_{b,k+1}(V)` and Pascal's rule
(`Finset.sum_antidiagonal_choose_succ_mul`). -/
theorem chud_H_mulVec_eq {n : ℕ} (T : ℚ[X]) (B : Matrix (Fin n) (Fin n) ℚ[X]) (a s : ℕ)
    (U : Fin n → ℚ[X]) (i : Fin n) :
    (chudH T B s *ᵥ U) i = ∑ j ∈ Finset.range (s + 1),
      ((-1) ^ j * (s.choose j : ℚ[X])) * chudPsi T (a + j) (s - j) (chudY T B a U j i) := by
  have key : ∀ (s a : ℕ) (U : Fin n → ℚ[X]) (i : Fin n), (chudH T B s *ᵥ U) i =
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal s, (s.choose x.1 : ℚ[X]) *
        ((-1) ^ x.1 * chudPsi T (a + x.1) x.2 (chudY T B a U x.1 i)) := by
    intro s
    induction s with
    | zero =>
      intro a U i
      simp
    | succ s ih =>
      intro a U i
      have hstep := chud_psi_step T B a U s 0 i
      rw [chudY_zero, zero_add] at hstep
      have hshift : ∀ k, chudY T B (a + 1) (chudY T B a U 1) k = chudY T B a U (k + 1) :=
        fun k ↦ by rw [chudY_shift, Nat.add_comm]
      rw [Finset.sum_antidiagonal_choose_succ_mul
        (fun j k ↦ (-1) ^ j * chudPsi T (a + j) k (chudY T B a U j i)) s]
      have h1 : (chudH T B (s + 1) *ᵥ U) i =
          T * derivative ((chudH T B s *ᵥ U) i) -
            ((a + s : ℕ) : ℚ[X]) * derivative T * (chudH T B s *ᵥ U) i -
            (chudH T B s *ᵥ chudY T B a U 1) i := by
        linear_combination -hstep
      rw [h1, ih a U i, ih (a + 1) (chudY T B a U 1) i, derivative_sum, Finset.mul_sum,
        Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx' : x.1 + x.2 = s := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      have hsymm : s.choose x.2 = s.choose x.1 := by
        rw [← hx']
        exact (Nat.choose_symm_add).symm
      have hpsi := chudPsi_succ T (a + x.1) x.2 (chudY T B a U x.1 i)
      rw [Nat.add_assoc, hx'] at hpsi
      rw [hshift, hsymm, hpsi, show a + 1 + x.1 = a + (x.1 + 1) by omega, derivative_mul,
        derivative_mul, derivative_natCast, derivative_pow, derivative_neg, derivative_one]
      ring
  rw [key s a U i, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Normalised iterate identity (P15n).** `(H_m / m!) Zmat = K_m`, where `Zmat` has columns
`Z_h = Y^{0,P}_h / h!` (`h < n`) and column `i` of `K_m` is
`Σ_{j ≤ m} (-1)^j C(i+j,j) Ψ_{i+j,m-j}(Z_{i+j}) / (m-j)!`.
Proof: `chud_H_mulVec_eq` with `a := i`, `U := Y^{0,P}_i`, `s := m`; `chudY_shift` gives
`Y^{i,Y_i}_j = Y^{0,P}_{i+j}`; divide by `m! i!`, using `C(m,j) / m! = 1 / (j! (m-j)!)` and
`(i+j)! / (i! j!) = C(i+j,j)`, and the `ℚ`-linearity of `Ψ` (`chudPsi_smul`). -/
theorem chud_H_mul_Zmat {n : ℕ} (T : ℚ[X]) (B : Matrix (Fin n) (Fin n) ℚ[X])
    (P : Fin n → ℚ[X]) (m : ℕ) :
    ((m.factorial : ℚ)⁻¹ • chudH T B m) * chudZmat T B P = chudKmat T B P m := by
  ext1 r i
  rw [Matrix.mul_apply, chudKmat_apply]
  have h1 : ∑ k, ((m.factorial : ℚ)⁻¹ • chudH T B m) r k * chudZmat T B P k i =
      ((m.factorial : ℚ)⁻¹ * (((i : ℕ).factorial : ℚ))⁻¹) •
        (chudH T B m *ᵥ chudY T B 0 P (i : ℕ)) r := by
    rw [Matrix.mulVec, dotProduct, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.smul_apply, chudZmat_apply, chudZ, smul_mul_smul_comm]
  rw [h1, chud_H_mulVec_eq T B (i : ℕ) m (chudY T B 0 P (i : ℕ)) r, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hshift : chudY T B (i : ℕ) (chudY T B 0 P (i : ℕ)) j = chudY T B 0 P ((i : ℕ) + j) := by
    have := chudY_shift T B 0 (i : ℕ) P j
    rwa [zero_add] at this
  have hc : ((-1 : ℚ[X]) ^ j * (m.choose j : ℚ[X])) = C ((-1 : ℚ) ^ j * (m.choose j : ℚ)) := by
    simp
  rw [hshift, chudZ, chudPsi_smul, smul_smul, hc, ← smul_eq_C_mul, smul_smul]
  congr 1
  have e1 : (m.choose j : ℚ) * j.factorial * (m - j).factorial = m.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjm
  have e2 : ((((i : ℕ) + j).choose j : ℕ) : ℚ) * j.factorial * (i : ℕ).factorial =
      ((i : ℕ) + j).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left j (i : ℕ))
    rw [Nat.add_sub_cancel] at this
    exact_mod_cast this
  have hcm : (m.choose j : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hjm).ne'
  have hcij : ((((i : ℕ) + j).choose j : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_left j (i : ℕ))).ne'
  have hj0 : (j.factorial : ℚ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  have hi0 : ((i : ℕ).factorial : ℚ) ≠ 0 := by exact_mod_cast (i : ℕ).factorial_ne_zero
  have hmj0 : ((m - j).factorial : ℚ) ≠ 0 := by exact_mod_cast (m - j).factorial_ne_zero
  rw [← e1, ← e2]
  field_simp

end Ising3D
