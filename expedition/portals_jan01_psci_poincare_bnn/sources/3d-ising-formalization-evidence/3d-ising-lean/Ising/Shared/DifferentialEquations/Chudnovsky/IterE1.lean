import Ising.Shared.DifferentialEquations.Chudnovsky.Recursion

/-!
# Chudnovsky's theorem over `ℚ`: the iterate identity (E1)

`Ψ_{a,s}(U) = Σ_{j ≤ s} C(s,j) H_{s-j} Y^{a,U}_j` for every level `a`, every `s` and every
polynomial vector `U` (the left-hand side is `Ψ_{a,s}` applied componentwise).
-/

open Polynomial Matrix

namespace Ising3D

/-- One step of the iterate identity: `T (H_k Y_j)' - (a + j + k) T' H_k Y_j =
H_{k+1} Y_j + H_k Y_{j+1}` (the `B`-terms cancel). -/
theorem chud_psi_step {n : ℕ} (T : ℚ[X]) (B : Matrix (Fin n) (Fin n) ℚ[X]) (a : ℕ)
    (U : Fin n → ℚ[X]) (k j : ℕ) (i : Fin n) :
    T * derivative ((chudH T B k *ᵥ chudY T B a U j) i) -
        ((a + (j + k) : ℕ) : ℚ[X]) * derivative T * (chudH T B k *ᵥ chudY T B a U j) i =
      (chudH T B (k + 1) *ᵥ chudY T B a U j) i + (chudH T B k *ᵥ chudY T B a U (j + 1)) i := by
  have hcomm : ∑ l, (∑ m, chudH T B k i m * B m l) * chudY T B a U j l =
      ∑ l, chudH T B k i l * ∑ m, B l m * chudY T B a U j m := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
  simp only [Matrix.mulVec, dotProduct, chudH_succ_apply, chudY_succ_apply, derivative_sum,
    derivative_mul]
  calc T * ∑ l, (derivative (chudH T B k i l) * chudY T B a U j l +
          chudH T B k i l * derivative (chudY T B a U j l)) -
        ((a + (j + k) : ℕ) : ℚ[X]) * derivative T * ∑ l, chudH T B k i l * chudY T B a U j l
      = ∑ l, ((T * derivative (chudH T B k i l) -
            (k : ℚ[X]) * derivative T * chudH T B k i l) * chudY T B a U j l +
          chudH T B k i l * (T * derivative (chudY T B a U j l) -
            ((a + j : ℕ) : ℚ[X]) * derivative T * chudY T B a U j l)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun l _ ↦ by push_cast; ring
    _ = ∑ l, ((T * derivative (chudH T B k i l) -
            (k : ℚ[X]) * derivative T * chudH T B k i l) * chudY T B a U j l +
          chudH T B k i l * (T * derivative (chudY T B a U j l) -
            ((a + j : ℕ) : ℚ[X]) * derivative T * chudY T B a U j l)) +
          (∑ l, (∑ m, chudH T B k i m * B m l) * chudY T B a U j l -
            ∑ l, chudH T B k i l * ∑ m, B l m * chudY T B a U j m) := by
        rw [hcomm, sub_self, add_zero]
    _ = ∑ l, (T * derivative (chudH T B k i l) - (k : ℚ[X]) * derivative T * chudH T B k i l +
            ∑ m, chudH T B k i m * B m l) * chudY T B a U j l +
          ∑ l, chudH T B k i l * (T * derivative (chudY T B a U j l) -
            ((a + j : ℕ) : ℚ[X]) * derivative T * chudY T B a U j l -
            ∑ m, B l m * chudY T B a U j m) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun l _ ↦ by ring

/-- **Iterate identity (E1).** For all `a`, `s` and `U : Fin n → ℚ[X]`,
`Ψ_{a,s}(U_i) = Σ_{j ≤ s} C(s,j) (H_{s-j} Y^{a,U}_j)_i`.
Proof: induction on `s` (with `a`, `U` fixed), substituting the recursions for `H` and `Y`; the
`B`-terms cancel, the `T'`-terms carry the coefficient `(s-j) + (a+j) - (a+s) = 0`, and Pascal's
rule closes the induction. -/
theorem chud_psi_eq_sum {n : ℕ} (T : ℚ[X]) (B : Matrix (Fin n) (Fin n) ℚ[X]) (a s : ℕ)
    (U : Fin n → ℚ[X]) (i : Fin n) :
    chudPsi T a s (U i) = ∑ j ∈ Finset.range (s + 1),
      (s.choose j : ℚ[X]) * (chudH T B (s - j) *ᵥ chudY T B a U j) i := by
  have key : ∀ s i, chudPsi T a s (U i) = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal s,
      (s.choose x.1 : ℚ[X]) * (chudH T B x.2 *ᵥ chudY T B a U x.1) i := by
    intro s
    induction s with
    | zero =>
      intro i
      simp
    | succ s ih =>
      intro i
      rw [chudPsi_succ, ih i, Finset.sum_antidiagonal_choose_succ_mul
        (fun j k ↦ (chudH T B k *ᵥ chudY T B a U j) i) s, derivative_sum, Finset.mul_sum,
        Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx' : x.1 + x.2 = s := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      have hstep := chud_psi_step T B a U x.2 x.1 i
      rw [hx'] at hstep
      have hsymm : s.choose x.2 = s.choose x.1 := by
        rw [← hx']
        exact (Nat.choose_symm_add).symm
      rw [derivative_mul, derivative_natCast, zero_mul, zero_add, hsymm]
      linear_combination (s.choose x.1 : ℚ[X]) * hstep
  rw [key, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

end Ising3D
