import Ising.Shared.DifferentialEquations.Chudnovsky.PadeIter
import Ising.Shared.DifferentialEquations.Chudnovsky.L1

/-!
# Chudnovsky's theorem over `ℚ`: the size of the normalised Padé iterates

`chud_pade_Z_size`: `|Z_j|₁ ≤ |T|₁^j 2^N |Q|₁ Σ_{k < N + M} |coeff_k F_i|` in the range
`j (t + 1) < M`, from the truncation formula `chud_pade_Z_trunc` and the `ℓ¹` calculus.
-/

open Polynomial Matrix

namespace Ising3D

/-- Below degree `m ≤ K`, `p F` only depends on the truncation of `F` below degree `K`. -/
theorem chud_trunc_smul_eq (p : ℚ[X]) (F : PowerSeries ℚ) {m K : ℕ} (hmK : m ≤ K) :
    PowerSeries.trunc m (p • F) =
      PowerSeries.trunc m ((p * PowerSeries.trunc K F : ℚ[X]) : PowerSeries ℚ) := by
  ext k
  rw [PowerSeries.coeff_trunc, PowerSeries.coeff_trunc]
  split_ifs with hk
  · rw [chud_coeff_smul, Polynomial.coeff_coe, Polynomial.coeff_mul]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx' := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    have hx2 : x.2 < K := by omega
    rw [PowerSeries.coeff_trunc]
    simp only [hx2, ↓reduceIte]
  · rfl

/-- **Size of `Z_j` (A6 applied to A4 (ii)).** In the situation of `chud_pade_Z_trunc`, with
`natDegree Q ≤ N`: `|Z_{j,i}|₁ ≤ |T|₁^j · 2^N · |Q|₁ · Σ_{k < N + M} |coeff_k F_i|`. -/
theorem chud_pade_Z_size {n : ℕ} (T : ℚ[X]) (B : Matrix (Fin n) (Fin n) ℚ[X]) (t : ℕ)
    (ht : T.natDegree ≤ t) (hBt : ∀ i j, (B i j).natDegree ≤ t) (F : Fin n → PowerSeries ℚ)
    (hode : ∀ i, T • PowerSeries.derivative (F i) = ∑ j, B i j • F j)
    (N M : ℕ) (Q : ℚ[X]) (hQN : Q.natDegree ≤ N) (P : Fin n → ℚ[X])
    (hPN : ∀ i, (P i).natDegree ≤ N) (hP : ChudPade F (N + M) Q P) (j : ℕ)
    (hj : j * (t + 1) < M) (i : Fin n) :
    chudL1 (chudZ T B P j i) ≤ chudL1 T ^ j * 2 ^ N * chudL1 Q *
      ∑ k ∈ Finset.range (N + M), |PowerSeries.coeff k (F i)| := by
  have hm : N + j * t + 1 ≤ N + M := by
    rw [Nat.mul_succ] at hj
    omega
  rw [chud_pade_Z_trunc T B t ht hBt F hode N M Q P hPN hP j hj i, chud_trunc_smul_eq _ _ hm]
  calc chudL1 (PowerSeries.trunc (N + j * t + 1)
        ((T ^ j * hasseDeriv j Q * PowerSeries.trunc (N + M) (F i) : ℚ[X]) : PowerSeries ℚ))
      ≤ chudL1 (T ^ j * hasseDeriv j Q * PowerSeries.trunc (N + M) (F i)) :=
        chudL1_trunc_coe_le _ _
    _ ≤ chudL1 (T ^ j * hasseDeriv j Q) * chudL1 (PowerSeries.trunc (N + M) (F i)) :=
        chudL1_mul_le _ _
    _ ≤ (chudL1 T ^ j * (2 ^ N * chudL1 Q)) *
          ∑ k ∈ Finset.range (N + M), |PowerSeries.coeff k (F i)| := by
        rw [chudL1_trunc]
        refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        refine (chudL1_mul_le _ _).trans (mul_le_mul (chudL1_pow_le _ _) ?_ (chudL1_nonneg _)
          (pow_nonneg (chudL1_nonneg _) _))
        refine (chudL1_hasseDeriv_le j Q).trans
          (mul_le_mul_of_nonneg_right ?_ (chudL1_nonneg _))
        exact pow_le_pow_right₀ (by norm_num) hQN
    _ = chudL1 T ^ j * 2 ^ N * chudL1 Q *
          ∑ k ∈ Finset.range (N + M), |PowerSeries.coeff k (F i)| := by ring

end Ising3D
