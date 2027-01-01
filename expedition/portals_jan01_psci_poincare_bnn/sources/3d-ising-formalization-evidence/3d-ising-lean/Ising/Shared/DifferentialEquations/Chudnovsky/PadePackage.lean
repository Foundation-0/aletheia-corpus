import Ising.Shared.DifferentialEquations.Chudnovsky.PadeSize
import Ising.Shared.DifferentialEquations.Chudnovsky.Siegel

/-!
# Chudnovsky's theorem over `ℚ`: the Padé package

`chud_pade_package`: for a system `T f' = B f` with G-bounds, and parameters `N`, `M` with
`M ≥ 2`, `2 n M ≤ N`, there is a Padé approximant `(Q, P)` of `f` of order `N + M` with
`Q ≠ 0`, `natDegree Q ≤ N`, whose normalised iterates `Z_h` are integral and explicitly bounded
in the range `h (t + 1) < M`. Assembled from the Siegel step, the integrality of the iterates
and their size bound, applied to `F := d f` with `d` the common denominator of the coefficients
of `f` below `N + M`.
-/

open Polynomial Matrix

namespace Ising3D

/-- **Padé package (A10, first half).** Let `T` be integral, `natDegree T ≤ t`,
`natDegree B_ij ≤ t`, `T f' = B f`, and let `f` satisfy the G-bounds with constant `C`. For
`M ≥ 2` and `2 n M ≤ N` there are `Q ≠ 0` with `natDegree Q ≤ N` and `P` with
`X^(N+M) ∣ Q f_i - P_i` such that for all `h` with `h (t + 1) < M` and all `i`, `Z_{h,i}` is
integral and `|Z_{h,i}|₁ ≤ |T|₁^h · 2^N · ((N+1)² C^(2(N+M))) · ((N+M) C^(2(N+M)))`. -/
theorem chud_pade_package {n : ℕ} (hn : 0 < n) (T : ℚ[X]) (hT : T ∈ chudIntPoly)
    (B : Matrix (Fin n) (Fin n) ℚ[X]) (t : ℕ) (ht : T.natDegree ≤ t)
    (hBt : ∀ i j, (B i j).natDegree ≤ t) (f : Fin n → PowerSeries ℚ)
    (hode : ∀ i, T • PowerSeries.derivative (f i) = ∑ j, B i j • f j)
    (C : ℝ) (hG : ChudGVec f C) (N M : ℕ) (hM : 2 ≤ M) (hNM : 2 * n * M ≤ N) :
    ∃ (Q : ℚ[X]) (P : Fin n → ℚ[X]), Q ≠ 0 ∧ Q.natDegree ≤ N ∧ ChudPade f (N + M) Q P ∧
      ∀ h, h * (t + 1) < M → ∀ i, chudZ T B P h i ∈ chudIntPoly ∧
        ((chudL1 (chudZ T B P h i) : ℚ) : ℝ) ≤ ((chudL1 T : ℚ) : ℝ) ^ h * 2 ^ N *
          ((N + 1) ^ 2 * C ^ (2 * (N + M))) * ((N + M) * C ^ (2 * (N + M))) := by
  obtain ⟨hC1, hsize, hden⟩ := hG
  obtain ⟨d, hd0, hdC, hdint⟩ := hden (N + M - 1)
  have hK : N + M - 1 + 1 = N + M := by omega
  rw [hK] at hdC
  have hd0' : (d : ℚ) ≠ 0 := by exact_mod_cast hd0.ne'
  have hC0 : (0 : ℝ) ≤ C := le_trans zero_le_one hC1
  set F : Fin n → PowerSeries ℚ := fun i ↦ (d : ℚ) • f i with hF
  have hcoeffF : ∀ i k, PowerSeries.coeff k (F i) = (d : ℚ) * PowerSeries.coeff k (f i) :=
    fun i k ↦ by simp [hF]
  have hodeF : ∀ i, T • PowerSeries.derivative (F i) = ∑ j, B i j • F j := by
    intro i
    have h1 : PowerSeries.derivative (F i) = (d : ℚ) • PowerSeries.derivative (f i) :=
      Derivation.map_smul _ _ _
    rw [h1, smul_comm, hode i, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ (smul_comm _ _ _).symm
  have hFint : ∀ i, ∀ k < N + M, ∃ z : ℤ, PowerSeries.coeff k (F i) = z := fun i k hk ↦ by
    rw [hcoeffF]
    exact hdint i k (by omega)
  have hA : (1 : ℝ) ≤ C ^ (2 * (N + M)) := one_le_pow₀ hC1
  have hFA : ∀ i, ∀ k < N + M,
      |((PowerSeries.coeff k (F i) : ℚ) : ℝ)| ≤ C ^ (2 * (N + M)) := by
    intro i k hk
    rw [hcoeffF, Rat.cast_mul, abs_mul, Rat.cast_natCast, Nat.abs_cast, two_mul, pow_add]
    exact mul_le_mul hdC ((hsize i k).trans (pow_le_pow_right₀ hC1 (by omega))) (abs_nonneg _)
      (pow_nonneg hC0 _)
  obtain ⟨Q₀, hQ₀int, hQ₀0, hQ₀N, hQ₀c, P, hPN, hPade⟩ :=
    chud_siegel hn F N M hM hNM hFint _ hA hFA
  refine ⟨(d : ℚ) • Q₀, P, smul_ne_zero hd0' hQ₀0, (natDegree_smul_le _ _).trans hQ₀N, ?_, ?_⟩
  · intro i
    have h1 : ((d : ℚ) • Q₀) • f i = Q₀ • F i := by
      rw [smul_assoc]
      exact (smul_comm _ _ _).symm
    rw [h1]
    exact hPade i
  · intro h hh i
    refine ⟨chud_pade_Z_mem T hT B t ht hBt F hodeF N M hFint Q₀ hQ₀int P hPN hPade h hh i, ?_⟩
    have h1 := chud_pade_Z_size T B t ht hBt F hodeF N M Q₀ hQ₀N P hPN hPade h hh i
    have h2 : ((chudL1 Q₀ : ℚ) : ℝ) ≤ (N + 1) ^ 2 * C ^ (2 * (N + M)) := by
      rw [chudL1_eq_sum_range (Nat.lt_succ_of_le hQ₀N)]
      push_cast
      calc ∑ k ∈ Finset.range (N + 1), |((Q₀.coeff k : ℚ) : ℝ)|
          ≤ ∑ _k ∈ Finset.range (N + 1), ((N + 1) * C ^ (2 * (N + M))) :=
            Finset.sum_le_sum fun k _ ↦ hQ₀c k
        _ = (N + 1) ^ 2 * C ^ (2 * (N + M)) := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            push_cast
            ring
    have h3 : ((∑ k ∈ Finset.range (N + M), |PowerSeries.coeff k (F i)| : ℚ) : ℝ) ≤
        (N + M) * C ^ (2 * (N + M)) := by
      push_cast
      calc ∑ k ∈ Finset.range (N + M), |((PowerSeries.coeff k (F i) : ℚ) : ℝ)|
          ≤ ∑ _k ∈ Finset.range (N + M), C ^ (2 * (N + M)) :=
            Finset.sum_le_sum fun k hk ↦ hFA i k (Finset.mem_range.mp hk)
        _ = (N + M) * C ^ (2 * (N + M)) := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            push_cast
            ring
    have hτ : (0 : ℝ) ≤ ((chudL1 T : ℚ) : ℝ) ^ h * 2 ^ N :=
      mul_nonneg (pow_nonneg (by exact_mod_cast chudL1_nonneg T) _) (by positivity)
    calc ((chudL1 (chudZ T B P h i) : ℚ) : ℝ)
        ≤ ((chudL1 T ^ h * 2 ^ N * chudL1 Q₀ *
            ∑ k ∈ Finset.range (N + M), |PowerSeries.coeff k (F i)| : ℚ) : ℝ) := by
          exact_mod_cast h1
      _ = ((chudL1 T : ℚ) : ℝ) ^ h * 2 ^ N * ((chudL1 Q₀ : ℚ) : ℝ) *
            ((∑ k ∈ Finset.range (N + M), |PowerSeries.coeff k (F i)| : ℚ) : ℝ) := by
          push_cast
          ring
      _ ≤ ((chudL1 T : ℚ) : ℝ) ^ h * 2 ^ N * ((N + 1) ^ 2 * C ^ (2 * (N + M))) *
            ((N + M) * C ^ (2 * (N + M))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h2 hτ) h3
            (by exact_mod_cast Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
            (mul_nonneg hτ (by positivity))

end Ising3D
