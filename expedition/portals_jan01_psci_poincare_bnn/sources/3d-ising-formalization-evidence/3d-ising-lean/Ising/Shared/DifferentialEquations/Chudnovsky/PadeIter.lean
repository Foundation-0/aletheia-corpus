import Ising.Shared.DifferentialEquations.Chudnovsky.Recursion

/-!
# Chudnovsky's theorem over `ℚ`: Padé iterates

Let `F` be a vector of power series with `T F' = B F` and let `(Q, P)` be a type-II Padé
approximant of order `K`. Then `(T^j Q^{(j)}, Y^{0,P}_j)` is a Padé approximant of order `K - j`
(`chud_pade_iterate`), and in the range `j (t + 1) < M` (`K = N + M`, degrees at most `N`) the
normalised iterate `Z_j = Y_j / j!` is the truncation of `T^j Q^{[j]} F` at degree `N + j t`
(`chud_pade_Z_trunc`), hence integral when `T`, `Q` and the coefficients of `F` below `K` are
(`chud_pade_Z_mem`).
-/

open Polynomial Matrix

namespace Ising3D

/-- If `X^(e+1)` divides a power series then `X^e` divides its derivative. -/
theorem chud_X_pow_dvd_derivative {g : PowerSeries ℚ} {e : ℕ}
    (h : (PowerSeries.X : PowerSeries ℚ) ^ (e + 1) ∣ g) :
    (PowerSeries.X : PowerSeries ℚ) ^ e ∣ PowerSeries.derivative g := by
  rw [PowerSeries.X_pow_dvd_iff] at h ⊢
  intro m hm
  rw [PowerSeries.coeff_derivative, h (m + 1) (by omega), zero_mul]

/-- `T (T^j)' = j T^j T'`. -/
theorem chud_mul_derivative_pow (T : ℚ[X]) (j : ℕ) :
    T * derivative (T ^ j) = (j : ℚ[X]) * T ^ j * derivative T := by
  cases j with
  | zero => simp
  | succ j =>
    rw [derivative_pow_succ, ← C_eq_natCast]
    push_cast
    ring

/-- One step of the Padé iteration: the remainders `R_j := T^j Q^{(j)} F - Y_j` satisfy the same
recursion as the `Y_j`. -/
theorem chud_pade_iterate_step {n : ℕ} (T : ℚ[X]) (B : Matrix (Fin n) (Fin n) ℚ[X])
    (F : Fin n → PowerSeries ℚ)
    (hode : ∀ i, T • PowerSeries.derivative (F i) = ∑ j, B i j • F j)
    (q : ℚ[X]) (Y : Fin n → ℚ[X]) (j : ℕ) (i : Fin n) :
    (T ^ (j + 1) * derivative q) • F i -
        ((T * derivative (Y i) - ((0 + j : ℕ) : ℚ[X]) * derivative T * Y i -
          ∑ k, B i k * Y k : ℚ[X]) : PowerSeries ℚ) =
      (T : PowerSeries ℚ) * PowerSeries.derivative ((T ^ j * q) • F i - (Y i : PowerSeries ℚ)) -
        ((j : ℚ[X]) : PowerSeries ℚ) * (derivative T : ℚ[X]) *
          ((T ^ j * q) • F i - (Y i : PowerSeries ℚ)) -
        ∑ k, (B i k : PowerSeries ℚ) * ((T ^ j * q) • F k - (Y k : PowerSeries ℚ)) := by
  have hode' : (T : PowerSeries ℚ) * PowerSeries.derivative (F i) =
      ∑ k, (B i k : PowerSeries ℚ) * F k := hode i
  have hpow := congrArg (Polynomial.coeToPowerSeries.ringHom (R := ℚ))
    (chud_mul_derivative_pow T j)
  simp only [map_mul, map_pow, Polynomial.coeToPowerSeries.ringHom_apply] at hpow
  have hcoe : ((T * derivative (Y i) - ((0 + j : ℕ) : ℚ[X]) * derivative T * Y i -
      ∑ k, B i k * Y k : ℚ[X]) : PowerSeries ℚ) =
      (T : PowerSeries ℚ) * PowerSeries.derivative (Y i : PowerSeries ℚ) -
        ((j : ℚ[X]) : PowerSeries ℚ) * (derivative T : ℚ[X]) * (Y i : PowerSeries ℚ) -
        ∑ k, (B i k : PowerSeries ℚ) * (Y k : PowerSeries ℚ) := by
    rw [PowerSeries.derivative_coe, zero_add]
    simp only [← Polynomial.coeToPowerSeries.ringHom_apply, map_sub, map_mul, map_sum]
  have hsum : ∑ k, (B i k : PowerSeries ℚ) * ((T ^ j * q) • F k - (Y k : PowerSeries ℚ)) =
      ((T ^ j * q : ℚ[X]) : PowerSeries ℚ) * ∑ k, (B i k : PowerSeries ℚ) * F k -
        ∑ k, (B i k : PowerSeries ℚ) * (Y k : PowerSeries ℚ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [chud_smul_eq_coe_mul]; ring
  have hd : PowerSeries.derivative ((T ^ j * q) • F i) =
      ((T ^ j * q : ℚ[X]) : PowerSeries ℚ) * PowerSeries.derivative (F i) +
        F i * (((T : PowerSeries ℚ) ^ j) * (derivative q : ℚ[X]) +
          ((derivative (T ^ j) : ℚ[X]) : PowerSeries ℚ) * (q : PowerSeries ℚ)) := by
    rw [chud_smul_eq_coe_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      PowerSeries.derivative_coe, derivative_mul]
    simp only [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_pow]
    ring
  rw [hcoe, hsum, map_sub, hd, chud_smul_eq_coe_mul, chud_smul_eq_coe_mul]
  simp only [Polynomial.coe_mul, Polynomial.coe_pow] at hpow ⊢
  linear_combination -((T : PowerSeries ℚ) ^ j * (q : PowerSeries ℚ)) * hode' -
    (F i * (q : PowerSeries ℚ)) * hpow

/-- **Padé iterates (A4 (i)).** If `T F_i' = Σ_j B_ij F_j` and `X^K ∣ Q F_i - P_i` for all `i`,
then `X^(K-j) ∣ T^j Q^{(j)} F_i - Y^{0,P}_{j,i}` for all `j` and all `i` (truncated subtraction:
the claim is empty for `j ≥ K`).
Proof: both `S_j := T^j Q^{(j)} F` and `Y_j` satisfy `S_{j+1} = T S_j' - j T' S_j - B S_j`, so
the difference `R_j` does too; `X^(e+1) ∣ g` implies `X^e ∣ g'`; induction on `j`. -/
theorem chud_pade_iterate {n : ℕ} (T : ℚ[X]) (B : Matrix (Fin n) (Fin n) ℚ[X])
    (F : Fin n → PowerSeries ℚ)
    (hode : ∀ i, T • PowerSeries.derivative (F i) = ∑ j, B i j • F j)
    (K : ℕ) (Q : ℚ[X]) (P : Fin n → ℚ[X]) (hP : ChudPade F K Q P) (j : ℕ) :
    ChudPade F (K - j) (T ^ j * (⇑derivative)^[j] Q) (chudY T B 0 P j) := by
  induction j with
  | zero => simpa using hP
  | succ j ih =>
    intro i
    rw [Function.iterate_succ_apply', chudY_succ_apply,
      chud_pade_iterate_step T B F hode ((⇑derivative)^[j] Q) (chudY T B 0 P j) j i]
    by_cases hjK : j < K
    · have hR : ∀ k, (PowerSeries.X : PowerSeries ℚ) ^ (K - (j + 1) + 1) ∣
          (T ^ j * (⇑derivative)^[j] Q) • F k - (chudY T B 0 P j k : PowerSeries ℚ) := by
        intro k
        have := ih k
        rwa [show K - j = K - (j + 1) + 1 by omega] at this
      have hR' : ∀ k, (PowerSeries.X : PowerSeries ℚ) ^ (K - (j + 1)) ∣
          (T ^ j * (⇑derivative)^[j] Q) • F k - (chudY T B 0 P j k : PowerSeries ℚ) :=
        fun k ↦ (pow_dvd_pow _ (Nat.le_succ _)).trans (hR k)
      exact dvd_sub (dvd_sub (Dvd.dvd.mul_left (chud_X_pow_dvd_derivative (hR i)) _)
        (Dvd.dvd.mul_left (hR' i) _)) (Finset.dvd_sum fun k _ ↦ Dvd.dvd.mul_left (hR' k) _)
    · rw [show K - (j + 1) = 0 by omega, pow_zero]
      exact one_dvd _

/-- **Truncation formula (A4 (ii)).** With degree bound `t` for `T` and `B`, `natDegree P_i ≤ N`
and Padé order `N + M`: for `j (t + 1) < M`, `Z_{j,i} = Y^{0,P}_{j,i} / j!` is the truncation of
`T^j Q^{[j]} F_i` to degree `≤ N + j t` (`Q^{[j]}` the Hasse derivative).
Proof: `chud_pade_iterate` divided by `j!` (`j! Q^{[j]} = Q^{(j)}`), `chudY_natDegree_le`, and
`N + j t < N + M - j`. -/
theorem chud_pade_Z_trunc {n : ℕ} (T : ℚ[X]) (B : Matrix (Fin n) (Fin n) ℚ[X]) (t : ℕ)
    (ht : T.natDegree ≤ t) (hBt : ∀ i j, (B i j).natDegree ≤ t) (F : Fin n → PowerSeries ℚ)
    (hode : ∀ i, T • PowerSeries.derivative (F i) = ∑ j, B i j • F j)
    (N M : ℕ) (Q : ℚ[X]) (P : Fin n → ℚ[X]) (hPN : ∀ i, (P i).natDegree ≤ N)
    (hP : ChudPade F (N + M) Q P) (j : ℕ) (hj : j * (t + 1) < M) (i : Fin n) :
    chudZ T B P j i = PowerSeries.trunc (N + j * t + 1) ((T ^ j * hasseDeriv j Q) • F i) := by
  rw [Nat.mul_succ] at hj
  have hit := (chudPade_iff_coeff _ _ _ _).mp
    (chud_pade_iterate T B F hode (N + M) Q P hP j) i
  have hfac : T ^ j * (⇑derivative)^[j] Q = (j.factorial : ℚ) • (T ^ j * hasseDeriv j Q) := by
    rw [← factorial_smul_hasseDeriv, LinearMap.smul_apply, Nat.cast_smul_eq_nsmul,
      mul_smul_comm]
  have hj0 : (j.factorial : ℚ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  ext k
  rw [PowerSeries.coeff_trunc]
  split_ifs with hk
  · have h1 := hit k (by omega)
    rw [hfac, smul_assoc, PowerSeries.coeff_smul] at h1
    rw [chudZ, AddMonoidAlgebra.coeff_smul_apply, ← h1, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hj0, one_mul]
  · rw [chudZ, AddMonoidAlgebra.coeff_smul_apply, coeff_eq_zero_of_natDegree_lt, smul_zero]
    exact lt_of_le_of_lt (chudY_natDegree_le T B ht hBt 0 P hPN j i) (by omega)

/-- **Integrality of `Z_j` (A4 (ii)).** If moreover `T` and `Q` are integral and the coefficients
of the `F_i` below `N + M` are integers, then `Z_{j,i}` is integral for `j (t + 1) < M`.
Proof: `chud_pade_Z_trunc`; the coefficients of index `≤ N + j t < N + M` of `T^j Q^{[j]} F_i`
are integer combinations of the coefficients of `F_i` below `N + M`. -/
theorem chud_pade_Z_mem {n : ℕ} (T : ℚ[X]) (hT : T ∈ chudIntPoly)
    (B : Matrix (Fin n) (Fin n) ℚ[X]) (t : ℕ)
    (ht : T.natDegree ≤ t) (hBt : ∀ i j, (B i j).natDegree ≤ t) (F : Fin n → PowerSeries ℚ)
    (hode : ∀ i, T • PowerSeries.derivative (F i) = ∑ j, B i j • F j)
    (N M : ℕ) (hF : ∀ i, ∀ k < N + M, ∃ z : ℤ, PowerSeries.coeff k (F i) = z)
    (Q : ℚ[X]) (hQ : Q ∈ chudIntPoly) (P : Fin n → ℚ[X]) (hPN : ∀ i, (P i).natDegree ≤ N)
    (hP : ChudPade F (N + M) Q P) (j : ℕ) (hj : j * (t + 1) < M) (i : Fin n) :
    chudZ T B P j i ∈ chudIntPoly := by
  rw [chud_pade_Z_trunc T B t ht hBt F hode N M Q P hPN hP j hj i, chudIntPoly_mem_iff]
  rw [Nat.mul_succ] at hj
  have hp : T ^ j * hasseDeriv j Q ∈ chudIntPoly :=
    Subring.mul_mem _ (Subring.pow_mem _ hT j) (chudIntPoly_hasseDeriv_mem j hQ)
  intro k
  rw [PowerSeries.coeff_trunc]
  split_ifs with hk
  · rw [chud_coeff_smul]
    have hmem : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k,
        (T ^ j * hasseDeriv j Q).coeff x.1 * PowerSeries.coeff x.2 (F i) ∈
          (Int.castRingHom ℚ).range := by
      refine Subring.sum_mem _ fun x hx ↦ Subring.mul_mem _ ?_ ?_
      · obtain ⟨z, hz⟩ := (chudIntPoly_mem_iff _).mp hp x.1
        exact ⟨z, by rw [hz, eq_intCast]⟩
      · have hx' := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
        obtain ⟨z, hz⟩ := hF i x.2 (by omega)
        exact ⟨z, by rw [hz, eq_intCast]⟩
    obtain ⟨z, hz⟩ := hmem
    exact ⟨z, by rw [← hz, eq_intCast]⟩
  · exact ⟨0, by simp⟩

end Ising3D
