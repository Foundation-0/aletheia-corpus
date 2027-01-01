import Ising.PaperII.Cubic.Coefficients.Shell
import Ising.PaperII.Cubic.Coefficients.Box
import Ising.PaperII.Cubic.Coefficients.Newton
import Ising.PaperII.Cubic.Coefficients.Partition

/-!
# The finite determinant formula for the energy (stage AG, Theorem 7.5 and tex 1667-1704)

`manuscript/cubic_ising_ams.tex`, tex 1630-1704 (`bulk:finite-coefficient`,
`bulk:finite-scalar`).

* `cubAG_logP_eq_expand`: `log P_m(z) = (log A_m)(z²)`, so `[z^{2n}] log P_m = [uⁿ] log A_m`.
* `cubAG_h_eq_shell_log`: `h_{2n-1} = 2 Σ_{m ∈ 𝒮_n} β_n(m) n [uⁿ] log A_m(u)` (shell formula and
  `H₃ = F₃'`).
* `cubAG_h_det`: `h_{2n-1} = 2 (-1)^{n-1} Σ_{m ∈ 𝒮_n} β_n(m) det 𝒩_n(A₁(m), …, A_n(m))`
  (eq. `bulk:finite-coefficient-eq`), and `cubAG_h_even_int`: `h_{2n-1}` is an even integer.
* `cubAG_h_partition`: `h_{2n-1} = 2 Σ_{m ∈ 𝒮_n} β_n(m) 𝒬_n(A₁(m), …, A_n(m))`
  (eq. `bulk:finite-scalar`).
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open Finset

/-- `P_m(z) = A_m(z²)` as power series, `A_m(u) = 1 + Σ_{j ≥ 1} A_j(m) u^j`. -/
theorem cubAG_coe_Pm_eq_expand (m : Fin 3 → ℕ) :
    ((((cubAG_Pm m).map (Int.castRingHom ℚ)) : Polynomial ℚ) : PowerSeries ℚ) =
      PowerSeries.expand 2 two_ne_zero (cubAG_Au m) := by
  ext k
  rw [Polynomial.coeff_coe, cubAG_coeff_Pm, PowerSeries.coeff_expand]
  split_ifs
  · rw [cubAG_Au, cubAG_Aser, PowerSeries.coeff_mk]
    split_ifs with h0
    · rw [h0, cubAG_A_zero]
    · rfl
  · rfl

/-- `A_m(u)` has constant term `1`. -/
theorem cubAG_constantCoeff_Au (m : Fin 3 → ℕ) : PowerSeries.constantCoeff (cubAG_Au m) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, cubAG_Au, cubAG_Aser, PowerSeries.coeff_mk]
  simp only [↓reduceIte]

/-- `log P_m(z) = (log A_m)(z²)`: the logarithm commutes with the expansion `u = z²`. -/
theorem cubAG_logP_eq_expand (m : Fin 3 → ℕ) :
    cubAG_logP m =
      PowerSeries.expand 2 two_ne_zero ((PowerSeries.log ℚ).subst (cubAG_Au m - 1)) := by
  have hf : PowerSeries.HasSubst (cubAG_Au m - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by
      rw [map_sub, cubAG_constantCoeff_Au, map_one, sub_self])
  have h := PowerSeries.expand_subst 2 two_ne_zero hf (PowerSeries.log ℚ)
  rw [map_sub, map_one] at h
  rw [cubAG_logP, cubAG_coe_Pm_eq_expand]
  exact h.symm

/-- `[z^{2n}] log P_m(z) = [uⁿ] log A_m(u)`. -/
theorem cubAG_coeff_logP_two_mul (m : Fin 3 → ℕ) (n : ℕ) :
    PowerSeries.coeff (2 * n) (cubAG_logP m) =
      PowerSeries.coeff n ((PowerSeries.log ℚ).subst (cubAG_Au m - 1)) := by
  rw [cubAG_logP_eq_expand, PowerSeries.coeff_expand_mul]

/-- `h_{2n-1} = 2 Σ_{m ∈ 𝒮_n} β_n(m) · n [uⁿ] log A_m(u)` for `n ≥ 1` (proof of Theorem 7.5,
tex 1650-1660). -/
theorem cubAG_h_eq_shell_log (n : ℕ) (hn : 1 ≤ n) :
    cubAB_h (2 * n - 1) = 2 * ∑ m ∈ cubAG_shell n, (cubAG_beta n m : ℚ) *
      ((n : ℚ) * PowerSeries.coeff n ((PowerSeries.log ℚ).subst (cubAG_Au m - 1))) := by
  rw [cubAB_h_eq, show 2 * n - 1 + 1 = 2 * n by omega, cubAG_coeff_F3_shell n (by omega)]
  simp only [cubAG_coeff_logP_two_mul]
  rw [show ((2 * n - 1 : ℕ) : ℚ) + 1 = 2 * (n : ℚ) by
    rw [Nat.cast_sub (by omega)]; push_cast; ring, mul_sum, mul_sum]
  refine sum_congr rfl fun m _ ↦ ?_
  ring

/-- **Finite determinant formula** (Theorem 7.5, eq. `bulk:finite-coefficient-eq`, tex 1630-1641):
for `n ≥ 1`, `h_{2n-1} = 2 (-1)^{n-1} Σ_{m ∈ 𝒮_n} β_n(m) det 𝒩_n(A₁(m), …, A_n(m))`. -/
theorem cubAG_h_det (n : ℕ) (hn : 1 ≤ n) :
    cubAB_h (2 * n - 1) = 2 * (-1) ^ (n - 1) *
      ∑ m ∈ cubAG_shell n, (cubAG_beta n m : ℚ) * (cubAG_newtonMat n (cubAG_A m)).det := by
  rw [cubAG_h_eq_shell_log n hn, mul_assoc]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [cubAG_Au, cubAG_newton n hn (cubAG_A m)]
  ring

/-- The Newton matrix commutes with ring homomorphisms applied entrywise. -/
theorem cubAG_newtonMat_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ)
    (a : ℕ → R) : (cubAG_newtonMat n a).map f = cubAG_newtonMat n (fun j ↦ f (a j)) := by
  ext i j
  simp only [Matrix.map_apply, cubAG_newtonMat, Matrix.of_apply, cubAG_seqExt]
  split_ifs <;> simp

/-- `det 𝒩_n(A₁(m), …, A_n(m))` is an integer. -/
theorem cubAG_det_newtonMat_A_int (n : ℕ) (m : Fin 3 → ℕ) :
    ∃ d : ℤ, (cubAG_newtonMat n (cubAG_A m)).det = d := by
  choose N hN using cubAG_A_nat m
  refine ⟨(cubAG_newtonMat n fun j ↦ ((N j : ℕ) : ℤ)).det, ?_⟩
  have h1 : cubAG_A m = fun j ↦ Int.castRingHom ℚ ((N j : ℕ) : ℤ) := by
    funext j
    rw [hN j]
    simp
  rw [h1, ← cubAG_newtonMat_map]
  exact (RingHom.map_det (Int.castRingHom ℚ) _).symm

/-- **Integrality** (Theorem 7.5, tex 1641-1643): `h_{2n-1}` is an even integer for `n ≥ 1`. -/
theorem cubAG_h_even_int (n : ℕ) (hn : 1 ≤ n) : ∃ k : ℤ, cubAB_h (2 * n - 1) = 2 * k := by
  choose d hd using fun m ↦ cubAG_det_newtonMat_A_int n m
  refine ⟨(-1) ^ (n - 1) * ∑ m ∈ cubAG_shell n, cubAG_beta n m * d m, ?_⟩
  rw [cubAG_h_det n hn]
  push_cast
  simp only [hd]
  ring

/-- **Finite scalar formula** (eq. `bulk:finite-scalar`, tex 1696-1704): for `n ≥ 1`,
`h_{2n-1} = 2 Σ_{m ∈ 𝒮_n} β_n(m) 𝒬_n(A₁(m), …, A_n(m))`. -/
theorem cubAG_h_partition (n : ℕ) (hn : 1 ≤ n) :
    cubAB_h (2 * n - 1) =
      2 * ∑ m ∈ cubAG_shell n, (cubAG_beta n m : ℚ) * cubAG_Q n (cubAG_A m) := by
  rw [cubAG_h_eq_shell_log n hn]
  congr 1
  refine sum_congr rfl fun m _ ↦ ?_
  rw [cubAG_Q_eq_coeff_log n hn]
  rfl

end

end Ising3D
