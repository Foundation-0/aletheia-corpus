import Ising.PaperII.Moments.Tori.Weak
import Ising.PaperII.Moments.Tori.Fold

/-!
# Stage ExAH: the fold product (ons:fold-product)

Tex 3910-3916 of `manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex`:
"For even `L`, write `s = t/(1+t)²`. Any reciprocal polynomial of degree at most `N_L` has an
expansion in the basis `t^j (1+t)^{N_L - 2j}`. Thus `Q_L^mag/(1+t)^{N_L}` is a polynomial
`W_L(y, s)` in `s`, with constant term one. By pairing inverse zeros for real `y` (the root
`-1`, if present, has even multiplicity), `W_L(y, s) = Π_{j=1}^{N_L/2} (1 - 4 λ_{L,j} s)`, where
each conjugate pair contributes one folded value `λ_{L,j}`."

* `exAH_W_spec` (every `L ≥ 1`): `W_L ∈ (ℤ[y])[s]` has degree at most `N_L/2` in `s`, constant
  term one, and `Q_L^mag = Σ_j [s^j] W_L · t^j (1+t)^{N_L - 2j}`, that is
  `Q_L^mag = (1+t)^{N_L} W_L(y, t/(1+t)²)`.
* `exAH_fold_product` (even `L`, `K ≥ 0`, i.e. `0 < y ≤ 1`): there are `N_L/2` numbers
  `λ_{L,j} ∈ [0, 1]` with `W_L(y, s) = Π_j (1 - 4 λ_{L,j} s)`,
  `Q_L^mag(y, t) = Π_j ((1+t)² - 4 λ_{L,j} t)`, and the folded zeros `cos²(θ_{L,j}/2)` are the
  `λ_{L,j}`, each twice.
* `exAH_fold_power_sum`: `Σ_j (4 λ_{L,j})^n = N_L C_n(y)` for `n ≥ 1`, `L ≥ 2n` ("by
  (ons:fold-product) this coefficient is `Σ_j (4 λ_{L,j})^n = N_L C_n(y)` for large `L`").

The divisibility `(1 - y)^k ∣ [s^k] W_L` of the same paragraph (the pole-order argument) is not
formalised in this stage: the divisibility of `C_n` by `(1 - y)^n` is proved by stage ExAE along
another route.
-/

open Polynomial

set_option autoImplicit false

namespace Ising3D

noncomputable section

/-- **The polynomial `W_L`.** For every `L ≥ 1`, `W_L` has degree at most `N_L/2` in `s`,
constant term one, and `Q_L^mag = Σ_{j ≤ N_L/2} [s^j] W_L · t^j (1 + t)^{N_L - 2j}`, i.e.
`Q_L^mag / (1 + t)^{N_L} = W_L(y, s)` with `s = t/(1 + t)²`. -/
theorem exAH_W_spec (L : ℕ) [NeZero L] :
    (exAH_W L).natDegree ≤ L ^ 3 / 2 ∧ (exAH_W L).coeff 0 = 1 ∧
      exAH_Q L = ∑ j ∈ Finset.range (L ^ 3 / 2 + 1),
        C ((exAH_W L).coeff j) * X ^ j * (1 + X) ^ (L ^ 3 - 2 * j) := by
  have h := exAH_recW_spec (L ^ 3) (exAH_Q L) (exAH_Q_natDegree L).le (exAH_Q_reflect L)
  rw [exAH_Q_coeff_zero] at h
  exact ⟨h.1, h.2.1, h.2.2.symm⟩

/-- **The fold product (ons:fold-product).** For even `L` and `K ≥ 0` (`0 < y = e^{-4K} ≤ 1`)
there are `N_L/2` numbers `λ_{L,j} ∈ [0, 1]` such that `W_L(y, s) = Π_j (1 - 4 λ_{L,j} s)`,
`Q_L^mag(y, t) = Π_j ((1 + t)² - 4 λ_{L,j} t)`, and the multiset of the folded zeros
`cos²(θ_{L,j}/2)` consists of the `λ_{L,j}`, each taken twice (each conjugate pair contributes
one folded value; the root `-1` has even multiplicity). -/
theorem exAH_fold_product (L : ℕ) [NeZero L] (hL : Even L) (K : ℝ) (hK : 0 ≤ K) :
    ∃ Λ : Multiset ℝ, Multiset.card Λ = L ^ 3 / 2 ∧ (∀ l ∈ Λ, 0 ≤ l ∧ l ≤ 1) ∧
      (exAH_W L).map (eval₂RingHom (Int.castRingHom ℝ) (exAE_y K)) =
        (Λ.map fun l ↦ (1 - C (4 * l) * X : ℝ[X])).prod ∧
      exAH_QR L K = (Λ.map fun l ↦ ((1 + X) ^ 2 - C (4 * l) * X : ℝ[X])).prod ∧
      (exAH_zeros L K).map exAH_fold = Λ + Λ := by
  have hmonic := exAH_QR_monic L K
  have hdeg := exAH_QR_natDegree L K
  have hLY := exAH_QR_isLeeYangPoly L K hK
  have hcirc : ∀ z : ℂ, aeval z (exAH_QR L K) = 0 → ‖z‖ = 1 := fun z hz ↦
    exAH_zeros_norm L K hK z (by
      rw [exAH_zeros, mem_aroots]
      exact ⟨hmonic.ne_zero, hz⟩)
  have h1 : (exAH_QR L K).eval 1 ≠ 0 :=
    (anisoBS_poly_eval_pos_of_isLeeYangPoly hLY zero_le_one).ne'
  obtain ⟨Λ, hcard, hΛ, hP, hroots⟩ := exAH_pair_factor (exAH_QR L K) hmonic hcirc h1
  have heven : L ^ 3 % 2 = 0 := Nat.even_iff.1 (hL.pow_of_ne_zero (by norm_num))
  rw [hdeg, heven] at hcard hroots
  rw [hdeg, heven, pow_zero, one_mul] at hP
  rw [Multiset.replicate_zero, zero_add] at hroots
  have hcard2 : 2 * Multiset.card Λ = L ^ 3 := by omega
  refine ⟨Λ, by omega, hΛ, ?_, hP, hroots⟩
  have hspec := exAH_recW_spec (L ^ 3) (exAH_QR L K) hdeg.le hLY.2.2.2.1
  have hW : (exAH_W L).map (eval₂RingHom (Int.castRingHom ℝ) (exAE_y K)) =
      exAH_recW (L ^ 3) (exAH_QR L K) := by
    rw [exAH_W, exAH_QR, exAH_recW_map]
  rw [hW]
  refine exAH_recSum_injective (L ^ 3) _ _ hspec.1 ?_ ?_
  · exact (exAH_fd_natDegree_prod_le Λ).trans (by omega)
  · rw [hspec.2.2]
    conv_rhs => rw [← hcard2, exAH_recSum_prod]
    exact hP

/-- **Power sums of the folded values.** For `K ≥ 0`, `n ≥ 1` and `L ≥ 2n`, if the folded zeros
are the numbers `λ_{L,j}`, each twice, then `Σ_j (4 λ_{L,j})^n = N_L C_n(y)`, `y = e^{-4K}`. -/
theorem exAH_fold_power_sum (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) (Λ : Multiset ℝ)
    (hΛ : (exAH_zeros L K).map exAH_fold = Λ + Λ) (n : ℕ) (hn : 1 ≤ n) (hL : 2 * n ≤ L) :
    (Λ.map fun l ↦ (4 * l) ^ n).sum = (L : ℝ) ^ 3 * aeval (exAE_y K) (exAE_C n) := by
  have h1 := exAH_moment_poly L K hK n hn hL
  have h2 : ((exAH_zeros L K).map fun ζ ↦ exAH_fold ζ ^ n).sum =
      2 * (Λ.map fun l ↦ l ^ n).sum := by
    have h3 : ((exAH_zeros L K).map fun ζ ↦ exAH_fold ζ ^ n) =
        ((exAH_zeros L K).map exAH_fold).map fun l ↦ l ^ n := by
      rw [Multiset.map_map]
      rfl
    rw [h3, hΛ, Multiset.map_add, Multiset.sum_add]
    ring
  have h4 : (Λ.map fun l ↦ (4 * l) ^ n).sum = (4 : ℝ) ^ n * (Λ.map fun l ↦ l ^ n).sum := by
    rw [← Multiset.sum_map_mul_left]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun l _ ↦ ?_)
    rw [mul_pow]
  have hL0 : (L : ℝ) ^ 3 ≠ 0 := pow_ne_zero 3 (Nat.cast_ne_zero.2 (NeZero.ne L))
  rw [exAH_integral_nuL, h2] at h1
  rw [h4]
  have h5 : (4 : ℝ) ^ n * (Λ.map fun l ↦ l ^ n).sum / (L : ℝ) ^ 3 =
      aeval (exAE_y K) (exAE_C n) := by
    have h6 : (4 : ℝ) ^ n * (2 * (Λ.map fun l ↦ l ^ n).sum / (L : ℝ) ^ 3) =
        2 * ((4 : ℝ) ^ n * (Λ.map fun l ↦ l ^ n).sum / (L : ℝ) ^ 3) := by ring
    rw [h6] at h1
    linarith
  rw [div_eq_iff hL0] at h5
  linarith

end

end Ising3D
