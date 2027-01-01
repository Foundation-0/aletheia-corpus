import Ising.PaperII.Results.Definitions.Identification
import Ising.PaperII.Results.Pressure.FieldSeriesAndRemainder
import Ising.PaperII.Pressure.Uniqueness.Torus
import Ising.PaperII.Pressure.Analyticity.Layers

set_option autoImplicit false

/-!
# Proved laws that check the order-34 coefficient rows

Three facts about the moment polynomials that any computed row `G_m`, `B_n` must satisfy, so that
every row of a large computation can be validated at no cost (research note of 17 December on the
order-34 pipeline of the hand-off repository, lemma L5 and lemma L2(a)):

* `|G_m(y)| ≤ 1` for `0 < y ≤ 1` (the zeros of `Q_V` lie on the unit circle);
* the moments `m_n(y) = 2 ξ₀^n B_n(y)` form a Hausdorff moment sequence on `[0, 1]`
  (with `m_0 = 1`): all iterated differences are nonnegative;
* the low-temperature valuation: `[y^k] G_n = 0` whenever `k³ < 27 n²`
  (the isoperimetric inequality of the cubic lattice).

The definitions are those of the Paper II challenge (`P2CHDefs`, namespace `IsingGalois`).
-/

open Polynomial Filter Topology MeasureTheory

noncomputable section

namespace IsingGalois

/-- **L5.** For `0 < y ≤ 1` and `m ≥ 1`, `|G_m(y)| ≤ 1`. -/
theorem numLaw_abs_G_le_one (m : ℕ) (hm : 1 ≤ m) (y : ℝ) (hy0 : 0 < y) (hy1 : y ≤ 1) :
    |aeval y (G m)| ≤ 1 := by
  have hK := Ising3D.p2F_K_nonneg y ⟨hy0, hy1⟩
  have h1 := Ising3D.p2D_powerSum_norm_le (2 * m + 1) hK m
  rw [Ising3D.p2D_powerSum_eq (2 * m + 1) hK m hm (by omega), Complex.norm_real, Real.norm_eq_abs,
    Ising3D.p2F_y_K y hy0] at h1
  have he : aeval y (G m) = aeval y (Ising3D.exAE_q m) := by
    rw [ch_G_eq m hm, ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap]
  rw [he]
  exact h1

/-- **Hausdorff positivity.** For `0 < y ≤ 1`, with `m_0 = 1`, every iterated difference of the
moment sequence is nonnegative: `Σ_{j ≤ k} (-1)^j binom(k, j) m_{n+j}(y) ≥ 0`. -/
theorem numLaw_hausdorff (y : ℝ) (hy0 : 0 < y) (hy1 : y ≤ 1) (n k : ℕ) :
    0 ≤ ∑ j ∈ Finset.range (k + 1),
      (-1 : ℝ) ^ j * (k.choose j : ℝ) * (if n + j = 0 then 1 else moment (n + j) y) := by
  obtain ⟨-, ν, hP, hS, -, hM, -⟩ := lee_yang_moments y hy0 hy1
  have hae : ∀ᵐ x ∂ν, x ∈ Set.Icc (0 : ℝ) 1 := ae_iff.2 hS
  have hint : ∀ p : ℕ, Integrable (fun x : ℝ ↦ x ^ p) ν := fun p ↦
    Integrable.of_bound (continuous_pow p).aestronglyMeasurable 1 (hae.mono fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_one₀ (abs_nonneg x) (abs_le.2 ⟨by linarith [hx.1], hx.2⟩))
  have hmom : ∀ p : ℕ, (if p = 0 then 1 else moment p y) = ∫ x, x ^ p ∂ν := by
    intro p
    split_ifs with hp
    · simp [hp]
    · exact (hM p (Nat.one_le_iff_ne_zero.2 hp)).symm
  have hsum : ∑ j ∈ Finset.range (k + 1),
      (-1 : ℝ) ^ j * (k.choose j : ℝ) * (if n + j = 0 then 1 else moment (n + j) y) =
        ∫ x, x ^ n * (1 - x) ^ k ∂ν := by
    simp_rw [hmom, ← integral_const_mul]
    rw [← integral_finsetSum _ fun j _ ↦ (hint (n + j)).const_mul _]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only
    rw [sub_eq_neg_add, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [one_pow, neg_pow, pow_add]
    ring
  rw [hsum]
  refine integral_nonneg_of_ae (hae.mono fun x hx ↦ ?_)
  have h1 : 0 ≤ 1 - x := by linarith [hx.2]
  exact mul_nonneg (pow_nonneg hx.1 n) (pow_nonneg h1 k)

/-- **L2(a), the low-temperature valuation.** For `n ≥ 1`, `[y^k] G_n = 0` whenever `k³ < 27 n²`;
so the `y`-valuation of `G_n` is at least `⌈(27 n²)^{1/3}⌉`. -/
theorem numLaw_G_coeff_eq_zero (n : ℕ) (hn : 1 ≤ n) (k : ℕ) (hk : k ^ 3 < 27 * n ^ 2) :
    (G n).coeff k = 0 := by
  rw [ch_G_eq n hn, Polynomial.coeff_map, eq_intCast, Int.cast_eq_zero]
  by_contra h
  have hc := Ising3D.p2M_coeff_freeEnergy_q n k hn
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hne : MvPowerSeries.coeff (Ising3D.lowT_mono n k) Ising3D.isoFld_freeEnergy ≠ 0 := by
    rw [hc, neg_ne_zero]
    exact div_ne_zero (Int.cast_ne_zero.2 h) hn0
  have h2 := (Ising3D.isoFld_coeff_law.1 n k hne).2
  omega

end IsingGalois
