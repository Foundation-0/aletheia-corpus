import Ising.Shared.Anisotropic.Domain.StabBox
import Ising.Shared.Strips.Slices.SlicePole

/-!
# Transverse stabilisation (manuscript Lemma `aniso:rationality`)

Let `Λ_{L,M}(x, y, z) = log λ_{L,M}` be the logarithm of the limiting strip ratio
`stripRatio L M` (the formal eigenvalue of the transfer matrix of the open `L × M` transverse
section on the branch of the empty state; `Λ_{0,M} = Λ_{L,0} = 0`), and let
`R_{j,k}(q) = slice htFreeEnergy j k` be the coefficient of `u^j v^k` in the reduced free
energy `f(q, u, v)`.

**Locked statement** (`combT_transverse_stabilization`). For `L ≥ j + 1` and `M ≥ k + 1`,
`R_{j,k}(q) = [y^{2j} z^{2k}] (Λ_{L,M} - Λ_{L-1,M} - Λ_{L,M-1} + Λ_{L-1,M-1})` (with
`q = x²`), and the same four-box difference of the coefficients of `log λ` of the per-bond strips
(`bondDirSum`, rational functions of `q`) is a rational function whose expansion at `q = 0` is
`R_{j,k}`: the identity holds in `ℚ(q)`.

The library had this only for square sections of width `N + 1 ≥ 2j + 1, 2k + 1`
(`slice_htFreeEnergy_eq_strip`, `coe_sliceRat`). The sharper threshold rests on the cut-degree
argument of `CombAnisoStabCut.lean`: a cluster contributing at transverse order `(j, k)`
crosses every transverse cut it spans at least twice, so it spans at most `j + 1` (resp.
`k + 1`) levels.

Corollaries: the four-box rational function does not depend on `(L, M)` in this range and
agrees with `sliceRat` (`combT_fourBoxRat_eq_of_le`, `combT_fourBoxRat_eq_sliceRat`); the
equal-transverse coefficient `T_n` is obtained from square sections of width `n + 1`
(`combT_transverseCoeff_eq_strip`, `combT_coe_transRat`).
-/

open scoped Polynomial PowerSeries LaurentSeries

namespace Ising3D

/-- The four-box difference `[y^{2j} z^{2k}] (Λ_{L,M} - Λ_{L-1,M} - Λ_{L,M-1} + Λ_{L-1,M-1})`
of the per-bond strip logarithms, as a rational function of `q`. -/
noncomputable def combT_fourBoxRat (j k L M : ℕ) : RatFunc ℚ :=
  ∑ ε₀ ∈ Finset.range 2, ∑ ε₁ ∈ Finset.range 2, (-1 : RatFunc ℚ) ^ (ε₀ + ε₁) *
    bondDirSum (crossSection (L - ε₀) (M - ε₁)) (2 * j + 2 * k) (2 * k)

/-- The slice `R_{j,k}` from the four strips with cross-sections `(L - ε₀) × (M - ε₁)`, for any
`L ≥ j + 1` and `M ≥ k + 1`. -/
theorem combT_slice_htFreeEnergy_eq_strip (j k L M : ℕ) (hL : j + 1 ≤ L) (hM : k + 1 ≤ M) :
    slice htFreeEnergy j k =
      ∑ ε₀ ∈ Finset.range 2, ∑ ε₁ ∈ Finset.range 2, (-1 : ℚ⟦X⟧) ^ (ε₀ + ε₁) *
        evenContract (slice ((PowerSeries.log ℚ).subst
          (stripRatio (L - ε₀) (M - ε₁) - 1)) (2 * j) (2 * k)) := by
  obtain ⟨N, rfl⟩ : ∃ N, L = N + 1 := ⟨L - 1, by omega⟩
  obtain ⟨N', rfl⟩ : ∃ N', M = N' + 1 := ⟨M - 1, by omega⟩
  have hc : ∀ (a m : ℕ) (g : ℚ⟦X⟧), PowerSeries.coeff a ((-1 : ℚ⟦X⟧) ^ m * g) =
      (-1 : ℚ) ^ m * PowerSeries.coeff a g := by
    intro a m g
    rw [show ((-1 : ℚ⟦X⟧) ^ m) = PowerSeries.C ((-1 : ℚ) ^ m) by simp, PowerSeries.coeff_C_mul]
  ext a
  rw [coeff_slice, combT_coeff_htFreeEnergy_eq_log_stripRatio a j k N N' (by omega) (by omega)]
  simp only [map_sum, hc, coeff_evenContract, coeff_slice]

/-- For `L ≥ j + 1` and `M ≥ k + 1` the expansion at `q = 0` of `combT_fourBoxRat j k L M` is
`R_{j,k}`. -/
theorem combT_coe_fourBoxRat (j k L M : ℕ) (hL : j + 1 ≤ L) (hM : k + 1 ≤ M) :
    ((combT_fourBoxRat j k L M : RatFunc ℚ) : ℚ⸨X⸩) =
      ((slice htFreeEnergy j k : ℚ⟦X⟧) : ℚ⸨X⸩) := by
  rw [combT_slice_htFreeEnergy_eq_strip j k L M hL hM, combT_fourBoxRat]
  simp only [map_sum, map_mul, map_pow, map_neg, map_one]
  refine Finset.sum_congr rfl fun ε₀ _ ↦ Finset.sum_congr rfl fun ε₁ _ ↦ ?_
  rw [coe_bondDirSum _ _ _ (Nat.le_add_left (2 * k) (2 * j)), Nat.add_sub_cancel]

/-- **Transverse stabilisation** (manuscript Lemma `aniso:rationality`). For `L ≥ j + 1` and
`M ≥ k + 1`, the coefficient `R_{j,k}(q)` of `u^j v^k` in the reduced free energy is
`[y^{2j} z^{2k}] (Λ_{L,M} - Λ_{L-1,M} - Λ_{L,M-1} + Λ_{L-1,M-1})` with
`Λ_{L,M} = log (stripRatio L M)` and `q = x²` (first conjunct); and the same four-box difference
of the coefficients of `log λ` of the per-bond strips, a rational function of `q`, has expansion
`R_{j,k}` at `q = 0`, so that the identity holds in `ℚ(q)` (second conjunct). -/
theorem combT_transverse_stabilization (j k L M : ℕ) (hL : j + 1 ≤ L) (hM : k + 1 ≤ M) :
    slice htFreeEnergy j k =
        ∑ ε₀ ∈ Finset.range 2, ∑ ε₁ ∈ Finset.range 2, (-1 : ℚ⟦X⟧) ^ (ε₀ + ε₁) *
          evenContract (slice ((PowerSeries.log ℚ).subst
            (stripRatio (L - ε₀) (M - ε₁) - 1)) (2 * j) (2 * k)) ∧
      ((∑ ε₀ ∈ Finset.range 2, ∑ ε₁ ∈ Finset.range 2, (-1 : RatFunc ℚ) ^ (ε₀ + ε₁) *
          bondDirSum (crossSection (L - ε₀) (M - ε₁)) (2 * j + 2 * k) (2 * k) : RatFunc ℚ) :
          ℚ⸨X⸩) = ((slice htFreeEnergy j k : ℚ⟦X⟧) : ℚ⸨X⸩) :=
  ⟨combT_slice_htFreeEnergy_eq_strip j k L M hL hM, combT_coe_fourBoxRat j k L M hL hM⟩

/-- Stabilisation in `ℚ(q)`: the four-box rational function is the same for all sections
`L ≥ j + 1`, `M ≥ k + 1`. -/
theorem combT_fourBoxRat_eq_of_le {j k L M L' M' : ℕ} (hL : j + 1 ≤ L) (hM : k + 1 ≤ M)
    (hL' : j + 1 ≤ L') (hM' : k + 1 ≤ M') :
    combT_fourBoxRat j k L M = combT_fourBoxRat j k L' M' :=
  coe_ratFunc_injective ((combT_coe_fourBoxRat j k L M hL hM).trans
    (combT_coe_fourBoxRat j k L' M' hL' hM').symm)

/-- The four-box rational function at any section `L ≥ j + 1`, `M ≥ k + 1` is the library's
`sliceRat j k N` (square sections of width `N + 1`, `N ≥ 2j, 2k`). -/
theorem combT_fourBoxRat_eq_sliceRat {j k L M N : ℕ} (hL : j + 1 ≤ L) (hM : k + 1 ≤ M)
    (hj : 2 * j ≤ N) (hk : 2 * k ≤ N) : combT_fourBoxRat j k L M = sliceRat j k N :=
  eq_sliceRat_of_coe_eq hj hk (combT_coe_fourBoxRat j k L M hL hM)

/-- The minimal sections: `R_{j,k}` is the expansion of the four-box difference over the
cross-sections `(j + 1 - ε₀) × (k + 1 - ε₁)`. -/
theorem combT_coe_fourBoxRat_min (j k : ℕ) :
    ((combT_fourBoxRat j k (j + 1) (k + 1) : RatFunc ℚ) : ℚ⸨X⸩) =
      ((slice htFreeEnergy j k : ℚ⟦X⟧) : ℚ⸨X⸩) :=
  combT_coe_fourBoxRat j k (j + 1) (k + 1) le_rfl le_rfl

/-- `T_n` from square sections of width `N + 1 ≥ n + 1`: for `N ≥ n`,
`T_n(q) = Σ_{ε₀, ε₁ ∈ {0,1}} (-1)^{ε₀+ε₁} Λ_ε(q)`, where `Λ_ε(x²)` is the transverse slice of
degree `2n` of `log` of the limiting ratio of the strip with cross-section
`(N + 1 - ε₀) × (N + 1 - ε₁)`. -/
theorem combT_transverseCoeff_eq_strip (n N : ℕ) (hN : n ≤ N) :
    transverseCoeff n =
      ∑ ε₀ ∈ Finset.range 2, ∑ ε₁ ∈ Finset.range 2, (-1 : ℚ⟦X⟧) ^ (ε₀ + ε₁) *
        evenContract (transSlice
          ((PowerSeries.log ℚ).subst (stripRatio (N + 1 - ε₀) (N + 1 - ε₁) - 1)) (2 * n)) := by
  have hc : ∀ (a k : ℕ) (g : ℚ⟦X⟧), PowerSeries.coeff a ((-1 : ℚ⟦X⟧) ^ k * g) =
      (-1 : ℚ) ^ k * PowerSeries.coeff a g := by
    intro a k g
    rw [show ((-1 : ℚ⟦X⟧) ^ k) = PowerSeries.C ((-1 : ℚ) ^ k) by simp, PowerSeries.coeff_C_mul]
  have key : ∀ (a W W' : ℕ), ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (2 * n),
      MvPowerSeries.coeff (expo (2 * a) p.1 p.2)
        ((PowerSeries.log ℚ).subst (stripRatio W W' - 1)) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        MvPowerSeries.coeff (expo (2 * a) (2 * p.1) (2 * p.2))
          ((PowerSeries.log ℚ).subst (stripRatio W W' - 1)) := fun a W W' ↦
    sum_antidiagonal_two_mul_of_odd n
      (fun j k ↦ MvPowerSeries.coeff (expo (2 * a) j k)
        ((PowerSeries.log ℚ).subst (stripRatio W W' - 1)))
      (fun j k hj ↦ coeff_log_stripRatio_eq_zero_of_odd W W' (i := 1) hj)
  ext a
  rw [transverseCoeff_eq_transSlice, coeff_transSlice]
  simp only [map_sum, hc, coeff_evenContract, coeff_transSlice, key, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun p hp ↦ combT_coeff_htFreeEnergy_eq_log_stripRatio a p.1 p.2 N N
    (by rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp; omega)
    (by rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp; omega)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ε₀ _ ↦ ?_
  rw [Finset.sum_comm]

/-- For `N ≥ n` the expansion at `q = 0` of `transRat n N` is `T_n` (the library's
`coe_transRat` requires `N ≥ 2n`). -/
theorem combT_coe_transRat (n N : ℕ) (hN : n ≤ N) :
    ((transRat n N : RatFunc ℚ) : ℚ⸨X⸩) = ((transverseCoeff n : ℚ⟦X⟧) : ℚ⸨X⸩) := by
  rw [combT_transverseCoeff_eq_strip n N hN, transRat]
  simp only [map_sum, map_mul, map_pow, map_neg, map_one, coe_bondRho]

end Ising3D
