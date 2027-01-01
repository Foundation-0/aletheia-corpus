import Ising.Shared.Consequences.DifferentialEquations.TopPoleCap

/-!
# The slices `R_{j,k}` have poles only at roots of unity (upstream FNC-JM-v1 JM2, CYCLO part a)

Upstream claim FNC-JM-v1 (JM2): "every `R_{jk}` is a rational function regular at `0`, with no
finite poles away from roots of unity". Here `R_{j,k} = slice htFreeEnergy j k` is the coefficient
of `u^j v^k` of the reduced high-temperature free energy, the expansion of a rational function of
`q` (`slice_htFreeEnergy_rational`), and `T_n = transverseCoeff n = Σ_{j+k=n} R_{j,k}`.

The proof is structural. The slice is a finite signed sum of coefficients of `log λ` of per-bond
strips (`eq_sliceRat_of_coe_eq`); the transfer recursion gives the regularity of every
coefficient of the eigenvalue `λ` at every point that is not a root of unity
(`bondLam_seriesRegAt`), and regularity of all coefficients passes to the formal logarithm
(`poleCapBd_log` with a shift equal to the degree).

* `quickCyclo_bondLogLam_seriesRegAt`: the coefficients of `log λ` of a per-bond strip are
  regular away from the roots of unity.
* `quickCyclo_slice_regAt`: `R_{j,k}` is regular at every `z` that is not a root of unity;
  `quickCyclo_slice_regAt_zero`: in particular at `q = 0`.
* `quickCyclo_slice_pole_pow_eq_one`, `quickCyclo_slice_pole_isPrimitiveRoot`: every complex root
  of the reduced denominator of `R_{j,k}` is a root of unity, more precisely a primitive `r`-th
  root of unity with `1 ≤ r` and `2r - 1 ≤ j + k` (the second part is the library regularity
  `slice_htFreeEnergy_regAt`).
* `quickCyclo_strip_regAt`: the same for a finite cross-section `W × W'`.
* `quickCyclo_transverse_eq_sum`, `quickCyclo_transverse_regAt`,
  `quickCyclo_transverse_pole_isPrimitiveRoot`: the same statements for `T_n`.
-/

open scoped Polynomial PowerSeries LaurentSeries

namespace Ising3D

/-! ### Regularity of `log λ` away from the roots of unity -/

/-- Away from the roots of unity every coefficient of `log λ` of a per-bond strip is regular:
if `z^m ≠ 1` for all `m > 0`, then all coefficients of `bondLogLam Ω 𝔅` lie in `regAt z`. -/
theorem quickCyclo_bondLogLam_seriesRegAt {z : ℂ} (hz : ∀ m : ℕ, 0 < m → z ^ m ≠ 1)
    (Ω : Finset Site) (𝔅 : Finset Bond) : seriesRegAt z (bondLogLam Ω 𝔅) := by
  intro μ
  have h := poleCapBd_log (z := z) (r := 0) (t := μ.degree) (constantCoeff_bondLam Ω 𝔅)
    (poleCapBd_of_seriesRegAt (bondLam_seriesRegAt hz Ω 𝔅) _) μ
  have h' : MvPowerSeries.coeff μ (bondLogLam Ω 𝔅) ∈ polarAt z 0 0 := by
    rw [bondLogLam]
    simpa only [Nat.sub_self] using h
  exact mem_polarAt_zero_iff.mp h'

/-- The graded sums of coefficients of `log λ` are regular away from the roots of unity. -/
theorem quickCyclo_bondDirSum_mem_regAt {z : ℂ} (hz : ∀ m : ℕ, 0 < m → z ^ m ≠ 1)
    (Ω : Finset Site) (N K : ℕ) : bondDirSum Ω N K ∈ regAt z :=
  Subring.sum_mem _ fun μ _ ↦ quickCyclo_bondLogLam_seriesRegAt hz _ _ μ

/-- `sliceRat j k N` is regular away from the roots of unity. -/
theorem quickCyclo_sliceRat_mem_regAt {z : ℂ} (hz : ∀ m : ℕ, 0 < m → z ^ m ≠ 1) (j k N : ℕ) :
    sliceRat j k N ∈ regAt z :=
  Subring.sum_mem _ fun _ _ ↦ Subring.sum_mem _ fun _ _ ↦ Subring.mul_mem _
    (Subring.pow_mem _ (Subring.neg_mem _ (Subring.one_mem _)) _)
    (quickCyclo_bondDirSum_mem_regAt hz _ _ _)

/-! ### The slices -/

/-- **No poles away from the roots of unity.** If `z^m ≠ 1` for all `m > 0`, every rational
function `R` whose expansion at `q = 0` is the slice `R_{j,k}` of the high-temperature free
energy is regular at `z`. -/
theorem quickCyclo_slice_regAt {z : ℂ} (hz : ∀ m : ℕ, 0 < m → z ^ m ≠ 1) (j k : ℕ)
    (R : RatFunc ℚ) (hR : (R : ℚ⸨X⸩) = ((slice htFreeEnergy j k : ℚ⟦X⟧) : ℚ⸨X⸩)) :
    R ∈ regAt z := by
  rw [eq_sliceRat_of_coe_eq (N := 2 * j + 2 * k) (by omega) (by omega) hR]
  exact quickCyclo_sliceRat_mem_regAt hz _ _ _

/-- `R_{j,k}` is regular at `q = 0`. -/
theorem quickCyclo_slice_regAt_zero (j k : ℕ) (R : RatFunc ℚ)
    (hR : (R : ℚ⸨X⸩) = ((slice htFreeEnergy j k : ℚ⟦X⟧) : ℚ⸨X⸩)) : R ∈ regAt 0 :=
  quickCyclo_slice_regAt (fun m hm ↦ by rw [zero_pow hm.ne']; exact zero_ne_one) j k R hR

/-- **Poles only at roots of unity.** Every complex root `z` of the reduced denominator of a
rational function with expansion `R_{j,k}` satisfies `z^m = 1` for some `m > 0`. -/
theorem quickCyclo_slice_pole_pow_eq_one {j k : ℕ} (R : RatFunc ℚ)
    (hR : (R : ℚ⸨X⸩) = ((slice htFreeEnergy j k : ℚ⟦X⟧) : ℚ⸨X⸩)) {z : ℂ}
    (hz : Polynomial.aeval z R.denom = 0) : ∃ m : ℕ, 0 < m ∧ z ^ m = 1 := by
  by_contra hc
  push Not at hc
  exact mem_regAt_iff.mp (quickCyclo_slice_regAt hc j k R hR) hz

/-- A complex number with `z^m = 1` for some `m > 0` is a primitive `r`-th root of unity for
`r = orderOf z > 0`. -/
theorem quickCyclo_isPrimitiveRoot_orderOf {z : ℂ} (h : ∃ m : ℕ, 0 < m ∧ z ^ m = 1) :
    0 < orderOf z ∧ IsPrimitiveRoot z (orderOf z) :=
  ⟨orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr h), IsPrimitiveRoot.orderOf z⟩

/-- **The poles of `R_{j,k}`.** Every complex root `z` of the reduced denominator of a rational
function with expansion `R_{j,k}` is a primitive `r`-th root of unity for some `r ≥ 1` with
`2r - 1 ≤ j + k`. -/
theorem quickCyclo_slice_pole_isPrimitiveRoot {j k : ℕ} (R : RatFunc ℚ)
    (hR : (R : ℚ⸨X⸩) = ((slice htFreeEnergy j k : ℚ⟦X⟧) : ℚ⸨X⸩)) {z : ℂ}
    (hz : Polynomial.aeval z R.denom = 0) :
    ∃ r : ℕ, 0 < r ∧ 2 * r ≤ j + k + 1 ∧ IsPrimitiveRoot z r := by
  obtain ⟨hr, hprim⟩ :=
    quickCyclo_isPrimitiveRoot_orderOf (quickCyclo_slice_pole_pow_eq_one R hR hz)
  refine ⟨orderOf z, hr, ?_, hprim⟩
  by_contra hc
  exact mem_regAt_iff.mp (slice_htFreeEnergy_regAt hprim (by omega) R hR) hz

/-! ### Finite cross-sections -/

/-- **No poles away from the roots of unity at a finite cross-section.** If `z^m ≠ 1` for all
`m > 0`, every rational function `R` whose expansion at `q = 0` is the coefficient of
`y^{N-K} z^K` in `log` of the limiting ratio `stripRatio W W'` of the strip partition functions
(as a series in `q = x²`) is regular at `z`. -/
theorem quickCyclo_strip_regAt {z : ℂ} (hz : ∀ m : ℕ, 0 < m → z ^ m ≠ 1) (W W' N : ℕ) {K : ℕ}
    (hK : K ≤ N) (R : RatFunc ℚ)
    (hR : (R : ℚ⸨X⸩) = ((evenContract (slice ((PowerSeries.log ℚ).subst
      (stripRatio W W' - 1)) (N - K) K) : ℚ⟦X⟧) : ℚ⸨X⸩)) : R ∈ regAt z := by
  have hRe : R = bondDirSum (crossSection W W') N K :=
    coe_ratFunc_injective (hR.trans (coe_bondDirSum W W' N hK).symm)
  rw [hRe]
  exact quickCyclo_bondDirSum_mem_regAt hz _ _ _

/-! ### The transverse coefficients `T_n` -/

/-- Every rational function with expansion `T_n = Σ_{j+k=n} R_{j,k}` is the sum of the rational
functions `sliceRat j k (2n)` over `j + k = n`. -/
theorem quickCyclo_transverse_eq_sum {n : ℕ} {R : RatFunc ℚ}
    (hR : (R : ℚ⸨X⸩) = ((transverseCoeff n : ℚ⟦X⟧) : ℚ⸨X⸩)) :
    R = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, sliceRat p.1 p.2 (2 * n) := by
  refine coe_ratFunc_injective (hR.trans ?_)
  rw [transverseCoeff_eq_transSlice, transSlice]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  exact (coe_sliceRat p.1 p.2 (2 * n) (by omega) (by omega)).symm

/-- **`T_n` has no poles away from the roots of unity.** If `z^m ≠ 1` for all `m > 0`, every
rational function `R` whose expansion at `q = 0` is `T_n` is regular at `z`. -/
theorem quickCyclo_transverse_regAt {z : ℂ} (hz : ∀ m : ℕ, 0 < m → z ^ m ≠ 1) (n : ℕ)
    (R : RatFunc ℚ) (hR : (R : ℚ⸨X⸩) = ((transverseCoeff n : ℚ⟦X⟧) : ℚ⸨X⸩)) :
    R ∈ regAt z := by
  rw [quickCyclo_transverse_eq_sum hR]
  exact Subring.sum_mem _ fun p _ ↦ quickCyclo_sliceRat_mem_regAt hz _ _ _

/-- **The poles of `T_n`.** Every complex root `z` of the reduced denominator of a rational
function with expansion `T_n` is a primitive `r`-th root of unity for some `r ≥ 1` with
`2r - 1 ≤ n`. -/
theorem quickCyclo_transverse_pole_isPrimitiveRoot {n : ℕ} (R : RatFunc ℚ)
    (hR : (R : ℚ⸨X⸩) = ((transverseCoeff n : ℚ⟦X⟧) : ℚ⸨X⸩)) {z : ℂ}
    (hz : Polynomial.aeval z R.denom = 0) :
    ∃ r : ℕ, 0 < r ∧ 2 * r ≤ n + 1 ∧ IsPrimitiveRoot z r := by
  have h1 : ∃ m : ℕ, 0 < m ∧ z ^ m = 1 := by
    by_contra hc
    push Not at hc
    exact mem_regAt_iff.mp (quickCyclo_transverse_regAt hc n R hR) hz
  obtain ⟨hr, hprim⟩ := quickCyclo_isPrimitiveRoot_orderOf h1
  refine ⟨orderOf z, hr, ?_, hprim⟩
  by_contra hc
  exact mem_regAt_iff.mp (transverseCoeff_regAt hprim (by omega) R hR) hz

end Ising3D
