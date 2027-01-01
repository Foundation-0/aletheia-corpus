import Ising.Shared.Anisotropic.Poles.TransversePole
import Ising.Shared.Strips.Slices.SlicePole
import Ising.Shared.Anisotropic.Poles.CatWitness

/-!
# The first-residue formula in the manuscript's form and the lower bound `4^{r-1}/r⁴`

Statements of the anisotropic section (Lemma `aniso:residue-formula`, eq. `aniso:positive-residue`
for `T_{2r-1}`) in the form in which the manuscript states them, derived from the strip normal
form of the library (`bondLogLam_seriesRegBelow`, `bondLogLam_residue`,
`transverseCoeff_residue_eq_ofReal`) and the caterpillar witness (`CatWitness.lean`).

* `combA_ratEval_inv_bondAmp`: the reverse amplitude `a_F(ζ⁻¹)` (the chain sum of the reverse
  gains `ζ^{-h}/(1 - ζ^{-h})`) equals `a_F(ζ)`.
* `combA_logLam_residue_formula`: for a transverse grid `(Ω, 𝔅)` every coefficient of
  `log λ` of total degree `< 2m = 4r - 2` is regular at `ζ`; in degree `2m` the pole is at most
  simple and `lim_{q → ζ} (1 - q^r) [w^ν] log λ = Σ_X Σ_{F, F'} a_F(ζ) a_{F'}(ζ⁻¹)` over the
  `2r`-sets `X` and the pairs of all-odd spanning trees of `X` with `1_F + 1_{F'} = ν`.
* `combA_catAmp_eq`: the caterpillar amplitude is `a_{W_r}(ζ) = (-2)^{r-1} / r²` at every
  primitive `r`-th root of unity.
* `combA_transverseCoeff_residue_ge`: `lim_{q → ζ} (1 - q^r) T_{2r-1}(q) ≥ 4^{r-1} / r⁴`.
-/

open scoped Polynomial PowerSeries LaurentSeries

namespace Ising3D

/-! ### The reverse amplitude -/

/-- **Reverse amplitudes.** For an all-odd spanning tree `F` of a set of `2r` sites and a
primitive `r`-th root of unity `ζ`, the value `a_F(ζ⁻¹)` is the chain sum of the reverse gains
`ζ^{-h}/(1 - ζ^{-h})` (`h = |∂B|/2`) and it equals `a_F(ζ)`. -/
theorem combA_ratEval_inv_bondAmp {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r) {J : Finset Bond}
    {S : Finset Site} (hJ : IsOddSpanTree J S) (hS : S.card = 2 * r) :
    ratEval ζ⁻¹ (bondAmp J) = chainSum (bondGainAt ζ⁻¹) J ∧
      ratEval ζ⁻¹ (bondAmp J) = ratEval ζ (bondAmp J) := by
  have hr : r ≠ 0 := by
    have := hJ.2.1
    omega
  have h1 := ratEval_bondAmp hζ.inv hJ hS
  refine ⟨h1, ?_⟩
  have hconj : (starRingEnd ℂ) ζ = ζ⁻¹ := (Complex.inv_eq_conj (hζ.norm'_eq_one hr)).symm
  have hgain : bondGainAt ζ⁻¹ = fun F ↦ (starRingEnd ℂ) (bondGainAt ζ F) := by
    funext F
    rw [bondGainAt, bondGainAt, map_div₀, map_sub, map_one, map_pow, hconj]
  rw [h1, hgain, ← map_chainSum, ← ratEval_bondAmp hζ hJ hS, conj_ratEval_bondAmp hζ hJ hS]

/-! ### The first-residue formula -/

open Classical in
/-- **First-residue formula (Lemma `aniso:residue-formula`).** Let `(Ω, 𝔅)` be a transverse grid
(sites `Ω`, independent bond variables for the bonds `𝔅`), `λ` its formal vacuum eigenvalue and
`ζ` a primitive `r`-th root of unity, `m = 2r - 1`. Every coefficient of `log λ` of total edge
degree below `2m` is regular at `ζ`. In degree `2m` the coefficients have at most simple poles,
and `lim_{q → ζ} (1 - q^r) [w^ν] log λ` is
`Σ_{X ⊆ Ω, |X| = 2r} Σ_{F, F'} a_F(ζ) a_{F'}(ζ⁻¹)`, the inner sum over the pairs of all-odd
spanning trees `F, F' ⊆ 𝔅` of `X` with `1_F + 1_{F'} = ν`. -/
theorem combA_logLam_residue_formula {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r)
    (Ω : Finset Site) (𝔅 : Finset Bond) :
    seriesRegBelow ζ (4 * r - 2) (bondLogLam Ω 𝔅) ∧
      ∀ ν : Bond →₀ ℕ, ν.degree + 2 = 4 * r →
        (1 - (RatFunc.X : RatFunc ℚ) ^ r) * MvPowerSeries.coeff ν (bondLogLam Ω 𝔅) ∈ regAt ζ ∧
          ratEval ζ ((1 - (RatFunc.X : RatFunc ℚ) ^ r) *
              MvPowerSeries.coeff ν (bondLogLam Ω 𝔅)) =
            ∑ X ∈ Ω.powersetCard (2 * r),
              ∑ F ∈ 𝔅.powerset.filter (fun F ↦ IsOddSpanTree F X),
                ∑ F' ∈ 𝔅.powerset.filter (fun F ↦ IsOddSpanTree F X),
                  if bondExp F + bondExp F' = ν then
                    ratEval ζ (bondAmp F) * ratEval ζ⁻¹ (bondAmp F') else 0 := by
  refine ⟨bondLogLam_seriesRegBelow hζ Ω 𝔅, fun ν hν ↦ ?_⟩
  obtain ⟨h1, h2⟩ := bondLogLam_residue hζ Ω 𝔅 hν
  refine ⟨h1, ?_⟩
  rw [h2, stripResidue, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun X hX ↦ ?_
  have hXc := (Finset.mem_powersetCard.mp hX).2
  rw [treeResidue, sq, Finset.sum_mul_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  rw [MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun F' hF' ↦ ?_
  rw [MvPolynomial.monomial_mul_monomial, MvPolynomial.coeff_monomial,
    (combA_ratEval_inv_bondAmp hζ (Finset.mem_filter.mp hF').2 hXc).2]

/-! ### The caterpillar amplitude -/

/-- The value of the caterpillar product at a primitive `r`-th root of unity:
`∏_{l=1}^{r-1} 2 ζ^l / (1 - ζ^l)² = (-2)^{r-1} / r²` (independently of the root). -/
theorem combA_prod_cat_eq {ζ : ℂ} {r : ℕ} (hr : 1 ≤ r) (hζ : IsPrimitiveRoot ζ r) :
    ∏ i ∈ Finset.range (r - 1), 2 * ζ ^ (i + 1) / (1 - ζ ^ (i + 1)) ^ 2 =
      (-2) ^ (r - 1) / (r : ℂ) ^ 2 := by
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have hne : ∀ i ∈ Finset.range n, (1 - ζ ^ (i + 1)) ≠ 0 := fun i hi ↦
    sub_ne_zero.mpr (Ne.symm (hζ.pow_ne_one_of_pos_of_lt (Nat.succ_ne_zero i)
      (by have := Finset.mem_range.mp hi; omega)))
  have hfac : ∀ i ∈ Finset.range n, 2 * ζ ^ (i + 1) / (1 - ζ ^ (i + 1)) ^ 2 =
      -2 / ((1 - ζ ^ (i + 1)) * (1 - ζ ^ (n - i))) := by
    intro i hi
    have hi' : i < n := Finset.mem_range.mp hi
    have hpow : ζ ^ (i + 1) * ζ ^ (n - i) = 1 := by
      rw [← pow_add, show i + 1 + (n - i) = n + 1 by omega, hζ.pow_eq_one]
    have h2 : (1 - ζ ^ (n - i)) ≠ 0 :=
      sub_ne_zero.mpr (Ne.symm (hζ.pow_ne_one_of_pos_of_lt (by omega) (by omega)))
    rw [div_eq_div_iff (pow_ne_zero 2 (hne i hi)) (mul_ne_zero (hne i hi) h2)]
    linear_combination (-2) * (1 - ζ ^ (i + 1)) * hpow
  have hrefl : ∏ i ∈ Finset.range n, (1 - ζ ^ (n - i)) =
      ∏ i ∈ Finset.range n, (1 - ζ ^ (i + 1)) := by
    rw [← Finset.prod_range_reflect]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hi' := Finset.mem_range.mp hi
    congr 2
    omega
  rw [Finset.prod_congr rfl hfac, Finset.prod_div_distrib, Finset.prod_const, Finset.card_range,
    Finset.prod_mul_distrib, hrefl, hζ.prod_one_sub_pow_eq_order]
  push_cast
  ring

/-- **The caterpillar amplitude.** For `r ≥ 1`, every primitive `r`-th root of unity `ζ` and
every base site, the amplitude of the caterpillar `W_r` (spine of `r` bonds, `r - 1` alternating
legs) is `a_{W_r}(ζ) = (-2)^{r-1} / r²`. -/
theorem combA_catAmp_eq {ζ : ℂ} {r : ℕ} (hr : 1 ≤ r) (hζ : IsPrimitiveRoot ζ r) (x₀ : Site) :
    ratEval ζ (bondAmp (catBonds r x₀)) = (-2) ^ (r - 1) / (r : ℂ) ^ 2 := by
  rw [ratEval_bondAmp_catBonds hr hζ x₀, combA_prod_cat_eq hr hζ]

/-! ### The lower bound for the residue of `T_{2r-1}` -/

/-- The caterpillar placed in the `(N + 1) × (N + 1)` cross-section so that it meets both far
faces (`2 ≤ r ≤ N`) is an anchored `2r`-set. -/
theorem combA_catSites_mem_anchoredSets {r N : ℕ} (hr : 2 ≤ r) (hN : r ≤ N) :
    catSites r ![0, (N : ℤ) - r, (N : ℤ) - 1] ∈ anchoredSets N (2 * r) := by
  have hr1 : 1 ≤ r := by omega
  rw [mem_anchoredSets]
  refine ⟨?_, card_catSites hr1 _, ⟨catSpineSite _ r, catSpineSite_mem_catSites le_rfl _, ?_⟩,
    ⟨catTip _ 1, catTip_mem_catSites le_rfl hr _, ?_⟩⟩
  · refine catSites_subset_crossSection rfl ?_ ?_ ?_ ?_ <;> simp <;> omega
  · simp [catSpineSite_apply]
  · simp [catTip_apply]

/-- **Lower bound for the first residue (eq. `aniso:positive-residue`, first and last terms).**
For `r ≥ 2` and every primitive `r`-th root of unity `ζ` (in particular `ζ_r = e^{2πi/r}`),
`(1 - q^r) T_{2r-1}(q)` is regular at `ζ` and its value there, the limit
`lim_{q → ζ} (1 - q^r) T_{2r-1}(q)`, is a real number `≥ 4^{r-1} / r⁴`. -/
theorem combA_transverseCoeff_residue_ge {ζ : ℂ} {r : ℕ} (hr : 2 ≤ r)
    (hζ : IsPrimitiveRoot ζ r) (R : RatFunc ℚ)
    (hR : (R : ℚ⸨X⸩) = ((transverseCoeff (2 * r - 1) : ℚ⟦X⟧) : ℚ⸨X⸩)) :
    (1 - (RatFunc.X : RatFunc ℚ) ^ r) * R ∈ regAt ζ ∧
      ∃ ρ : ℝ, ratEval ζ ((1 - (RatFunc.X : RatFunc ℚ) ^ r) * R) = ρ ∧
        (4 : ℝ) ^ (r - 1) / (r : ℝ) ^ 4 ≤ ρ := by
  have hn : 2 * r - 1 + 1 = 2 * r := by omega
  have hres := transverseCoeff_residue hζ hn (le_refl _) R hR
  have hreal := transverseCoeff_residue_eq_ofReal hζ hn (le_refl _) R hR
  refine ⟨hres.1, _, hreal.1, ?_⟩
  have hr1 : 1 ≤ r := by omega
  set N := 2 * (2 * r - 1)
  set x₀ : Site := ![0, (N : ℤ) - r, (N : ℤ) - 1]
  have hmem : catSites r x₀ ∈ anchoredSets N (2 * r) :=
    combA_catSites_mem_anchoredSets hr (by omega)
  have hA : treeAmp ζ (catSites r x₀) = (((-2 : ℝ) ^ (r - 1) / (r : ℝ) ^ 2 : ℝ) : ℂ) := by
    rw [treeAmp_eq_of_unique ζ (isOddSpanTree_catBonds hr1 x₀)
      (fun _ _ h ↦ eq_catBonds_of_isOddSpanTree h), combA_catAmp_eq hr1 hζ]
    push_cast
    ring
  have hle := Finset.single_le_sum (f := fun S ↦ (treeAmp ζ S).re ^ 2)
    (fun _ _ ↦ sq_nonneg _) hmem
  refine le_trans (le_of_eq ?_) hle
  simp only [hA, Complex.ofReal_re]
  rw [div_pow, ← pow_mul, mul_comm (r - 1) 2, pow_mul, ← pow_mul]
  norm_num
  rw [pow_mul]
  norm_num
  ring

end Ising3D
