import Ising.Shared.Strips.Slices.CycloPoles

/-!
# The cyclotomic common denominator of the slices (upstream ICR-v2 (5.1), (6.5), CYCLO part b)

Upstream claim ICR-v2 defines

`D_m(q) = ∏_{d=1}^{⌊m/2⌋} Φ_d(q)^{m-2d+1}`,  `D̃_m(q) = ∏_{r=1}^{⌊m/2⌋} (1 - q^r)^{m-2r+1}`

(`Φ_d` the `d`-th cyclotomic polynomial, empty products `1`) and asserts that every coefficient
`[y^{2i} z^{2j}] F`, `i + j = n ≥ 1`, of the reduced high-temperature germ lies in `ℚ(q)` with
denominator dividing `D_{2n}(q)`, and that `D_{2n}(q) T_n(q) ∈ ℚ[q]` for the equal-transverse
coefficients `T_n` (6.5); both `D` and `D̃` are valid common denominators.

In the library the coefficient of `y^{2i} z^{2j}` is the slice `R_{i,j} = slice htFreeEnergy i j`
and `T_n = transverseCoeff n = Σ_{i+j=n} R_{i,j}`. The statements follow from

* the absence of poles away from the roots of unity (`quickCyclo_slice_regAt`),
* the regularity of `R_{i,j}` at the primitive `r`-th roots of unity for `i + j < 2r - 1`
  (`slice_htFreeEnergy_regAt`) and the pole-order cap `2(i + j) - 4r + 3` for `i + j ≥ 2r - 1`
  (`slice_htFreeEnergy_poleCap`), which is at most the exponent `2n - 2r + 1` of `Φ_r` in `D_{2n}`,
* a rational function that is regular at every complex number is a polynomial.

Main statements: `quickCyclo_slice_denom_mul`, `quickCyclo_slice_denom_dvd` (slices),
`quickCyclo_transverse_denom_mul`, `quickCyclo_transverse_denom_dvd` (the claim (6.5)),
the variants with `D̃` (`…_denomTilde_mul`), and the sharper common denominator
`∏_{d=1}^{⌊(n+1)/2⌋} Φ_d^{2n-4d+3}` given by the library caps (`quickCyclo_slice_denomSharp_dvd`,
`quickCyclo_transverse_denomSharp_dvd`).
-/

open scoped Polynomial PowerSeries LaurentSeries

namespace Ising3D

/-! ### The denominators -/

/-- The cyclotomic denominator `D_m(q) = ∏_{d=1}^{⌊m/2⌋} Φ_d(q)^{m-2d+1}` of ICR-v2 (5.1). -/
noncomputable def quickCyclo_denom (m : ℕ) : ℚ[X] :=
  ∏ d ∈ Finset.Icc 1 (m / 2), Polynomial.cyclotomic d ℚ ^ (m - 2 * d + 1)

/-- The denominator `D̃_m(q) = ∏_{r=1}^{⌊m/2⌋} (1 - q^r)^{m-2r+1}` of ICR-v2 (5.1). -/
noncomputable def quickCyclo_denomTilde (m : ℕ) : ℚ[X] :=
  ∏ r ∈ Finset.Icc 1 (m / 2), (1 - Polynomial.X ^ r) ^ (m - 2 * r + 1)

/-- The sharper denominator `∏_{d=1}^{⌊(n+1)/2⌋} Φ_d(q)^{2n-4d+3}` given by the pole-order caps
of the library for total transverse degree `n`. -/
noncomputable def quickCyclo_denomSharp (n : ℕ) : ℚ[X] :=
  ∏ d ∈ Finset.Icc 1 ((n + 1) / 2), Polynomial.cyclotomic d ℚ ^ (2 * n + 3 - 4 * d)

/-- `D_m ≠ 0`. -/
theorem quickCyclo_denom_ne_zero (m : ℕ) : quickCyclo_denom m ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun d _ ↦ pow_ne_zero _ (Polynomial.cyclotomic_ne_zero d ℚ)

/-- The sharper denominator is not `0`. -/
theorem quickCyclo_denomSharp_ne_zero (n : ℕ) : quickCyclo_denomSharp n ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun d _ ↦ pow_ne_zero _ (Polynomial.cyclotomic_ne_zero d ℚ)

/-- `D_m` divides `D̃_m`: `Φ_r` divides `1 - q^r`. -/
theorem quickCyclo_denom_dvd_denomTilde (m : ℕ) : quickCyclo_denom m ∣ quickCyclo_denomTilde m :=
  Finset.prod_dvd_prod_of_dvd _ _ fun r _ ↦ pow_dvd_pow_of_dvd
    ((dvd_sub_comm).mp (Polynomial.cyclotomic.dvd_X_pow_sub_one r ℚ)) _

/-! ### Rational functions without complex poles -/

/-- A rational function with rational coefficients that is regular at every complex number is a
polynomial. -/
theorem quickCyclo_exists_polynomial_of_forall_regAt {f : RatFunc ℚ} (h : ∀ z : ℂ, f ∈ regAt z) :
    ∃ P : ℚ[X], f = algebraMap ℚ[X] (RatFunc ℚ) P := by
  have hdeg : (f.denom.map (algebraMap ℚ ℂ)).degree ≤ 0 := by
    by_contra hc
    obtain ⟨z, hz⟩ := Complex.exists_root (not_le.mp hc)
    rw [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap] at hz
    exact mem_regAt_iff.mp (h z) hz
  have hd1 : f.denom = 1 := by
    refine Polynomial.eq_one_of_monic_natDegree_zero (RatFunc.monic_denom f) ?_
    have h0 := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr hdeg
    rwa [Polynomial.natDegree_map] at h0
  refine ⟨f.num, ?_⟩
  conv_lhs => rw [← RatFunc.num_div_denom f, hd1, map_one, div_one]

/-- If `D * R` is a polynomial and `D ≠ 0`, the reduced denominator of `R` divides `D`. -/
theorem quickCyclo_denom_dvd_of_mul_eq {D P : ℚ[X]} (hD : D ≠ 0) {R : RatFunc ℚ}
    (h : algebraMap ℚ[X] (RatFunc ℚ) D * R = algebraMap ℚ[X] (RatFunc ℚ) P) : R.denom ∣ D :=
  (RatFunc.denom_dvd hD).mpr
    ⟨P, by rw [← h, mul_div_cancel_left₀ _ (RatFunc.algebraMap_ne_zero hD)]⟩

/-! ### Cyclotomic factors at a root of unity -/

/-- At a primitive `r`-th root of unity `ζ` (`r ≥ 1`) the cofactor of `Φ_r` in `q^r - 1` does not
vanish, so `Φ_r` may replace `1 - q^r`: if `(1 - q^r)^k f` is regular at `ζ`, so is `Φ_r^k f`. -/
theorem quickCyclo_cyclotomic_pow_mul_mem_regAt {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r)
    (hr : 0 < r) {k : ℕ} {f : RatFunc ℚ}
    (h : (1 - (RatFunc.X : RatFunc ℚ) ^ r) ^ k * f ∈ regAt ζ) :
    algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.cyclotomic r ℚ) ^ k * f ∈ regAt ζ := by
  obtain ⟨Ψ, hΨ⟩ := Polynomial.cyclotomic.dvd_X_pow_sub_one r ℚ
  have hΦζ : Polynomial.aeval ζ (Polynomial.cyclotomic r ℚ) = 0 := by
    rw [Polynomial.cyclotomic_eq_minpoly_rat hζ hr]
    exact minpoly.aeval ℚ ζ
  have hΨζ : Polynomial.aeval ζ Ψ ≠ 0 := by
    intro h0
    have hd := congrArg (fun p : ℚ[X] ↦ Polynomial.aeval ζ (Polynomial.derivative p)) hΨ
    simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
      Polynomial.derivative_one, sub_zero, map_add, map_mul, h0, hΦζ, mul_zero,
      zero_mul, add_zero] at hd
    simp only [map_natCast, map_pow, Polynomial.aeval_X] at hd
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hr.ne') (pow_ne_zero _ (hζ.ne_zero hr.ne')) hd
  have hgz : ratEval ζ (algebraMap ℚ[X] (RatFunc ℚ) ((-Ψ) ^ k)) ≠ 0 := by
    rw [ratEval_algebraMap, map_pow, map_neg]
    exact pow_ne_zero _ (neg_ne_zero.mpr hΨζ)
  refine mem_regAt_of_mul_mem hgz ?_
  have h1 : (1 - (RatFunc.X : RatFunc ℚ) ^ r) = algebraMap ℚ[X] (RatFunc ℚ) (-Ψ) *
      algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.cyclotomic r ℚ) := by
    rw [← map_mul, neg_mul, mul_comm, ← hΨ, neg_sub, map_sub, map_one, map_pow,
      RatFunc.algebraMap_X]
  have he : algebraMap ℚ[X] (RatFunc ℚ) ((-Ψ) ^ k) *
      (algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.cyclotomic r ℚ) ^ k * f) =
      (1 - (RatFunc.X : RatFunc ℚ) ^ r) ^ k * f := by
    rw [h1, mul_pow, map_pow, mul_assoc]
  rw [he]
  exact h

/-- **A product of cyclotomic powers clears all poles.** Let `R` be a rational function that is
regular away from the roots of unity, regular at the primitive `r`-th roots of unity for
`r ∉ s`, and with pole order at most `e r` at the primitive `r`-th roots of unity for `r ∈ s`.
Then `(∏_{d ∈ s} Φ_d^{e d}) R` is regular at every complex number. -/
theorem quickCyclo_prod_cyclotomic_mul_mem_regAt (s : Finset ℕ) (e : ℕ → ℕ) {R : RatFunc ℚ}
    (hreg : ∀ z : ℂ, (∀ m : ℕ, 0 < m → z ^ m ≠ 1) → R ∈ regAt z)
    (hout : ∀ (ζ : ℂ) (r : ℕ), IsPrimitiveRoot ζ r → 0 < r → r ∉ s → R ∈ regAt ζ)
    (hcap : ∀ (ζ : ℂ) (r : ℕ), IsPrimitiveRoot ζ r → 0 < r → r ∈ s →
      (1 - (RatFunc.X : RatFunc ℚ) ^ r) ^ e r * R ∈ regAt ζ) (z : ℂ) :
    algebraMap ℚ[X] (RatFunc ℚ) (∏ d ∈ s, Polynomial.cyclotomic d ℚ ^ e d) * R ∈ regAt z := by
  by_cases hz : ∀ m : ℕ, 0 < m → z ^ m ≠ 1
  · exact Subring.mul_mem _ (algebraMap_mem_regAt z _) (hreg z hz)
  · push Not at hz
    obtain ⟨hr, hprim⟩ := quickCyclo_isPrimitiveRoot_orderOf hz
    by_cases hs : orderOf z ∈ s
    · rw [← Finset.mul_prod_erase s _ hs, map_mul, map_pow, mul_right_comm]
      exact Subring.mul_mem _
        (quickCyclo_cyclotomic_pow_mul_mem_regAt hprim hr (hcap z _ hprim hr hs))
        (algebraMap_mem_regAt z _)
    · exact Subring.mul_mem _ (algebraMap_mem_regAt z _) (hout z _ hprim hr hs)

/-! ### The slices -/

/-- The library cap in the weaker form matching `D_{2n}`: for a primitive `r`-th root of unity
`ζ`, `r ≥ 1`, the function `(1 - q^r)^{2(j+k)-2r+1} R_{j,k}` is regular at `ζ` (natural
subtraction in the exponent; for `r > j + k` the slice itself is regular at `ζ`). -/
theorem quickCyclo_slice_cap {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r) (hr : 0 < r) {j k : ℕ}
    (R : RatFunc ℚ) (hR : (R : ℚ⸨X⸩) = ((slice htFreeEnergy j k : ℚ⟦X⟧) : ℚ⸨X⸩)) :
    (1 - (RatFunc.X : RatFunc ℚ) ^ r) ^ (2 * (j + k) - 2 * r + 1) * R ∈ regAt ζ := by
  by_cases h : j + k + 1 < 2 * r
  · exact Subring.mul_mem _ (Subring.pow_mem _ (one_sub_X_pow_mem_regAt ζ r) _)
      (slice_htFreeEnergy_regAt hζ h R hR)
  · have h1 := slice_htFreeEnergy_poleCap hζ hr (j := j) (k := k) (l := j + k + 1 - 2 * r)
      (by omega) R hR
    exact mem_polarAt_iff.mp (polarAt_mono (by omega) (mem_polarAt_iff.mpr h1))

/-- `D_{2(j+k)} R_{j,k}` is regular at every complex number. -/
theorem quickCyclo_slice_denom_mul_mem_regAt (j k : ℕ) (R : RatFunc ℚ)
    (hR : (R : ℚ⸨X⸩) = ((slice htFreeEnergy j k : ℚ⟦X⟧) : ℚ⸨X⸩)) (z : ℂ) :
    algebraMap ℚ[X] (RatFunc ℚ) (quickCyclo_denom (2 * (j + k))) * R ∈ regAt z := by
  rw [quickCyclo_denom]
  refine quickCyclo_prod_cyclotomic_mul_mem_regAt _ (fun d ↦ 2 * (j + k) - 2 * d + 1)
    (fun z hz ↦ quickCyclo_slice_regAt hz j k R hR) ?_ ?_ z
  · intro ζ r hζ hr hrs
    rw [Finset.mem_Icc] at hrs
    exact slice_htFreeEnergy_regAt hζ (by omega) R hR
  · intro ζ r hζ hr _
    exact quickCyclo_slice_cap hζ hr R hR

/-- The sharper denominator times `R_{j,k}` is regular at every complex number. -/
theorem quickCyclo_slice_denomSharp_mul_mem_regAt (j k : ℕ) (R : RatFunc ℚ)
    (hR : (R : ℚ⸨X⸩) = ((slice htFreeEnergy j k : ℚ⟦X⟧) : ℚ⸨X⸩)) (z : ℂ) :
    algebraMap ℚ[X] (RatFunc ℚ) (quickCyclo_denomSharp (j + k)) * R ∈ regAt z := by
  rw [quickCyclo_denomSharp]
  refine quickCyclo_prod_cyclotomic_mul_mem_regAt _ (fun d ↦ 2 * (j + k) + 3 - 4 * d)
    (fun z hz ↦ quickCyclo_slice_regAt hz j k R hR) ?_ ?_ z
  · intro ζ r hζ hr hrs
    rw [Finset.mem_Icc] at hrs
    exact slice_htFreeEnergy_regAt hζ (by omega) R hR
  · intro ζ r hζ hr hrs
    rw [Finset.mem_Icc] at hrs
    have h1 := slice_htFreeEnergy_poleCap hζ hr (j := j) (k := k) (l := j + k + 1 - 2 * r)
      (by omega) R hR
    rwa [show 2 * (j + k + 1 - 2 * r) + 1 = 2 * (j + k) + 3 - 4 * r by omega] at h1

/-- **ICR-v2, common denominator of the slices.** For every rational function `R` whose
expansion at `q = 0` is the slice `R_{j,k}` of the high-temperature free energy,
`D_{2(j+k)}(q) R(q)` is a polynomial with rational coefficients. -/
theorem quickCyclo_slice_denom_mul (j k : ℕ) (R : RatFunc ℚ)
    (hR : (R : ℚ⸨X⸩) = ((slice htFreeEnergy j k : ℚ⟦X⟧) : ℚ⸨X⸩)) :
    ∃ P : ℚ[X], algebraMap ℚ[X] (RatFunc ℚ) (quickCyclo_denom (2 * (j + k))) * R =
      algebraMap ℚ[X] (RatFunc ℚ) P :=
  quickCyclo_exists_polynomial_of_forall_regAt (quickCyclo_slice_denom_mul_mem_regAt j k R hR)

/-- **ICR-v2, "denominator dividing `D_{2n}`".** The reduced denominator of every rational
function with expansion `R_{j,k}` divides `D_{2(j+k)}(q) = ∏_{d=1}^{j+k} Φ_d(q)^{2(j+k)-2d+1}`. -/
theorem quickCyclo_slice_denom_dvd (j k : ℕ) (R : RatFunc ℚ)
    (hR : (R : ℚ⸨X⸩) = ((slice htFreeEnergy j k : ℚ⟦X⟧) : ℚ⸨X⸩)) :
    R.denom ∣ quickCyclo_denom (2 * (j + k)) := by
  obtain ⟨P, hP⟩ := quickCyclo_slice_denom_mul j k R hR
  exact quickCyclo_denom_dvd_of_mul_eq (quickCyclo_denom_ne_zero _) hP

/-- **The sharp common denominator of the slices.** The reduced denominator of every rational
function with expansion `R_{j,k}`, `j + k = n`, divides `∏_{d=1}^{⌊(n+1)/2⌋} Φ_d(q)^{2n-4d+3}`. -/
theorem quickCyclo_slice_denomSharp_dvd (j k : ℕ) (R : RatFunc ℚ)
    (hR : (R : ℚ⸨X⸩) = ((slice htFreeEnergy j k : ℚ⟦X⟧) : ℚ⸨X⸩)) :
    R.denom ∣ quickCyclo_denomSharp (j + k) := by
  obtain ⟨P, hP⟩ := quickCyclo_exists_polynomial_of_forall_regAt
    (quickCyclo_slice_denomSharp_mul_mem_regAt j k R hR)
  exact quickCyclo_denom_dvd_of_mul_eq (quickCyclo_denomSharp_ne_zero _) hP

/-- **ICR-v2 with `D̃`.** For every rational function `R` with expansion `R_{j,k}`,
`D̃_{2(j+k)}(q) R(q) = ∏_{r=1}^{j+k} (1 - q^r)^{2(j+k)-2r+1} R(q)` is a polynomial. -/
theorem quickCyclo_slice_denomTilde_mul (j k : ℕ) (R : RatFunc ℚ)
    (hR : (R : ℚ⸨X⸩) = ((slice htFreeEnergy j k : ℚ⟦X⟧) : ℚ⸨X⸩)) :
    ∃ P : ℚ[X], algebraMap ℚ[X] (RatFunc ℚ) (quickCyclo_denomTilde (2 * (j + k))) * R =
      algebraMap ℚ[X] (RatFunc ℚ) P := by
  obtain ⟨P, hP⟩ := quickCyclo_slice_denom_mul j k R hR
  obtain ⟨c, hc⟩ := quickCyclo_denom_dvd_denomTilde (2 * (j + k))
  exact ⟨c * P, by rw [hc, map_mul, map_mul, mul_right_comm, hP, mul_comm]⟩

/-! ### The transverse coefficients `T_n` -/

/-- `D_{2n} T_n` is regular at every complex number. -/
theorem quickCyclo_transverse_denom_mul_mem_regAt (n : ℕ) (R : RatFunc ℚ)
    (hR : (R : ℚ⸨X⸩) = ((transverseCoeff n : ℚ⟦X⟧) : ℚ⸨X⸩)) (z : ℂ) :
    algebraMap ℚ[X] (RatFunc ℚ) (quickCyclo_denom (2 * n)) * R ∈ regAt z := by
  rw [quickCyclo_transverse_eq_sum hR, Finset.mul_sum]
  refine Subring.sum_mem _ fun p hp ↦ ?_
  have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have h := quickCyclo_slice_denom_mul_mem_regAt p.1 p.2 _
    (coe_sliceRat p.1 p.2 (2 * n) (by omega) (by omega)) z
  rwa [hp'] at h

/-- The sharper denominator times `T_n` is regular at every complex number. -/
theorem quickCyclo_transverse_denomSharp_mul_mem_regAt (n : ℕ) (R : RatFunc ℚ)
    (hR : (R : ℚ⸨X⸩) = ((transverseCoeff n : ℚ⟦X⟧) : ℚ⸨X⸩)) (z : ℂ) :
    algebraMap ℚ[X] (RatFunc ℚ) (quickCyclo_denomSharp n) * R ∈ regAt z := by
  rw [quickCyclo_transverse_eq_sum hR, Finset.mul_sum]
  refine Subring.sum_mem _ fun p hp ↦ ?_
  have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have h := quickCyclo_slice_denomSharp_mul_mem_regAt p.1 p.2 _
    (coe_sliceRat p.1 p.2 (2 * n) (by omega) (by omega)) z
  rwa [hp'] at h

/-- **ICR-v2 (6.5): `D_{2n}(q) T_n(q) ∈ ℚ[q]`.** For every rational function `R` whose expansion
at `q = 0` is the equal-transverse coefficient `T_n = Σ_{j+k=n} R_{j,k}` of the high-temperature
free energy, `D_{2n}(q) R(q)` is a polynomial with rational coefficients, where
`D_{2n}(q) = ∏_{d=1}^{n} Φ_d(q)^{2n-2d+1}`. -/
theorem quickCyclo_transverse_denom_mul (n : ℕ) (R : RatFunc ℚ)
    (hR : (R : ℚ⸨X⸩) = ((transverseCoeff n : ℚ⟦X⟧) : ℚ⸨X⸩)) :
    ∃ P : ℚ[X], algebraMap ℚ[X] (RatFunc ℚ) (quickCyclo_denom (2 * n)) * R =
      algebraMap ℚ[X] (RatFunc ℚ) P :=
  quickCyclo_exists_polynomial_of_forall_regAt (quickCyclo_transverse_denom_mul_mem_regAt n R hR)

/-- **ICR-v2 (6.5), divisibility form.** The reduced denominator of every rational function with
expansion `T_n` divides `D_{2n}(q)`. -/
theorem quickCyclo_transverse_denom_dvd (n : ℕ) (R : RatFunc ℚ)
    (hR : (R : ℚ⸨X⸩) = ((transverseCoeff n : ℚ⟦X⟧) : ℚ⸨X⸩)) :
    R.denom ∣ quickCyclo_denom (2 * n) := by
  obtain ⟨P, hP⟩ := quickCyclo_transverse_denom_mul n R hR
  exact quickCyclo_denom_dvd_of_mul_eq (quickCyclo_denom_ne_zero _) hP

/-- **The sharp common denominator of `T_n`.** The reduced denominator of every rational function
with expansion `T_n` divides `∏_{d=1}^{⌊(n+1)/2⌋} Φ_d(q)^{2n-4d+3}`. -/
theorem quickCyclo_transverse_denomSharp_dvd (n : ℕ) (R : RatFunc ℚ)
    (hR : (R : ℚ⸨X⸩) = ((transverseCoeff n : ℚ⟦X⟧) : ℚ⸨X⸩)) :
    R.denom ∣ quickCyclo_denomSharp n := by
  obtain ⟨P, hP⟩ := quickCyclo_exists_polynomial_of_forall_regAt
    (quickCyclo_transverse_denomSharp_mul_mem_regAt n R hR)
  exact quickCyclo_denom_dvd_of_mul_eq (quickCyclo_denomSharp_ne_zero _) hP

/-- **ICR-v2 (6.5) with `D̃`.** For every rational function `R` with expansion `T_n`,
`D̃_{2n}(q) R(q) = ∏_{r=1}^{n} (1 - q^r)^{2n-2r+1} R(q)` is a polynomial. -/
theorem quickCyclo_transverse_denomTilde_mul (n : ℕ) (R : RatFunc ℚ)
    (hR : (R : ℚ⸨X⸩) = ((transverseCoeff n : ℚ⟦X⟧) : ℚ⸨X⸩)) :
    ∃ P : ℚ[X], algebraMap ℚ[X] (RatFunc ℚ) (quickCyclo_denomTilde (2 * n)) * R =
      algebraMap ℚ[X] (RatFunc ℚ) P := by
  obtain ⟨P, hP⟩ := quickCyclo_transverse_denom_mul n R hR
  obtain ⟨c, hc⟩ := quickCyclo_denom_dvd_denomTilde (2 * n)
  exact ⟨c * P, by rw [hc, map_mul, map_mul, mul_right_comm, hP, mul_comm]⟩

end Ising3D
