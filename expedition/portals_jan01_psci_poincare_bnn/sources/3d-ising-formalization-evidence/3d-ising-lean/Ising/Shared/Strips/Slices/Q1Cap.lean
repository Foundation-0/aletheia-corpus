import Ising.Shared.Strips.Slices.CycloPoles

/-!
# The pole cap at `q = 1` for the slices (upstream claim Q1-CAP-v1)

Upstream claim Q1-CAP-v1 ("direct connected-kernel `q = 1` pole cap"): for `j, k ≥ 0` with
`j + k ≥ 1`, the coefficient `R_{j,k}(q)` of `y^{2j} z^{2k}` in the bulk high-temperature
reduced-pressure germ is a rational function of `q` with

`poleord_{q = 1} R_{j,k} ≤ 2 (j + k) - 1`,

equivalently `(1 - q)^{2(j+k)-1} R_{j,k}(q)` is holomorphic at `q = 1`; the finite-`L` coefficient
after the longitudinal limit obeys the same bound.

In the library `R_{j,k} = slice htFreeEnergy j k` (a power series in `q`, the expansion of a
rational function by `slice_htFreeEnergy_rational`), and the claim is the case `r = 1`, `ζ = 1` of
the pole-order cap `slice_htFreeEnergy_poleCap` of `ChallengeTopPoleCap.lean`: for `r = 1` the
hypothesis `j + k = (2r - 1) + l` reads `l = j + k - 1` and the cap `2l + 1` is `2(j + k) - 1`.

* `quickQ1Cap_regAt_one`: `(1 - q)^{2(j+k)-1} R_{j,k}` is regular at `q = 1`.
* `quickQ1Cap_poleOrder`, `quickQ1Cap_poleOrder_rat`: `1` is a root of multiplicity at most
  `2(j + k) - 1` of the reduced denominator of `R_{j,k}` (over `ℂ` and over `ℚ`).
* `quickQ1Cap_statement`: the claim in the upstream wording: `R_{j,k}` is the expansion of a
  rational function of `q` that is regular at `q = 0`, has poles only at roots of unity
  (`QuickCycloPoles.lean`), and has pole order at most `2(j + k) - 1` at `q = 1`.
* `quickQ1Cap_strip_regAt_one`, `quickQ1Cap_strip_poleOrder`: the same bound for the finite
  cross-section `W × W'` after the longitudinal limit (the coefficient of `y^{2j} z^{2k}` in
  `log` of the limiting ratio `stripRatio W W'` of the strip partition functions; the upstream
  finite-`L` coefficient is this coefficient for `W = W' = L` divided by the number `L²` of
  sites of the cross-section).

The statements are relative to the library definitions: the upstream description of `R_{j,k}`
as an iterated limit of cumulants of independent stationary spin chains, and its expression by
connected transverse-carrier contributions, are not part of the library and are not restated.
-/

open scoped Polynomial PowerSeries LaurentSeries

namespace Ising3D

/-- **Q1-CAP-v1, "holomorphic after multiplication" form.** For `j + k ≥ 1` and every rational
function `R` whose expansion at `q = 0` is the slice `R_{j,k}` of the high-temperature free
energy, `(1 - q)^{2(j+k)-1} R` is regular at `q = 1`. -/
theorem quickQ1Cap_regAt_one {j k : ℕ} (hjk : 1 ≤ j + k) (R : RatFunc ℚ)
    (hR : (R : ℚ⸨X⸩) = ((slice htFreeEnergy j k : ℚ⟦X⟧) : ℚ⸨X⸩)) :
    (1 - (RatFunc.X : RatFunc ℚ)) ^ (2 * (j + k) - 1) * R ∈ regAt 1 := by
  have h := slice_htFreeEnergy_poleCap (ζ := 1) (r := 1) IsPrimitiveRoot.one one_pos
    (j := j) (k := k) (l := j + k - 1) (by omega) R hR
  rwa [pow_one, show 2 * (j + k - 1) + 1 = 2 * (j + k) - 1 by omega] at h

/-- **Q1-CAP-v1, pole order.** For `j + k ≥ 1` the pole order of `R_{j,k}` at `q = 1` is at most
`2(j + k) - 1`: for every rational function `R` whose expansion at `q = 0` is `R_{j,k}`, the
point `1` is a root of multiplicity at most `2(j + k) - 1` of the reduced denominator of `R`
(viewed over `ℂ`, as in `toppole_cap`). -/
theorem quickQ1Cap_poleOrder {j k : ℕ} (hjk : 1 ≤ j + k) (R : RatFunc ℚ)
    (hR : (R : ℚ⸨X⸩) = ((slice htFreeEnergy j k : ℚ⟦X⟧) : ℚ⸨X⸩)) :
    (R.denom.map (algebraMap ℚ ℂ)).rootMultiplicity 1 ≤ 2 * (j + k) - 1 := by
  refine polarAt_rootMultiplicity_le IsPrimitiveRoot.one one_pos ?_
  rw [pow_one]
  exact quickQ1Cap_regAt_one hjk R hR

/-- The multiplicity of a rational root of a rational polynomial does not change over `ℂ`. -/
theorem quickQ1Cap_rootMultiplicity_map (p : ℚ[X]) (a : ℚ) :
    (p.map (algebraMap ℚ ℂ)).rootMultiplicity (algebraMap ℚ ℂ a) = p.rootMultiplicity a :=
  (Polynomial.eq_rootMultiplicity_map (algebraMap ℚ ℂ).injective a).symm

/-- **Q1-CAP-v1, pole order over `ℚ`.** For `j + k ≥ 1` and every rational function `R` whose
expansion at `q = 0` is `R_{j,k}`, the factor `q - 1` divides the reduced denominator of `R` at
most `2(j + k) - 1` times. -/
theorem quickQ1Cap_poleOrder_rat {j k : ℕ} (hjk : 1 ≤ j + k) (R : RatFunc ℚ)
    (hR : (R : ℚ⸨X⸩) = ((slice htFreeEnergy j k : ℚ⟦X⟧) : ℚ⸨X⸩)) :
    R.denom.rootMultiplicity 1 ≤ 2 * (j + k) - 1 := by
  have h := quickQ1Cap_poleOrder hjk R hR
  rwa [← map_one (algebraMap ℚ ℂ), quickQ1Cap_rootMultiplicity_map] at h

/-- **Q1-CAP-v1 in the upstream wording.** For `j, k ≥ 0` with `j + k ≥ 1` the slice `R_{j,k}`
of the high-temperature free energy is the expansion of a rational function `R ∈ ℚ(q)` that is
regular at `q = 0`, whose poles in `ℂ` are roots of unity, and whose pole order at `q = 1` is at
most `2(j + k) - 1`; equivalently `(1 - q)^{2(j+k)-1} R` is regular at `q = 1`. -/
theorem quickQ1Cap_statement {j k : ℕ} (hjk : 1 ≤ j + k) :
    ∃ R : RatFunc ℚ, (R : ℚ⸨X⸩) = ((slice htFreeEnergy j k : ℚ⟦X⟧) : ℚ⸨X⸩) ∧
      R ∈ regAt 0 ∧
      (∀ z : ℂ, Polynomial.aeval z R.denom = 0 → ∃ m : ℕ, 0 < m ∧ z ^ m = 1) ∧
      (R.denom.map (algebraMap ℚ ℂ)).rootMultiplicity 1 ≤ 2 * (j + k) - 1 ∧
      R.denom.rootMultiplicity 1 ≤ 2 * (j + k) - 1 ∧
      (1 - (RatFunc.X : RatFunc ℚ)) ^ (2 * (j + k) - 1) * R ∈ regAt 1 :=
  have hR := coe_sliceRat j k (2 * j + 2 * k) (by omega) (by omega)
  ⟨_, hR, quickCyclo_slice_regAt_zero j k _ hR,
    fun _ hz ↦ quickCyclo_slice_pole_pow_eq_one _ hR hz, quickQ1Cap_poleOrder hjk _ hR,
    quickQ1Cap_poleOrder_rat hjk _ hR, quickQ1Cap_regAt_one hjk _ hR⟩

/-- **Q1-CAP-v1 at a finite cross-section.** The finite-`L` coefficient after the longitudinal
limit obeys the same bound: for `j + k ≥ 1`, every cross-section `W × W'` and every rational
function `R` whose expansion at `q = 0` is the coefficient of `y^{2j} z^{2k}` in `log` of the
limiting ratio `stripRatio W W'` of the strip partition functions (as a series in `q = x²`),
`(1 - q)^{2(j+k)-1} R` is regular at `q = 1`. -/
theorem quickQ1Cap_strip_regAt_one {j k : ℕ} (hjk : 1 ≤ j + k) (W W' : ℕ) (R : RatFunc ℚ)
    (hR : (R : ℚ⸨X⸩) = ((evenContract (slice ((PowerSeries.log ℚ).subst
      (stripRatio W W' - 1)) (2 * j) (2 * k)) : ℚ⟦X⟧) : ℚ⸨X⸩)) :
    (1 - (RatFunc.X : RatFunc ℚ)) ^ (2 * (j + k) - 1) * R ∈ regAt 1 := by
  have hb := coe_bondDirSum W W' (2 * j + 2 * k) (K := 2 * k) (by omega)
  rw [Nat.add_sub_cancel] at hb
  have hRe : R = bondDirSum (crossSection W W') (2 * j + 2 * k) (2 * k) :=
    coe_ratFunc_injective (hR.trans hb.symm)
  rw [hRe]
  have h := bondDirSum_mem_polarAt (ζ := 1) (r := 1) IsPrimitiveRoot.one (crossSection W W')
    (2 * j + 2 * k) (2 * k)
  rwa [mem_polarAt_iff, pow_one,
    show 2 * j + 2 * k + 3 - 4 * 1 = 2 * (j + k) - 1 by omega] at h

/-- **Q1-CAP-v1 at a finite cross-section, pole order.** For `j + k ≥ 1` and every cross-section
`W × W'`, the factor `q - 1` divides the reduced denominator of the coefficient of
`y^{2j} z^{2k}` in `log (stripRatio W W')` at most `2(j + k) - 1` times. -/
theorem quickQ1Cap_strip_poleOrder {j k : ℕ} (hjk : 1 ≤ j + k) (W W' : ℕ) (R : RatFunc ℚ)
    (hR : (R : ℚ⸨X⸩) = ((evenContract (slice ((PowerSeries.log ℚ).subst
      (stripRatio W W' - 1)) (2 * j) (2 * k)) : ℚ⟦X⟧) : ℚ⸨X⸩)) :
    R.denom.rootMultiplicity 1 ≤ 2 * (j + k) - 1 := by
  have h := polarAt_rootMultiplicity_le (ζ := 1) (k := 2 * (j + k) - 1) (R := R)
    IsPrimitiveRoot.one one_pos (by rw [pow_one]; exact quickQ1Cap_strip_regAt_one hjk W W' R hR)
  rwa [← map_one (algebraMap ℚ ℂ), quickQ1Cap_rootMultiplicity_map] at h

end Ising3D
