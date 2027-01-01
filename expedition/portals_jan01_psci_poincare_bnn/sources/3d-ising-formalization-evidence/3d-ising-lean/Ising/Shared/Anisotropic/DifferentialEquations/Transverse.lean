import Ising.Shared.Anisotropic.DifferentialEquations.Core
import Ising.Shared.Analysis.PowerSeries.RegAt
import Ising.Shared.Consequences.DifferentialEquations.Slices
import Ising.Shared.Anisotropic.Rays.SeriesCoeff

/-!
# No algebraic differential equation for the equal-transverse germ, from its pole structure

Statement C23 of `Challenge_full.lean` (Theorem A45 (N1)), conditionally on the pole structure
`TransversePoles` of the transverse coefficients `T_n(q)` of `F(q, u) = Σ_n T_n(q) uⁿ`: for every
prime `r` and every primitive `r`-th root of unity `ζ`, the rational functions `T_n`,
`n < 2r - 1`, are regular at `ζ`, and `T_{2r-1}` is not.

`equalTransverse_no_ADE_of_poles` is `not_satisfiesADE₂_of_fresh_poles` (file `ADECore.lean`)
applied to `G = F`, after translating regularity of a `RatFunc ℚ` at `ζ` (`regAt ζ`) into
regularity of the complexified power series (`regSeries ζ`).

The scaffold: `ADELayers` (layers of two-variable series), `ADETaylor` (first-order Taylor
expansion, minimal relations), `ADERegSeries` (rational series over `ℂ`, regularity, values),
`ADEPoleLemma`, `ADELinearise`, `ADEVanishing`, `ADECore`, and this file.
-/

open scoped Polynomial PowerSeries LaurentSeries

namespace Ising3D

/-- **The pole structure of the transverse coefficients** (hypothesis of the conditional form of
C23). For every prime `r` and every primitive `r`-th root of unity `ζ`:

* for `n < 2r - 1` the rational function `T_n` (the `R : RatFunc ℚ` whose expansion is
  `transverseCoeff n`) is regular at `ζ`;
* the rational function `T_{2r-1}` is not regular at `ζ`.

(The rational function `R` is unique, so "every `R`" is "the `R`". No bound on the pole order of
`T_{2r-1}` is needed.) -/
def TransversePoles : Prop :=
  ∀ r : ℕ, r.Prime → ∀ ζ : ℂ, IsPrimitiveRoot ζ r →
    (∀ n < 2 * r - 1, ∀ R : RatFunc ℚ,
      (R : ℚ⸨X⸩) = ((transverseCoeff n : ℚ⟦X⟧) : ℚ⸨X⸩) → R ∈ regAt ζ) ∧
    ∀ R : RatFunc ℚ,
      (R : ℚ⸨X⸩) = ((transverseCoeff (2 * r - 1) : ℚ⟦X⟧) : ℚ⸨X⸩) → R ∉ regAt ζ

/-- Every transverse coefficient `T_n = Σ_{j+k=n} R_{j,k}` is the expansion of a rational
function of `q` with rational coefficients (from C2, `slice_htFreeEnergy_rational`). -/
theorem ade_transverseCoeff_rational (n : ℕ) :
    ∃ R : RatFunc ℚ, (R : ℚ⸨X⸩) = ((transverseCoeff n : ℚ⟦X⟧) : ℚ⸨X⸩) := by
  classical
  have hsum : transverseCoeff n =
      ∑ k ∈ Finset.range (n + 1), slice htFreeEnergy k (n - k) := by
    ext a
    rw [transverseCoeff, PowerSeries.coeff_mk, map_sum]
    have h1 : (Finsupp.equivFunOnFinite.symm ![a, n] : Fin 2 →₀ ℕ) =
        Finsupp.single 0 a + Finsupp.single 1 n := by
      ext i
      fin_cases i <;> simp
    rw [h1, coeff_equalTransverse]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h2 : expo a k (n - k) =
        Finsupp.single 0 a + Finsupp.single 1 k + Finsupp.single 2 (n - k) := by
      ext i
      fin_cases i <;> simp [expo]
    rw [slice, PowerSeries.coeff_mk, h2]
  choose R hR using fun k : ℕ ↦ slice_htFreeEnergy_rational k (n - k)
  refine ⟨∑ k ∈ Finset.range (n + 1), R k, ?_⟩
  have h1 : ((∑ k ∈ Finset.range (n + 1), R k : RatFunc ℚ) : ℚ⸨X⸩) =
      ∑ k ∈ Finset.range (n + 1), (R k : ℚ⸨X⸩) := map_sum _ R _
  have h2 : ((∑ k ∈ Finset.range (n + 1), slice htFreeEnergy k (n - k) : ℚ⟦X⟧) : ℚ⸨X⸩) =
      ∑ k ∈ Finset.range (n + 1), ((slice htFreeEnergy k (n - k) : ℚ⟦X⟧) : ℚ⸨X⸩) :=
    map_sum (HahnSeries.ofPowerSeries ℤ ℚ) _ _
  rw [hsum, h1, h2]
  exact Finset.sum_congr rfl fun k _ ↦ hR k

/-- If the power series `T` is the expansion of the rational function `R`, then
`denom(R) * T = num(R)` as power series. -/
theorem ade_denom_mul_eq_num {R : RatFunc ℚ} {T : ℚ⟦X⟧}
    (h : (R : ℚ⸨X⸩) = ((T : ℚ⟦X⟧) : ℚ⸨X⸩)) : (R.denom : ℚ⟦X⟧) * T = (R.num : ℚ⟦X⟧) := by
  have key : (R : ℚ⸨X⸩) * ((R.denom : ℚ⟦X⟧) : ℚ⸨X⸩) = ((R.num : ℚ⟦X⟧) : ℚ⸨X⸩) := by
    rw [RatFunc.coe_coe, RatFunc.coe_coe, ← map_mul]
    congr 1
    have h := RatFunc.num_div_denom R
    have hd := RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero R)
    rw [div_eq_iff hd] at h
    exact h.symm
  rw [h, ← PowerSeries.coe_mul] at key
  rw [mul_comm]
  exact HahnSeries.ofPowerSeries_injective key

/-- The complexification of the expansion of a rational function over `ℚ` is a rational series
over `ℂ`. -/
theorem ade_map_mem_ratSeriesC {R : RatFunc ℚ} {T : ℚ⟦X⟧}
    (h : (R : ℚ⸨X⸩) = ((T : ℚ⟦X⟧) : ℚ⸨X⸩)) :
    PowerSeries.map (algebraMap ℚ ℂ) T ∈ ratSeriesC := by
  refine mem_ratSeriesC_iff.mpr ⟨R.num.map (algebraMap ℚ ℂ), R.denom.map (algebraMap ℚ ℂ),
    Polynomial.map_ne_zero (RatFunc.denom_ne_zero R), ?_⟩
  rw [Polynomial.polynomial_map_coe, Polynomial.polynomial_map_coe, ← map_mul,
    ade_denom_mul_eq_num h]

/-- Regularity at `ζ` of a rational function over `ℚ` (reduced denominator not vanishing at
`ζ`) is regularity at `ζ` of its complexified expansion (some denominator over `ℂ` not vanishing
at `ζ`). -/
theorem ade_map_mem_regSeries_iff {ζ : ℂ} {R : RatFunc ℚ} {T : ℚ⟦X⟧}
    (h : (R : ℚ⸨X⸩) = ((T : ℚ⟦X⟧) : ℚ⸨X⸩)) :
    PowerSeries.map (algebraMap ℚ ℂ) T ∈ regSeries ζ ↔ R ∈ regAt ζ := by
  have hmap : ((R.denom.map (algebraMap ℚ ℂ) : ℂ[X]) : ℂ⟦X⟧) *
      PowerSeries.map (algebraMap ℚ ℂ) T = ((R.num.map (algebraMap ℚ ℂ) : ℂ[X]) : ℂ⟦X⟧) := by
    rw [Polynomial.polynomial_map_coe, Polynomial.polynomial_map_coe, ← map_mul,
      ade_denom_mul_eq_num h]
  constructor
  · rintro ⟨N', D', hD', h'⟩ hden
    have hD'' : D'.eval ζ ≠ 0 := hD'
    have hpoly : D' * R.num.map (algebraMap ℚ ℂ) = N' * R.denom.map (algebraMap ℚ ℂ) := by
      apply Polynomial.coe_injective ℂ
      rw [Polynomial.coe_mul, Polynomial.coe_mul, ← hmap, ← h']
      ring
    have hev := congrArg (Polynomial.eval ζ) hpoly
    rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_map, Polynomial.eval_map, hden,
      mul_zero] at hev
    have hnum : Polynomial.eval₂ (algebraMap ℚ ℂ) ζ R.num = 0 :=
      (mul_eq_zero.mp hev).resolve_left hD''
    obtain ⟨a, b, hab⟩ := RatFunc.isCoprime_num_denom R
    have h1 := congrArg (Polynomial.eval₂ (algebraMap ℚ ℂ) ζ) hab
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul, hnum, hden, mul_zero,
      mul_zero, add_zero, Polynomial.eval₂_one] at h1
    exact zero_ne_one h1
  · intro hR
    refine ⟨R.num.map (algebraMap ℚ ℂ), R.denom.map (algebraMap ℚ ℂ), ?_, hmap⟩
    show (R.denom.map (algebraMap ℚ ℂ)).eval ζ ≠ 0
    rw [Polynomial.eval_map]
    exact hR

/-- The layers of the complexified equal-transverse germ are the complexified transverse
coefficients. -/
theorem uLayer_map_equalTransverse (n : ℕ) :
    uLayer n (MvPowerSeries.map (algebraMap ℚ ℂ) equalTransverse) =
      PowerSeries.map (algebraMap ℚ ℂ) (transverseCoeff n) := by
  rw [uLayer_map, transverseCoeff_eq_uLayer]

/-- **C23** (Theorem A45 (N1)), conditional on the pole structure of the transverse
coefficients: `F(q, u)` satisfies no algebraic differential equation over `ℂ(q, u)`. -/
theorem equalTransverse_no_ADE_of_poles (hpole : TransversePoles) :
    ¬ SatisfiesADE₂ (MvPowerSeries.map (algebraMap ℚ ℂ) equalTransverse) := by
  refine not_satisfiesADE₂_of_fresh_poles _ (fun n ↦ ?_) fun r₀ ↦ ?_
  · obtain ⟨R, hR⟩ := ade_transverseCoeff_rational n
    rw [uLayer_map_equalTransverse]
    exact ade_map_mem_ratSeriesC hR
  · obtain ⟨r, hr₀, hr⟩ := Nat.exists_infinite_primes r₀
    refine ⟨r, hr₀, hr, fun ζ hζ ↦ ⟨fun m hm ↦ ?_, ?_⟩⟩
    · obtain ⟨R, hR⟩ := ade_transverseCoeff_rational m
      rw [uLayer_map_equalTransverse, ade_map_mem_regSeries_iff hR]
      exact (hpole r hr ζ hζ).1 m hm R hR
    · obtain ⟨R, hR⟩ := ade_transverseCoeff_rational (2 * r - 1)
      rw [uLayer_map_equalTransverse, ade_map_mem_regSeries_iff hR]
      exact (hpole r hr ζ hζ).2 R hR

end Ising3D
