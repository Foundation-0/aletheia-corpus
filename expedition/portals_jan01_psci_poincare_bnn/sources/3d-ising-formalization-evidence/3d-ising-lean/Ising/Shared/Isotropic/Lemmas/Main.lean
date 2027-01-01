import Ising.Shared.Isotropic.Lemmas.Sep
import Ising.Shared.Isotropic.Lemmas.Const
import Ising.Shared.Isotropic.Lemmas.Different
import Ising.Shared.Isotropic.Lemmas.Igusa
import Ising.Shared.Isotropic.Lemmas.Theta
import Ising.Shared.Theta.CharacteristicTwo.Gauge

/-!
# Isotropic auxiliary lemmas of the combined manuscript in their own form

Lemmas of Sections "Theta fields and normalized Hasse derivatives", "The derivative fields of the
Ising unit", "Ramification estimates and weighted growth" and Appendix "Theta coordinates, Igusa
extensions, and local estimates" of `ising_obstructions_combined.tex` whose conclusions the
library reaches by other routes, stated and proved in the manuscript's form:

* `lem:sep` (`CombIsoAuxSep.lean`): `combI_sep`, `combI_sep_of_root`, `combI_sep_field`,
  `combI_pow_two_pow_mem`. Below it is used as in the manuscript: theta fields are closed under
  `2^k`-th roots (`combI_main_root_closed`, the library's `thetaTower_sqrt_closed` and its
  `y`-analogue as special cases) and `K_d(V_d) = K_d` (`combI_main_gauge_mem`).
* `lem:gauge` constants (`CombIsoAuxConst.lean`): `A_d`, `B_d`, the power sums, `λ_d` (a `2`-adic
  unit), `c_d` (odd), and the dictionary with the library's `μ_d`; below, `eq:Ugauge` with the
  manuscript's exponents `-7 + 9λ_d` and `c_d` (`combI_main_Ugauge`).
* `lem:diff`/App. D.2 and `lem:local` (`CombIsoAuxDiff.lean`), in the library's valuation
  language for the fields `L_d = artTower_Ly n`: the offset `η = δ̃ + 1 - d ≤ (2d - 1)(d - 1)`
  (`combI_level_sharp`), the local Hasse bound `V(y^j D^{[j]} h/h) ≥ -(2j - 1)η`
  (`combI_local_hasse`) and `eq:basebound` (`combI_basebound_sharp`).
* `lem:theta-add`, equation `eq:sum` (`CombIsoAuxTheta.lean`): `Σ_r u_{m,r} = 1` and
  `ord u_{m,r} = (r² - 1)/8` at any point of order one (`combI_theta_sum`, `combI_theta_order`).
* App. D.3 (`CombIsoAuxIgusa.lean`): Igusa's curve `Y² + XY = X³ + x` (`j = x⁻¹`), duplication,
  the Kummer recurrence, the theta elements `X_m` with the same recurrence generating the theta
  fields, and their realisation by compatible points of exact order `2^m`
  (`combI_igusa_identification`).
-/

open PowerSeries

namespace Ising3D

local notation "Ω" => LaurentSeries (ZMod 2)
local notation "𝔽" => RatFunc (ZMod 2)

/-- **Root closure of the theta fields from `lem:sep`.** The theta fields `L_n^{(z)}` and
`L_d = artTower_Ly n` are algebraic over `F₂(z)`, resp. `F₂(y)`, hence (`combI_pow_two_pow_mem`)
closed under `2^k`-th roots taken in the Laurent field. -/
theorem combI_main_root_closed (n k : ℕ) (t : Ω) :
    (t ^ 2 ^ k ∈ thetaTowerField modTwoS n → t ∈ thetaTowerField modTwoS n) ∧
      (t ^ 2 ^ k ∈ artTower_Ly n → t ∈ artTower_Ly n) := by
  have := thetaTower_finiteDimensional n
  refine ⟨fun h ↦ combI_pow_two_pow_mem k h, fun h ↦ combI_pow_two_pow_mem k h⟩

/-- **`K_d(V_d) = K_d`, by the manuscript's argument.** `V_d(s)^d` lies in the theta field
(`modTwoGauge_pow_mem`: `V_d^d ∏_r u_{2d-r}^{r²} = x^{A_d}`), and `lem:sep` extracts the
`d`-th root, `d = 2ⁿ`; so `V_d(s(z)) ∈ L_n`. -/
theorem combI_main_gauge_mem (n : ℕ) :
    ((modTwoComp (thetaTowerV n) modTwoS : (ZMod 2)⟦X⟧) : Ω) ∈ thetaTowerField modTwoS n := by
  have := thetaTower_finiteDimensional n
  refine combI_pow_two_pow_mem n
    (modTwoGauge_pow_mem modTwoS modTwo_S_spec.2.1 thetaTowerField_S_ne_zero n _ ?_ ?_)
  · rw [thetaTowerField_delta]
    exact IntermediateField.algebraMap_mem _ _
  · intro r hr
    exact IntermediateField.subset_adjoin _ _ ⟨n, le_refl n, r, hr, rfl⟩

/-- **Equation `eq:Ugauge` with the manuscript's exponents** (coordinate `z`, `d = 2ⁿ`). There
are integers `c = c_d = 30λ_d - 7` (odd) and `e = -7 + 9λ_d`, both negative, and a formal unit
`Ξ` with `𝔍⁷ = (1 + z)^{-e} V_d(s)³ V_d(s³)⁹ Y^{-c} Ξ^{8d}`. Since `1 + z = (1 + y)⁻¹` and
`Y = Θ(s) = ψ(b)⁻¹`, this is `U = (1 + y)^{-7 + 9λ_d} ψ(b)^{c_d} V_d(b)³ V_d(a)⁹ Ξ^{8d}`. -/
theorem combI_main_Ugauge (n : ℕ) :
    ∃ (c e : ℤ) (Ξ : (ZMod 2)⟦X⟧), (c : ℚ) = combI_cd (2 ^ n) ∧
      (e : ℚ) = -7 + 9 * combI_lam (2 ^ n) ∧ Odd c ∧ c < 0 ∧ e < 0 ∧ constantCoeff Ξ = 1 ∧
      modTwoJz ^ 7 = (1 + X) ^ (-e).toNat * modTwoComp (thetaTowerV n) modTwoS ^ 3 *
        modTwoComp (thetaTowerV n) (modTwoS ^ 3) ^ 9 * thetaTowerY ^ (-c).toNat *
        Ξ ^ (8 * 2 ^ n) := by
  obtain ⟨-, c, e, hodd, hc, he, hcμ, heμ⟩ := combI_gauge_cd n (2 ^ n) rfl
  obtain ⟨Ξ, hΞ, hJ⟩ := thetaTower_actual_gauge n
  refine ⟨c, e, Ξ, hc, he, hodd, by omega, by omega, hΞ, ?_⟩
  have h1 : (-e).toNat = 7 + 3 * thetaTowerMu n := by omega
  have h2 : (-c).toNat = 7 + 10 * thetaTowerMu n := by omega
  rw [h1, h2]
  exact hJ

end Ising3D
