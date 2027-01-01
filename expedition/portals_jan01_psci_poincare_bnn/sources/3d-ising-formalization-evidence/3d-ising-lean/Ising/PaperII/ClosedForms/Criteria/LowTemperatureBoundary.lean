import Ising.Shared.LowTemperature.Analysis.Limit
import Ising.Shared.LowTemperature.Expansion.Bounds
import Ising.Shared.Foundations.BoxSplit

/-!
# Free boundary versus plus boundary at low temperature

The free-boundary partition function `Z_Λ(K) = partitionFn Λ (fun _ ↦ K) 0` of a finite region
`Λ ⊆ ℤ³` is compared with the plus-boundary one (free spins in `Λ`, plus spins outside, all the
bonds meeting `Λ`).

* The bonds of `Λ` are plus bonds of `Λ` (`noGoJ_lowT_bonds_subset`); for `K ≥ 0` every extra
  bond contributes `K σ σ' ≥ -K` to the plus energy, so termwise in the configuration
  `Z_Λ^{free}(K) ≤ e^{K c(Λ)} Z_Λ^{+}(K)`, `c(Λ)` the number of extra bonds
  (`noGoJ_lowT_partitionFn_le`).
* The cube `Λ_L = [0, L)³` has `3 (L³ + L²)` plus bonds and `3 (L - 1) L²` bonds, so
  `c(Λ_L) = 6 L²` (`noGoJ_lowT_card_extra`), a surface term.
* Dividing the logarithms by `L³` and letting `L → ∞` (the pressure is a limit over all boxes,
  in particular along the cubes; the plus-boundary limit is `lowTA_pressure_limit`):
  `ψ(K) ≤ 3 K + F(e^{-4K}, e^{-4K})` for `K > 6` (`noGoJ_lowT_isoPressure_le`).
-/

set_option autoImplicit false

open Filter Topology

namespace Ising3D

/-- The bonds of a region (both ends inside) are among its plus bonds (one end inside). -/
theorem noGoJ_lowT_bonds_subset (Λ : Finset Site) : bonds Λ ⊆ quickEvalHt_plusBonds Λ := by
  intro b hb
  rw [bonds, Finset.mem_filter] at hb
  exact Finset.mem_union_left _ hb.1

/-- A product of two spins is at least `-1`. -/
theorem noGoJ_lowT_neg_one_le_spin_mul (S : Finset Site) (x y : Site) :
    -1 ≤ spin S x * spin S y := by
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [spin, hx, hy]

/-- **Energy comparison.** For `K ≥ 0` the free-boundary energy of a configuration is at most
its plus-boundary energy plus `K` times the number of plus bonds that are not bonds of `Λ`. -/
theorem noGoJ_lowT_energy_le (Λ : Finset Site) {K : ℝ} (hK : 0 ≤ K) (S : Finset Site) :
    ∑ b ∈ bonds Λ, K * spin S b.1 * spin S (b.1 + unitVec b.2) ≤
      K * ((quickEvalHt_plusBonds Λ \ bonds Λ).card : ℝ) +
        quickEvalHt_energy (quickEvalHt_plusBonds Λ) (fun _ ↦ K) S := by
  rw [quickEvalHt_energy, ← Finset.sum_sdiff (noGoJ_lowT_bonds_subset Λ)]
  have h1 : -(K * ((quickEvalHt_plusBonds Λ \ bonds Λ).card : ℝ)) ≤
      ∑ b ∈ quickEvalHt_plusBonds Λ \ bonds Λ,
        K * (spin S b.1 * spin S (b.1 + unitVec b.2)) := by
    have hb : ∀ b ∈ quickEvalHt_plusBonds Λ \ bonds Λ,
        -K ≤ K * (spin S b.1 * spin S (b.1 + unitVec b.2)) := by
      intro b _
      nlinarith [noGoJ_lowT_neg_one_le_spin_mul S b.1 (b.1 + unitVec b.2)]
    calc -(K * ((quickEvalHt_plusBonds Λ \ bonds Λ).card : ℝ))
        = ∑ _b ∈ quickEvalHt_plusBonds Λ \ bonds Λ, -K := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ _ := Finset.sum_le_sum hb
  have h2 : ∑ b ∈ bonds Λ, K * spin S b.1 * spin S (b.1 + unitVec b.2) =
      ∑ b ∈ bonds Λ, K * (spin S b.1 * spin S (b.1 + unitVec b.2)) :=
    Finset.sum_congr rfl fun b _ ↦ mul_assoc _ _ _
  linarith

/-- **Free versus plus boundary.** For `K ≥ 0` and every finite region `Λ`,
`Z_Λ^{free}(K) ≤ e^{K c(Λ)} Z_Λ^{+}(K)`, where `c(Λ)` is the number of plus bonds of `Λ` that are
not bonds of `Λ`. -/
theorem noGoJ_lowT_partitionFn_le (Λ : Finset Site) {K : ℝ} (hK : 0 ≤ K) :
    partitionFn Λ (fun _ ↦ K) 0 ≤
      Real.exp (K * ((quickEvalHt_plusBonds Λ \ bonds Λ).card : ℝ)) *
        quickEvalHt_sum Λ (quickEvalHt_plusBonds Λ) (fun _ ↦ K) fun _ ↦ 1 := by
  rw [partitionFn, quickEvalHt_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun S _ ↦ ?_
  rw [boltzmann, one_mul, ← Real.exp_add, zero_mul, add_zero]
  exact Real.exp_le_exp.2 (noGoJ_lowT_energy_le Λ hK S)

/-- The cube `Λ_L` (`L ≥ 1`) has `3 (L³ + L²)` plus bonds. -/
theorem noGoJ_lowT_card_plusBonds (L : ℕ) (hL : 1 ≤ L) :
    (quickEvalHt_plusBonds (lowT_cube L)).card = 3 * (L ^ 3 + L ^ 2) := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Finset.univ)
    fun _ _ ↦ Finset.mem_univ _]
  have h : ∀ i : Fin 3,
      ((quickEvalHt_plusBonds (lowT_cube L)).filter fun b ↦ b.2 = i).card = L ^ 3 + L ^ 2 := by
    intro i
    rw [lowTM_plusBonds_filter,
      Finset.card_image_of_injective _ fun v w h ↦ (Prod.mk.inj h).1, lowTM_card_dirEnds L hL]
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- The cube `Λ_L` has `3 (L - 1) L²` bonds. -/
theorem noGoJ_lowT_card_bonds (L : ℕ) : (bonds (lowT_cube L)).card = 3 * ((L - 1) * L ^ 2) := by
  rw [lowT_cube, card_bonds_box, Fin.sum_univ_three]
  simp only [Fin.prod_univ_three]
  simp
  ring

/-- The cube `Λ_L` (`L ≥ 1`) has `6 L²` plus bonds that are not bonds of the cube. -/
theorem noGoJ_lowT_card_extra (L : ℕ) (hL : 1 ≤ L) :
    ((quickEvalHt_plusBonds (lowT_cube L) \ bonds (lowT_cube L)).card : ℝ) = 6 * (L : ℝ) ^ 2 := by
  rw [Finset.cast_card_sdiff (noGoJ_lowT_bonds_subset _), noGoJ_lowT_card_plusBonds L hL,
    noGoJ_lowT_card_bonds]
  push_cast [Nat.cast_sub hL]
  ring

/-- The isotropic coupling vector `![K, K, K]` is the constant function. -/
theorem noGoJ_lowT_vec_const (K : ℝ) : (![K, K, K] : Fin 3 → ℝ) = fun _ ↦ K := by
  funext i
  fin_cases i <;> rfl

/-- **Free versus plus boundary on the cube.** For `K ≥ 0` and `L ≥ 1`,
`Z_L^{free}(K) ≤ e^{6 K L²} Z_L^{+}(K, K)`. -/
theorem noGoJ_lowT_partitionFn_cube_le (L : ℕ) (hL : 1 ≤ L) {K : ℝ} (hK : 0 ≤ K) :
    partitionFn (lowT_cube L) (fun _ ↦ K) 0 ≤
      Real.exp (K * (6 * (L : ℝ) ^ 2)) * lowT_Z L K K := by
  have h := noGoJ_lowT_partitionFn_le (lowT_cube L) hK
  rw [noGoJ_lowT_card_extra L hL] at h
  rw [lowT_Z, noGoJ_lowT_vec_const K]
  exact h

/-- The plus-boundary partition function of the cube is positive. -/
theorem noGoJ_lowT_Z_pos (L : ℕ) (K : ℝ) : 0 < lowT_Z L K K := by
  rw [lowT_Z, quickEvalHt_sum]
  refine Finset.sum_pos (fun S _ ↦ ?_) ⟨∅, Finset.empty_mem_powerset _⟩
  rw [one_mul]
  exact Real.exp_pos _

/-- The diagonal `L ↦ (L, L, L)` tends to infinity in `ℕ³`. -/
theorem noGoJ_lowT_tendsto_diag :
    Tendsto (fun L : ℕ ↦ (fun _ ↦ L : Fin 3 → ℕ)) atTop atTop :=
  tendsto_atTop_atTop.2 fun b ↦
    ⟨Finset.univ.sup b, fun _ hn i ↦ (Finset.le_sup (Finset.mem_univ i)).trans hn⟩

/-- **The free pressure along the cubes.** `L^{-3} log Z_L^{free}(K) → ψ(K)`. -/
theorem noGoJ_lowT_tendsto_cube (K : ℝ) :
    Tendsto (fun L : ℕ ↦ Real.log (partitionFn (lowT_cube L) (fun _ ↦ K) 0) / (L : ℝ) ^ 3)
      atTop (𝓝 (isoPressure K)) := by
  refine ((tendsto_pressure (fun _ ↦ K) 0).comp noGoJ_lowT_tendsto_diag).congr fun L ↦ ?_
  simp only [Function.comp_apply, lowT_cube]
  congr 1
  push_cast
  ring

/-- **Low-temperature upper bound for the pressure.** For `K > 6`,
`ψ(K) ≤ 3 K + F(e^{-4K}, e^{-4K})`, with `F` the analytic reduced pressure of the plus-boundary
expansion. -/
theorem noGoJ_lowT_isoPressure_le {K : ℝ} (hK : 6 < K) :
    isoPressure K ≤
      3 * K + (lowTA_F ((Real.exp (-4 * K) : ℂ), (Real.exp (-4 * K) : ℂ))).re := by
  have hK0 : 0 ≤ K := by linarith
  have hplus := lowTA_pressure_limit K K hK hK
  have hcorr : Tendsto (fun L : ℕ ↦ 6 * K * (1 / (L : ℝ))) atTop (𝓝 (6 * K * 0)) :=
    tendsto_one_div_atTop_nhds_zero_nat.const_mul _
  have hlim := hcorr.add hplus
  rw [show 6 * K * 0 + (K + 2 * K +
      (lowTA_F ((Real.exp (-4 * K) : ℂ), (Real.exp (-4 * K) : ℂ))).re) =
    3 * K + (lowTA_F ((Real.exp (-4 * K) : ℂ), (Real.exp (-4 * K) : ℂ))).re by ring] at hlim
  refine le_of_tendsto_of_tendsto (noGoJ_lowT_tendsto_cube K) hlim ?_
  filter_upwards [eventually_ge_atTop 1] with L hL
  have hL0 : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.2 (by omega)
  have hL3 : (0 : ℝ) < (L : ℝ) ^ 3 := by positivity
  have hZ := partitionFn_pos (lowT_cube L) (fun _ ↦ K) 0
  have hle := Real.log_le_log hZ (noGoJ_lowT_partitionFn_cube_le L hL hK0)
  rw [Real.log_mul (Real.exp_pos _).ne' (noGoJ_lowT_Z_pos L K).ne', Real.log_exp] at hle
  have hdiv : 6 * K * (1 / (L : ℝ)) + Real.log (lowT_Z L K K) / (L : ℝ) ^ 3 =
      (K * (6 * (L : ℝ) ^ 2) + Real.log (lowT_Z L K K)) / (L : ℝ) ^ 3 := by
    field_simp
  rw [hdiv]
  exact div_le_div_of_nonneg_right hle hL3.le

end Ising3D
