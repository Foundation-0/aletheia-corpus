import Ising.Shared.HighField.Virial.Analytic
import Ising.Shared.HighField.Virial.Mayer
import Ising.Shared.HighField.Virial.Tree
import Ising.Shared.HighField.Virial.Zero
import Ising.Shared.HighField.Virial.Controls

/-!
# The scalar block (virial) equation for the high-field pressure: main statements

SCALAR-BLOCK-REDUCTION-v1 (`block_statement.md`): for `K ≥ 0`, `a = e^{-12K}`, `β = e^{4K}`,
`R_K = a²/32`, the high-field scalar `F_K = hfScalar K` is characterised near `z = 0` through the
density `ρ = z F_K'(z)` by the single scalar equation

`ρ = a z A_K(ρ)⁶ (1 - ρ)⁻⁵ exp I_K(ρ)`,

where `I_K` is the difference of the rooted block series of `ℤ³` and of the 6-regular tree, and
`F_K = ρ + B_K(ρ) - ρ B_K'(ρ)` (Legendre form).

The 17 locked statements of the catalog skeleton are distributed as follows.

* Stage 1 `blockRed_blockSum_cubic_eq_finset` (`BlockEqLocal`), Stage 2
  `blockRed_mayerCoeff_eq_connSum` (`BlockEqMayer`), Stage 3 `blockRed_blockTree_cubic`,
  `blockRed_blockTree_tree` (`BlockEqBlockTree`), Stage 4 `blockRed_tree_hasSum`
  (`BlockEqTree`), Stage 5 `blockRed_density_inverse` (`BlockEqInverse`);
* Claim 1: `blockRed_summable`, `blockRed_branches` (`BlockEqBranch`), `blockRed_bder_eq`;
* Claim 2: `blockRed_density_physical`, `blockRed_density_unique`, `blockRed_scalar_legendre`;
* Claim 3: `blockRed_global_selection`;
* Claim 4: `blockRed_kernelCoeff_low`, `blockRed_kernelCoeff_three_pos` (`BlockEqControls`),
  `blockRed_zero_coupling` (`BlockEqZero`);
* Claim 5: `blockRed_chain_control`.

Claims 1–3 are derived here from the conditional analytic theorems of `BlockEqAnalytic` (which
take Stages 2, 3, 4 as explicit hypotheses) by inserting the stage statements.  All stages are
proved: the Mayer bridge through the exponential formula for labelled graphs with positions
(`BlockEqExpFormula`, `BlockEqMayer`), the block-tree identity through the root-component and
block-with-pendants decompositions (`BlockEqBtCut`, `BlockEqBtDecomp`, `BlockEqBtSumA`,
`BlockEqBtSumB`, `BlockEqBlockTree`), and the tree evaluation through the cavity equations
(`BlockEqCavity`, `BlockEqTree`).
-/

open Filter Topology Metric
open scoped PowerSeries

namespace Ising3D

noncomputable section

/-- Stage 2 in the form of the hypothesis of the analytic part. -/
theorem blockEq_main_mayerHyp (K : ℝ) : BlockEqMayerHyp K :=
  fun m ↦ blockRed_mayerCoeff_eq_connSum K m

/-- Stage 3 in the form of the hypothesis of the analytic part. -/
theorem blockEq_main_treeIdHyp (K : ℝ) : BlockEqTreeIdHyp K :=
  blockRed_blockTree_cubic (blockRed_beta K)

/-- Stage 4 in the form of the hypothesis of the analytic part. -/
theorem blockEq_main_treeSumHyp {K : ℝ} (hK : 0 ≤ K) : BlockEqTreeSumHyp K :=
  fun _ hρ ↦ blockRed_tree_hasSum hK hρ

/-- **Claim 1 (convergence).** `B_K'`, `B_K` and `I_K` converge as ordinary scalar power series
on `|ρ| < a²/32`. -/
theorem blockRed_summable {K : ℝ} (hK : 0 ≤ K) {ρ : ℂ} (hρ : ‖ρ‖ < blockRed_radius K) :
    Summable (fun m : ℕ ↦ (blockRed_bderCoeff K m : ℂ) * ρ ^ m) ∧
      Summable (fun m : ℕ ↦
        ((blockRed_SZ K (m + 1) / (m + 2).factorial : ℝ) : ℂ) * ρ ^ (m + 2)) ∧
      Summable (fun m : ℕ ↦ (blockRed_kernelCoeff K m : ℂ) * ρ ^ m) :=
  blockEq_an_summable hK (blockEq_main_mayerHyp K) (blockEq_main_treeIdHyp K)
    (blockEq_main_treeSumHyp hK) hρ

/-- **Claim 1 (`B_K' = g_K + I_K`).** -/
theorem blockRed_bder_eq {K : ℝ} (hK : 0 ≤ K) {ρ : ℂ} (hρ : ‖ρ‖ < blockRed_radius K) :
    blockRed_bder K ρ = blockRed_g K ρ + blockRed_kernel K ρ :=
  blockEq_an_bder_eq_g_add_kernel hK (blockEq_main_mayerHyp K) (blockEq_main_treeIdHyp K)
    (blockEq_main_treeSumHyp hK) hρ

/-- **Claim 2 (existence: the physical density solves the equation).** -/
theorem blockRed_density_physical {K : ℝ} (hK : 0 ≤ K) :
    ∀ᶠ z in 𝓝 (0 : ℂ), blockRed_DensityEq K z (z * deriv (hfScalar K) z) := by
  have ha0 : 0 < blockRed_act K := blockEq_act_pos K
  filter_upwards [ball_mem_nhds (0 : ℂ) (by positivity : 0 < blockRed_act K / 64)] with z hz
  exact blockEq_an_density_physical hK (blockEq_main_mayerHyp K) (blockEq_main_treeIdHyp K)
    (blockEq_main_treeSumHyp hK) (mem_ball_zero_iff.1 hz)

/-- **Claim 2 (uniqueness of the holomorphic germ).** -/
theorem blockRed_density_unique {K : ℝ} (hK : 0 ≤ K) {r₁ r₂ : ℂ → ℂ}
    (h₁ : AnalyticAt ℂ r₁ 0) (h₂ : AnalyticAt ℂ r₂ 0) (h₁0 : r₁ 0 = 0) (h₂0 : r₂ 0 = 0)
    (e₁ : ∀ᶠ z in 𝓝 (0 : ℂ), blockRed_DensityEq K z (r₁ z))
    (e₂ : ∀ᶠ z in 𝓝 (0 : ℂ), blockRed_DensityEq K z (r₂ z)) :
    r₁ =ᶠ[𝓝 0] r₂ :=
  blockEq_an_density_unique hK (blockEq_main_mayerHyp K) (blockEq_main_treeIdHyp K)
    (blockEq_main_treeSumHyp hK) h₁.continuousAt h₂.continuousAt h₁0 h₂0 e₁ e₂

/-- **Claim 2 (Legendre form).** Near `0`, `F_K = ρ + B_K(ρ) - ρ B_K'(ρ)` with `ρ = z F_K'`. -/
theorem blockRed_scalar_legendre {K : ℝ} (hK : 0 ≤ K) :
    ∀ᶠ z in 𝓝 (0 : ℂ), hfScalar K z =
      z * deriv (hfScalar K) z + blockRed_bfun K (z * deriv (hfScalar K) z) -
        z * deriv (hfScalar K) z * blockRed_bder K (z * deriv (hfScalar K) z) := by
  have ha0 : 0 < blockRed_act K := blockEq_act_pos K
  filter_upwards [ball_mem_nhds (0 : ℂ) (by positivity : 0 < blockRed_act K / 64)] with z hz
  exact blockEq_an_legendre hK (blockEq_main_mayerHyp K) (blockEq_main_treeIdHyp K)
    (mem_ball_zero_iff.1 hz)

/-- **Claim 3 (global selection and zero-field recovery).** A holomorphic `G` on the unit disc
with `G(0) = 0` whose density `z G'(z)` obeys the scalar equation near `0` is `F_K` on the whole
disc, and recovers `ψ(K) = 3K + G(1⁻)`. -/
theorem blockRed_global_selection {K : ℝ} (hK : 0 ≤ K) {G : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G (ball 0 1)) (hG0 : G 0 = 0)
    (heq : ∀ᶠ z in 𝓝 (0 : ℂ), blockRed_DensityEq K z (z * deriv G z)) :
    Set.EqOn G (hfScalar K) (ball 0 1) ∧ isoPressure K = hfScalarZeroField K G :=
  blockEq_an_global_selection hK (blockEq_main_mayerHyp K) (blockEq_main_treeIdHyp K)
    (blockEq_main_treeSumHyp hK) hG hG0 heq

/-- **Claim 5 (one-dimensional control).** On the chain (`D = 2`), with `a = w²`,
`A₁(ρ) = (1 - 2ρ + √(1 + 4(β-1)ρ(1-ρ)))/2`, `β = w⁻²`: the chain block series is
`2 log A₁(ρ) - log(1 - ρ)` near `0`, and the density `ρ = z μ'(z)/μ(z)` of
`μ(z) = (1 + z + √((1-z)² + 4zw²))/2` satisfies `ρ = a z A₁(ρ)²/(1 - ρ)` near `z = 0`. -/
theorem blockRed_chain_control {K : ℝ} (hK : 0 ≤ K) :
    (∀ᶠ ρ in 𝓝 (0 : ℂ), HasSum (fun m : ℕ ↦
        ((blockRed_blockSum blockRed_chainGraph 0 (blockRed_beta K) m / m.factorial : ℝ) : ℂ) *
          ρ ^ m)
      (2 * Complex.log
          ((1 - 2 * ρ + (1 + 4 * ((blockRed_beta K : ℂ) - 1) * ρ * (1 - ρ)) ^ (1 / 2 : ℂ)) / 2)
        - Complex.log (1 - ρ))) ∧
    ∀ᶠ z in 𝓝 (0 : ℂ),
      let w : ℂ := (Real.exp (-2 * K) : ℂ)
      let μ : ℂ → ℂ := fun z ↦ (1 + z + ((1 - z) ^ 2 + 4 * z * w ^ 2) ^ (1 / 2 : ℂ)) / 2
      let r : ℂ := z * deriv μ z / μ z
      r = w ^ 2 * z *
          ((1 - 2 * r +
            (1 + 4 * ((blockRed_beta K : ℂ) - 1) * r * (1 - r)) ^ (1 / 2 : ℂ)) / 2) ^ 2 /
        (1 - r) :=
  ⟨blockEq_chain_series hK, blockEq_chain_density hK⟩

end

end Ising3D
