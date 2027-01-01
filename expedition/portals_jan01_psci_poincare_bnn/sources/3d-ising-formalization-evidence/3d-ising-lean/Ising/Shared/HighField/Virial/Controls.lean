import Ising.Shared.HighField.Virial.ControlsHosts
import Ising.Shared.HighField.Virial.ControlsChain

/-!
# The scalar block equation: the first lattice correction and the chain density (stage K7)

* `blockRed_kernelCoeff_low`: `S_{n,ℤ³} = S_{n,T₆}` for `n = 1, 2, 3`, and the coefficient of
  `ρ³` in `I_K` is `12(β - 1)⁴`.  Both graphs are 6-regular and triangle-free, so every diagram
  on at most three distinct sites has the same weight on both; with four distinct positions a
  block on four vertices in a triangle-free graph is a 4-cycle; there are three labelled
  4-cycles, each with `24` rooted injective embeddings in `ℤ³` and none in the tree, so
  `S_{4,ℤ³} - S_{4,T₆} = 3 · 24 (β - 1)⁴` and the coefficient is `72/3! = 12`.
* `blockRed_kernelCoeff_three_pos`: for `K > 0` the correction is nonzero.
* `blockEq_chain_density`: the one-dimensional control, analytic half: the density
  `ρ = z μ'(z)/μ(z)` of the transfer eigenvalue `μ(z) = (1 + z + √((1-z)² + 4zw²))/2` solves
  `ρ = w² z A₁(ρ)²/(1 - ρ)` near `z = 0`.

The proofs live in the helper files: `BlockEqControlsSum` (transfer identity and iterated
sums), `BlockEqControlsBlocks` (the blocks on at most four labels), `BlockEqControlsEval`
(the block sums of a 6-regular triangle-free graph: `S_2 = -1 + 6u`, `S_3 = -1 - 18u²`,
`S_4 = -2 + 36u² + 120u³ - 198u⁴ + 3u⁴ W`, `u = β - 1`, `W` the number of closed walks of length
four at the root), `BlockEqControlsHosts` (`W = 90` on `ℤ³`, `W = 66` on `T₆`) and
`BlockEqControlsChain` (the chain density).
-/

open Filter Topology Metric
open scoped PowerSeries

namespace Ising3D

noncomputable section

open Classical

/-- **Claim 4 (first lattice correction).** `S_{n,ℤ³} = S_{n,T₆}` for `n = 1, 2, 3`, and the
coefficient of `ρ³` in `I_K` is `12(β - 1)⁴` (three labelled 4-cycles, 24 rooted embeddings
each, `3 · 24 / 3! = 12`); every real `K`. -/
theorem blockRed_kernelCoeff_low (K : ℝ) :
    blockRed_kernelCoeff K 0 = 0 ∧ blockRed_kernelCoeff K 1 = 0 ∧ blockRed_kernelCoeff K 2 = 0 ∧
      blockRed_kernelCoeff K 3 = 12 * (blockRed_beta K - 1) ^ 4 := by
  refine ⟨blockEq_kernelCoeff_zero K, ?_, ?_, ?_⟩
  · unfold blockRed_kernelCoeff blockRed_SZ blockRed_ST
    rw [blockEq_ctrl_cubic_one, blockEq_ctrl_tree_one, sub_self, zero_div]
  · unfold blockRed_kernelCoeff blockRed_SZ blockRed_ST
    rw [blockEq_ctrl_cubic_two, blockEq_ctrl_tree_two, sub_self, zero_div]
  · unfold blockRed_kernelCoeff blockRed_SZ blockRed_ST
    rw [blockEq_ctrl_cubic_three, blockEq_ctrl_tree_three]
    have h : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [h]
    ring

/-- **Claim 4 (`K > 0`: the correction is nonzero).** -/
theorem blockRed_kernelCoeff_three_pos {K : ℝ} (hK : 0 < K) : 0 < blockRed_kernelCoeff K 3 := by
  rw [(blockRed_kernelCoeff_low K).2.2.2]
  have h : 1 < blockRed_beta K := Real.one_lt_exp_iff.2 (by linarith)
  have h' : 0 < blockRed_beta K - 1 := by linarith
  positivity

set_option linter.unusedVariables false in
/-- **Claim 5 (one-dimensional control, analytic half).** With `a = w²`, `β = w⁻²`,
`A₁(ρ) = (1 - 2ρ + √(1 + 4(β-1)ρ(1-ρ)))/2`: the density `ρ = z μ'(z)/μ(z)` of
`μ(z) = (1 + z + √((1-z)² + 4zw²))/2` satisfies `ρ = a z A₁(ρ)²/(1 - ρ)` near `z = 0`.  (The
identity holds for every real `K`, `blockEq_ctrl_chain_density`; the hypothesis `0 ≤ K` of the
catalog statement is not used.) -/
theorem blockEq_chain_density {K : ℝ} (hK : 0 ≤ K) :
    ∀ᶠ z in 𝓝 (0 : ℂ),
      let w : ℂ := (Real.exp (-2 * K) : ℂ)
      let μ : ℂ → ℂ := fun z ↦ (1 + z + ((1 - z) ^ 2 + 4 * z * w ^ 2) ^ (1 / 2 : ℂ)) / 2
      let r : ℂ := z * deriv μ z / μ z
      r = w ^ 2 * z *
          ((1 - 2 * r +
            (1 + 4 * ((blockRed_beta K : ℂ) - 1) * r * (1 - r)) ^ (1 / 2 : ℂ)) / 2) ^ 2 /
        (1 - r) :=
  blockEq_ctrl_chain_density K

end

end Ising3D
