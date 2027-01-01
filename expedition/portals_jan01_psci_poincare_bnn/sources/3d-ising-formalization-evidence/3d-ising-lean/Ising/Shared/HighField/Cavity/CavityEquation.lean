import Ising.Shared.HighField.Cavity.Chain
import Ising.Shared.HighField.Cavity.Tree

/-!
# The scalar block equation: the cavity equations on the regular tree and the chain (stage K4)

On a tree the lattice gas factorises at every vertex: if the root `o` has the neighbours
`r₁, …, r_k`, lying in distinct components of the graph minus `o`, then for every finite set of
positions the occupation ratio of the root is
`ρ_o/(1 - ρ_o) = λ Π_i (1 + (β - 1) ρ_{r_i})`, where `ρ_{r_i}` is the occupation probability of
`r_i` in its component.  By the rooted exponential formula (`blockEq_exp_formula_rooted`) the
occupation probability is `λ` times the exponential generating series of the rooted connected
sums over the finite set, and these agree with the rooted connected sums of the infinite graph
up to any prescribed order once the finite set contains a large enough ball.  With `t` the
occupation ratio of the root of a branch (`(1 + β t)/(1 + t) = 1 + (β - 1) ρ_branch`):

* `blockEq_cavity_tree`: on `T₆`, `t = λ ((1 + β t)/(1 + t))⁵` and
  `ρ/(1 - ρ) = λ ((1 + β t)/(1 + t))⁶`;
* `blockEq_cavity_chain`: on the chain, `t = λ (1 + β t)/(1 + t)` and
  `ρ/(1 - ρ) = λ ((1 + β t)/(1 + t))²`;

as identities of formal power series cleared of denominators, `ρ` being the rooted connected
series `blockRed_rhoSer`.

Proof layout (all parts proved):

* `BlockEqCavityGas.lean`: the gas polynomials `Ξ_T`, `Ξ°_{T,o}` of a finite set of a general
  graph, the labelled gas sums of the Mayer bond as their coefficients, and
  `occ(T, o) · Ξ_T = Ξ°_{T,o}` for the rooted connected series `occ(T, o)` restricted to `T`;
* `BlockEqCavityFactor.lean`: the factorisation at a cut vertex
  `occ(T, o) = (1 - occ(T, o)) X Π_i (1 + (β - 1) occ(A i, r i))`, truncation
  (`occ(T, o) ≡ ρ mod X^{m+2}` if `T` contains the ball of radius `m`), invariance under graph
  isomorphisms;
* `BlockEqCavityLimit.lean`: the depth recursion `τ_{m+1} = (1 - τ_{m+1}) X (1 + (β-1) τ_m)^d`
  converges `X`-adically and its limit yields `t`;
* `BlockEqCavityChain.lean` (segments `[0, m]`, `[-m, m]`), `BlockEqCavityTreeGeom.lean` and
  `BlockEqCavityTree.lean` (balls, cones and branches of `T₆` in terms of reduced words): the
  depth recursions on the two graphs.
-/

open scoped PowerSeries

namespace Ising3D

noncomputable section

open Classical

/-- **Cavity equations on `T₆`** (formal, denominators cleared): there is a series `t` without
constant term with `t (1 + t)⁵ = λ (1 + β t)⁵` and `ρ (1 + t)⁶ = (1 - ρ) λ (1 + β t)⁶`, `ρ` the
rooted connected series of the tree. -/
theorem blockEq_cavity_tree (β : ℝ) :
    ∃ t : ℝ⟦X⟧, PowerSeries.constantCoeff t = 0 ∧
      t * (1 + t) ^ 5 = PowerSeries.X * (1 + PowerSeries.C β * t) ^ 5 ∧
      blockRed_rhoSer blockRed_treeGraph 1 β * (1 + t) ^ 6 =
        (1 - blockRed_rhoSer blockRed_treeGraph 1 β) * PowerSeries.X *
          (1 + PowerSeries.C β * t) ^ 6 :=
  blockEq_cav_tree_main β

/-- **Cavity equations on the chain** (formal, denominators cleared): there is a series `t`
without constant term with `t (1 + t) = λ (1 + β t)` and `ρ (1 + t)² = (1 - ρ) λ (1 + β t)²`,
`ρ` the rooted connected series of the chain. -/
theorem blockEq_cavity_chain (β : ℝ) :
    ∃ t : ℝ⟦X⟧, PowerSeries.constantCoeff t = 0 ∧
      t * (1 + t) = PowerSeries.X * (1 + PowerSeries.C β * t) ∧
      blockRed_rhoSer blockRed_chainGraph 0 β * (1 + t) ^ 2 =
        (1 - blockRed_rhoSer blockRed_chainGraph 0 β) * PowerSeries.X *
          (1 + PowerSeries.C β * t) ^ 2 := by
  obtain ⟨t, h0, h1, h2⟩ := blockEq_cav_chain_main β
  rw [pow_one, pow_one] at h1
  exact ⟨t, h0, h1, h2⟩

end

end Ising3D
