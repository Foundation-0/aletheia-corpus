import Ising.Shared.HighField.BlockTrees.SumA
import Ising.Shared.HighField.BlockTrees.SumB

/-!
# The scalar block equation: the block-tree identity (stage K3)

For a locally finite host graph whose rooted connected sums do not depend on the root (the cubic
lattice, the tree `T₆`, the chain), the rooted connected series
`ρ(λ) = Σ_{n ≥ 1} c_n λⁿ/(n-1)!` and the block series `B'(ρ) = Σ_{m ≥ 1} S_{m+1} ρ^m/m!` satisfy
the formal identity

`ρ = λ exp(B'(ρ))`   (`blockEq_blockTree_general`).

Mechanism (classical Mayer virial theory, with repeated positions allowed):

* step A (`blockEq_bt_connSum_succ`, `BlockEqBtSumA.lean`): a rooted connected labelled graph is
  the root together with the set of the components of the graph minus the root, each with its
  edges to the root; in exponential generating series, `ρ/λ = exp(N)`, `N = Σ_n N_n λⁿ/n!` the
  series of the rooted connected graphs whose root is not a cut vertex;
* step B (`blockEq_bt_ncSer_eq`, `BlockEqBtSumB.lean`): a connected graph whose root is not a cut
  vertex is the unique block containing the root together with a rooted connected graph
  attached at each non-root vertex of the block; edge weights multiply, position sums factor,
  and root independence makes every attached rooted sum equal to the one rooted at `o`:
  `N = B'(ρ)`.

Stage 3 of the catalog skeleton: `blockRed_blockTree_cubic`, `blockRed_blockTree_tree`; the
chain instance is `blockEq_blockTree_chain`.  The statements of this file are derived from
steps A and B without further gaps.
-/

open Filter Topology Metric
open scoped PowerSeries

namespace Ising3D

noncomputable section

open Classical

/-- **The block-tree identity** `ρ = λ exp(B'(ρ))` for a locally finite host graph whose rooted
connected sums do not depend on the root. -/
theorem blockEq_blockTree_general {V : Type*} (G : SimpleGraph V)
    (hG : ∀ v : V, (G.neighborSet v).Finite) (o : V) (β : ℝ)
    (hroot : ∀ (x : V) (m : ℕ), blockRed_connSum G x β m = blockRed_connSum G o β m) :
    blockRed_rhoSer G o β =
      PowerSeries.X * (PowerSeries.exp ℝ).subst
        ((blockRed_bderSer G o β).subst (blockRed_rhoSer G o β)) := by
  have hC := blockEq_expf_of_rec (blockRed_connSum G o β) (blockEq_bt_ncRootSum G o β)
    (blockEq_connSum_zero G o β) (blockEq_bt_ncRootSum_zero G o β)
    (blockEq_bt_connSum_succ G hG o β)
  rw [← blockEq_bt_ncSer_eq G hG o β hroot, ← hC]
  ext n
  rcases n with _ | n
  · simp [blockRed_rhoSer]
  · rw [blockEq_coeff_rhoSer_succ, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]

/-- **Stage 3 (block-tree identity, formal, `ℤ³`).** `ρ = λ exp(B'(ρ))` in `ℝ[[λ]]`. -/
theorem blockRed_blockTree_cubic (β : ℝ) :
    blockRed_rhoSer blockRed_cubicGraph 0 β =
      PowerSeries.X * (PowerSeries.exp ℝ).subst
        ((blockRed_bderSer blockRed_cubicGraph 0 β).subst
          (blockRed_rhoSer blockRed_cubicGraph 0 β)) :=
  blockEq_blockTree_general blockRed_cubicGraph blockEq_cubic_locallyFinite 0 β
    fun x m ↦ blockEq_connSum_cubic_root x β m

/-- **Stage 3' (block-tree identity, formal, `T₆`).** -/
theorem blockRed_blockTree_tree (β : ℝ) :
    blockRed_rhoSer blockRed_treeGraph 1 β =
      PowerSeries.X * (PowerSeries.exp ℝ).subst
        ((blockRed_bderSer blockRed_treeGraph 1 β).subst
          (blockRed_rhoSer blockRed_treeGraph 1 β)) :=
  blockEq_blockTree_general blockRed_treeGraph blockEq_tree_locallyFinite 1 β
    fun x m ↦ blockEq_connSum_tree_root x β m

/-! ### The chain -/

/-- Adjacency in the chain. -/
theorem blockEq_bt_chain_adj (x y : ℤ) :
    blockRed_chainGraph.Adj x y ↔ x ≠ y ∧ (y = x + 1 ∨ x = y + 1) := by
  unfold blockRed_chainGraph
  rw [SimpleGraph.fromRel_adj]

/-- The Mayer bond of the chain is translation invariant. -/
theorem blockEq_bt_mayerF_chain_add (β : ℝ) (x y t : ℤ) :
    blockRed_mayerF blockRed_chainGraph β (x + t) (y + t) =
      blockRed_mayerF blockRed_chainGraph β x y := by
  have h : blockRed_chainGraph.Adj (x + t) (y + t) ↔ blockRed_chainGraph.Adj x y := by
    rw [blockEq_bt_chain_adj, blockEq_bt_chain_adj]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, by omega⟩
  unfold blockRed_mayerF
  simp only [add_left_inj, h]
  congr

/-- Translating all positions does not change a chain weight. -/
theorem blockEq_bt_weight_chain_add (β : ℝ) {n : ℕ} (H : SimpleGraph (Fin n)) (x : Fin n → ℤ)
    (t : ℤ) :
    blockRed_weight blockRed_chainGraph β H (fun i ↦ x i + t) =
      blockRed_weight blockRed_chainGraph β H x := by
  unfold blockRed_weight
  simp only [blockEq_bt_mayerF_chain_add]

/-- The rooted connected sums of the chain do not depend on the root. -/
theorem blockEq_bt_connSum_chain_root (x : ℤ) (β : ℝ) (m : ℕ) :
    blockRed_connSum blockRed_chainGraph x β m = blockRed_connSum blockRed_chainGraph 0 β m := by
  have hcons : ∀ y : Fin m → ℤ, (Fin.cons x (y + fun _ ↦ x) : Fin (m + 1) → ℤ) =
      fun i ↦ (Fin.cons 0 y : Fin (m + 1) → ℤ) i + x := by
    intro y
    funext i
    refine Fin.cases ?_ (fun k ↦ ?_) i
    · simp
    · simp
  unfold blockRed_connSum
  rw [← (Equiv.addRight (fun _ : Fin m ↦ x)).tsum_eq]
  refine tsum_congr fun y ↦ Finset.sum_congr rfl fun H _ ↦ ?_
  rw [Equiv.coe_addRight, hcons, blockEq_bt_weight_chain_add]

/-- **The block-tree identity on the chain.** -/
theorem blockEq_blockTree_chain (β : ℝ) :
    blockRed_rhoSer blockRed_chainGraph 0 β =
      PowerSeries.X * (PowerSeries.exp ℝ).subst
        ((blockRed_bderSer blockRed_chainGraph 0 β).subst
          (blockRed_rhoSer blockRed_chainGraph 0 β)) :=
  blockEq_blockTree_general blockRed_chainGraph blockEq_chain_locallyFinite 0 β
    fun x m ↦ blockEq_bt_connSum_chain_root x β m

end

end Ising3D
