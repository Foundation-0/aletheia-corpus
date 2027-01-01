import Ising.Shared.HighField.BlockTrees.Fin
import Ising.Shared.HighField.BlockTrees.Decomp
import Ising.Shared.HighField.BlockTrees.SumBCount
import Ising.Shared.HighField.BlockTrees.SumBPos

/-!
# The block-tree identity: root-non-cut graphs as blocks with pendants (stage K3, step B)

Summing the pointwise expansion `blockEq_bt_nc_expansion` over the positions: the block
containing the root contributes the rooted block sum `S_{m+1}`, and every non-root vertex `v` of
the block carries a rooted connected graph on the labels attached at `v`, whose position sum is
the rooted connected sum at the position of `v`; by root independence this is the rooted
connected sum at `o` (`blockEq_btsb_term` in `BlockEqBtSumBPos.lean`).  With `m` block vertices
chosen among `n` labels and the remaining labels distributed over them
(`blockEq_btsb_retraction_sum`, `blockEq_btsb_sum_card_nonroot` in `BlockEqBtSumBCount.lean`)
this gives the coefficient identity

`N_n = Σ_{m ≤ n} (n choose m) S_{m+1} (n-m)! [X^{n-m}] Ĉ^m`,  `Ĉ = Σ_k c_{k+1} X^k/k!`

(`blockEq_btsb_ncRootSum_eq`), which is the formal identity

`Σ_n N_n Xⁿ/n! = B'(ρ)`,  `B' = Σ_m S_{m+1} X^m/m!`,  `ρ = X·Ĉ = Σ_n c_{n+1} X^{n+1}/n!`

(`blockEq_bt_ncSer_eq`).  Inputs from outside this step: the pointwise expansion
`blockEq_bt_nc_expansion` (`BlockEqBtDecomp.lean`) and the interface between graphs on `Fin n`
and edge sets together with the truncation of the rooted sums (`BlockEqBtFin.lean`).
-/

open scoped PowerSeries

namespace Ising3D

noncomputable section

open Classical

/-- **Step B, position sums for a general label type.** For a host graph with
root-independent rooted connected sums, a finite label type `ι` with root `r` and a finite set
`T` of positions containing the ball of radius `2|ι|` around `o`: the position sum (root label
at `o`, the others in `T`) of the root-non-cut sum is
`Σ_m (|ι|-1 choose m) S_{m+1} j! [X^j] Ĉ^m`, `j = |ι| - 1 - m`, `Ĉ = Σ_k c_{k+1} X^k/k!`
(choose the `m` labels of the block of the root other than the root, and distribute the
remaining `j` labels over them). -/
theorem blockEq_btsb_ncSum_pos {V : Type*} (G : SimpleGraph V) (o : V) (β : ℝ)
    (hroot : ∀ (x : V) (m : ℕ), blockRed_connSum G x β m = blockRed_connSum G o β m)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (T : Finset V)
    (hT : ∀ v, G.Reachable o v → G.dist o v ≤ 2 * Fintype.card ι → v ∈ T) (r : ι) :
    ∑ x ∈ Fintype.piFinset (fun i : ι ↦ if i = r then ({o} : Finset V) else T),
        blockEq_bt_ncSum (fun e ↦ Sym2.lift
          ⟨blockRed_mayerF G β, blockEq_local_mayerF_comm G β⟩ (e.map x)) r Finset.univ =
      ∑ m ∈ Finset.range (Fintype.card ι), ((Fintype.card ι - 1).choose m : ℝ) *
        (blockRed_blockSum G o β m * ((Fintype.card ι - (m + 1)).factorial *
          PowerSeries.coeff (Fintype.card ι - (m + 1))
            ((PowerSeries.mk fun k ↦ blockRed_connSum G o β k / k.factorial) ^ m))) := by
  rw [← blockEq_btsb_sum_card_nonroot r
    (fun m ↦ blockRed_blockSum G o β m * ((Fintype.card ι - (m + 1)).factorial *
      PowerSeries.coeff (Fintype.card ι - (m + 1))
        ((PowerSeries.mk fun k ↦ blockRed_connSum G o β k / k.factorial) ^ m)))
    (by rw [blockEq_blockSum_zero, zero_mul])]
  refine (Finset.sum_congr rfl fun x _ ↦ blockEq_bt_nc_expansion _ r).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun M hM ↦ ?_
  obtain ⟨-, hM0, -⟩ := Finset.mem_filter.mp hM
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, ← blockEq_btsb_retraction_sum r M hM0
    (fun k ↦ blockRed_connSum G o β k), Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  obtain ⟨-, ha0, haM, ha'⟩ := Finset.mem_filter.mp ha
  exact blockEq_btsb_term G o β hroot T hT hM0 ha0 haM ha'

/-- **Step B, coefficientwise.** For a locally finite host graph whose rooted connected sums do
not depend on the root:
`N_n = Σ_{m ≤ n} (n choose m) S_{m+1} (n-m)! [X^{n-m}] Ĉ^m`, `Ĉ = Σ_k c_{k+1} X^k/k!`. -/
theorem blockEq_btsb_ncRootSum_eq {V : Type*} (G : SimpleGraph V)
    (hG : ∀ v : V, (G.neighborSet v).Finite) (o : V) (β : ℝ)
    (hroot : ∀ (x : V) (m : ℕ), blockRed_connSum G x β m = blockRed_connSum G o β m) (n : ℕ) :
    blockEq_bt_ncRootSum G o β n = ∑ m ∈ Finset.range (n + 1), (n.choose m : ℝ) *
      (blockRed_blockSum G o β m * ((n - m).factorial * PowerSeries.coeff (n - m)
        ((PowerSeries.mk fun k ↦ blockRed_connSum G o β k / k.factorial) ^ m))) := by
  have hT : ∀ v, G.Reachable o v → G.dist o v ≤ 2 * Fintype.card (Fin (n + 1)) →
      v ∈ blockEq_bt_ball G hG o (2 * Fintype.card (Fin (n + 1))) :=
    fun v hr hd ↦ (blockEq_bt_mem_ball G hG o _ v).mpr ⟨hr, hd⟩
  generalize blockEq_bt_ball G hG o (2 * Fintype.card (Fin (n + 1))) = T at hT
  have h1 : blockEq_bt_ncRootSum G o β n =
      ∑ x ∈ Fintype.piFinset (fun i : Fin (n + 1) ↦ if i = 0 then ({o} : Finset V) else T),
        blockEq_bt_ncSum (fun e ↦ Sym2.lift
          ⟨blockRed_mayerF G β, blockEq_local_mayerF_comm G β⟩ (e.map x)) 0 Finset.univ := by
    unfold blockEq_bt_ncRootSum
    rw [blockEq_bt_tsum_eq_sum G β o n (blockEq_bt_ncGraphs n)
      (fun H hH ↦ (Finset.mem_filter.mp hH).2.1) T
      (fun v hr hd ↦ hT v hr (by rw [Fintype.card_fin]; omega)), blockEq_expf_sum_cons]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [blockEq_bt_ncSum_fin]
    rfl
  rw [h1, blockEq_btsb_ncSum_pos G o β hroot T hT 0]
  simp only [Fintype.card_fin, Nat.add_sub_cancel, Nat.add_sub_add_right]

/-- **Step B, summed.** For a locally finite host graph whose rooted connected sums do not
depend on the root: `Σ_n N_n Xⁿ/n! = B'(ρ)` as formal power series. -/
theorem blockEq_bt_ncSer_eq {V : Type*} (G : SimpleGraph V)
    (hG : ∀ v : V, (G.neighborSet v).Finite) (o : V) (β : ℝ)
    (hroot : ∀ (x : V) (m : ℕ), blockRed_connSum G x β m = blockRed_connSum G o β m) :
    PowerSeries.mk (fun n ↦ blockEq_bt_ncRootSum G o β n / n.factorial) =
      (blockRed_bderSer G o β).subst (blockRed_rhoSer G o β) :=
  blockEq_btsb_series_of_coeff _ _ _ (blockEq_btsb_ncRootSum_eq G hG o β hroot)

end

end Ising3D
