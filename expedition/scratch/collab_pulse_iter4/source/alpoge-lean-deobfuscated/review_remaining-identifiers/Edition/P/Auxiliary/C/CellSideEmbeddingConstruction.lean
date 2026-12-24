/- Reading edition
Orders the four sides of a cell and constructs a finite injective placement where paired
sides lie at distance κ, with load-weighted side distances bounded by √2/(2h) times the
total load.
-/

module

public import P.Auxiliary.G.GridTensorContractionsAndDiagonalCostsPart2
public import P.Auxiliary.D.DyadicApproximationsBySignNetworksPart2
import P.Auxiliary.G.GridEdgeCoordinatesAndCoarseDistances

@[expose] public section

open Finset Filter Topology

namespace AuxiliaryTheory

namespace TensorWordExpansion

def orderedCellSides : Fin 4 → CellSide := ![(0, false), (1, false), (0, true), (1, true)]

def pairedCellSide (i : Fin 4) (b : Bool) : CellSide := orderedCellSides (SignedSumProduct.fourCycleEndpoints i b)

open Construction10 in
private theorem paired_edges_forward_step_either_way {g : ℕ} (s : ImportedHeightTransferSite g) (i : Fin 4) :
    ForwardStep (fineCoordinates (cellEdge s (pairedCellSide i false))) (fineCoordinates (cellEdge s (pairedCellSide i true))) ∨
      ForwardStep (fineCoordinates (cellEdge s (pairedCellSide i true))) (fineCoordinates (cellEdge s (pairedCellSide i false))) := by
  fin_cases i <;> simp [pairedCellSide, orderedCellSides, SignedSumProduct.fourCycleEndpoints, cellEdge, fineCoordinates, ForwardStep] <;> omega

theorem exists_weighted_grid_edge_placement (κ : ℕ) :
    ∃ (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ) (pos : Λ → EuclideanPlane)
    (hm : Compatibility κ → Λ), Function.Injective pos ∧
    (∀ i j, dist (pos (hm (i, true, j))) (pos (hm (i, false, j))) = κ) ∧
    (∀ p q, dist (pos p) (pos q) ≤ 4 * κ + 8) ∧
    ∀ h : ℕ, 0 < h → ∀ load : ImportedHeightTransferSite (κ * h) → Fin 4 → ℝ, (∀ s i, 0 ≤ load s i) →
      ∃ π : GridEdge (κ * h) → Λ,
      ∑ s, ∑ i, load s i *
          dist (pos (π (cellEdge s (pairedCellSide i false)))) (pos (π (cellEdge s (pairedCellSide i true)))) ≤
        √2 / (2 * h) * ∑ s, ∑ i, load s i ∧
      ∀ e, dist (pos (π (boundaryEdge e))) (pos (hm (coarsenBoundary e))) ≤ 3 := by
  open Construction10 in
  refine ⟨gradedFamily κ, inferInstance, inferInstance, (stageFactor ·), fun e => ⟨base_proof e, base_mem_square e⟩,
    stageFactor_injective.comp Subtype.val_injective, dist_paired_base_eq,
    fun p q => by linarith [dist_le_of_mem_square p.2 q.2], fun h hh load hl => ?_⟩
  obtain ⟨s, hs, hsum⟩ := exists_shift_weighted_dist_le hh (W := _ × _)
    (fun w => fineCoordinates (cellEdge w.1 (pairedCellSide w.2 false))) (fun w => fineCoordinates (cellEdge w.1 (pairedCellSide w.2 true)))
    (fun w => paired_edges_forward_step_either_way w.1 w.2) (Function.uncurry load) (fun w => hl w.1 w.2)
  refine ⟨fun e => ⟨box h s (fineCoordinates e), box_fine_coordinates_mem_square hs e⟩, ?_,
    fun e => by linarith [dist_box_fine_base_le_one hs e]⟩
  simpa only [Fintype.sum_prod_type, Function.uncurry_apply_pair] using hsum

end TensorWordExpansion

end AuxiliaryTheory
