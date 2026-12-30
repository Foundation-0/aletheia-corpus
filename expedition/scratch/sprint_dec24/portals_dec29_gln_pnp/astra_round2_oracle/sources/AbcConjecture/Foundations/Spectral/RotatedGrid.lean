module

public import AbcConjecture.Foundations.Spectral.ArrayDefs
public import AbcConjecture.Foundations.DiagonalArgument.RatedStatements
import AbcConjecture.Foundations.Spectral.RotatedGrid.Joints

@[expose] public section

open Finset Filter Topology

namespace AbcFoundations

namespace SpectralArray

def ringLeg : Fin 4 → Leg := ![(0, false), (1, false), (0, true), (1, true)]

def sideLeg (i : Fin 4) (b : Bool) : Leg := ringLeg (Diagonal.side i b)

open Turned in
private theorem step_side {g : ℕ} (s : Site g) (i : Fin 4) :
    Step (turn (arm s (sideLeg i false))) (turn (arm s (sideLeg i true))) ∨
      Step (turn (arm s (sideLeg i true))) (turn (arm s (sideLeg i false))) := by
  fin_cases i <;> simp [Step, turn, arm, sideLeg, ringLeg, Diagonal.side] <;> omega

theorem exists_coarsening (κ : ℕ) : ∃ (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ) (pos : Λ → E2)
    (hm : End κ → Λ), Function.Injective pos ∧ (∀ i j, dist (pos (hm (i, true, j))) (pos (hm (i, false, j))) = κ) ∧
    (∀ p q, dist (pos p) (pos q) ≤ 4 * κ + 8) ∧
    ∀ h : ℕ, 0 < h → ∀ load : Site (κ * h) → Fin 4 → ℝ, (∀ s i, 0 ≤ load s i) → ∃ π : Joint (κ * h) → Λ,
      ∑ s, ∑ i, load s i * dist (pos (π (arm s (sideLeg i false)))) (pos (π (arm s (sideLeg i true)))) ≤
        √2 / (2 * h) * ∑ s, ∑ i, load s i ∧
      ∀ e, dist (pos (π (port e))) (pos (hm (coarse e))) ≤ 3 := by
  refine ⟨Turned.cells κ, inferInstance, inferInstance, fun p => Turned.place p, fun e => ⟨_, Turned.base_mem e⟩,
    Turned.place_injective.comp Subtype.val_injective, Turned.dist_base, fun p q => ?_, fun h hh load hl => ?_⟩
  · linarith [Turned.dist_place_cells p.2 q.2]
  · obtain ⟨t, ht, hbest⟩ := Turned.exists_shift hh
      (fun w : Site (κ * h) × Fin 4 => Turned.turn (arm w.1 (sideLeg w.2 false)))
      (fun w => Turned.turn (arm w.1 (sideLeg w.2 true))) (fun w => step_side w.1 w.2)
      (fun w => load w.1 w.2) fun w => hl w.1 w.2
    refine ⟨fun e => ⟨_, Turned.box_turn_mem ht e⟩, ?_, fun e => ?_⟩
    · simpa only [Fintype.sum_prod_type] using hbest
    · linarith [Turned.dist_endJoint_base_le ht e]

end SpectralArray

end AbcFoundations
