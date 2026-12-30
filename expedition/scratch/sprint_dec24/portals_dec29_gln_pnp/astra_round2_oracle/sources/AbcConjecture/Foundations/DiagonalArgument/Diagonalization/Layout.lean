module

public import AbcConjecture.Foundations.DiagonalArgument.Diagonalization.Defs
import AbcConjecture.Foundations.DiagonalArgument.Diagonalization.Layout.Summation

@[expose] public section

namespace AbcFoundations.Diagonal
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit nv vn nv_vn_of_lt_two_pow nv_lt_two_pow binaryValue_injective binaryValue_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

theorem layout {𝓛 : CellLayout} {x : ℕ} (P : Prog 𝓛 x) (hψ : 𝓛.IsValidPlacement) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (E : (𝓛.WindowVariable → F) → WeightRing)
    (w : Bits 𝓛.T × (𝓛.StrandWordIndex ⊕ Fin 𝓛.qa) → BitWord (𝓛.l + 1)) :
    ∑ κ, ind (P.good κ) * (P.plan κ).val E w =
      P.form (fun a => w (a.1, .inr a.2)) (fun _ z a b => 𝓛.cell (allW E) z * ind (a = b))
        (fun g p => w (g, .inl p.1) (Fin.cons 0 p.2)) fun g p => w (g, .inl p.1) (Fin.cons 1 p.2) := by
  rw [Prog.form, line, @sum_sum_fun Val.nil]
  refine sum_congr rfl fun κ _ => ?_
  by_cases h : P.good κ
  · rw [← SlotAssignment.sum_bus_strands_eq_val (P.ok κ h) (SlotAssignment.placed (P.ok κ h) hψ hb) E κ, ind_pos h, one_mul]
    simp only [Sum.elim_inl, ind_pos h, one_mul]
  · simp only [Sum.elim_inl, ind_neg h, zero_mul, sum_const_zero]

end
end AbcFoundations.Diagonal
