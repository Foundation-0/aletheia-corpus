module

public import AbcConjecture.Foundations.DiagonalArgument.Diagonalization.Defs
public import AbcConjecture.Foundations.DiagonalArgument.Nets.Size
import AbcConjecture.Foundations.DiagonalArgument.Diagonalization.SimulatingNet.Control
import AbcConjecture.Foundations.DiagonalArgument.Diagonalization.SimulatingNet.Form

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

theorem exists_coverNet_cell_control {𝓛 : CellLayout} {x c : ℕ} (hψ : 𝓛.IsValidPlacement) (hn : 𝓛.PsiNet c) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (h5 : 10 ^ 8 ≤ 𝓛.T)
    (h6 : 𝓛.b ≤ 𝓛.T) (h7 : (𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.CellControlIndex + 1) + (c + 1) * (card 𝓛.StrandWordIndex + 1)) * 𝓛.T ^ 5 ≤ x)
    (h8 : x ≤ 2 ^ 𝓛.T) : @HasAdviceCoverNet Val.nil _ _ _ (10 * x * 𝓛.T ^ 4) (2 * x * 𝓛.T ^ 2) fun (P : Prog 𝓛 x)
      (y : Bits 𝓛.T → Fin 𝓛.k₀ ⊕ Fin (𝓛.H + 1) × 𝓛.CellControlIndex ⊕ 𝓛.StrandWordIndex × Fin 𝓛.b ⊕ Fin 𝓛.Rt → F) =>
      ind (P.good (fun g k => y g (.inl k)) ∧ ∀ g,
        (∀ c k, y g (.inr (.inl (c, k))) = (P.plan fun g k => y g (.inl k)).cellControl c g k) ∧
        (∀ q t, y g (.inr (.inr (.inl (q, t)))) = (P.plan fun g k => y g (.inl k)).key (g, q) t) ∧
        ∀ r, y g (.inr (.inr (.inr r))) =
          ind ((P.plan fun g k => y g (.inl k)).cellOf (g, .inr (.inl (r, false))) ≠ none)) :=
  exists_coverNet_cell_control_aux hψ hn hb h5 h6 h7 h8

theorem sim_net [V : Val] {𝓛 : CellLayout} {x c s α : ℕ} (hψ : 𝓛.IsValidPlacement) (hn : 𝓛.PsiNet c) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b)
    (h5 : 10 ^ 8 ≤ 𝓛.T) (h6 : 𝓛.b ≤ 𝓛.T)
    (h7 : (𝓛.k₀ + (𝓛.H + 1) * (card 𝓛.CellControlIndex + 1) + (c + 1) * (card 𝓛.StrandWordIndex + 1)) * 𝓛.T ^ 5 ≤ x) (h8 : x ≤ 2 ^ 𝓛.T)
    (Bx : Fin (𝓛.H + 1) → (Bits 𝓛.T → 𝓛.Cv ⊕ Bool × 𝓛.CellFaceIndex → F) → WeightRing) (hB : ∀ c, IsSingleAdviceNet s α (Bx c)) :
    HasAdviceCoverNet (20 * x * 𝓛.T ^ 4 + (𝓛.H + 1) * s +
                       10 ^ 4 * 2 ^ 𝓛.l * ((c + 𝓛.l + 𝓛.H + 2) * card 𝓛.StrandWordIndex + (𝓛.l + 2) * card 𝓛.Bus))
      (3 * x * 𝓛.T ^ 2 + (𝓛.H + 1) * α) fun (P : Prog 𝓛 x) (y : Bits 𝓛.T → 𝓛.CopyInputBit → F) =>
      P.form (fun a => 𝓛.gatheredWords y (a.1, .inr a.2)) (fun c z a b => Bx c (join z a b)) (𝓛.half 0 y) (𝓛.half 1 y) := by
  have ctl : SimulatingNet.HasControlNet 𝓛 x (10 * x * 𝓛.T ^ 4) (2 * x * 𝓛.T ^ 2) :=
    @HasAdviceCoverNet.mono Val.nil _ _ _ _ _ _ _ _ _ (exists_coverNet_cell_control hψ hn hb h5 h6 h7 h8) le_rfl le_rfl fun P y =>
      ind_congr (and_congr_right' (SimulatingNet.bits_iff (y := fun g k => y g (.inr k))).symm)
  exact (SimulatingNet.form_net ctl hn hb hB).mono (SimulatingNet.size_le h5 h6 h7) (SimulatingNet.advice_le h5 h7) fun _ _ => rfl

end
end AbcFoundations.Diagonal
