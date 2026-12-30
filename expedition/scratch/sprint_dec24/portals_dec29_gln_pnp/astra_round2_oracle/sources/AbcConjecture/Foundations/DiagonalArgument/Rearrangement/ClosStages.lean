module

public import AbcConjecture.Foundations.DiagonalArgument.Boxes.Defs
public import AbcConjecture.Foundations.DiagonalArgument.Boxes.Cycles
public import AbcConjecture.Foundations.DiagonalArgument.Boxes.StableSort
public import AbcConjecture.Foundations.DiagonalArgument.Nets.Size
import AbcConjecture.Foundations.DiagonalArgument.Rearrangement.ClosStages.InsideInstance
import AbcConjecture.Foundations.DiagonalArgument.Rearrangement.ClosStages.AcrossCopiesReduction
import AbcConjecture.Foundations.DiagonalArgument.Rearrangement.ClosStages.EulerSplittingIteration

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

theorem colour (J Kt Kg : Type) [Fintype J] [Fintype Kt] [Fintype Kg] (σ η : ℕ) (hJ : card J ≤ 2 ^ σ) (hη : η ≤ σ) :
    ∃ col : (J × ((Bool ⊕ Kt) ⊕ Kg) → F) → J × Fin η → F,
      Fn (10 ^ 12 * card J * (card Kt + card Kg + σ + 1) ^ 5) col ∧ ∀ c, IsValidPairControl (fun j k => c (j, .inl k)) →
        (∀ i j, Mate (fun j k => c (j, .inl k)) i j → ∀ t, col c (i, t) = col c (j, t)) ∧
        ∀ (γ : Kg → F) (m : Fin η → F) (ρ : F),
          2 ^ η * #{j | (c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ t, c (j, .inr t) = γ t) ∧
            ∀ t, col c (j, t) = m t} <
          #{j | c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ t, c (j, .inr t) = γ t} + 2 ^ η :=
  let ⟨col, net, h⟩ := Euler.rounds (Kt := Kt) (Kg := Kg) hJ η
  ⟨col, Euler.fn_le net (Euler.rounds_size hη), h⟩

theorem closStage_reduction (T η : ℕ) (Q J Kt Kv : Type) [Fintype Q] [Fintype J] [Fintype Kt] [Fintype Kv]
    (hJ : card J ≤ 2 ^ (2 * η)) :
    CRed (10 ^ 15 * card Q * 2 ^ (2 * η) * (card Kv + (card Kt + η + 1) ^ 5)) 0
      (20 * card Q * 2 ^ (2 * η) * (card Kv + card Kt + η + 1)) (PrT (T := T) (Q := Q) (J := J) (Kt := Kt) (Kv := Kv))
      (PrT (Q := Q × Bool × Bits η) (J := Fin 3 × Bits η) (Kt := Fin η) (Kv := Kv)) :=
  ClosStages.closStage_reduction_of_coloring colour T η Q J Kt Kv hJ

theorem clos_across_copies_reduction (T N : ℕ) (J Kt Kv : Type) [Fintype J] [Fintype Kt] [Fintype Kv] (hT : 10 ^ 8 ≤ T)
    (hJ : card J ≤ N) (h1 : 2 ^ (T / 2 + 1) ≤ N) (h2 : N * (card Kt + T) ^ 8 ≤ 2 ^ T) :
    CRed (100 * N * (card Kv + (card Kt + T) ^ 12)) (N * (card Kt + T) ^ 10) (100 * N * (card Kv + card Kt + T))
      (PrX (T := T) (J := J) (Kt := Kt) (Kv := Kv))
      (PrT (Q := Fin 3) (J := Fin (16 * N)) (Kt := Fin T) (Kv := Kv)) :=
  ClosStages.closAcross_of_coloring colour T N J Kt Kv hT hJ h1 h2

end
end AbcFoundations.Diagonal
