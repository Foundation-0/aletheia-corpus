module

public import AbcConjecture.Foundations.Models.FiltrationModel
import AbcConjecture.Foundations.Tiling.TensorLength.TensorFunctor

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AbcFoundations.Tiling

inductive Basic {M : FiniteLengthSystem.{0} ℚ} (B : Set (M.Sub Unit)) : ∀ (ι : Type) [Fintype ι], M.Sub ι → Prop
  | sum {ι κ : Type} [Fintype ι] [Fintype κ] (v : Matrix ι κ ℚ) (U : κ → M.Sub Unit) :
      (∀ k, U k ∈ B ∨ U k = ⊤) → Basic B ι (⨆ k, PP.Sub.col (fun i => v i k) (U k))
  | ker {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] (v : Matrix κ ι ℚ) (U : ι → M.Sub Unit) :
      (∀ i, U i ∈ B ∨ U i = ⊤) →
      Basic B ι ((⨆ i, PP.Sub.col (Pi.single i 1) (U i)) ⊓ PP.Sub.comap v ⊥)

section
variable {M : FiniteLengthSystem.{0} ℚ} {B : Set (M.Sub Unit)} {J ρ : Type} [Fintype J] [Fintype ρ] {U : J → M.Sub Unit}

private theorem map_pi_eq (t : Matrix ρ (Unit × J) ℚ) (U : J → M.Sub Unit) :
    (PP.Sub.pi U).map t = (⨆ j, PP.Sub.col (fun i => t i ((), j)) (U j) : M.Sub ρ) :=
  (FiniteLengthSystem.iSup_col (fun i j => t i ((), j)) U).symm

private theorem basic_image (hU : ∀ j, U j ∈ B ∨ U j = ⊤) (t : Matrix ρ (Unit × J) ℚ) :
    Basic B ρ ((PP.Sub.pi U).map t) :=
  map_pi_eq t U ▸ Basic.sum (fun i j => t i ((), j)) U hU

private theorem basic_kernel (hU : ∀ j, U j ∈ B ∨ U j = ⊤) (t : Matrix ρ (Unit × J) ℚ) :
    Basic B (Unit × J) (PP.Sub.pi U ⊓ PP.Sub.comap t ⊥) := by
  classical
  have sum : (⨆ i : Unit × J, PP.Sub.col (Pi.single i 1) (U i.2) : M.Sub (Unit × J)) = PP.Sub.pi U := by
    rw [← PP.Sub.map_one (PP.Sub.pi U), map_pi_eq, iSup_prod, iSup_unique]
    refine iSup_congr fun j => congrArg (PP.Sub.col · (U j)) (funext fun i => ?_)
    rw [Matrix.one_apply, Pi.single_apply]
  exact sum ▸ Basic.ker t (fun i => U i.2) fun i => hU i.2

private theorem prod_word {ι κ : Type} [Fintype ι] [Fintype κ] {T : M.Sub κ}
    (h : ∀ {ρ : Type} [Fintype ρ] (S : M.Sub ρ), Basic B ρ S → TensorLength.Prod T S) {S : M.Sub ι} (hS : PP.Word B ι S) :
    TensorLength.Prod T S := by
  obtain ⟨n, m, U, k, p, hU, rfl⟩ := hS.normal
  exact TensorLength.prod_map_ker (fun t => h _ (basic_image hU t)) (fun t => h _ (basic_kernel hU t)) k p

end

theorem words_of_basic {M : FiniteLengthSystem.{0} ℚ} (B B' : Set (M.Sub Unit))
    (h : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (S : M.Sub ι) (T : M.Sub κ), Basic B ι S → Basic B' κ T →
      FiniteLengthSystem.lg (M := M) (S.tens T) = FiniteLengthSystem.lg S * FiniteLengthSystem.lg T)
    {ι κ : Type} [Fintype ι] [Fintype κ] (S : M.Sub ι) (T : M.Sub κ) (hS : PP.Word B ι S)
    (hT : PP.Word B' κ T) : FiniteLengthSystem.lg (M := M) (S.tens T) = FiniteLengthSystem.lg S * FiniteLengthSystem.lg T := by
  have left : ∀ {ρ : Type} [Fintype ρ] (T : M.Sub ρ), Basic B' ρ T → TensorLength.Prod S T := fun T hT => by
    have : TensorLength.Prod T S := prod_word (fun A hA => h A T hA hT) hS
    rw [TensorLength.Prod, TensorLength.length_tensor_comm₂, this, mul_comm]
  rw [TensorLength.length_tensor_comm₂, prod_word left hT, mul_comm]

end AbcFoundations.Tiling
