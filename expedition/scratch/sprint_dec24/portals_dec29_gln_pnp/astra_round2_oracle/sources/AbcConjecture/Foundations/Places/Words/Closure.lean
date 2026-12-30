module

public import AbcConjecture.Foundations.HadamardValuedLattices.FiniteLengthLattices

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcFoundations
universe u

namespace FiniteLengthSystem
variable {R : Type} [CommRing R] {M : FiniteLengthSystem.{u} R} {𝒰 : Set (M.Sub Unit)} {ι : Type} [Fintype ι]

theorem word_sSup {s : Set (M.Sub ι)} (hs : s.Finite) (h : ∀ A ∈ s, PP.Word 𝒰 ι A) : PP.Word 𝒰 ι (sSup s) := by
  induction s, hs using Set.Finite.induction_on with
  | empty => rw [sSup_empty]; exact .bot ι
  | insert _ _ ih =>
    rw [sSup_insert]
    exact (h _ (Set.mem_insert _ _)).sup (ih fun A hA => h A (Set.mem_insert_of_mem _ hA))

theorem word_sInf {s : Set (M.Sub ι)} (hs : s.Finite) (h : ∀ A ∈ s, PP.Word 𝒰 ι A) : PP.Word 𝒰 ι (sInf s) := by
  induction s, hs using Set.Finite.induction_on with
  | empty => rw [sInf_empty]; exact .top ι
  | insert _ _ ih =>
    rw [sInf_insert]
    exact (h _ (Set.mem_insert _ _)).inf (ih fun A hA => h A (Set.mem_insert_of_mem _ hA))
end FiniteLengthSystem

end AbcFoundations
