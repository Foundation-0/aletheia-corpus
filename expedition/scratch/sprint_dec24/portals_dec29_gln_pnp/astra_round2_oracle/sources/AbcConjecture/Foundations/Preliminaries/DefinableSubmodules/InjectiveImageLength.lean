module

public import AbcConjecture.Foundations.HadamardValuedLattices.FiniteLengthLattices
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.Calculus

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
universe u
open PP PP.Sub

namespace FiniteLengthSystem
variable {R : Type} [CommRing R] {M : FiniteLengthSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem length_comap_equiv (e : κ ≃ ι) (X : M.Sub κ) : lg (M := M) (X.comap (sel R e)) = lg X := by
  rw [length_eq_map_add_ker (sel R e)]
  have h₁ : (X.comap (sel R e)).map (sel R e) = X := ext_mem fun y => by
    simp only [mem_map_selection_iff, mem_comap_selection_iff]
    exact ⟨fun ⟨x, hx, h⟩ => h ▸ hx, fun hy => ⟨y ∘ e.symm, by simpa [Function.comp_assoc] using hy,
      by simp [Function.comp_assoc]⟩⟩
  have h₂ : X.comap (sel R e) ⊓ PP.Sub.comap (sel R e) ⊥ = ⊥ := bot_unique fun x hx => mem_bot.2 <| by
    have : x ∘ e = 0 := mem_bot.1 (mem_comap_selection_iff.1 hx.2)
    funext i
    simpa using congrFun this (e.symm i)
  rw [h₁, h₂, length_bot₂, add_zero]

omit [Fintype κ] in
theorem mem_iInf_of_finite [Finite κ] {S : κ → M.Sub ι} {y} : y ∈ (⨅ j, S j).1 ↔ ∀ j, y ∈ (S j).1 := by
  refine ⟨fun h j => (iInf_le S j : (⨅ j, S j) ≤ S j) h, fun h => ?_⟩
  have := Fintype.ofFinite κ
  rw [← Finset.inf_univ_eq_iInf]
  exact Finset.inf_induction (p := fun T : M.Sub ι => y ∈ T.1) trivial (fun _ h _ h' => ⟨h, h'⟩) fun j _ => h j

theorem length_map_of_ker {t : Matrix κ ι R} (h : PP.Sub.comap (M := M.toPP) t ⊥ = ⊥) (A : M.Sub ι) :
    lg (M := M) (A.map t) = lg A := by
  rw [length_eq_map_add_ker t A, h, inf_bot_eq, length_bot₂, add_zero]

end FiniteLengthSystem
end AbcFoundations
