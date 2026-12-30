import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
namespace PCurvatureTheory.Monodromy
open Module

theorem exists_coords {K κ : Type} [Field K] [Fintype κ] (W : Submodule K (κ → K)) :
    ∃ (s : Set κ) (e : W ≃ₗ[K] (s → K)), ∀ x k, e x k = x.1 k := by
  classical
  let φ (k : κ) : Dual K W := LinearMap.proj k ∘ₗ W.subtype
  obtain ⟨s, -, -, sp, li⟩ := exists_linearIndepOn_extension (linearIndepOn_empty K φ) (Set.empty_subset .univ)
  let e : W →ₗ[K] s → K := .pi fun k => φ k
  have inj : Function.Injective e := (injective_iff_map_eq_zero e).2 fun x h => by
    have : Submodule.span K (φ '' s) ≤ LinearMap.ker (Dual.eval K W x) :=
      Submodule.span_le.2 (Set.image_subset_iff.2 fun k hk => congrFun h ⟨k, hk⟩)
    ext k; exact this (sp ⟨k, trivial, rfl⟩)
  exact ⟨s, e.linearEquivOfInjective inj ((e.finrank_le_finrank_of_injective inj).antisymm (by simpa using li.fintype_card_le_finrank)), fun _ _ => rfl⟩

end PCurvatureTheory.Monodromy
