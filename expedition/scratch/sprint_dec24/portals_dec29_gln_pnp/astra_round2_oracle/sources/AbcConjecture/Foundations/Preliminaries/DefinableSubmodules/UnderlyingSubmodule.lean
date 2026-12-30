module

public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.Endomorphisms

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcFoundations
universe u

namespace PP
variable {R : Type} [CommRing R] {M : PP.{u} R} {ι : Type} [Fintype ι]

namespace Sub

def el (U : M.Sub Unit) : Submodule R M.W := U.1.comap (LinearMap.pi fun _ => LinearMap.id)

variable {U V : M.Sub Unit} {w : M.W}
theorem mem_iff_mem_elements {x : Unit → M.W} : x ∈ U.1 ↔ x () ∈ U.el := Iff.rfl
theorem elements_mono₃ (h : U ≤ V) : U.el ≤ V.el := fun _ hw => h hw
theorem le_of_elements_subset₂ (h : ∀ w ∈ U.el, w ∈ V.el) : U ≤ V := fun x hx => h (x ()) hx
theorem mem_elements_inf₂ : w ∈ (U ⊓ V).el ↔ w ∈ U.el ∧ w ∈ V.el := Iff.rfl
theorem mem_elements_sup₂ : w ∈ (U ⊔ V).el ↔ ∃ a ∈ U.el, ∃ b ∈ V.el, a + b = w :=
  mem_sup.trans ⟨fun ⟨a, ha, b, hb, e⟩ => ⟨a (), ha, b (), hb, congrFun e ()⟩,
    fun ⟨a, ha, b, hb, e⟩ => ⟨fun _ => a, ha, fun _ => b, hb, funext fun _ => e⟩⟩
theorem mem_elements_sup_iff_sub : w ∈ (U ⊔ V).el ↔ ∃ a ∈ U.el, w - a ∈ V.el :=
  mem_elements_sup₂.trans ⟨fun ⟨a, ha, b, hb, e⟩ => ⟨a, ha, by rwa [← e, add_sub_cancel_left]⟩,
    fun ⟨a, ha, hb⟩ => ⟨a, ha, _, hb, add_sub_cancel a w⟩⟩
theorem mem_elements_top₂ (w : M.W) : w ∈ (⊤ : M.Sub Unit).el := trivial
theorem mem_elements_bot₂ : w ∈ (⊥ : M.Sub Unit).el ↔ w = 0 :=
  mem_bot.trans ⟨fun h => congrFun h (), fun h => funext fun _ => h⟩
theorem mem_elements_map {t : Matrix Unit ι R} {A : M.Sub ι} :
    w ∈ (A.map t).el ↔ ∃ x ∈ A.1, act M.W t x () = w :=
  ⟨fun ⟨x, hx, e⟩ => ⟨x, hx, congrFun e ()⟩, fun ⟨x, hx, e⟩ => ⟨x, hx, funext fun _ => e⟩⟩
theorem mem_elements_mapEnd₂ {f : M.defEnd} : w ∈ (U.mapEnd f).el ↔ ∃ v ∈ U.el, f.1 v = w :=
  ⟨fun ⟨x, hx, e⟩ => ⟨x (), hx, congrFun e ()⟩, fun ⟨v, hv, e⟩ => ⟨fun _ => v, hv, funext fun _ => e⟩⟩
theorem mem_elements_comapEnd {f : M.defEnd} : w ∈ (U.comapEnd f).el ↔ f.1 w ∈ U.el := Iff.rfl
end Sub
end PP

end AbcFoundations
