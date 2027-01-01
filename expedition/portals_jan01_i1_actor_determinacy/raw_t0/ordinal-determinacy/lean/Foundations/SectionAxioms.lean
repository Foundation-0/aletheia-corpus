import Foundations.SectionClosure

/-! Elementary ZF operations and Separation in the section. -/
namespace UniversalDet.Foundations.Construct
noncomputable section
open ZFSet
variable {M X F a b : Z}
  (m : ModelsZF M) (hx : X ∈ M) (hf : F ∈ M) (tx : X.IsTransitive)
include m hx hf tx

theorem pairing (ha : a ∈ sectionL M X F) (hb : b ∈ sectionL M X F) :
    ({a,b} : Z) ∈ sectionL M X F := by
  have c : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      v none = v (some 0) ∨ v none = v (some 1)) := by firstOrder
  apply write m hx hf tx (m.pair _ (subset _ _ _ ha) _ (subset _ _ _ hb))
    (fun _ h => h) c ![a,b] (by intro i; fin_cases i; exact ha; exact hb)
  intro z
  refine ⟨fun k => ⟨?_,mem_pair.mp k⟩,fun k => mem_pair.mpr k.2⟩
  rcases mem_pair.mp k with rfl|rfl
  · exact ha
  exact hb

theorem unions (ha : a ∈ sectionL M X F) : ⋃₀ a ∈ sectionL M X F := by
  have c : Expressible (fun _ (v : Option (Fin 1) → Z) =>
      ∃ y ∈ v (some 0), v none ∈ y) := by firstOrder
  have t := transitive m hx hf tx
  apply write m hx hf tx (m.union _ (subset _ _ _ ha)) (fun _ h => h) c (fun _ => a) (fun _ => ha)
  intro z
  refine ⟨fun k => ⟨?_,mem_sUnion.mp k⟩,fun k => mem_sUnion.mpr k.2⟩
  obtain ⟨y,h,k⟩ := mem_sUnion.mp k
  exact t _ (t _ ha h) k

theorem power (ha : a ∈ sectionL M X F) : a.powerset ∩ sectionL M X F ∈ sectionL M X F := by
  have c : Expressible (fun _ (v : Option (Fin 1) → Z) =>
      ∀ y ∈ v none, y ∈ v (some 0)) := by firstOrder
  refine write m hx hf tx (m.power _ (subset _ _ _ ha)) ?_ c (fun _ => a) (fun _ => ha) ?_
  · intro z k
    exact mem_inter.mpr ⟨(mem_inter.mp k).1,subset _ _ _ (mem_inter.mp k).2⟩
  intro z
  rw [mem_inter,mem_powerset]
  exact ⟨fun ⟨u,h⟩ => ⟨h,fun _ k => u k⟩,fun ⟨h,u⟩ => ⟨fun {_} => u _,h⟩⟩

theorem separates : Separates (sectionL M X F) := by
  intro n p v hv a ha
  have c : Expressible (fun W (w : Option (Option (Fin n)) → Z) =>
      w none ∈ w (some none) ∧ Holds W p (bindVar (w none) (w ∘ some ∘ some))) := by
    apply Expressible.conj
    · firstOrder
    refine Block.change (Forcing.pure_expr p (Option.map some)) ?_
    intro W r
    rw [show r ∘ Option.map some = bindVar (r none) (r ∘ some ∘ some)
      from funext fun i => by cases i <;> rfl]
  apply write m hx hf tx (subset _ _ _ ha) sep_subset c (bindVar a v)
    (by rintro (_|i); exact ha; exact hv i)
  intro z
  exact ⟨fun k => ⟨transitive m hx hf tx _ ha (mem_sep.mp k).1,mem_sep.mp k⟩,
    fun k => mem_sep.mpr k.2⟩

end
end UniversalDet.Foundations.Construct
