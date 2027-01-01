import Foundations.TowerRep

/-! A finite tuple of representatives has a single small support.
Its pointwise interpretation can be used as the environment of any
formula in a ground separation or collection instance. -/
namespace UniversalDet.Foundations.Tower
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
variable {α β : Type}

theorem finite_all [Fintype α] (P : α → Z → (β → Z) → Prop)
    (h : ∀ i, Expressible (P i)) : Expressible (fun W v => ∀ i, P i W v) := by
  classical
  have t (s : Finset α) : Expressible (fun W v => ∀ i ∈ s, P i W v) := by
    induction s using Finset.induction_on with
    | empty =>
      have c : Expressible (fun W (_ : β → Z) => ∀ x ∈ W, x = x) := by firstOrder
      exact Block.change c (by simp)
    | insert i s _ ih =>
      exact Block.change ((h i).conj ih) (by simp)
  exact Block.change (t Finset.univ) (by simp)

theorem bounded_tuple [Fintype α] (m : ModelsZF M) {v : α → Z} (h : InModel M v) :
    ∃ B ∈ M, InModel B v := by
  classical
  have t (s : Finset α) : ∃ B ∈ M, ∀ i ∈ s, v i ∈ B := by
    induction s using Finset.induction_on with
    | empty => exact ⟨_,m.empty,by simp⟩
    | insert i s _ ih =>
      obtain ⟨B,hb,k⟩ := ih
      refine ⟨_,m.adjoin (h i) hb,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|e
      · exact mem_insert _ _
      exact mem_insert_of_mem _ (k _ e)
  obtain ⟨B,hb,k⟩ := t Finset.univ
  exact ⟨_,hb,fun _ => k _ (Finset.mem_univ _)⟩

def interpret (v : α → Rep M κ) (a : Z) : α → Z := fun i => (v i).get a
def tags (v : α → Rep M κ) : α → Z := fun i => (v i).code

theorem tags_mem (m : ModelsZF M) (v : α → Rep M κ) : InModel M (tags v) :=
  fun i => (v i).code_mem m

theorem common [Fintype α] (m : ModelsZF M) (sk : SupercompactIn M κ) (v : α → Rep M κ) :
    ∃ X ∈ rankIn M κ, ∀ a, interpret v (a ∩ X) = interpret v a := by
  have d := Magidor.cut m sk
  obtain ⟨B,hb,t⟩ := bounded_tuple d (v := fun i => (v i).X) (fun i => (v i).small)
  exact ⟨_,d.union _ hb,fun a => funext fun i =>
    (v i).restrict (fun _ w => mem_sUnion_of_mem w (t i)) a⟩

def At (R : Z → (α → Z) → (β → Z) → Prop) (M : Z) (v : α → Z) (a : Z) (w : β → Z) :=
  ∃ B ∈ M, ∃ u, InModel B u ∧ (∀ i, Reads M (v i) a (u i)) ∧ R M u w

theorem at_code [Fintype α] {R : Z → (α → Z) → (β → Z) → Prop} (c : Block.Code R)
    (v : α → ι) (a : ι) (w : β → ι) : Expressible (fun M r => At R M (r ∘ v) (r a) (r ∘ w)) := by
  unfold At
  apply Expressible.bound
  apply Block.exists_tuple (R := fun M r u =>
    (∀ i, Reads M (r (some (v i))) (r (some a)) (u i)) ∧ R M u (r ∘ some ∘ w))
  intro γ f g
  apply Expressible.conj
  · apply finite_all
    exact fun i => reads_code _ _ _
  exact c g (f ∘ some ∘ w)

theorem at_iff [Fintype α] {R : Z → (α → Z) → (β → Z) → Prop}
    (m : ModelsZF M) (v : α → Rep M κ) (ha : a ∈ CountableIn M Y) (w : β → Z) :
    At R M (tags v) a w ↔ R M (interpret v a) w := by
  constructor
  · rintro ⟨B,_,u,_,h,k⟩
    have e : interpret v a = u := funext fun i => ((v i).reads m ha).mp (h i)
    rwa [e]
  intro k
  obtain ⟨B,hb,l⟩ := bounded_tuple m (v := interpret v a) (fun i => (v i).get_mem m ha)
  exact ⟨_,hb,_,l,fun i => ((v i).reads m ha).mpr rfl,k⟩

end
end UniversalDet.Foundations.Tower
