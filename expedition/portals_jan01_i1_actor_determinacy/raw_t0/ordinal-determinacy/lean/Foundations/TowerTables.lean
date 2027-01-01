import Foundations.TowerCapture

/-! Small collections of functions on a fixed domain. A higher
supercompact rank contains every ground function on K into that rank.
The selection lemma produces binary operations on W. -/
namespace UniversalDet.Foundations.Tower
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}

def book (M K W : Z) := ((prod K W).powerset ∩ M).sep (IsFunc K W)
abbrev ops (M W : Z) := book M (prod W W) W

theorem book_mem (m : ModelsZF M) (hk : K ∈ M) (hw : W ∈ M) : book M K W ∈ M :=
  (Expressible.mapping (α := Option (Fin 2)) (some 0) (some 1) none).sep m
    (m.power _ (m.product hk hw)) ![K,W] (by intro j; fin_cases j; exact hk; exact hw)

theorem book_iff : f ∈ book M K W ↔ f ∈ M ∧ IsFunc K W f :=
  ⟨fun h => ⟨(mem_inter.mp (mem_sep.mp h).1).2,(mem_sep.mp h).2⟩,
    fun h => mem_sep.mpr ⟨mem_inter.mpr ⟨mem_powerset.mpr h.2.1,h.1⟩,h.2⟩⟩

theorem book_inside (m : ModelsZF M) (sc : SupercompactIn M δ)
    (k : K ∈ rankIn M δ) : book M K (rankIn M δ) ⊆ rankIn M δ := by
  intro f hf
  let W := rankIn M δ
  have w := Magidor.cut m sc
  obtain ⟨g,u⟩ := book_iff.mp hf
  have hv := values_mem m (low k) (m.rank_mem sc.2.1.1) g
  have r := Magidor.bounded_image m sc k g (isFunc_unique u) hv (fun _ h => mem_sep.mp h)
  apply Cross.subset_in (w.product k r) g
  intro p hp
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod.mp (u.1 hp)
  exact pair_mem_prod.mpr ⟨hx,mem_sep.mpr ⟨hy,_,hx,hp⟩⟩

def Link (F x y z : Z) := pair (pair x y) z ∈ F

theorem link_code (f x y z : ι) :
    Expressible (fun _ v => Link (v f) (v x) (v y) (v z)) := by
  have k : Expressible (fun W v => ∃ p ∈ W, p = pair (v x) (v y) ∧ pair p (v z) ∈ v f) := by
    firstOrder
  obtain ⟨φ,c⟩ := k
  refine ⟨φ,?_⟩
  intro M m S v hv
  rw [c _ m _ v hv]
  exact ⟨fun ⟨_,_,rfl,l⟩ => l,fun l => ⟨_,fst_in m (m _ (hv _) l),rfl,l⟩⟩

abbrev Rule3 (α : Type) := Z → (α → Z) → Z → Z → Z → Prop

def Described3 {α : Type} (T : Rule3 α) :=
  ∀ {β : Type} (f : α → β) (x y z : β),
    Expressible (fun W v => T W (v ∘ f) (v x) (v y) (v z))

theorem binary {α : Type} [Fintype α] {T : Rule3 α} {v : α → Z}
    (m : ModelsZFC M) (hk : K ∈ M) (hw : W ∈ M) (c : Described3 T)
    (hv : InModel M v) (t : ∀ x ∈ K, ∀ y ∈ K, ∃ z ∈ W, T M v x y z) :
    ∃ F ∈ book M (prod K K) W, ∀ x ∈ K, ∀ y ∈ K, ∀ z, Link F x y z → T M v x y z := by
  let P : Forcing.Binary (Option α) := fun M r p z =>
    ∃ x ∈ r none, ∃ y ∈ r none, p = pair x y ∧ T M (r ∘ some) x y z
  have k : Definable P := by
    intro β f p z
    unfold P
    apply Expressible.bounded
    apply Expressible.bounded
    apply Expressible.conj (by firstOrder)
    exact c (some ∘ some ∘ f ∘ some) (some none) none (some (some z))
  have d := m.1.product hk hk
  obtain ⟨F,hf,u,r⟩ := Omega.select m d hw (relation_mem m.1 k (hv.cons hk) d hw) (by
    intro p hp
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod.mp hp
    obtain ⟨z,hz,w⟩ := t _ hx _ hy
    exact ⟨_,hz,relation_iff.mpr ⟨hp,hz,_,hx,_,hy,rfl,w⟩⟩)
  refine ⟨_,book_iff.mpr ⟨hf,u⟩,?_⟩
  intro x _ y _ z e
  obtain ⟨_,_,a,_,b,_,l,w⟩ := relation_iff.mp (r e)
  obtain ⟨rfl,rfl⟩ := pair_inj.mp l
  exact w

end
end UniversalDet.Foundations.Tower
