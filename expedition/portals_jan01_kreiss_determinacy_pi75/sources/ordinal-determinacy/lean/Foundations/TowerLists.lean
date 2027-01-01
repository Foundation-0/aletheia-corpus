import Foundations.TowerOrder

/-! Enumerating internally countable sets with possibly partial graphs.
No choice of an enumeration is needed for the empty set. -/
namespace UniversalDet.Foundations.Tower
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Limit.Packing

theorem table_mem {n : ℕ} (m : ModelsZF M) (ha : A ∈ M) (v : Fin n → Z)
    (hv : InModel M v) (pred : Z → Z → Prop)
    (φ : Z → (Option (Option (Option (Fin n))) → Z) → Prop)
    (code : Expressible φ)
    (eq : ∀ x ∈ M, ∀ y ∈ M, ∀ z ∈ A, φ M (bindVar y (bindVar x (bindVar z v))) ↔ pred x y) :
    filterPairs A pred ∈ M := by
  obtain ⟨f,hf⟩ := code
  apply m.filter ha _ v hv f
  intro x hx y hy z hz
  exact (hf _ m.trans _ (bindVar y (bindVar x (bindVar z v)))
    (((hv.cons (m.trans _ ha hz)).cons hx).cons hy)).trans (eq _ hx _ hy _ hz)

theorem lists_of_count (m : ModelsZF M) (h : A ∈ CountableIn M X) :
    Lists M omegaZ A := by
  rcases countTest h with k|⟨f,hf,u,c⟩
  · refine ⟨_,m.empty,fun {_ _ _} e => (notMem_empty _ e).elim,fun x hx => ?_⟩
    exact (k ⟨_,hx,rfl⟩).elim
  exact ⟨_,hf,isFunc_unique u,c⟩

theorem count_of_lists (m : ModelsZF M) (ha : A ∈ M) (s : A ⊆ X) (l : Lists M omegaZ A) :
    A ∈ CountableIn M X := by
  refine mem_sep.mpr ⟨mem_inter.mpr ⟨mem_powerset.mpr s,ha⟩,?_⟩
  by_cases k : A.Nonempty
  · obtain ⟨f,hf,u,c⟩ := l
    obtain ⟨g,hg,v,d⟩ := UniversalDet.Columns.total m m.omega_mem ha k hf u c
    exact .inr ⟨_,hg,v,d⟩
  exact .inl (fun ⟨x,hx,_⟩ => k ⟨x,hx⟩)

theorem count_subset (m : ModelsZF M) (h : A ∈ CountableIn M X)
    (hb : B ∈ M) (s : B ⊆ A) (k : B ⊆ Y) : B ∈ CountableIn M Y :=
  count_of_lists m hb k ((lists_of_count m h).adjust (fun _ w => w) s)

theorem trace_count (m : ModelsZF M) (h : a ∈ CountableIn M X) (hy : Y ∈ M) :
    a ∩ Y ∈ CountableIn M Y :=
  count_subset m h (m.intersection (countable_parts h).1 hy)
    (fun _ w => (mem_inter.mp w).1) (fun _ w => (mem_inter.mp w).2)

theorem lists_square (m : ModelsZF M) (ha : A ∈ M) (l : Lists M omegaZ A) :
    Lists M omegaZ (prod A A) :=
  (Limit.Packing.square m m.omega_mem le_rfl).chain (l.square m m.omega_mem ha)
    m m.omega_mem (m.product m.omega_mem m.omega_mem) (m.product ha ha)

def Partial (w X F : Z) :=
  ((∀ i ∈ w, ∀ x ∈ X, ∀ y ∈ X, pair i x ∈ F → pair i y ∈ F → x = y) ∧
    ∀ x ∈ X, ∃ i ∈ w, pair i x ∈ F)

theorem partial_exists (m : ModelsZF M) (hx : X ∈ M) (s : X ⊆ Y) (l : Lists M omegaZ X) :
    ∃ F ∈ (prod omegaZ Y).powerset ∩ M, Partial omegaZ X F := by
  obtain ⟨G,hg,u,c⟩ := l
  let F := prod omegaZ X ∩ G
  have hf : F ∈ M := m.intersection (m.product m.omega_mem hx) hg
  refine ⟨F,mem_inter.mpr ⟨mem_powerset.mpr ?_,hf⟩,?_,?_⟩
  · intro p hp
    obtain ⟨i,hi,x,h,rfl⟩ := mem_prod.mp (mem_inter.mp hp).1
    exact pair_mem_prod.mpr ⟨hi,s h⟩
  · exact fun _ _ _ _ _ _ a b => u (mem_inter.mp a).2 (mem_inter.mp b).2
  intro x h
  obtain ⟨i,hi,e⟩ := c _ h
  exact ⟨_,hi,mem_inter.mpr ⟨pair_mem_prod.mpr ⟨hi,h⟩,e⟩⟩

end
end UniversalDet.Foundations.Tower
