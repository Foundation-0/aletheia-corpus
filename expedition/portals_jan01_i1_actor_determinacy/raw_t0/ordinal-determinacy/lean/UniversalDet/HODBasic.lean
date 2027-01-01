import UniversalDet.DefEquivalence
import UniversalDet.Omega

/-! Hereditary ordinal definability in the final model. A transitive
container witnessing heredity must itself be available in that model. -/
namespace UniversalDet
noncomputable section
open ZFSet OrdinalDefinition Construction Omega

def HOD (W : Z) : Z :=
  W.sep fun x => ∃ B ∈ W, x ∈ B ∧ B.IsTransitive ∧ ∀ y ∈ B, OD W y

namespace HOD
variable {W D x y S U A B C T : Z} {κ : Ord}

theorem od (h : x ∈ HOD W) : OD W x := by
  obtain ⟨_,B,_,hx,_,f⟩ := mem_sep.mp h
  exact f _ hx

theorem trans (W : Z) : (HOD W).IsTransitive := by
  intro x hx y hy
  obtain ⟨_,B,hb,hx,t,f⟩ := mem_sep.mp hx
  have h := t _ hx hy
  exact mem_sep.mpr ⟨(f _ h).1,B,hb,h,t,f⟩

theorem write {F : Operation} (m : ModelsZF W) (e : Code F)
    (a : OD W A) (b : OD W B) (c : OD W C) (d : OD W T)
    (hx : x ∈ W) (t : ∀ y ∈ W, y ∈ x ↔ F W A B C T y) : OD W x := by
  apply apply_four (F := fun M i j k l r => ∀ z ∈ M, z ∈ r ↔ F M i j k l z) m _ a b c d hx
  · intro y hy
    constructor
    · intro s
      ext z
      by_cases hz : z ∈ W
      · exact (s z hz).trans (t z hz).symm
      exact iff_of_false (fun h => hz (m.trans _ hy h)) (fun h => hz (m.trans _ hx h))
    · rintro rfl
      exact t
  intro ι i j k l r
  apply Expressible.univ
  apply Expressible.iff (Expressible.member _ _)
  apply e

theorem subsets_od (m : ModelsZF W) (b : Big W κ) : OD W (subsets W κ) := by
  have o := ordinal b.card.1 (isOrdinal_toZFSet _)
  apply write (F := fun _ K _ _ _ z => ∀ x ∈ z, x ∈ K) m _ o o o o (b.subsets_mem m)
  · intro z hz
    rw [mem_subsets,and_iff_left hz]
    exact ⟨fun h _ k => h k,fun h _ k => h _ k⟩
  intro ι i j k l r
  firstOrder

def cut (W A : Z) : Z := A.sep (Generated W)

theorem cut_od (m : ModelsZF W) (a : OD W A) : OD W (cut W A) := by
  have h : cut W A ∈ W :=
    (generated_code (ι := Option (Fin 0)) none).sep m a.1 Fin.elim0 (fun i => Fin.elim0 i)
  apply write (F := fun M B _ _ _ z => z ∈ B ∧ Generated M z) m _ a a a a h
  · exact fun _ _ => mem_sep
  intro ι i j k l r
  apply Expressible.conj (Expressible.member _ _)
  apply generated_code

theorem low (m : ModelsZF W) (b : Big W κ) (hx : x ∈ κ.toZFSet) : OD W x := by
  obtain ⟨α,h,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
  exact ordinal (b.low m h) (isOrdinal_toZFSet _)

theorem of_subset (m : ModelsZF W) (b : Big W κ) (s : S ⊆ κ.toZFSet)
    (o : OD W S) : S ∈ HOD W := by
  refine mem_sep.mpr ⟨o.1,_,m.adjoin o.1 b.card.1,mem_insert _ _,?_,?_⟩
  · intro x hx y hy
    apply mem_insert_of_mem
    rcases mem_insert_iff.mp hx with rfl|k
    · exact s hy
    exact (isOrdinal_toZFSet κ).isTransitive _ k hy
  intro x hx
  rcases mem_insert_iff.mp hx with rfl|k
  · exact o
  exact low m b k

theorem of_family (m : ModelsZF W) (b : Big W κ) (o : OD W U)
    (s : ∀ S ∈ U, S ⊆ κ.toZFSet ∧ OD W S) : U ∈ HOD W := by
  refine mem_sep.mpr ⟨o.1,_,m.adjoin o.1 (m.un o.1 b.card.1),mem_insert _ _,?_,?_⟩
  · intro x hx y hy
    apply mem_insert_of_mem
    rcases mem_insert_iff.mp hx with rfl|k
    · exact mem_union.mpr (.inl hy)
    apply mem_union.mpr
    rcases mem_union.mp k with k|k
    · exact .inr ((s _ k).1 hy)
    exact .inr ((isOrdinal_toZFSet κ).isTransitive _ k hy)
  intro x hx
  rcases mem_insert_iff.mp hx with rfl|k
  · exact o
  rcases mem_union.mp k with k|k
  · exact (s _ k).2
  exact low m b k

end HOD
end
end UniversalDet
