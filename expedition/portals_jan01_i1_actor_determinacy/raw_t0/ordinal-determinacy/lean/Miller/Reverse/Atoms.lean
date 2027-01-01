import Miller.Basic

/-! The atoms are the members of the given family. The family itself
can serve as a top condition by foundation. Every atom yields an
explicit generic filter, even over an uncountable model. -/
namespace UniversalDet.Miller.Reverse
noncomputable section
open ZFSet Forcing Iteration TA Search.Code MitchellChoice
variable {M A G g x y p q t : Z}

def conditions (A : Z) : Z := insert A A
def order (A : Z) := filterPairs (prod (conditions A) (conditions A)) fun p q => p = q ∨ q = A

theorem compare :
    relates (order A) p q ↔ p ∈ conditions A ∧ q ∈ conditions A ∧ (p = q ∨ q = A) := by
  rw [relates,order,pair_filterPairs,pair_mem_prod,and_assoc]

theorem basic (m : ModelsZF M) (ha : A ∈ M) : Base M (conditions A) (order A) := by
  have hp : conditions A ∈ M := m.adjoin ha ha
  have code : Definable (α := Fin 1) (fun _ v p q => p = q ∨ q = v 0) := by
    intro _ _ _ _
    firstOrder
  refine ⟨m,hp,internal_pairs m (m.product hp hp) (@code) (v := fun _ => A)
    (fun _ => ha),by unfold order filterPairs; exact sep_subset,fun p k => compare.mpr ⟨k,k,.inl rfl⟩,?_⟩
  intro p q r h k
  obtain ⟨a,_,u⟩ := compare.mp h
  obtain ⟨_,b,v⟩ := compare.mp k
  refine compare.mpr ⟨a,b,?_⟩
  rcases v with rfl|e
  · exact u
  exact .inr e

theorem top (A : Z) : IsTop (conditions A) (order A) A :=
  ⟨mem_insert _ _,fun _ h => compare.mpr ⟨h,mem_insert _ _,.inr rfl⟩⟩

theorem atom (h : x ∈ A) (k : relates (order A) p x) : p = x :=
  (compare.mp k).2.2.resolve_right fun e => mem_irrefl A (e ▸ h)

theorem generic (M : Z) (h : x ∈ A) : Generic M (conditions A) (order A) {x,A} := by
  have a : x ∈ conditions A := mem_insert_of_mem _ h
  have b : x ∈ ({x,A} : Z) := mem_pair.mpr (.inl rfl)
  have s (p) (hp : p ∈ ({x,A} : Z)) : relates (order A) x p := by
    rcases mem_pair.mp hp with rfl|rfl
    · exact compare.mpr ⟨a,a,.inl rfl⟩
    exact (top _).2 _ a
  refine ⟨⟨_,b⟩,fun p hp => (compare.mp (s p hp)).2.1,?_,
    fun p hp q hq => ⟨_,b,s p hp,s q hq⟩,?_⟩
  · intro p hp q _ k
    rcases (compare.mp k).2.2 with rfl|e
    · exact hp
    exact mem_pair.mpr (.inr e)
  intro D _ d
  obtain ⟨p,hp,r⟩ := d.2.1 _ a
  exact ⟨_,b,atom h r ▸ hp⟩

theorem through (ne : A.Nonempty) (hp : p ∈ conditions A) :
    ∃ x ∈ A, p ∈ ({x,A} : Z) := by
  rcases mem_insert_iff.mp hp with rfl|k
  · obtain ⟨x,t⟩ := ne
    exact ⟨_,t,mem_pair.mpr (.inr rfl)⟩
  exact ⟨_,k,mem_pair.mpr (.inl rfl)⟩

theorem at_atom (z : y ∈ A) (k : y ∈ ({x,A} : Z)) : y = x :=
  (mem_pair.mp k).resolve_right fun e => mem_irrefl A (e ▸ z)

end
end UniversalDet.Miller.Reverse
