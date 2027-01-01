import UniversalDet.ForcingZF

/-! Uniform choice from an ordinal enumeration of any required set
with possible extra values. -/
namespace UniversalDet.Forcing
noncomputable section
open ZFSet
variable {M A B D y z : Z}

def CoversFrom (A D B : Z) :=
  UniqueValues B ∧ ∀ x ∈ A, ∃ i ∈ D, pair i x ∈ B

def First (D B y z : Z) :=
  z ∈ y ∧ ∃ i ∈ D, pair i z ∈ B ∧ ∀ j ∈ i, ¬ ∃ x ∈ y, pair j x ∈ B

theorem first_exists (ord : D.IsOrdinal) (a : CoversFrom (⋃₀ A) D B) (hy : y ∈ A) (h : y.Nonempty) :
    ∃ z, First D B y z := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨i,hi,k⟩ := a.2 _ (mem_sUnion.mpr ⟨y,hy,hx⟩)
  obtain ⟨j,⟨hj,z,hz,w⟩,l⟩ := ZFSet.mem_wf.has_min
    {i | i ∈ D ∧ ∃ x ∈ y, pair i x ∈ B} ⟨i,hi,x,hx,k⟩
  exact ⟨z,hz,j,hj,w,fun b hb t => l b ⟨ord.isTransitive _ hj hb,t⟩ hb⟩

theorem first_unique {w : Z} (h : D.IsOrdinal) (u : UniqueValues B)
    (a : First D B y z) (b : First D B y w) : z = w := by
  obtain ⟨hz,i,hi,iz,l⟩ := a
  obtain ⟨hw,j,hj,jw,k⟩ := b
  rw [← h.toZFSet_rank_eq] at hi hj
  obtain ⟨r,_,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hi
  obtain ⟨s,_,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hj
  rcases lt_trichotomy r s with lt|eq|lt
  · exact (k _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr lt) ⟨z,hz,iz⟩).elim
  · subst s
    exact u iz jw
  · exact (l _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr lt) ⟨w,hw,jw⟩).elim

theorem choose_of_covers (m : ModelsZF M) (ha : A ∈ M) (ne : ∀ x ∈ A, x.Nonempty)
    (c : ∃ D ∈ M, D.IsOrdinal ∧ ∃ B ∈ M, CoversFrom (⋃₀ A) D B) :
    ∃ f ∈ M, IsFunc A (⋃₀ A) f ∧ ∀ x ∈ A, ∀ y : Z, pair x y ∈ f → y ∈ x := by
  have hu := m.union _ ha
  obtain ⟨D,hd,ord,B,hb,k⟩ := c
  let F := (prod A (⋃₀ A)).sep fun p => ∃ x ∈ A, ∃ y ∈ ⋃₀ A, p = pair x y ∧ First D B x y
  have h : Expressible (fun _ (v : Option (Fin 4) → Z) =>
      ∃ x ∈ v (some 0), ∃ y ∈ v (some 1), v none = pair x y ∧
        First (v (some 2)) (v (some 3)) x y) := by
    unfold First
    firstOrder
  have hf : F ∈ M := h.sep m (m.product ha hu) ![A,⋃₀ A,D,B] (by
    intro i; fin_cases i; exact ha; exact hu; exact hd; exact hb)
  have read {x y : Z} (hy : pair x y ∈ F) : First D B x y := by
    obtain ⟨_,_,_,_,_,e,t⟩ := mem_sep.mp hy
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact t
  refine ⟨F,hf,⟨sep_subset,?_⟩,fun _ _ _ e => (read e).1⟩
  intro x hx
  obtain ⟨y,e⟩ := first_exists ord k hx (ne x hx)
  have hy := mem_sUnion.mpr ⟨x,hx,e.1⟩
  exact ⟨y,mem_sep.mpr ⟨pair_mem_prod.mpr ⟨hx,hy⟩,x,hx,y,hy,rfl,e⟩,
    fun z hz => first_unique ord k.1 (read hz) e⟩
theorem choice_of_covers (m : ModelsZF M)
    (c : ∀ A ∈ M, ∃ D ∈ M, D.IsOrdinal ∧ ∃ B ∈ M, CoversFrom A D B) : ChoiceIn M :=
  fun _ ha ne => choose_of_covers m ha ne (c _ (m.union _ ha))
end
end UniversalDet.Forcing
