import UniversalDet.ColumnFill

/-!
# Internal partial enumerations

All graphs are required to belong to M. Unused indices and values
outside the target are allowed. Totalization on a nonempty target
is by the ordinary ZF construction in ColumnFill.
-/
namespace UniversalDet.Limit.Packing
noncomputable section
open ZFSet Iteration
variable {M I J A B C K F : Z} {α β γ : Ord}

def Lists (M I A : Z) := ∃ f ∈ M, UniqueValues f ∧ Covers I A f

theorem Lists.idle (m : ModelsZF M) (ha : A ∈ M) : Lists M A A := by
  let f := filterPairs (prod A A) fun x y => x = y
  have hf : f ∈ M := m.filter (m.product ha ha) _ (fun _ : Fin 1 => A)
    (fun _ => ha) (.eq (some none) none) (fun _ _ _ _ _ _ => Iff.rfl)
  refine ⟨f,hf,?_,?_⟩
  · exact fun {_ _ _} a b => (pair_filterPairs.mp a).2.symm.trans (pair_filterPairs.mp b).2
  · exact fun _ a => ⟨_,a,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨a,a⟩,rfl⟩⟩

theorem Lists.adjust (a : Lists M I A) (s : I ⊆ J) (t : B ⊆ A) : Lists M J B := by
  obtain ⟨f,h,u,c⟩ := a
  refine ⟨f,h,u,?_⟩
  intro b hb
  obtain ⟨i,hi,e⟩ := c _ (t hb)
  exact ⟨i,s hi,e⟩

theorem Lists.contra (a : Lists M α.toZFSet γ.toZFSet)
    (m : ModelsZF M) (h : CardinalIn M γ) (lt : α < γ) : False := by
  obtain ⟨_,hf,u,c⟩ := a
  have ne : γ.toZFSet.Nonempty := ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr lt⟩
  exact h.2 α lt (Columns.total m (m.trans _ h.1 (Ordinal.toZFSet_mem_toZFSet_iff.mpr lt))
    h.1 ne hf u c)

theorem Lists.chain (a : Lists M A B) (b : Lists M B C) (m : ModelsZF M)
    (ha : A ∈ M) (hb : B ∈ M) (hc : C ∈ M) : Lists M A C := by
  obtain ⟨f,hf,u,c⟩ := a
  obtain ⟨g,hg,v,d⟩ := b
  refine ⟨_,m.compose_mem ha hb hc hf hg,?_,?_⟩
  · intro i x y hx hy
    obtain ⟨_,_,_,_,a',b'⟩ := pair_mem_compose.mp hx
    obtain ⟨_,_,_,_,c',d'⟩ := pair_mem_compose.mp hy
    obtain rfl := u a' c'
    exact v b' d'
  · intro x hx
    obtain ⟨y,hy,e⟩ := d _ hx
    obtain ⟨z,hz,r⟩ := c _ hy
    exact ⟨z,hz,pair_mem_compose.mpr ⟨hz,hx,y,hy,r,e⟩⟩

def both (I A F : Z) :=
  filterPairs (prod (prod I I) (prod A A)) fun p q =>
    ∃ i ∈ I, ∃ j ∈ I, ∃ x ∈ A, ∃ y ∈ A, p = pair i j ∧ q = pair x y ∧
      pair i x ∈ F ∧ pair j y ∈ F

theorem both_mem (m : ModelsZF M) (hi : I ∈ M) (ha : A ∈ M) (hf : F ∈ M) :
    both I A F ∈ M := by
  let k := fun j : Fin 3 => some (some (some j))
  have c : Expressible (fun _ (v : Option (Option (Option (Fin 3))) → Z) =>
      ∃ i ∈ v (k 0), ∃ j ∈ v (k 0), ∃ x ∈ v (k 1), ∃ y ∈ v (k 1),
        v (some none) = pair i j ∧ v none = pair x y ∧
          pair i x ∈ v (k 2) ∧ pair j y ∈ v (k 2)) := by firstOrder
  obtain ⟨p,hp⟩ := c
  have bound := m.product (m.product hi hi) (m.product ha ha)
  have hv : InModel M ![I,A,F] := by intro n; fin_cases n; exact hi; exact ha; exact hf
  apply m.filter bound _ _ hv p
  intro x a y b z d
  exact hp M m.trans (fun _ => False) (bindVar y (bindVar x (bindVar z ![I,A,F])))
    (((hv.cons (m.trans _ bound d)).cons a).cons b)

theorem Lists.square (a : Lists M I A) (m : ModelsZF M) (hi : I ∈ M) (ha : A ∈ M) :
    Lists M (prod I I) (prod A A) := by
  obtain ⟨f,hf,u,c⟩ := a
  refine ⟨_,both_mem m hi ha hf,?_,?_⟩
  · intro p q r h k
    obtain ⟨_,i,_,j,_,x,_,y,_,e,rfl,a,b⟩ := pair_filterPairs.mp h
    obtain ⟨_,i',_,j',_,x',_,y',_,e',rfl,a',b'⟩ := pair_filterPairs.mp k
    obtain ⟨rfl,rfl⟩ := pair_inj.mp (e.symm.trans e')
    exact pair_inj.mpr ⟨u a a',u b b'⟩
  · intro p hp
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod.mp hp
    obtain ⟨i,a,b⟩ := c x hx
    obtain ⟨j,d,e⟩ := c y hy
    have ij := pair_mem_prod.mpr ⟨a,d⟩
    exact ⟨_,ij,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨ij,hp⟩,i,a,j,d,x,hx,y,hy,rfl,rfl,b,e⟩⟩

theorem sub (h : α ≤ β) : α.toZFSet ⊆ β.toZFSet := by
  rcases h.eq_or_lt with rfl|k
  · exact fun _ p => p
  · exact (isOrdinal_toZFSet β).isTransitive _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr k)

theorem low (m : ModelsZF M) (hb : β.toZFSet ∈ M) (lt : α < β) : α.toZFSet ∈ M :=
  m.trans _ hb (Ordinal.toZFSet_mem_toZFSet_iff.mpr lt)

theorem down (ha : α.toZFSet ∈ M) (nc : ¬ CardinalIn M α) :
    ∃ β < α, Lists M β.toZFSet α.toZFSet := by
  unfold CardinalIn at nc
  rw [and_iff_right ha] at nc
  push Not at nc
  obtain ⟨β,lt,f,hf,h,c⟩ := nc
  exact ⟨β,lt,f,hf,isFunc_unique h,c⟩

end
end UniversalDet.Limit.Packing
