import MLChain

/-! A single membership formula for exterior normal measures, with
    only the index ordinal and omega as parameters. -/
namespace UniversalDet.MitchellChoice.Descent
noncomputable section
open ZFSet Forcing Iteration Search.Code Search.Code.Small Measure TA
variable {W I U V O R A B : Z}

def Law (W I O U : Z) :=
  (∀ A ∈ U, ∀ i ∈ A, i ∈ I) ∧ I ∈ U ∧
  (∀ A ∈ U, ∃ i ∈ A, i ∈ I) ∧
  (∀ A ∈ U, ∀ B ∈ W, (∀ i ∈ B, i ∈ I) → (∀ i ∈ A, i ∈ B) → B ∈ U) ∧
  (∀ A ∈ U, ∀ B ∈ U, ∃ C ∈ U, Slice A B C) ∧
  (∀ A ∈ W, (∀ i ∈ A, i ∈ I) → A ∈ U ∨ ∃ B ∈ U, Opposite I A B) ∧
  (∀ F ∈ W, IsFunc O U F → ∃ S ∈ U, ∀ i ∈ O, ∀ A ∈ U, pair i A ∈ F → ∀ x ∈ S, x ∈ A) ∧
  (∀ x ∈ I, ∃ A ∈ U, ∀ i ∈ I, i ∈ A ↔ x ∈ i) ∧
  (∀ F ∈ W, IsFunc I U F → ∃ A ∈ U, ∀ i ∈ I, i ∈ A ↔
    ∀ x ∈ i, ∃ B ∈ U, pair x B ∈ F ∧ i ∈ B)

theorem law_code {α : Type} (i o u : α) :
    Expressible (fun W v => Law W (v i) (v o) (v u)) := by
  unfold Law Slice Opposite
  firstOrder

theorem law_iff (m : ModelsZF W) (hi : I ∈ W) (hu : U ∈ W) :
    Law W I omegaZ U ↔ OrdNormal W I U := by
  constructor
  · rintro ⟨s,t,n,a,b,c,d,e,f⟩
    have sub : U ⊆ powers W I := fun _ h => mem_powers.mpr ⟨m.trans _ hu h,s _ h⟩
    refine ⟨⟨⟨sub,t,?_,fun A h B k g => a A h B (mem_powers.mp k).1
      (mem_powers.mp k).2 g,?_,?_,?_⟩,hu⟩,?_,?_⟩
    · intro z
      obtain ⟨i,k,_⟩ := n _ z
      exact notMem_empty _ k
    · intro A x B y
      obtain ⟨C,h,j⟩ := b _ x _ y
      exact TA.slice_iff.mp j ▸ h
    · intro A h
      rcases c A (mem_powers.mp h).1 (mem_powers.mp h).2 with l|⟨B,y,j⟩
      · exact .inl l
      exact .inr (opposite_iff.mp j ▸ y)
    · intro p hp all
      let w : Play (Letter U) := fun n => ⟨p n,all n⟩
      obtain ⟨S,k,z⟩ := d _ hp (play_isFunc w)
      apply a _ k _ (meet_mem m hi hu hp all) (fun _ j => (mem_sep.mp j).1)
      exact fun _ j => mem_sep.mpr ⟨s _ k _ j,fun n =>
        z _ (natZ_in_omega n) _ (all n) ((seqZ_apply _ _ _).mpr rfl) _ j⟩
    · intro x k
      obtain ⟨A,h,y⟩ := e _ k
      have eq : A = I.sep (fun i => x ∈ i) := by
        ext i
        rw [mem_sep]
        exact ⟨fun w => ⟨s _ h _ w,(y _ (s _ h _ w)).mp w⟩,fun z => (y i z.1).mpr z.2⟩
      exact eq ▸ h
    intro F h k
    obtain ⟨A,l,y⟩ := f _ h k
    have eq : A = ordDiagonal I U F := by
      ext i
      rw [ordDiagonal,mem_sep]
      exact ⟨fun w => ⟨s _ l _ w,(y _ (s _ l _ w)).mp w⟩,fun z => (y i z.1).mpr z.2⟩
    exact eq ▸ l
  intro v
  have u := v.toIsMeasure
  refine ⟨fun _ h => (u.parts h).2,u.unit,?_,
    fun _ h _ k d g => u.upward _ h _ (mem_powers.mpr ⟨k,d⟩) g,
    fun _ h _ k => ⟨_,u.inter _ h _ k,TA.slice_iff.mpr rfl⟩,?_,?_,?_,?_⟩
  · intro A h
    obtain ⟨i,k⟩ := u.nonempty h
    exact ⟨i,k,(u.parts h).2 k⟩
  · intro A h k
    exact (u.decides _ (mem_powers.mpr ⟨h,k⟩)).imp_right fun l => ⟨_,l,opposite_iff.mpr rfl⟩
  · intro F h k
    obtain ⟨S,z,g⟩ := u.meet_partial m h (isFunc_iff.mp k).2.1
    exact ⟨_,z,fun i d _ j q => g _ j ⟨i,d,q⟩⟩
  · exact fun x h => ⟨_,v.tails x h,fun _ k => mem_sep.trans (and_iff_right k)⟩
  exact fun F h k => ⟨_,v.diagonal F h k,fun _ l => mem_sep.trans (and_iff_right l)⟩

def normals (W I : Z) := (powers W (powers W I)).sep (Law W I omegaZ)

theorem normals_in (m : ModelsZF W) (hi : I ∈ W) : normals W I ∈ W :=
  (law_code (some 0) (some 1) none).sep m (m.power _ (m.power _ hi))
    ![I,omegaZ] (by intro j; fin_cases j; exact hi; exact m.omega_mem)

theorem normal_member (m : ModelsZF W) (hi : I ∈ W) : U ∈ normals W I ↔ OrdNormal W I U := by
  constructor
  · intro h
    obtain ⟨a,b⟩ := mem_sep.mp h
    exact (law_iff m hi (mem_powers.mp a).1).mp b
  intro u
  exact mem_sep.mpr ⟨mem_powers.mpr ⟨u.internal,u.onAlgebra⟩,(law_iff m hi u.internal).mpr u⟩

def edges (W I : Z) :=
  filterPairs (prod (normals W I) (normals W I)) fun V U =>
    ∃ F ∈ space W I, Works I (powers W I) U V F

theorem edges_mem (m : ModelsZF W) (hi : I ∈ W) : edges W I ∈ W := by
  have e : Definable (α := Fin 3) (fun _ t v u => ∃ F ∈ t 0, Works (t 1) (t 2) u v F) := by
    intro α f v u
    unfold Works AtBit Slice
    firstOrder
  have n := normals_in m hi
  exact internal_pairs m (m.product n n) (@e) (v := ![space W I,I,powers W I]) (by
    intro j; fin_cases j
    exact m.power _ (m.product hi (m.power _ hi))
    exact hi
    exact m.power _ hi)

theorem edge_iff (m : ModelsZF W) (hi : I ∈ W) (o : I.IsOrdinal)
    (u : OrdNormal W I U) (v : OrdNormal W I V) :
    pair V U ∈ edges W I ↔ Mitchell W I U V := by
  rw [edges,pair_filterPairs,pair_mem_prod,and_iff_right
    ⟨(normal_member m hi).mpr v,(normal_member m hi).mpr u⟩,
    normal_test m hi o u.toIsMeasure v,reduces_iff m hi v.toIsMeasure]

#print axioms edge_iff
end
end UniversalDet.MitchellChoice.Descent
