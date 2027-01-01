import Cutoffs.Cofinality

namespace UniversalDet.Cutoffs
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing
open Limit.Packing
variable {D I J U V X Y A B R F G K L H s t i j x y z a b : Z} {α β γ δ ν κ τ : Ord}

def NoSmallWords (D B : Z) := ∀ a ∈ B, a.Nonempty → ¬ ImageOf D (sequences D a) B

def values (D F A : Z) := im (sequences D A) (ev F)

theorem values_mem (m : ModelsZF D) (hf : F ∈ D) (ha : A ∈ D) : values D F A ∈ D :=
  im_mem m (sequences_in m ha) (by model)

theorem values_sub (o : B.IsOrdinal) (f : IsFunc (sequences D B) L F)
    (a : A ∈ B) : values D F A ⊆ L := by
  intro z h
  obtain ⟨x,b,rfl⟩ := im_iff.mp h
  exact value f (word_sub (o.subset_of_mem a) b)

theorem word_bound (c : UncountableCofinality D B)
    (h : s ∈ sequences D B) : ∃ a ∈ B, s ∈ sequences D a := by
  obtain ⟨hs,f⟩ := word.mp h
  obtain ⟨a,b,e⟩ := c _ hs f
  refine ⟨_,b,word.mpr ⟨hs,?_,f.2⟩⟩
  intro z d
  obtain ⟨i,k,x,_,rfl⟩ := mem_prod.mp (f.1 d)
  rw [← ev_eq (isFunc_iff.mp f).2.1 d]
  exact pair_mem_prod.mpr ⟨k,e _ k⟩

theorem no_large_range (m : ModelsZF D) (hb : B ∈ D) (ne : B.Nonempty)
    (h : NoSmallWords D B) (hf : F ∈ D) (a : A ∈ B) :
    ¬ Emb D B (values D F A) := by
  intro e
  have ha := m.trans _ hb a
  have w := sequences_in m ha
  have v := values_mem m hf ha
  have l : Lists D (sequences D A) (values D F A) :=
    lists_fn m w (f := ev F) (by model) fun _ k => im_iff.mp k
  have t := total m w hb ne (l.chain (e.lists m hb v) m w v hb)
  obtain ⟨b,c⟩ := ne
  have a' := t
  obtain ⟨_,_,_,k⟩ := a'
  obtain ⟨s,d,_⟩ := k _ c
  exact h _ a ⟨_,value (word.mp d).2 (natZ_in_omega 0)⟩ t

theorem range_type (m : ModelsZF D) (hb : B ∈ D) (o : B.IsOrdinal) (ne : B.Nonempty)
    (h : NoSmallWords D B) (hl : L ∈ D) (ol : L.IsOrdinal)
    (hf : F ∈ D) (f : IsFunc (sequences D B) L F) (a : A ∈ B) :
    ∃ K ∈ B, OrderType D (values D F A) K := by
  have hv := values_mem m hf (m.trans _ hb a)
  obtain ⟨K,k,_,_⟩ := enumeration m hl ol hv (values_sub o f a)
  refine ⟨K,?_,k⟩
  obtain ⟨_,ok,G,hg,g,_,l⟩ := k
  by_contra bad
  apply no_large_range m hb ne h hf a
  apply Emb.down (A := K) _ ((ok.notMem_iff_subset o).mp bad)
  refine ⟨G,hg,fun _ b => value g b,?_⟩
  intro i b j d e
  rcases (ok.mem b).mem_trichotomous (ok.mem d) with z|z|z
  · exact (mem_irrefl _ (e ▸ (l i b j d).mp z)).elim
  · exact z
  exact (mem_irrefl _ (e ▸ (l j d i b).mp z)).elim

def firstAlphabet (D B F y : Z) := firstIn (B.sep fun a => y ∈ values D F a)

theorem first_alphabet (o : B.IsOrdinal)
    (c : UncountableCofinality D B) (a : y ∈ values D F B) :
    firstAlphabet D B F y ∈ B ∧ y ∈ values D F (firstAlphabet D B F y) ∧
    ∀ z ∈ B, y ∈ values D F z → z ∉ firstAlphabet D B F y := by
  obtain ⟨s,b,rfl⟩ := im_iff.mp a
  obtain ⟨z,d,e⟩ := word_bound c b
  obtain ⟨l,t⟩ := first o (A := B.sep fun a => ev F s ∈ values D F a) sep_subset
    ⟨_,mem_sep.mpr ⟨d,im_iff.mpr ⟨s,e,rfl⟩⟩⟩
  exact ⟨(mem_sep.mp l).1,(mem_sep.mp l).2,fun _ p q => t _ (mem_sep.mpr ⟨p,q⟩)⟩

end
end UniversalDet.Cutoffs
