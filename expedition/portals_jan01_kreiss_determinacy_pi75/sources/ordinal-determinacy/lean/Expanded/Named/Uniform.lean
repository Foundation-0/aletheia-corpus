import MLMain
import Foundations.OrdinalEnumeration

/-! Size and tails refer to internal bijections, ordinal cofinality and the
finite ultrafilter laws. No completeness assumption is used here. -/
namespace UniversalDet.Expanded.Named
noncomputable section
open ZFSet Forcing Iteration TA Search.Code Search.Code.Listing Limit.Packing
open MitchellChoice
variable {W I U X F B : Z} {κ : Ord}

def FullSize (W I X : Z) : Prop :=
  ∃ f ∈ W, Onto I X f ∧ Bounds.Injects I X f

def Uniform (W I U : Z) : Prop :=
  U ∈ W ∧ FiniteUltra W I U ∧ ∀ X ∈ U, FullSize W I X

/-- Enumerate a subset of κ in increasing order inside W. A putative
κ-th entry would put all earlier entries below a smaller ordinal. -/
theorem list_subset (m : ModelsZF W) (c : CardinalIn W κ)
    (h : X ∈ W) (s : X ⊆ κ.toZFSet) :
    ∃ a, a.IsOrdinal ∧ a ⊆ κ.toZFSet ∧ FullSize W a X := by
  let R := filterPairs (prod X X) fun y x => y ∈ x
  have hr : R ∈ W := m.filter (m.product h h) _ (fun _ : Fin 1 => X)
    (fun _ => h) (.mem (some none) none) (fun _ _ _ _ _ _ => Iff.rfl)
  have rel (u) (hu : u ∈ X) (v) (hv : v ∈ X) :
      pair u v ∈ R ↔ u ∈ v :=
    pair_filterPairs.trans (and_iff_right (pair_mem_prod.mpr ⟨hu,hv⟩))
  have o := isOrdinal_toZFSet κ
  obtain ⟨sel,graph⟩ := Foundations.Point.selects (r := id) m h hr
    (fun _ hu => o.mem (s hu)) (fun _ _ _ _ e => e) rel
  obtain ⟨a,_,f,hf,p,e,cover⟩ := listing m h sel
  have unique (i j x : Z) (b : pair i x ∈ f) (d : pair j x ∈ f) : i = j :=
    index_unique sel ((e _ _).mp b) ((e _ _).mp d)
  have d := ordinal_iff.mp p.1
  refine ⟨a,d,?_,f,hf,⟨p.2.1,cover⟩,(isFunc_iff.mp p.2.1).2.2,
    fun i _ j _ x _ => unique i j x⟩
  rcases o.mem_or_subset d with gt|le
  · obtain ⟨x,hx,fx⟩ := (isFunc_iff.mp p.2.1).2.2 _ gt
    have early (i) (hi : i ∈ κ.toZFSet) : ∃ y ∈ x, pair i y ∈ f := by
      have ia := d.mem_trans hi gt
      obtain ⟨y,hy,fy⟩ := (isFunc_iff.mp p.2.1).2.2 _ ia
      obtain ⟨A,ha,u,_,pick⟩ := p.have ia fy
      have xa := (u.2 _ hx).mpr fun _ l t => mem_asymm hi ((unique _ _ _ t fx) ▸ l)
      rw [graph] at pick
      have minimal := ((Foundations.Point.choices_iff ha (show A ⊆ X from fun {_} => u.1 _)).mp pick).2
      refine ⟨y,?_,fy⟩
      rcases (o.mem (s hy)).mem_trichotomous (o.mem (s hx)) with b|rfl|b
      · exact b
      · exact (mem_irrefl _ ((unique i _ _ fy fx) ▸ hi)).elim
      · exact (minimal _ xa ((rel _ hx _ hy).mpr b)).elim
    have back := reverse_list m c.1 (m.trans _ h hx) hf unique early
    obtain ⟨β,b,rfl⟩ := Ordinal.mem_toZFSet_iff.mp (s hx)
    exact (back.contra m c b).elim
  exact le

theorem unbounded_size (m : ModelsZF W) (c : CardinalIn W κ)
    (reg : RegularBound W κ) (hx : X ∈ W) (s : X ⊆ κ.toZFSet)
    (u : ∀ b ∈ κ.toZFSet, ∃ x ∈ X, b ∈ x) :
    FullSize W κ.toZFSet X := by
  obtain ⟨a,oa,sub,sz⟩ := list_subset m c hx s
  rcases oa.mem_or_subset (isOrdinal_toZFSet κ) with h|t
  · obtain ⟨β,b,rfl⟩ := Ordinal.mem_toZFSet_iff.mp h
    obtain ⟨f,hf,onto,_⟩ := sz
    have fn : IsFunc β.toZFSet κ.toZFSet f := by
      refine ⟨?_,onto.1.2⟩
      intro z hz
      obtain ⟨i,hi,x,hx,rfl⟩ := mem_prod.mp (onto.1.1 hz)
      exact pair_mem_prod.mpr ⟨hi,s hx⟩
    obtain ⟨γ,g,bound⟩ := reg _ b _ hf fn
    obtain ⟨x,h,t⟩ := u _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr g)
    obtain ⟨i,hi,v⟩ := onto.2 x h
    exact (mem_irrefl _ (bound i hi _ v t)).elim
  exact (show a = κ.toZFSet from subset_antisymm sub t) ▸ sz

theorem tails_of_uniform (m : ModelsZF W) (c : CardinalIn W κ)
    (big : Ordinal.omega0 ≤ κ) (u : Uniform W κ.toZFSet U) :
    Tails κ.toZFSet U := by
  intro x hx
  have code : Expressible (fun _ (v : Option (Fin 1) → Z) => v (some 0) ∈ v none) := by firstOrder
  have h : (κ.toZFSet.sep fun i => x ∈ i) ∈ powers W κ.toZFSet :=
    mem_powers.mpr ⟨code.sep m c.1 (fun _ => x) (fun _ => m.trans _ c.1 hx),sep_subset⟩
  apply (u.2.1.decides _ h).resolve_right
  intro t
  obtain ⟨f,hf,b,inj⟩ := u.2.2 _ t
  obtain ⟨β,a,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
  have lt := (c.limit m big).succ_lt a
  have small (i) (hi : i ∈ κ.toZFSet) : ∃ y ∈ (β+1).toZFSet, pair i y ∈ f := by
    obtain ⟨y,hy,p⟩ := inj.1 _ hi
    obtain ⟨ys,miss⟩ := mem_sdiff.mp hy
    refine ⟨_,?_,p⟩
    rw [Ordinal.toZFSet_add_one,mem_insert_iff]
    rcases ((isOrdinal_toZFSet κ).mem ys).mem_trichotomous (isOrdinal_toZFSet β) with l|l|l
    · exact .inr l
    · exact .inl l
    · exact (miss (mem_sep.mpr ⟨ys,l⟩)).elim
  have unique (i j y) (a : pair i y ∈ f) (e : pair j y ∈ f) : i = j :=
    inj.2 i (pair_mem_prod.mp (b.1.1 a)).1 j (pair_mem_prod.mp (b.1.1 e)).1
      y (pair_mem_prod.mp (b.1.1 a)).2 a e
  exact (reverse_list m c.1 (low m c.1 lt) hf unique small).contra m c lt

theorem uniform_of_tails (m : ModelsZF W) (c : CardinalIn W κ) (reg : RegularBound W κ)
    (hu : U ∈ W) (u : FiniteUltra W κ.toZFSet U) (t : Tails κ.toZFSet U) :
    Uniform W κ.toZFSet U := by
  refine ⟨hu,u,?_⟩
  intro X hx
  obtain ⟨w,s⟩ := mem_powers.mp (u.onAlgebra hx)
  apply unbounded_size m c reg w s
  intro b hb
  by_contra! e
  apply u.proper
  have hit := u.inter X hx _ (t _ hb)
  have eq : X ∩ (κ.toZFSet.sep fun i => b ∈ i) = ∅ := by
    ext y
    simp only [mem_inter,mem_sep,notMem_empty,iff_false]
    exact fun l => e _ l.1 l.2.2
  exact eq ▸ hit

theorem uniform_iff (m : ModelsZF W) (c : CardinalIn W κ)
    (big : Ordinal.omega0 ≤ κ) (reg : RegularBound W κ) :
    Uniform W κ.toZFSet U ↔ U ∈ W ∧ FiniteUltra W κ.toZFSet U ∧ Tails κ.toZFSet U :=
  ⟨fun h => ⟨h.1,h.2.1,tails_of_uniform m c big h⟩,
    fun h => uniform_of_tails m c reg h.1 h.2.1 h.2.2⟩

theorem family_iff (m : ModelsZF W) (c : CardinalIn W κ)
    (big : Ordinal.omega0 ≤ κ) (reg : RegularBound W κ) (h : B ∈ W) :
    (∀ U ∈ B, Uniform W κ.toZFSet U) ↔ TailFamily W κ.toZFSet B :=
  ⟨fun a U u => ⟨(a U u).2.1,tails_of_uniform m c big (a U u)⟩,
    fun t U u => uniform_of_tails m c reg (m.trans _ h u) (t U u).1 (t U u).2⟩

end
end UniversalDet.Expanded.Named
