import Boundary.Events
import Comparison.Measure

/-! Countable additivity of a zero-one probability graph on the full
internal power set. The two values are the von Neumann ordinals 0 and 1.
In a disjoint sum either every summand is zero, or exactly one is one.
Only sequences coded in D enter the additivity requirement. -/
namespace UniversalDet.Revised.Probability
noncomputable section
open ZFSet Iteration Search.Code Search.Code.Small Measure TA Boundary Classical
variable {D I U F f A B i j s : Z}

def one : Z := {∅}
def bits : Z := {∅,one}

def joined (I f : Z) := I.sep fun x => ∃ i ∈ omegaZ, x ∈ ev f i

def Separate (f : Z) :=
  ∀ i ∈ omegaZ, ∀ j ∈ omegaZ, ∀ x, x ∈ ev f i → x ∈ ev f j → i = j

/-- A total graph, normalized on the whole support, with the two
possible disjoint sums given by their exact values. -/
def BinaryProbability (D I F : Z) :=
  F ∈ D ∧ IsFunc (powers D I) bits F ∧ pair I one ∈ F ∧
    ∀ f ∈ D, IsFunc omegaZ (powers D I) f → Separate f →
      (pair (joined I f) ∅ ∈ F ∧ ∀ i ∈ omegaZ, pair (ev f i) ∅ ∈ F) ∨
      (pair (joined I f) one ∈ F ∧ ∃ i ∈ omegaZ, pair (ev f i) one ∈ F ∧
        ∀ j ∈ omegaZ, j ≠ i → pair (ev f j) ∅ ∈ F)

def events (D I F : Z) := (powers D I).sep fun X => pair X one ∈ F

def indicator (D I U : Z) := graphOn (powers D I) fun X => if X ∈ U then one else ∅

/-- The corresponding rule stated just for the events of mass one. -/
def Sums (D I U : Z) :=
  ∀ f ∈ D, IsFunc omegaZ (powers D I) f → Separate f →
    (joined I f ∈ U ↔ ∃ i ∈ omegaZ, ev f i ∈ U) ∧
    ∀ i ∈ omegaZ, ∀ j ∈ omegaZ, ev f i ∈ U → ev f j ∈ U → i = j

theorem one_ne : one ≠ ∅ := by
  intro h
  have a : (∅ : Z) ∈ one := mem_singleton.mpr rfl
  rw [h] at a
  exact notMem_empty _ a

theorem joined_mem (m : ModelsZF D) (hi : I ∈ D) (hf : f ∈ D) :
    joined I f ∈ powers D I := by
  have w := m.omega_mem
  exact mem_powers.mpr ⟨Rel.sep m hi (by model),sep_subset⟩

theorem sums (m : ModelsZF D) (u : IsMeasure D I U) : Sums D I U := by
  intro f hf fn dis
  have hi := dom u
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro pos
    by_contra! no
    let g := graphOn omegaZ fun i => I \ ev f i
    have hg : g ∈ D := graph_mem m m.omega_mem (by model)
    have un : UniqueValues g := fun _ _ _ p q =>
      (pair_graphOn.mp p).2.trans (pair_graphOn.mp q).2.symm
    obtain ⟨S,s,t⟩ := u.meet_partial m hg un
    obtain ⟨x,hx⟩ := u.nonempty (u.inter _ pos _ s)
    obtain ⟨a,b⟩ := mem_inter.mp hx
    obtain ⟨_,i,k,z⟩ := mem_sep.mp a
    have comp := (u.decides _ (value fn k)).resolve_left (no i k)
    exact (mem_sdiff.mp (t _ comp ⟨_,k,pair_graphOn.mpr ⟨k,rfl⟩⟩ b)).2 z
  · rintro ⟨i,k,z⟩
    exact u.upward _ z _ (joined_mem m hi hf) fun _ p =>
      mem_sep.mpr ⟨(u.parts z).2 p,i,k,p⟩
  intro i a j b x y
  obtain ⟨z,hz⟩ := u.nonempty (u.inter _ x _ y)
  exact dis i a j b z (mem_inter.mp hz).1 (mem_inter.mp hz).2

/-- The internal list A, B, ∅, ∅, ... recovers finite additivity.
Both terms of a disjoint pair cannot be positive. -/
theorem binary (m : ModelsZF D) (sum : Sums D I U)
    (a : A ∈ powers D I) (b : B ∈ powers D I) (dis : ∀ x ∈ A, x ∉ B) :
    (A ∈ U → B ∉ U) ∧ (A ∪ B ∈ U → A ∈ U ∨ B ∈ U ∨ ∅ ∈ U) := by
  let x := natZ 0
  let y := natZ 1
  have w := m.omega_mem
  have hx : x ∈ omegaZ := natZ_in_omega _
  have hy : y ∈ omegaZ := natZ_in_omega _
  have h0 := m.trans _ w hx
  have h1 := m.trans _ w hy
  have ne : x ≠ y := fun h => Nat.zero_ne_one (natZ_inj.mp h)
  have ha := (mem_powers.mp a).1
  have hb := (mem_powers.mp b).1
  have hz := m.empty
  let r := fun i => if i = x then A else if i = y then B else ∅
  let f := graphOn omegaZ r
  have hg : f ∈ D := graph_mem m w (by unfold r; model)
  have fn : IsFunc omegaZ (powers D I) f := graph_fn fun i _ => by
    unfold r
    split
    · exact a
    split
    · exact b
    exact mem_powers.mpr ⟨m.empty,fun _ p => (notMem_empty _ p).elim⟩
  have left : ev f x = A := (ev_graph hx).trans (by simp [r])
  have right : ev f y = B := (ev_graph hy).trans (by simp [r,ne.symm])
  have splitAt (i) (u : i ∈ omegaZ) :
      (i = x ∧ ev f i = A) ∨ (i = y ∧ ev f i = B) ∨ ev f i = ∅ := by
    by_cases l : i = x
    · exact .inl ⟨l,l.symm ▸ left⟩
    by_cases t : i = y
    · exact .inr (.inl ⟨t,t.symm ▸ right⟩)
    exact .inr (.inr ((ev_graph u).trans (by simp [r,l,t])))
  have casesAt (i) (u : i ∈ omegaZ) (z) (k : z ∈ ev f i) :
      (i = x ∧ z ∈ A) ∨ (i = y ∧ z ∈ B) := by
    rcases splitAt i u with ⟨e,t⟩|⟨e,t⟩|e
    · exact .inl ⟨e,t ▸ k⟩
    · exact .inr ⟨e,t ▸ k⟩
    exact (notMem_empty _ (e ▸ k)).elim
  have sep : Separate f := by
    intro i u j v z r₁ r₂
    rcases casesAt i u z r₁ with ⟨e,t⟩|⟨e,t⟩ <;>
      rcases casesAt j v z r₂ with ⟨d,k⟩|⟨d,k⟩
    · exact e.trans d.symm
    · exact (dis _ t k).elim
    · exact (dis _ k t).elim
    exact e.trans d.symm
  have same : joined I f = A ∪ B := by
    ext z
    rw [joined,mem_sep,mem_union]
    constructor
    · rintro ⟨_,i,u,k⟩
      exact (casesAt i u z k).imp And.right And.right
    rintro (l|t)
    · exact ⟨(mem_powers.mp a).2 l,_,hx,left.symm ▸ l⟩
    exact ⟨(mem_powers.mp b).2 t,_,hy,right.symm ▸ t⟩
  obtain ⟨union,uniq⟩ := sum f hg fn sep
  rw [same] at union
  refine ⟨fun u v => ne (uniq _ hx _ hy (left.symm ▸ u) (right.symm ▸ v)),?_⟩
  intro k
  obtain ⟨i,u,t⟩ := union.mp k
  rcases splitAt i u with ⟨_,d⟩|⟨_,d⟩|d
  · exact .inl (d ▸ t)
  · exact .inr (.inl (d ▸ t))
  exact .inr (.inr (d ▸ t))

/-- Turn the failure of countably many tests into a disjoint cover,
by assigning a point to its least failing index. This needs only
the supplied internal listing, with repetitions allowed. -/
theorem meets (m : ModelsZF D) (hi : I ∈ D) (hu : U ∈ D) (sub : U ⊆ powers D I)
    (unit : I ∈ U) (sum : Sums D I U) : Meets I (traces D I) U := by
  intro s hs
  have emp : (∅ : Z) ∈ powers D I := mem_powers.mpr ⟨m.empty,
    fun _ k => (notMem_empty _ k).elim⟩
  have proper : (∅ : Z) ∉ U :=
    fun h => (binary m sum emp emp (fun _ k => (notMem_empty _ k).elim)).1 h h
  unfold traces CountableIn at hs
  rcases (mem_sep.mp hs).2 with k|⟨G,hG,g,onto⟩
  · have ne : I.Nonempty := by
      by_contra v
      have e : I = ∅ := by
        ext x
        exact iff_of_false (fun h => v ⟨x,h⟩) (notMem_empty _)
      exact proper (e ▸ unit)
    obtain ⟨x,hx⟩ := ne
    exact ⟨x,hx,fun A h => (k ⟨A,h,rfl⟩).elim⟩
  by_contra no
  let bad := fun i => I.sep fun x => ev G i ∈ U ∧ x ∉ ev G i ∧
    ∀ j ∈ i, ev G j ∈ U → x ∈ ev G j
  let f := graphOn omegaZ bad
  have w := m.omega_mem
  have hf : f ∈ D := graph_mem m w (by unfold bad; model)
  have val (i) (k : i ∈ omegaZ) : ev f i = bad i := ev_graph k
  have fn : IsFunc omegaZ (powers D I) f := by
    apply graph_fn
    intro i k
    have h := m.trans _ w k
    exact mem_powers.mpr ⟨Rel.sep m hi (by model),sep_subset⟩
  have o : omegaZ.IsOrdinal := isOrdinal_toZFSet _
  have dis : Separate f := by
    intro i a j b x u v
    rw [val i a] at u
    rw [val j b] at v
    obtain ⟨_,p,q,r⟩ := mem_sep.mp u
    obtain ⟨_,l,t,z⟩ := mem_sep.mp v
    rcases (o.mem a).mem_trichotomous (o.mem b) with e|e|e
    · exact (q (z _ e p)).elim
    · exact e
    exact (t (r _ e l)).elim
  have whole : joined I f = I := by
    ext x
    rw [joined,mem_sep]
    refine and_iff_left_of_imp fun hx => ?_
    have hit : ∃ i ∈ omegaZ, ev G i ∈ U ∧ x ∉ ev G i := by
      by_contra! h
      apply no
      refine ⟨x,hx,?_⟩
      intro A a k
      obtain ⟨i,b,v⟩ := onto _ a
      have e := (g.2 _ b).unique (entry g b) v
      exact e ▸ h i b (e.symm ▸ k)
    obtain ⟨i,a,p,q⟩ := hit
    obtain ⟨j,⟨b,l,v⟩,least⟩ := ZFSet.mem_wf.has_min
      {n : Z | n ∈ omegaZ ∧ ev G n ∈ U ∧ x ∉ ev G n} ⟨i,a,p,q⟩
    refine ⟨j,b,?_⟩
    rw [val j b]
    exact mem_sep.mpr ⟨hx,l,v,fun k u t => of_not_not
      (fun n => least k ⟨o.isTransitive _ b u,t,n⟩ u)⟩
  obtain ⟨i,a,v⟩ := (sum f hf fn dis).1.mp (whole.symm ▸ unit)
  rw [val i a] at v
  have positive : ev G i ∈ U := by
    by_contra k
    have e : bad i = ∅ := by
      ext x
      exact iff_of_false (fun h => k (mem_sep.mp h).2.1) (notMem_empty _)
    exact proper (e ▸ v)
  exact (binary m sum (sub v) (sub positive) (fun _ h => (mem_sep.mp h).2.2.1)).1 v positive

theorem of_sums (m : ModelsZF D) (hi : I ∈ D) (hu : U ∈ D) (sub : U ⊆ powers D I)
    (unit : I ∈ U) (sum : Sums D I U) : IsMeasure D I U := by
  refine from_tests m hi hu sub ?_ (meets m hi hu sub unit sum)
  intro A a
  have emp : (∅ : Z) ∈ powers D I := mem_powers.mpr ⟨m.empty,
    fun _ k => (notMem_empty _ k).elim⟩
  have proper : (∅ : Z) ∉ U :=
    fun h => (binary m sum emp emp (fun _ k => (notMem_empty _ k).elim)).1 h h
  have ca : I \ A ∈ powers D I := mem_powers.mpr
    ⟨m.difference hi (mem_powers.mp a).1,fun _ k => (mem_sdiff.mp k).1⟩
  have eq : A ∪ (I \ A) = I := by
    ext x
    rw [mem_union,mem_sdiff]
    exact ⟨fun k => k.elim (fun t => (mem_powers.mp a).2 t) And.left,
      fun k => or_iff_not_imp_left.mpr fun t => ⟨k,t⟩⟩
  have h := (binary m sum a ca (fun _ u t => (mem_sdiff.mp t).2 u)).2 (eq.symm ▸ unit)
  exact h.imp_right (fun k => k.resolve_right proper)

theorem large_iff (a : A ∈ powers D I) :
    A ∈ events D I F ↔ pair A one ∈ F := mem_sep.trans (and_iff_right a)

theorem small_iff (fn : IsFunc (powers D I) bits F) (a : A ∈ powers D I) :
    A ∉ events D I F ↔ pair A ∅ ∈ F := by
  rw [large_iff a]
  constructor
  · intro no
    obtain ⟨v,hv,k⟩ := (isFunc_iff.mp fn).2.2 _ a
    rcases mem_insert_iff.mp hv with rfl|y
    · exact k
    obtain rfl := mem_singleton.mp y
    exact (no k).elim
  exact fun h k => one_ne ((fn.2 _ a).unique k h)

/-- The zero sum cannot hide positive terms. The positive sum is
witnessed at a unique index even when the sequence repeats events. -/
theorem sums_iff (m : ModelsZF D) (hi : I ∈ D) (fn : IsFunc (powers D I) bits F) :
    Sums D I (events D I F) ↔
      ∀ f ∈ D, IsFunc omegaZ (powers D I) f → Separate f →
        (pair (joined I f) ∅ ∈ F ∧ ∀ i ∈ omegaZ, pair (ev f i) ∅ ∈ F) ∨
        (pair (joined I f) one ∈ F ∧ ∃ i ∈ omegaZ, pair (ev f i) one ∈ F ∧
          ∀ j ∈ omegaZ, j ≠ i → pair (ev f j) ∅ ∈ F) := by
  constructor
  · intro h f hf seq dis
    obtain ⟨k,t⟩ := h _ hf seq dis
    have u := joined_mem m hi hf
    by_cases pos : joined I f ∈ events D I F
    · obtain ⟨i,r,v⟩ := k.mp pos
      exact .inr ⟨(large_iff u).mp pos,i,r,(large_iff (value seq r)).mp v,
        fun j s ne => (small_iff fn (value seq s)).mp (fun w => ne (t j s i r w v))⟩
    exact .inl ⟨(small_iff fn u).mp pos,fun i r =>
      (small_iff fn (value seq r)).mp fun v => pos (k.mpr ⟨i,r,v⟩)⟩
  intro h f hf seq dis
  have u := joined_mem m hi hf
  rcases h _ hf seq dis with ⟨neg,v⟩|⟨pos,i,r,v,t⟩
  · have no : ∀ j ∈ omegaZ, ev f j ∉ events D I F :=
      fun j s => (small_iff fn (value seq s)).mpr (v j s)
    exact ⟨iff_of_false ((small_iff fn u).mpr neg)
      (fun ⟨j,s,k⟩ => no j s k),fun j s _ _ k => (no j s k).elim⟩
  have uniq (j) (s : j ∈ omegaZ) (w : ev f j ∈ events D I F) : j = i :=
    by_contra fun ne => (small_iff fn (value seq s)).mpr (t j s ne) w
  exact ⟨iff_of_true ((large_iff u).mpr pos) ⟨i,r,(large_iff (value seq r)).mpr v⟩,
    fun j s k l w z => (uniq j s w).trans (uniq k l z).symm⟩

/-- Both directions with a fixed graph, with only ZF in the model. -/
theorem binary_iff (m : ModelsZF D) (hi : I ∈ D) :
    BinaryProbability D I F ↔
      F ∈ D ∧ IsFunc (powers D I) bits F ∧ IsMeasure D I (events D I F) := by
  have full : I ∈ powers D I := mem_powers.mpr ⟨hi,fun _ h => h⟩
  constructor
  · rintro ⟨hf,fn,top,t⟩
    have p := m.power _ hi
    have bit : one ∈ D := m.adjoin m.empty m.empty
    have hu : events D I F ∈ D := Rel.sep m p (by model)
    exact ⟨hf,fn,of_sums m hi hu sep_subset ((large_iff full).mpr top)
      ((sums_iff m hi fn).mpr t)⟩
  rintro ⟨hf,fn,u⟩
  exact ⟨hf,fn,(large_iff full).mp u.unit,(sums_iff m hi fn).mp (sums m u)⟩

/-- Recover the graph on its entire domain from its mass-one sets. -/
theorem graph_roundtrip (fn : IsFunc (powers D I) bits F) :
    indicator D I (events D I F) = F := by
  ext z
  constructor
  · intro h
    obtain ⟨A,a,rfl⟩ := mem_graphOn.mp h
    split
    · exact (large_iff a).mp (by assumption)
    exact (small_iff fn a).mp (by assumption)
  intro k
  obtain ⟨A,a,v,_,rfl⟩ := mem_prod.mp (fn.1 k)
  refine pair_graphOn.mpr ⟨a,(fn.2 _ a).unique k ?_⟩
  split
  · exact (large_iff a).mp (by assumption)
  exact (small_iff fn a).mp (by assumption)

theorem event_roundtrip (sub : U ⊆ powers D I) :
    events D I (indicator D I U) = U := by
  ext A
  rw [events,mem_sep,indicator,pair_graphOn]
  by_cases h : A ∈ U
  · exact iff_of_true ⟨sub h,sub h,by simp [h]⟩ h
  exact iff_of_false (fun k => one_ne (by simpa [h] using k.2.2)) h

theorem of_measure (m : ModelsZF D) (u : IsMeasure D I U) :
    BinaryProbability D I (indicator D I U) := by
  have p := m.power _ (dom u)
  have bit : one ∈ D := m.adjoin m.empty m.empty
  have zero := m.empty
  have hu := u.internal
  refine (binary_iff m (dom u)).mpr ⟨graph_mem m p (by model),graph_fn ?_,?_⟩
  · intro x _
    split
    · exact mem_insert_of_mem _ (mem_singleton.mpr rfl)
    exact mem_insert _ _
  rwa [event_roundtrip u.onAlgebra]

/-- Every countably complete ultrafilter has exactly one graph with
the required normalization and disjoint countable sums, and conversely. -/
theorem equivalence (m : ModelsZF D) (hi : I ∈ D) :
    IsMeasure D I U ↔ ∃! F, BinaryProbability D I F ∧ events D I F = U := by
  constructor
  · intro u
    refine ⟨_,⟨of_measure m u,event_roundtrip u.onAlgebra⟩,?_⟩
    rintro F ⟨k,e⟩
    exact (graph_roundtrip k.2.1).symm.trans (congrArg (indicator D I) e)
  rintro ⟨F,⟨k,rfl⟩,_⟩
  exact ((binary_iff m hi).mp k).2.2

theorem exactly_one (m : ModelsZF D) (hi : I ∈ D) (p : BinaryProbability D I F)
    (hf : f ∈ D) (seq : IsFunc omegaZ (powers D I) f) (dis : Separate f)
    (pos : pair (joined I f) one ∈ F) :
    ∃! i, i ∈ omegaZ ∧ pair (ev f i) one ∈ F := by
  have u := ((binary_iff m hi).mp p).2.2
  obtain ⟨k,t⟩ := sums m u _ hf seq dis
  obtain ⟨i,a,b⟩ := k.mp ((large_iff (joined_mem m hi hf)).mpr pos)
  exact ⟨i,⟨a,(large_iff (value seq a)).mp b⟩,fun j h =>
    t j h.1 i a ((large_iff (value seq h.1)).mpr h.2) b⟩

theorem empty (m : ModelsZF D) (hi : I ∈ D) (p : BinaryProbability D I F) :
    pair ∅ ∅ ∈ F := by
  have u := ((binary_iff m hi).mp p).2.2
  have e : (∅ : Z) ∈ powers D I := mem_powers.mpr ⟨m.empty,fun _ k => (notMem_empty _ k).elim⟩
  exact (small_iff p.2.1 e).mp u.proper

/-- The bounded expression used for the countable union agrees with
the unrestricted union of the image of the sequence. -/
theorem actual_union (seq : IsFunc omegaZ (powers D I) f) :
    joined I f = ⋃₀ (ZFSet.range fun i : omegaZ => ev f i.val) := by
  ext x
  rw [joined,mem_sep,mem_sUnion]
  constructor
  · rintro ⟨_,i,a,t⟩
    exact ⟨_,mem_range.mpr ⟨⟨i,a⟩,rfl⟩,t⟩
  rintro ⟨Y,y,t⟩
  obtain ⟨⟨i,a⟩,rfl⟩ := mem_range.mp y
  exact ⟨(mem_powers.mp (value seq a)).2 t,i,a,t⟩

example (m : ModelsZF D) (hi : I ∈ D) :
    TA.IsMeasure D I U ↔ ∃! F,
      (F ∈ D ∧ IsFunc (powers D I) ({∅,({∅} : Z)} : Z) F ∧ pair I {∅} ∈ F ∧
        ∀ f ∈ D, IsFunc omegaZ (powers D I) f →
          (∀ i ∈ omegaZ, ∀ j ∈ omegaZ, ∀ x, x ∈ ev f i → x ∈ ev f j → i = j) →
          (pair (I.sep fun x => ∃ i ∈ omegaZ, x ∈ ev f i) ∅ ∈ F ∧
            ∀ i ∈ omegaZ, pair (ev f i) ∅ ∈ F) ∨
          (pair (I.sep fun x => ∃ i ∈ omegaZ, x ∈ ev f i) {∅} ∈ F ∧
            ∃ i ∈ omegaZ, pair (ev f i) {∅} ∈ F ∧
              ∀ j ∈ omegaZ, j ≠ i → pair (ev f j) ∅ ∈ F)) ∧
      (powers D I).sep (fun X => pair X {∅} ∈ F) = U :=
  equivalence m hi

example (m : ModelsZF D) (hi : I ∈ D) (p : BinaryProbability D I F)
    (hf : f ∈ D) (seq : IsFunc omegaZ (powers D I) f) (dis : Separate f)
    (pos : pair (⋃₀ (ZFSet.range fun i : omegaZ => ev f i.val)) {∅} ∈ F) :
    ∃! i, i ∈ omegaZ ∧ pair (ev f i) {∅} ∈ F := by
  rw [← actual_union seq] at pos
  exact exactly_one m hi p hf seq dis pos

end
end UniversalDet.Revised.Probability
