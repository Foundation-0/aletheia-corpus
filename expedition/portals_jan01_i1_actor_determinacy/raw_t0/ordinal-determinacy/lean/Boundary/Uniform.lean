import Boundary.Heights
namespace UniversalDet.Boundary
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA
variable {D I J U V X Y A B R F G s t i j x y z : Z}

variable {α : Type} {f g : (α → Z) → Z} {K : Z}

theorem Tm.image [Fintype α] (m : ModelsZF D) (h : Tm D f)
    {q : (α → Z) → Z → Z}
    (k : Tm D (fun v : Option α → Z => q (v ∘ some) (v none))) :
    Tm D (fun v => im (f v) (q v)) := by
  apply Tm.byMem m
  · intro v hv
    have a := (Tm.graphOn' (q := q) m h k).closed v hv
    have e : im (f v) (q v) = im (f v) (ev (graphOn (f v) (q v))) := by
      ext y
      rw [im_iff,im_iff]
      exact exists_congr fun x => and_congr_right fun hx => by rw [ev_graph hx]
    rw [e]
    exact im_mem m (h.closed _ hv) (by model)
  · apply (Rel.bex (P := fun v : Option α → Z => fun x =>
      q (v ∘ some) x = v none) m (h.lift some)
        ((k.lift (Option.map some)).eq (Tm.var (some none)))).iff_of
    exact fun _ _ => im_iff.symm

theorem Tm.join (m : ModelsZF D) (h : Tm D f) (k : Tm D g) :
    Tm D (fun v => f v ∪ g v) := by
  apply Tm.byMem m (fun v hv => m.un (h.closed _ hv) (k.closed _ hv))
  exact (((Tm.var none).mem (h.lift some)).disj ((Tm.var none).mem (k.lift some))).iff_of
    (fun _ _ => mem_union.symm)

theorem Tm.adjoin (m : ModelsZF D) (h : Tm D f) (k : Tm D g) :
    Tm D (fun v => insert (f v) (g v)) := by
  apply Tm.byMem m (fun v hv => m.adjoin (h.closed _ hv) (k.closed _ hv))
  exact (h.graph.disj ((Tm.var none).mem (k.lift some))).iff_of (fun _ _ => mem_insert_iff.symm)

theorem Tm.countable [Fintype α] (m : ModelsZF D) (h : Tm D f) :
    Tm D (fun v => CountableIn D (f v)) := by
  have w := m.omega_mem
  have a : Fn D (CountableIn D) := by
    unfold Fn CountableIn
    zf
  exact a.use h

theorem Tm.canonical [Fintype α] (m : ModelsZF D) (h : Tm D f) :
    Tm D (fun v => quasi D (f v)) := by
  have w := m.omega_mem
  have a : Fn D (quasi D) := by
    unfold Fn quasi
    apply Tm.sep m (Tm.power m (Tm.countable m (Tm.var ())))
    unfold Large Generates BaseTrans SmallSet Closed Answers Adjoins Slice
    zf
  exact a.use h

macro "uniform" : tactic =>
  `(tactic| repeat' first
    | apply Rel.ord; assumption
    | apply Rel.func; assumption
    | apply Tm.image; assumption
    | apply Tm.hartogs; assumption
    | apply Tm.canonical; assumption
    | apply Tm.countable; assumption
    | apply Tm.power; assumption
    | apply Tm.adjoin; assumption
    | apply Tm.join; assumption
    | modelStep)

/- Return the unique internally defined value, using the empty set
when the defining predicate is empty. The choice below can only be
used together with uniqueness for the internality theorem. -/
open Classical in
def pickValue (D : Z) (p : Z → Prop) : Z :=
  if h : ∃ x ∈ D, p x then h.choose else ∅

theorem pickValue_eq {p : Z → Prop} (u : ∀ x ∈ D, ∀ y ∈ D, p x → p y → x = y)
    (a : x ∈ D) (k : p x) : pickValue D p = x := by
  have t : ∃ x ∈ D, p x := ⟨_,a,k⟩
  rw [pickValue,dite_eq_left t]
  exact u _ t.choose_spec.1 _ a t.choose_spec.2 k

theorem Tm.pickValueOf (m : ModelsZF D) {p : (α → Z) → Z → Prop}
    (k : Rel D (fun v : Option α → Z => p (v ∘ some) (v none)))
    (u : ∀ v, InModel D v → ∀ x ∈ D, ∀ y ∈ D, p v x → p v y → x = y) :
    Tm D (fun v => pickValue D (p v)) := by
  have a := m.empty
  constructor
  · intro v _
    unfold pickValue
    split
    · rename_i h
      exact h.choose_spec.1
    · exact a
  · apply (k.disj (((Rel.ex (P := p) k).neg.lift some).conj (Rel.param none a))).iff_of
    intro v hv
    have w := u (v ∘ some) fun i => hv (some i)
    by_cases h : ∃ x ∈ D, p (v ∘ some) x
    · obtain ⟨x,b,t⟩ := h
      rw [pickValue_eq w b t]
      exact ⟨fun l => w _ (hv none) _ b (l.resolve_right fun z => z.1 ⟨_,b,t⟩) t,
        fun e => .inl (e.symm ▸ t)⟩
    · rw [pickValue,dite_eq_right h]
      exact ⟨fun l => (l.resolve_left fun z => h ⟨_,hv none,z⟩).2,fun e => .inr ⟨h,e⟩⟩


end
end UniversalDet.Boundary

