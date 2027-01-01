import Expanded.Existence.Points

/-!
The transitive collapse where it exists. The recursive equations cover
all predecessors of a point in both directions. Countable completeness
in W does not assert external well-foundedness of the entire quotient.
-/
namespace UniversalDet.Expanded.Collapse
noncomputable section
open ZFSet TA Boundary
variable {W I V A B x y : Z}

def Value (v : OrdNormal W I V) (p : Point v) (x : Z) : Prop :=
  (∀ q, below v q p → ∃ y, ∃ _h : y ∈ x, Value v q y) ∧
  (∀ y, ∀ _h : y ∈ x, ∃ q, below v q p ∧ Value v q y)
termination_by x.rank
decreasing_by all_goals exact rank_lt_of_mem _h

theorem unique (v : OrdNormal W I V) {p : Point v}
    (a : Value v p x) (b : Value v p y) : x = y := by
  induction x using ZFSet.mem_wf.induction generalizing y p with
  | h x ih =>
    rw [Value] at a b
    ext z
    constructor
    · intro hz
      obtain ⟨q,e,t⟩ := a.2 _ hz
      obtain ⟨r,k,d⟩ := b.1 _ e
      exact (ih z hz t d).symm ▸ k
    intro hz
    obtain ⟨q,e,t⟩ := b.2 _ hz
    obtain ⟨r,k,d⟩ := a.1 _ e
    exact ih r k d t ▸ k

theorem injective (w : ModelsZFC W) (v : OrdNormal W I V) {p q : Point v}
    (a : Value v p x) (b : Value v q x) : p = q := by
  induction x using ZFSet.mem_wf.induction generalizing p q with
  | h x ih =>
    rw [Value] at a b
    apply extensional w v
    intro t
    constructor
    · intro e
      obtain ⟨y,k,d⟩ := a.1 _ e
      obtain ⟨r,l,s⟩ := b.2 _ k
      exact (ih y k d s).symm ▸ l
    intro e
    obtain ⟨y,k,d⟩ := b.1 _ e
    obtain ⟨r,l,s⟩ := a.2 _ k
    exact (ih y k d s).symm ▸ l


/-- The representative codes are indexed by the small set W. -/
def read (m : ModelsZF W) (v : OrdNormal W I V) (f : W) : Point v :=
  pt v ⟨ev f.val,by have t := f.property; model⟩

theorem reads (m : ModelsZF W) (v : OrdNormal W I V) :
    Function.Surjective (read m v) := by
  intro p
  obtain ⟨a,rfl⟩ := Quotient.mk_surjective p
  have u := v.toIsMeasure
  refine ⟨⟨_,a.graph m (dom u)⟩,?_⟩
  apply (point_eq v _ a).mpr
  exact AE.of_all u (fun _ h => ev_graph h)

/-- The recursion has an exact domain, the externally accessible points.
All choices of recursive values below are in the metatheory. -/
theorem accessible (m : ModelsZF W) (v : OrdNormal W I V) (p : Point v) :
    Acc (below v) p ↔ ∃ x, Value v p x := by
  constructor
  · intro h
    induction h with
    | intro p _ ih =>
      let T := {f : W // below v (read m v f) p}
      let r := fun t : T => (ih _ t.property).choose
      have k (t : T) : Value v (read m v t.val) (r t) := (ih _ t.property).choose_spec
      refine ⟨ZFSet.range r,?_⟩
      rw [Value]
      constructor
      · intro q hq
        obtain ⟨f,rfl⟩ := reads m v q
        exact ⟨_,mem_range.mpr ⟨⟨f,hq⟩,rfl⟩,k ⟨f,hq⟩⟩
      intro y hy
      obtain ⟨t,rfl⟩ := mem_range.mp hy
      exact ⟨_,t.property,k t⟩
  rintro ⟨x,a⟩
  induction x using ZFSet.mem_wf.induction generalizing p with
  | h x ih =>
    rw [Value] at a
    constructor
    intro q e
    obtain ⟨y,k,t⟩ := a.1 _ e
    exact ih _ k q t

/-- The whole externally well-founded part identified by the recursion. -/
abbrev Part (v : OrdNormal W I V) := {p : Point v // ∃ x, Value v p x}

def collapse (v : OrdNormal W I V) (p : Part v) : Z := p.property.choose

theorem value_of (v : OrdNormal W I V) (p : Part v) :
    Value v p.val (collapse v p) := p.property.choose_spec

theorem transitive (v : OrdNormal W I V) (p : Part v) {z : Z}
    (h : z ∈ collapse v p) :
    ∃ q : Part v, below v q.val p.val ∧ collapse v q = z := by
  have r := value_of v p
  rw [Value] at r
  obtain ⟨q,e,t⟩ := r.2 _ h
  exact ⟨⟨q,z,t⟩,e,unique v (value_of v ⟨q,z,t⟩) t⟩

theorem preserves (v : OrdNormal W I V) (p q : Part v)
    (h : below v p.val q.val) : collapse v p ∈ collapse v q := by
  have r := value_of v q
  rw [Value] at r
  obtain ⟨z,e,t⟩ := r.1 _ h
  exact (unique v (value_of v p) t).symm ▸ e

theorem founded (v : OrdNormal W I V) :
    WellFounded (fun p q : Part v => below v p.val q.val) :=
  Subrelation.wf (fun {p q} => preserves v p q) (InvImage.wf (collapse v) ZFSet.mem_wf)

theorem isomorphism (w : ModelsZFC W) (v : OrdNormal W I V) :
    Function.Injective (collapse v) ∧
    ∀ p q : Part v, below v p.val q.val ↔ collapse v p ∈ collapse v q := by
  have inj : Function.Injective (collapse v) := fun a b e =>
    Subtype.ext (injective w v (value_of v a) (e.symm ▸ value_of v b))
  refine ⟨inj,fun p q => ⟨preserves v p q,?_⟩⟩
  intro h
  obtain ⟨r,e,t⟩ := transitive v q h
  exact inj t ▸ e

end
end UniversalDet.Expanded.Collapse
