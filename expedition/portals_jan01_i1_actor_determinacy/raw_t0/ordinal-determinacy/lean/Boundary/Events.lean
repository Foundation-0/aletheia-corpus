import Boundary.Graphs
namespace UniversalDet.Boundary
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA
variable {D I J U V X Y A B R F G s t i j x y z : Z}

variable {p q : Z → Prop} {f : Z → Z}

/-- Contains a member of the internal filter. We never infer a set lies
in the model just because it contains such a member. -/
def AE (U : Z) (p : Z → Prop) := ∃ a ∈ U, ∀ i ∈ a, p i

theorem dom (u : IsMeasure D I U) : I ∈ D := (u.parts u.unit).1

theorem AE.of_mem (h : A ∈ U) : AE U (fun i => i ∈ A) := ⟨_,h,fun _ a => a⟩
theorem AE.of_sep (h : I.sep p ∈ U) : AE U p := ⟨_,h,fun _ a => (mem_sep.mp a).2⟩
theorem AE.of_all (u : IsMeasure D I U) (h : ∀ i ∈ I, p i) : AE U p := ⟨_,u.unit,h⟩

theorem AE.mono (h : AE U p) (u : IsMeasure D I U) (e : ∀ i ∈ I, p i → q i) : AE U q := by
  obtain ⟨a,b,c⟩ := h
  exact ⟨_,b,fun i k => e i ((u.parts b).2 k) (c i k)⟩

theorem AE.congr (u : IsMeasure D I U) (h : ∀ i ∈ I, p i ↔ q i) : AE U p ↔ AE U q :=
  ⟨fun t => t.mono u (fun i a => (h i a).mp),fun t => t.mono u (fun i a => (h i a).mpr)⟩

theorem AE.and (h : AE U p) (u : IsMeasure D I U) (k : AE U q) :
    AE U (fun i => p i ∧ q i) := by
  obtain ⟨a,b,c⟩ := h
  obtain ⟨d,e,l⟩ := k
  exact ⟨_,u.inter _ b _ e,fun i t => ⟨c i (mem_inter.mp t).1,l i (mem_inter.mp t).2⟩⟩

theorem AE.get (h : AE U p) (u : IsMeasure D I U) : ∃ i ∈ I, p i := by
  obtain ⟨a,b,c⟩ := h
  obtain ⟨x,k⟩ := u.nonempty b
  exact ⟨_,(u.parts b).2 k,c _ k⟩

theorem AE.const (u : IsMeasure D I U) {P : Prop} : AE U (fun _ => P) ↔ P :=
  ⟨fun h => by obtain ⟨_,_,t⟩ := h.get u; exact t,fun h => .of_all u fun _ _ => h⟩

theorem AE.to_mem (h : AE U (fun i => i ∈ A)) (u : IsMeasure D I U)
    (ha : A ∈ powers D I) : A ∈ U := by
  obtain ⟨_,a,e⟩ := h
  exact u.upward _ a _ ha (fun i => e i)

theorem AE.to_sep (h : AE U p) (u : IsMeasure D I U) (k : I.sep p ∈ D) : I.sep p ∈ U :=
  (h.mono u (q := fun i => i ∈ I.sep p) (fun _ a b => mem_sep.mpr ⟨a,b⟩)).to_mem u
    (mem_powers.mpr ⟨k,sep_subset⟩)

theorem AE.not_both (h : AE U p) (u : IsMeasure D I U) (k : AE U fun i => ¬ p i) : False := by
  obtain ⟨_,_,a,b⟩ := (h.and u k).get u
  exact b a

def Pred (D : Z) (p : Z → Prop) := Rel D (fun v : Unit → Z => p (v ()))
def Fn (D : Z) (f : Z → Z) := Tm D (fun v : Unit → Z => f (v ()))

theorem AE.other (h : ¬ AE U p) (m : ModelsZF D) (u : IsMeasure D I U)
    (hp : Pred D p) : AE U fun i => ¬ p i := by
  have t := (u.decides _ (mem_powers.mpr ⟨Rel.sep m (dom u) hp,sep_subset⟩)).resolve_left
    (fun a => h (.of_sep a))
  exact ⟨_,t,fun _ k a => (mem_sdiff.mp k).2 (mem_sep.mpr ⟨(mem_sdiff.mp k).1,a⟩)⟩

theorem AE.closed (h : AE U p) (m : ModelsZF D) (u : IsMeasure D I U) (hp : Pred D p) :
    I.sep p ∈ U := h.to_sep u (Rel.sep m (dom u) hp)

theorem AE.by_agreement (u : IsMeasure D I U) (h : AE U fun i => p i ↔ q i) :
    AE U p ↔ AE U q :=
  ⟨fun a => (h.and u a).mono u fun _ _ k => k.1.mp k.2,
    fun a => (h.and u a).mono u fun _ _ k => k.1.mpr k.2⟩

variable {α : Type} {g : (α → Z) → Z}
theorem Rel.event (m : ModelsZF D) (h : Tm D g)
    {P : (α → Z) → Z → Prop}
    (k : Rel D (fun v : Option α → Z => P (v ∘ some) (v none))) :
    Rel D (fun v => AE (g v) (P v)) := by
  apply Rel.bex m h
  apply Rel.ball m (Tm.var none)
  exact k.lift (Option.map some)

theorem Fn.use (h : Fn D f) (t : Tm D g) : Tm D (fun v => f (g v)) := by
  refine ⟨fun _ hv => h.closed _ (fun _ => t.closed _ hv),?_⟩
  apply (t.lift some).subst (P := fun v : Option α → Z => fun x => v none = f x)
  exact h.graph.lift (Option.elim · (some none) (fun _ => none))

theorem Pred.use (h : Pred D p) (t : Tm D g) : Rel D (fun v => p (g v)) :=
  t.subst (P := fun _ x => p x) (Rel.lift h (fun _ => none))

theorem Fn.val (h : Fn D f) (hx : x ∈ D) : f x ∈ D := h.closed _ (fun _ => hx)

macro "modelStep" : tactic =>
  `(tactic| first
    | insideStep
    | apply Rel.event; assumption
    | apply Tm.graphOn'; assumption
    | apply Tm.product; assumption
    | apply Tm.branch
    | unfold Fn
    | unfold Pred
    | apply Fn.use; assumption
    | apply Pred.use; assumption)

macro "model" : tactic => `(tactic| repeat' modelStep)

def im (X : Z) (f : Z → Z) := ZFSet.range fun x : X => f x.val

theorem im_iff : y ∈ im X f ↔ ∃ x ∈ X, f x = y := by
  rw [im,mem_range]
  exact ⟨fun ⟨a,e⟩ => ⟨_,a.property,e⟩,fun ⟨_,a,e⟩ => ⟨⟨_,a⟩,e⟩⟩

theorem im_mem (m : ModelsZF D) (hx : X ∈ D) (hf : Fn D f) : im X f ∈ D := by
  obtain ⟨B,hb,k⟩ := Rel.replace m hx (P := fun x y => y = f x) hf.graph
    (fun x a => ⟨_,⟨hf.val (m.trans _ hx a),rfl⟩,fun _ t => t.2⟩)
  have e : im X f = B := by
    ext y
    rw [im_iff,k]
    exact ⟨by rintro ⟨_,a,rfl⟩; exact ⟨hf.val (m.trans _ hx a),_,a,rfl⟩,
      by rintro ⟨_,_,a,rfl⟩; exact ⟨_,a,rfl⟩⟩
  rwa [e]

theorem im_count (m : ModelsZF D) (hs : s ∈ CountableIn D X) (hf : Fn D f) :
    im s f ∈ CountableIn D (im s f) := by
  have a := (countable_parts hs).1
  have b := im_mem m a hf
  apply count_of_lists m b (fun _ h => h)
  refine (lists_of_count hs m).chain ⟨_,graph_mem m a hf,?_,?_⟩ m m.omega_mem a b
  · exact fun _ _ _ u v => (pair_graphOn.mp u).2.trans (pair_graphOn.mp v).2.symm
  · intro x k
    obtain ⟨y,c,rfl⟩ := im_iff.mp k
    exact ⟨_,c,pair_graphOn.mpr ⟨c,rfl⟩⟩

theorem AE.count (m : ModelsZF D) (u : IsMeasure D I U) (hs : s ∈ CountableIn D X)
    {P : Z → Z → Prop} (k : Rel D (fun v : Option Unit → Z => P (v (some ())) (v none)))
    (h : ∀ x ∈ s, AE U (P x)) : AE U fun i => ∀ x ∈ s, P x i := by
  have a : Fn D (fun x => I.sep (P x)) := Tm.sep (P := fun v x => P (v ()) x) m
    (Tm.const (dom u)) k
  obtain ⟨A,ha,t⟩ := u.common m (im_count m hs a)
  refine ⟨A,ha,fun i hi x hx => ?_⟩
  have old := a.val (m.trans _ (countable_parts hs).1 hx)
  exact (mem_sep.mp (t _ (im_iff.mpr ⟨_,hx,rfl⟩) ((h x hx).to_sep u old) hi)).2

example (m : ModelsZF D) (h : Fn D f) (k : U ∈ D) : Pred D (fun x => AE U fun y => f y ∈ x) := by
  model


end
end UniversalDet.Boundary

