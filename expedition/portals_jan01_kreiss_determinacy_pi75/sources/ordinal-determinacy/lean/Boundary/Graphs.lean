import Boundary.Terms
namespace UniversalDet.Boundary
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA
variable {D I J U V X Y A B R F G s t i j x y z : Z}

variable {α : Type} {f g : (α → Z) → Z} {q : Z → Z}

/-- Functional replacement with all parameters explicitly internal. -/
theorem Rel.replace (m : ModelsZF D) (hx : X ∈ D) {P : Z → Z → Prop}
    (h : Rel D (fun v : Option Unit → Z => P (v (some ())) (v none)))
    (ht : ∀ x ∈ X, ∃! y, y ∈ D ∧ P x y) :
    ∃ B ∈ D, ∀ y : Z, y ∈ B ↔ y ∈ D ∧ ∃ x ∈ X, P x y := by
  obtain ⟨γ,g,c,hc,p,k⟩ := h
  let e := Fintype.equivFin γ
  let l : Option Unit ⊕ γ → Option (Option (Fin (Fintype.card γ))) :=
    Sum.elim (Option.map (fun _ => none)) (some ∘ some ∘ e)
  let r x y := Holds D (rename l p) (bindVar y (bindVar x (c ∘ e.symm)))
  have spec (x : Z) (a : x ∈ X) (y : Z) (b : y ∈ D) : r x y ↔ P x y := by
    have t : bindVar y (bindVar x (c ∘ e.symm)) ∘ l =
        Sum.elim (bindVar y (fun _ => x)) c := by
      funext i
      rcases i with (_|j)|i
      · rfl
      · rfl
      · exact congrArg c (e.symm_apply_apply i)
    unfold r
    rw [Holds,sat_rename,t]
    exact k _ (InModel.cons (v := fun _ => x) (fun _ => m.trans _ hx a) b)
  have t (x : Z) (a : x ∈ X) : ∃! y, y ∈ D ∧ r x y := by
    simp_rw [show ∀ y, (y ∈ D ∧ r x y) ↔ y ∈ D ∧ P x y from
      fun y => and_congr_right (spec x a y)]
    exact ht x a
  obtain ⟨B,hb,u⟩ := m.repl _ (rename l p) (c ∘ e.symm) (fun i => hc (e.symm i)) _ hx t
  refine ⟨_,hb,fun y => (u y).trans (and_congr_right (fun b => ?_))⟩
  exact exists_congr fun x => and_congr_right fun a => spec x a y b

theorem Rel.graph (m : ModelsZF D) (hx : X ∈ D)
    (h : Rel D (fun v : Option Unit → Z => v none = q (v (some ()))))
    (hc : ∀ x ∈ X, q x ∈ D) : graphOn X q ∈ D := by
  have p : Rel D (fun v : Option Unit → Z =>
      ∃ y ∈ D, y = q (v (some ())) ∧ v none = pair (v (some ())) y) := by
    apply Rel.ex
    apply Rel.conj
    · exact h.lift (Option.map some)
    · inside
  have t (x : Z) (a : x ∈ X) : ∃! z, z ∈ D ∧ ∃ y ∈ D, y = q x ∧ z = pair x y :=
    ⟨_,⟨m.ordered (m.trans _ hx a) (hc x a),_,hc x a,rfl,rfl⟩,by rintro _ ⟨_,_,_,rfl,rfl⟩; rfl⟩
  obtain ⟨B,hb,k⟩ := Rel.replace m hx (P := fun x z => ∃ y ∈ D, y = q x ∧ z = pair x y) p t
  have e : graphOn X q = B := by
    ext z
    rw [mem_graphOn,k]
    exact ⟨by rintro ⟨x,a,rfl⟩; exact ⟨m.ordered (m.trans _ hx a) (hc x a),x,a,_,hc x a,rfl,rfl⟩,
      by rintro ⟨_,x,a,_,_,rfl,rfl⟩; exact ⟨x,a,rfl⟩⟩
  rwa [e]

theorem graph_mem (m : ModelsZF D) (hx : X ∈ D)
    (h : Tm D (fun v : Unit → Z => q (v ()))) : graphOn X q ∈ D :=
  Rel.graph m hx h.graph (fun _ a => h.closed _ (fun _ => m.trans _ hx a))

theorem graph_fn (h : ∀ x ∈ X, q x ∈ Y) : IsFunc X Y (graphOn X q) := by
  constructor
  · intro z hz
    obtain ⟨x,a,rfl⟩ := mem_graphOn.mp hz
    exact pair_mem_prod.mpr ⟨a,h _ a⟩
  · exact fun x a => ⟨_,pair_graphOn.mpr ⟨a,rfl⟩,fun _ t => (pair_graphOn.mp t).2⟩

theorem Tm.graphOn' [Fintype α] (m : ModelsZF D) (h : Tm D f)
    {q : (α → Z) → Z → Z}
    (k : Tm D (fun v : Option α → Z => q (v ∘ some) (v none))) :
    Tm D (fun v => graphOn (f v) (q v)) := by
  apply Tm.byMem m
  · intro v hv
    apply graph_mem m (h.closed v hv)
    refine ⟨fun w hw => k.closed _ (hv.cons (hw ())),?_⟩
    have p := k.graph
    obtain ⟨γ,c,b,hb,r,u⟩ := p
    let l : Option (Option α) ⊕ γ → Option Unit ⊕ (α ⊕ γ) :=
      Sum.elim (Option.elim · (.inl none) (Option.elim · (.inl (some ())) (Sum.inr ∘ Sum.inl)))
        (Sum.inr ∘ Sum.inr)
    refine ⟨_,inferInstance,Sum.elim v b,Sum.rec hv hb,rename l r,?_⟩
    intro w hw
    have e : Sum.elim w (Sum.elim v b) ∘ l =
        Sum.elim (bindVar (w none) (bindVar (w (some ())) v)) b := by
      funext j; rcases j with (_|(_|j))|i <;> rfl
    rw [Holds,sat_rename,e]
    exact u _ ((hv.cons (hw (some ()))).cons (hw none))
  · apply (Rel.bex (P := fun v : Option α → Z => fun x =>
      v none = pair x (q (v ∘ some) x)) m (h.lift some)
        ((Tm.var (some none)).eq (Tm.ordered m (Tm.var none) (k.lift (Option.map some))))).iff_of
    exact fun _ _ => mem_graphOn.symm

open Classical in
theorem Tm.branch {p : (α → Z) → Prop} (a : Rel D p) (h : Tm D f) (k : Tm D g) :
    Tm D (fun v => if p v then f v else g v) := by
  refine ⟨fun v hv => ?_,?_⟩
  · split
    · exact h.closed v hv
    · exact k.closed v hv
  · apply (((a.lift some).conj h.graph).disj ((a.neg.lift some).conj k.graph)).iff_of
    intro v _
    split <;> simp_all only [true_and,not_true_eq_false,false_and,or_false,false_or,not_false_eq_true]

theorem Tm.product (m : ModelsZF D) (h : Tm D f) (k : Tm D g) :
    Tm D (fun v => prod (f v) (g v)) := by
  apply Tm.byMem m (fun v hv => m.product (h.closed _ hv) (k.closed _ hv))
  apply (Rel.bex (P := fun v : Option α → Z => fun x =>
    ∃ y ∈ g (v ∘ some), v none = pair x y) m (h.lift some) ?_).iff_of
  · exact fun _ _ => mem_prod.symm
  · apply Rel.bex m (k.lift (some ∘ some))
    inside

macro "internalize" : tactic =>
  `(tactic| repeat' first
    | insideStep
    | apply Tm.graphOn'; assumption
    | apply Tm.product; assumption
    | apply Tm.branch)


end
end UniversalDet.Boundary

