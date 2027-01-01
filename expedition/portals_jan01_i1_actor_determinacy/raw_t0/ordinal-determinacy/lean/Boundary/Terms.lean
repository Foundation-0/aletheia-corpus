import Boundary.Formula

namespace UniversalDet.Boundary
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA
variable {D I J U V X Y A B R F G s t i j x y z : Z}

variable {α : Type} {f g : (α → Z) → Z} {P : (α → Z) → Z → Prop}

theorem Rel.fixed [Fintype α] (h : Rel D (fun v : Option α → Z => P (v ∘ some) (v none)))
    {w : α → Z} (hw : InModel D w) : Rel D (fun v : Unit → Z => P w (v ())) := by
  obtain ⟨γ,g,c,hc,p,t⟩ := h
  let l : Option α ⊕ γ → Unit ⊕ (α ⊕ γ) :=
    Sum.elim (Option.elim · (.inl ()) (Sum.inr ∘ Sum.inl)) (Sum.inr ∘ Sum.inr)
  refine ⟨_,inferInstance,Sum.elim w c,Sum.rec hw hc,rename l p,?_⟩
  intro v hv
  have e : Sum.elim v (Sum.elim w c) ∘ l = Sum.elim (bindVar (v ()) w) c := by
    funext i; rcases i with (_|a)|b <;> rfl
  rw [Holds,sat_rename,e]
  exact t _ (hw.cons (hv ()))

theorem Rel.bex (m : ModelsZF D) (h : Tm D f)
    (p : Rel D (fun v : Option α → Z => P (v ∘ some) (v none))) :
    Rel D (fun v => ∃ x ∈ f v, P v x) := by
  apply (Rel.ex (P := fun v x => x ∈ f v ∧ P v x)
    (((Tm.var none).mem (h.lift some)).conj p)).iff_of
  intro v hv
  exact ⟨fun ⟨x,_,k⟩ => ⟨x,k⟩,fun ⟨x,hx,k⟩ => ⟨x,m.trans _ (h.closed v hv) hx,hx,k⟩⟩

theorem Rel.ball (m : ModelsZF D) (h : Tm D f)
    (p : Rel D (fun v : Option α → Z => P (v ∘ some) (v none))) :
    Rel D (fun v => ∀ x ∈ f v, P v x) :=
  (Rel.bex (P := fun v x => ¬ P v x) m h p.neg).neg.iff_of (by simp)

theorem Tm.byMem (m : ModelsZF D)
    (hc : ∀ v, InModel D v → f v ∈ D)
    (p : Rel D (fun v : Option α → Z => v none ∈ f (v ∘ some))) : Tm D f := by
  refine ⟨hc,?_⟩
  let l : Option α → Option (Option α) := Option.map some
  apply (Rel.all (P := fun v : Option α → Z => fun x => x ∈ v none ↔ x ∈ f (v ∘ some))
    ((Rel.varMem none (some none)).iff (p.lift l))).iff_of
  intro v hv
  constructor
  · intro h
    ext x
    exact ⟨fun k => (h _ (m.trans _ (hv none) k)).mp k,
      fun k => (h _ (m.trans _ (hc _ (fun j => hv (some j))) k)).mpr k⟩
  · intro e x _
    rw [e]

theorem Tm.sep [Fintype α] (m : ModelsZF D) (h : Tm D f)
    (p : Rel D (fun v : Option α → Z => P (v ∘ some) (v none))) :
    Tm D (fun v => (f v).sep (P v)) := by
  apply Tm.byMem m (fun v hv => Rel.sep m (h.closed v hv) (p.fixed (P := P) hv))
  exact (((Tm.var none).mem (h.lift some)).conj p).iff_of (fun _ _ => mem_sep.symm)

theorem Tm.double (m : ModelsZF D) (h : Tm D f) (k : Tm D g) :
    Tm D (fun v => ({f v,g v} : Z)) := by
  apply Tm.byMem m (fun v hv => m.pair _ (h.closed v hv) _ (k.closed v hv))
  exact (h.graph.disj k.graph).iff_of (fun _ _ => mem_pair.symm)

theorem Tm.single (m : ModelsZF D) (h : Tm D f) : Tm D (fun v => ({f v} : Z)) := by
  simpa using Tm.double m h h

theorem Tm.ordered (m : ModelsZF D) (h : Tm D f) (k : Tm D g) :
    Tm D (fun v => pair (f v) (g v)) := Tm.double m (Tm.single m h) (Tm.double m h k)

theorem Tm.inter (m : ModelsZF D) (h : Tm D f) (k : Tm D g) :
    Tm D (fun v => f v ∩ g v) := by
  apply Tm.byMem m (fun v hv => m.intersection (h.closed v hv) (k.closed v hv))
  exact (((Tm.var none).mem (h.lift some)).conj ((Tm.var none).mem (k.lift some))).iff_of
    (fun _ _ => mem_inter.symm)

theorem Tm.diff (m : ModelsZF D) (h : Tm D f) (k : Tm D g) :
    Tm D (fun v => f v \ g v) := by
  apply Tm.byMem m (fun v hv => m.difference (h.closed v hv) (k.closed v hv))
  exact (((Tm.var none).mem (h.lift some)).conj ((Tm.var none).mem (k.lift some)).neg).iff_of
    (fun _ _ => mem_sdiff.symm)

theorem Tm.union (m : ModelsZF D) (h : Tm D f) :
    Tm D (fun v => ⋃₀ f v) := by
  apply Tm.byMem m (fun v hv => m.union _ (h.closed v hv))
  exact (Rel.bex (P := fun v : Option α → Z => fun x => v none ∈ x) m (h.lift some)
    (Rel.varMem (some none) none)).iff_of (fun _ _ => mem_sUnion.symm)

theorem Tm.power (m : ModelsZF D) (h : Tm D f) :
    Tm D (fun v => powers D (f v)) := by
  apply Tm.byMem m (fun v hv => m.power _ (h.closed v hv))
  apply (Rel.ball (P := fun v : Option α → Z => fun x => x ∈ f (v ∘ some)) m (Tm.var none)
    ((Tm.var none).mem ((h.lift some).lift some))).iff_of
  intro v hv
  exact ⟨fun k => mem_powers.mpr ⟨hv none,fun x => k x⟩,fun k _ e => (mem_powers.mp k).2 e⟩

/-- Totalized function application. For a nonfunction this takes the union of outputs. -/
def ev (F x : Z) := ⋃₀ (⋃₀ (⋃₀ F)).sep (fun y => pair x y ∈ F)

theorem ev_eq (u : UniqueValues F) (e : pair x y ∈ F) : ev F x = y := by
  have a : y ∈ ⋃₀ (⋃₀ F) :=
    mem_sUnion.mpr ⟨({x,y} : Z),mem_sUnion.mpr ⟨_,e,by simp [pair]⟩,by simp⟩
  ext z
  rw [ev,mem_sUnion]
  exact ⟨fun ⟨_,h,k⟩ => u (mem_sep.mp h).2 e ▸ k,
    fun k => ⟨y,mem_sep.mpr ⟨a,e⟩,k⟩⟩

theorem ev_graph (h : x ∈ X) {q : Z → Z} : ev (graphOn X q) x = q x :=
  ev_eq (fun _ _ _ a b => (pair_graphOn.mp a).2.trans (pair_graphOn.mp b).2.symm)
    (pair_graphOn.mpr ⟨h,rfl⟩)

theorem entry (h : IsFunc X Y F) (hx : x ∈ X) : pair x (ev F x) ∈ F := by
  obtain ⟨y,e,_⟩ := h.2 _ hx
  rw [ev_eq (isFunc_iff.mp h).2.1 e]
  exact e

theorem value (h : IsFunc X Y F) (hx : x ∈ X) : ev F x ∈ Y :=
  (pair_mem_prod.mp (h.1 (entry h hx))).2

theorem Tm.app [Fintype α] (m : ModelsZF D) (h : Tm D f) (k : Tm D g) :
    Tm D (fun v => ev (f v) (g v)) :=
  Tm.union m (Tm.sep (P := fun v x => pair (g v) x ∈ f v) m (Tm.union m (Tm.union m h))
    ((Tm.ordered m (k.lift some) (Tm.var none)).mem (h.lift some)))

macro "insideStep" : tactic =>
  `(tactic| first
    | assumption
    | apply Tm.var
    | apply Tm.const; assumption
    | apply Tm.mem
    | apply Tm.eq
    | apply Rel.conj
    | apply Rel.iff
    | apply Rel.disj
    | apply Rel.neg
    | apply Rel.ex
    | apply Rel.all
    | apply Rel.bex; assumption
    | apply Rel.ball; assumption
    | apply Rel.imp
    | apply Tm.app; assumption
    | apply Tm.sep; assumption
    | apply Tm.single; assumption
    | apply Tm.ordered; assumption
    | apply Tm.double; assumption
    | apply Tm.inter; assumption
    | apply Tm.diff; assumption
    | apply Tm.union; assumption
    | apply Tm.power; assumption)

macro "inside" : tactic => `(tactic| repeat' insideStep)

example (m : ModelsZF D) (h : F ∈ D) (k : I ∈ D) :
    I.sep (fun x => ∀ y ∈ ev F x, (I.sep fun z => pair z y ∈ F) ∈ ev F y) ∈ D := by
  apply Rel.sep m k
  inside


end
end UniversalDet.Boundary

