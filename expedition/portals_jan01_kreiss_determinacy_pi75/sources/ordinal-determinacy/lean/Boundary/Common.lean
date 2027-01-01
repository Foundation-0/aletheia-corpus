import Boundary.Club
namespace UniversalDet.Boundary
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA
variable {D I J U V X Y A B R F G s t i j x y z : Z}

open Classical

theorem image_union (m : ModelsZF D) (a : ImageOf D (Cantor D) I)
    (b : ImageOf D (Cantor D) J) : ImageOf D (Cantor D) (I ∪ J) := by
  obtain ⟨F,hf,f,p⟩ := a
  obtain ⟨G,hg,g,q⟩ := b
  have w := m.omega_mem
  have e := m.empty
  let r := fun x => if (∅ : Z) ∈ x then ev F (unpack x) else ev G (unpack x)
  apply image_fn m (cantor_mem m) (f := r) (by unfold r unpack; uniform)
  · intro x h
    unfold r
    split
    · exact mem_union.mpr (.inl (value f (unpack_real m h)))
    · exact mem_union.mpr (.inr (value g (unpack_real m h)))
  intro z h
  rcases mem_union.mp h with k|k
  · obtain ⟨x,l,rfl⟩ := p _ k
    obtain ⟨y,t,j,d⟩ := (two_codes m l).1
    exact ⟨_,t,by unfold r; rw [ite_eq_left d,j]⟩
  · obtain ⟨x,l,rfl⟩ := q _ k
    obtain ⟨y,t,j,d⟩ := (two_codes m l).2
    exact ⟨_,t,by unfold r; rw [ite_eq_right d,j]⟩

def enlargeTo (D X U : Z) := push D X U id

theorem enlarge_measure (m : ModelsZF D) (u : IsMeasure D I U)
    (hx : X ∈ D) (i : I ⊆ X) : IsMeasure D X (enlargeTo D X U) :=
  push_measure m u hx (Tm.var ()) (.of_all u fun _ a => i a)

theorem extend_rows (m : ModelsZF D) (hi : I ∈ D) (s : I ⊆ X)
    (v : IsMeasure D J V) (q : Family D X X F) {r : Z → Z}
    (hr : Fn D r) (t : ∀ j ∈ X, r j ∈ J) :
    ∃ Q, Family D I J Q ∧ ∀ i ∈ I, ∀ p : Z → Prop, Pred D p →
      (AE (ev Q i) p ↔ AE (ev F i) fun j => p (r j)) := by
  have a := q.1
  have hj := dom v
  have b : powers D J ∈ D := m.power _ hj
  let k := fun i => push D J (ev F i) r
  have h : Fn D k := by unfold k push; model
  refine ⟨_,family_graph m hi h (fun i e => push_measure m (q.atIndex (s e)) hj hr
    (.of_all (q.atIndex (s e)) t)),?_⟩
  intro i e p hp
  rw [ev_graph e]
  exact push_event m (q.atIndex (s e)) hj hr (.of_all (q.atIndex (s e)) t) hp

theorem retract_test (m : ModelsZF D) (u : IsMeasure D I U) (v : IsMeasure D J V)
    (hx : X ∈ D) (s : I ⊆ X) (t : J ⊆ X)
    (h : ProductTest D X X (enlargeTo D X U) (enlargeTo D X V)) :
    ProductTest D I J U V := by
  obtain ⟨F,G,c⟩ := h
  obtain ⟨i,b⟩ := u.domain
  obtain ⟨j,d⟩ := v.domain
  have hi := dom u
  have hj := dom v
  have bi := m.trans _ hi b
  have dj := m.trans _ hj d
  let l := fun x => if x ∈ I then x else i
  let r := fun x => if x ∈ J then x else j
  have hl : Fn D l := by unfold l; model
  have hr : Fn D r := by unfold r; model
  obtain ⟨Q,q,k⟩ := extend_rows m hi s v c.row hr (by intro x _; unfold r; split <;> assumption)
  obtain ⟨P,p,w⟩ := extend_rows m hj t u c.col hl (by intro x _; unfold l; split <;> assumption)
  refine ⟨Q,P,q,p,?_⟩
  intro E a
  have e := (mem_powers.mp a).1
  have f := c.row.1
  have g := c.col.1
  have z := c.flip m (enlarge_measure m u hx s) (enlarge_measure m v hx t)
    (E := fun x y => pair (l x) (r y) ∈ E) (by unfold Pred₂; model)
  have a₁ := push_event (p := fun x => AE (ev F x) fun y => pair (l x) (r y) ∈ E)
    (f := id) m u hx (Tm.var ()) (.of_all u fun _ a => s a) (by model)
  have a₂ := push_event (p := fun y => AE (ev G y) fun x => pair (l x) (r y) ∈ E)
    (f := id) m v hx (Tm.var ()) (.of_all v fun _ a => t a) (by model)
  unfold Law
  refine Iff.trans (AE.congr u ?_) (a₁.symm.trans (Iff.trans z (a₂.trans (AE.congr v ?_))))
  · intro x h
    have o := m.trans _ hi h
    simpa only [l,id_eq,ite_eq_left h] using k _ h (fun y => pair x y ∈ E) (by model)
  · intro y h
    have o := m.trans _ hj h
    simpa only [r,id_eq,ite_eq_left h] using (w _ h (fun x => pair x y ∈ E) (by model)).symm

def RealUA (D : Z) :=
  ∀ X ∈ D, ImageOf D (Cantor D) X → ∀ U V, IsMeasure D X U → IsMeasure D X V → Square D X X U V

def OrdinalUA (D : Z) :=
  ∀ X ∈ D, X.IsOrdinal → ∀ U V, IsMeasure D X U → IsMeasure D X V → Square D X X U V

theorem one_support (m : ModelsZF D) (u : IsMeasure D I U) (v : IsMeasure D J V)
    (a : ImageOf D (Cantor D) I) (b : ImageOf D (Cantor D) J) (h : ¬ Square D I J U V) :
    ¬ RealUA D := by
  intro ua
  have s : I ⊆ I ∪ J := fun _ e => mem_union.mpr (.inl e)
  have t : J ⊆ I ∪ J := fun _ e => mem_union.mpr (.inr e)
  have z := m.un (dom u) (dom v)
  have i := enlarge_measure m u z s
  have j := enlarge_measure m v z t
  exact h (square_of_test m u v (retract_test m u v z s t
    ((square_iff m i j).mp (ua _ z (image_union m a b) _ _ i j))))


end
end UniversalDet.Boundary

