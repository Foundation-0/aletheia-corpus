import Literature.Successor
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace Reduction


def Fits (D I U K : Z) := ∃ A ∈ U, A ⊆ I ∧ Emb D A K

structure Compression (D I U K : Z) (f g : Z → Z) : Prop where
  code : Fn D f
  decode : Fn D g
  small : ∀ i ∈ I, f i ∈ K
  back : ∀ a ∈ K, g a ∈ I
  returns : AE U fun i => g (f i) = i

theorem compress (m : ModelsZF D) (u : IsMeasure D I U)
    (h : Fits D I U K) :
    ∃ f g, Compression D I U K f g := by
  obtain ⟨A,a,_,F,b,c,d⟩ := h
  have ha := (u.parts a).1
  have s := (u.parts a).2
  obtain ⟨i,h',e⟩ := (AE.of_mem a).get u
  let f := fun x => if x ∈ A then ev F x else ev F i
  let g := fun x => if ∃ y ∈ A, ev F y = x then firstIn (A.sep fun y => ev F y = x) else i
  have r := m.trans _ (dom u) h'
  have fn : Fn D f := by unfold f; model
  have gn : Fn D g := by unfold g firstIn; model
  have inv (y : Z) (l : y ∈ A) : g (ev F y) = y := by
    have p : A.sep (fun t => ev F t = ev F y) = {y} := by
      ext t
      rw [mem_sep,mem_singleton]
      exact ⟨fun v => d _ v.1 _ l v.2,by rintro rfl; exact ⟨l,rfl⟩⟩
    unfold g
    rw [ite_eq_left (show ∃ y' ∈ A, ev F y' = ev F y from ⟨_,l,rfl⟩),p]
    apply singleton_union (mem_singleton.mpr rfl)
    intro v t
    obtain rfl := mem_singleton.mp t
    exact iff_of_true (fun _ z b => mem_irrefl _ ((mem_singleton.mp b) ▸ z)) rfl
  refine ⟨f,g,fn,gn,?_,?_,(AE.of_mem a).mono u ?_⟩
  · intro y _
    unfold f
    split <;> exact c _ (by assumption)
  · intro y _
    by_cases z : ∃ v ∈ A, ev F v = y
    · obtain ⟨v,l,rfl⟩ := z
      rw [inv v l]
      exact s l
    rw [show g y = i from ite_eq_right z]
    exact h'
  intro y _ l
  unfold f
  rw [ite_eq_left l,inv y l]

theorem rows (m : ModelsZF D) (u : IsMeasure D I U) (v : IsMeasure D J V)
    {f g : Z → Z} (c : Compression D I U K f g)
    {r t : Z → Z} (d : Compression D J V K r t)
    (p : Family D K K F) :
    ∃ Q, Family D I J Q ∧ ∀ i ∈ I, ∀ P : Z → Prop, Pred D P →
      (AE (ev Q i) P ↔ AE (ev F (f i)) fun y => P (t y)) := by
  have hi := dom u
  have hj := dom v
  have o := p.1
  have l := c.code
  have b := d.decode
  have h := m.power _ hj
  let e := fun i => push D J (ev F (f i)) t
  have he : Fn D e := by unfold e push; model
  refine ⟨_,family_graph m hi he (fun i a => push_measure m (p.atIndex (c.small _ a))
    hj b (AE.of_all (p.atIndex (c.small _ a)) d.back)),?_⟩
  intro i a P hp
  rw [ev_graph a]
  exact push_event m (p.atIndex (c.small _ a)) hj b
    (AE.of_all (p.atIndex (c.small _ a)) d.back) hp

theorem lift (m : ModelsZF D) (u : IsMeasure D I U) (v : IsMeasure D J V)
    (hk : K ∈ D) {f g : Z → Z} (c : Compression D I U K f g)
    {r t : Z → Z} (d : Compression D J V K r t)
    (h : ProductTest D K K (push D K U f) (push D K V r)) :
    ProductTest D I J U V := by
  obtain ⟨F,G,l⟩ := h
  obtain ⟨Q,q,p⟩ := rows m u v c d l.row
  obtain ⟨P,b,z⟩ := rows m v u d c l.col
  refine ⟨Q,P,q,b,?_⟩
  intro E a
  have of' := l.row.1
  have og := l.col.1
  have gt := c.decode
  have tt := d.decode
  have old := (mem_powers.mp a).1
  have uf := push_measure m u hk c.code (.of_all u c.small)
  have vr := push_measure m v hk d.code (.of_all v d.small)
  have law := l.flip m uf vr (E := fun x y => pair (g x) (t y) ∈ E) (by unfold Pred₂; model)
  have left := push_event m u hk c.code (.of_all u c.small)
    (p := fun x => AE (ev F x) fun y => pair (g x) (t y) ∈ E) (by model)
  have right := push_event m v hk d.code (.of_all v d.small)
    (p := fun y => AE (ev G y) fun x => pair (g x) (t y) ∈ E) (by model)
  unfold Law
  refine Iff.trans (AE.by_agreement u ?_) (left.symm.trans (Iff.trans law
    (right.trans (AE.by_agreement v ?_))))
  · apply c.returns.mono u
    intro i a h
    have oi := m.trans _ (dom u) a
    rw [h]
    exact p i a (fun y => pair i y ∈ E) (by model)
  apply d.returns.mono v
  intro j a h
  have oj := m.trans _ (dom v) a
  rw [h]
  exact (z j a (fun x => pair x j ∈ E) (by model)).symm

end Reduction

end
end UniversalDet.Literature
