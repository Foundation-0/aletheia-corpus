import Boundary.Joint
import Boundary.GraphLaw

namespace UniversalDet.Boundary
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA
variable {D I J U V X Y A B R F G s t i j x y z : Z}

open Classical
variable {Q P : Z}

def trim (m : ModelsZF D) (a : Pt D) (hj : J ∈ D) (h : j ∈ J) : Pt D :=
  ⟨fun i x => if a i x ∈ J then a i x else j,
    Tm.branch (a.code.mem (Tm.const hj)) a.code (Tm.const (m.trans _ hj h))⟩

theorem trim_eq (S : Step D I U) (m : ModelsZF D) {a : Pt D} (hj : J ∈ D) (h : j ∈ J)
    (t : S.mem a (Pt.const hj)) : S.eq a (trim m a hj h) :=
  S.mono t fun i _ x _ k => (ite_eq_left (show a i x ∈ J from k)).symm

theorem trim_in (m : ModelsZF D) (a : Pt D) (hj : J ∈ D) (h : j ∈ J) (i x : Z) :
    trim m a hj h i x ∈ J := by
  change (if a i x ∈ J then a i x else j) ∈ J
  split <;> assumption

theorem Step.push_family (S : Step D I U) (m : ModelsZF D) (hj : J ∈ D) (a : Pt D)
    (ha : ∀ i x, a i x ∈ J) :
    ∃ Q, Family D I J Q ∧ ∀ i ∈ I, ∀ p : Z → Prop, Pred D p →
      (AE (ev Q i) p ↔ AE (ev S.W i) fun x => p (a i x)) := by
  have hw := S.hw
  have k : powers D J ∈ D := m.power _ hj
  let f (i : Z) := push D J (ev S.W i) (a i)
  have fn : Fn D f := by
    unfold f push
    pointwise
  have b (i : Z) (h : i ∈ I) : Fn D (a i) := by
    have hi := m.trans _ (dom S.base) h
    exact ⟨fun v hv => a.code.closed _ (InModel.cons (v := fun _ => i) (fun _ => hi) (hv ())),
      (Tm.const hi).subst (P := fun v : Option Unit → Z => fun y => v none = a y (v (some ())))
        (a.code.graph.lift (Option.elim · (some none) (Option.elim · (some (some ())) (fun _ => none))))⟩
  refine ⟨_,family_graph m (dom S.base) fn (fun i h => push_measure m (S.fiber i h) hj (b i h)
    (.of_all (S.fiber i h) fun _ _ => ha _ _)),?_⟩
  intro i h p hp
  rw [ev_graph h]
  exact push_event m (S.fiber i h) hj (b i h) (.of_all (S.fiber i h) fun _ _ => ha _ _) hp

theorem diagram_test (m : ModelsZF D) (h : Internal D I J U V) : ProductTest D I J U V := by
  obtain ⟨S,T,⟨e⟩⟩ := h
  obtain ⟨a,ha⟩ := e.back (Pt.fst D)
  obtain ⟨b,hb⟩ := e.forth (Pt.fst D)
  have hi := dom S.base
  have hj := dom T.base
  obtain ⟨i,r⟩ := S.base.domain
  obtain ⟨j,t⟩ := T.base.domain
  have eq₁ := trim_eq S m hj t ((e.mem ha (e.ground hj)).mpr (T.proj hj))
  have eq₂ := trim_eq T m hi r ((e.mem hb (e.ground hi)).mp (S.proj hi))
  obtain ⟨Q,q,hq⟩ := S.push_family m hj _ (trim_in m a hj t)
  obtain ⟨P,p,hp⟩ := T.push_family m hi _ (trim_in m b hi r)
  refine ⟨Q,P,q,p,?_⟩
  intro E k
  have he := (mem_powers.mp k).1
  have left : (AE U fun i => AE (ev Q i) fun j => pair i j ∈ E) ↔
      S.big (fun i x => pair i (a i x) ∈ E) := by
    refine (AE.congr S.base fun l d => hq _ d (fun j => pair l j ∈ E)
      (by have o := m.trans _ hi d; model)).trans ?_
    exact ⟨fun z => S.mono (S.conj eq₁ z) fun _ _ _ _ w => w.1.symm ▸ w.2,
      fun z => S.mono (S.conj eq₁ z) fun _ _ _ _ w => w.1 ▸ w.2⟩
  have right : (AE V fun j => AE (ev P j) fun i => pair i j ∈ E) ↔
      T.big (fun j y => pair (b j y) j ∈ E) := by
    refine (AE.congr T.base fun l d => hp _ d (fun i => pair i l ∈ E)
      (by have o := m.trans _ hj d; model)).trans ?_
    exact ⟨fun z => T.mono (T.conj eq₂ z) fun _ _ _ _ w => w.1.symm ▸ w.2,
      fun z => T.mono (T.conj eq₂ z) fun _ _ _ _ w => w.1 ▸ w.2⟩
  exact left.trans ((e.joint m hb ha k).trans right.symm)

def rect (m : ModelsZF D) (u : IsMeasure D I U) (hj : J ∈ D)
    (q : Family D I J Q) : Step D I U where
  base := u
  Y := graphOn I (fun _ => J)
  W := Q
  hy := graph_mem m (dom u) (Tm.const hj)
  hw := q.1
  fiber := fun _ h => by rw [ev_graph h]; exact q.atIndex h

def Pt.swap (a : Pt D) : Pt D :=
  ⟨fun i j => a j i,a.use none (some ())⟩

theorem diagram_of_test (m : ModelsZF D) (u : IsMeasure D I U) (v : IsMeasure D J V)
    (h : ProductTest D I J U V) : Internal D I J U V := by
  obtain ⟨Q,P,c⟩ := h
  let S := rect m u (dom v) c.row
  let T := rect m v (dom u) c.col
  have flipEq (a b : Pt D) : S.eq a b ↔ T.eq a.swap b.swap :=
    c.flip m u v (E := fun i j => a i j = b i j) (by unfold Pred₂; pointwise)
  have flipMem (a b : Pt D) : S.mem a b ↔ T.mem a.swap b.swap :=
    c.flip m u v (E := fun i j => a i j ∈ b i j) (by unfold Pred₂; pointwise)
  refine ⟨S,T,⟨⟨fun a b => T.eq a.swap b,fun a => ⟨_,T.refl _⟩,
    fun b => ⟨b.swap,T.refl b⟩,?_,?_,fun _ => T.refl _⟩⟩⟩
  · intro a b d f l k
    exact (flipEq a d).trans
      ⟨fun w => T.trans (T.symm l) (T.trans w k),fun w => T.trans l (T.trans w (T.symm k))⟩
  · exact fun {a b d f} l k => (flipMem a d).trans (T.respects l k)

theorem internal_iff (m : ModelsZF D) (u : IsMeasure D I U) (v : IsMeasure D J V) :
    Internal D I J U V ↔ ProductTest D I J U V :=
  ⟨diagram_test m,diagram_of_test m u v⟩

theorem disintegration_iff (m : ModelsZF D) (hx : X ∈ D) (hy : Y ∈ D) (le : X ⊆ Y)
    (u : FineMeasure D X U) (v : FineMeasure D Y V) :
    Internal D (CountableIn D X) (CountableIn D Y) U V ↔
      Disintegrates D (CountableIn D X) (CountableIn D Y) U V (fun t => t ∩ X) := by
  rw [internal_iff m u.measure v.measure]
  exact ⟨fun ⟨Q,_,c⟩ => ⟨Q,split_of_coupling m hx hy le u v c⟩,
    fun ⟨_,k⟩ => test_of_split m u.measure v.measure (by model) (fun _ => trace_small m hx) k⟩


end
end UniversalDet.Boundary

