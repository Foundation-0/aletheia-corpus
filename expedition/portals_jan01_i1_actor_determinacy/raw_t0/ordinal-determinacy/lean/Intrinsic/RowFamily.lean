import Intrinsic.RowDiag

/-! Canonical row graphs, their sum, and the projection to the second factor. -/
namespace UniversalDet.Intrinsic
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing
variable {D I J U V X Y A B F G H P Q E i t x y z : Z}

def CanonRows (D I Y F Q : Z) :=
  Family D I (CountableIn D Y) Q ∧
  ∀ i ∈ I, ∀ p : Z → Prop, Pred D p →
    (AE (ev Q i) p ↔ AE (quasi D (ev F i)) p)

theorem supply_rows (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (hi : I ∈ D) (hy : Y ∈ D) (h : Witness D I U Y F) :
    ∃ Q, CanonRows D I Y F Q := by
  have hf := h.internal
  have hj := countable_in m hy
  have box : powers D (CountableIn D Y) ∈ D := m.power _ hj
  let f := fun i => push D (CountableIn D Y) (quasi D (ev F i)) (fun t => t)
  have defn : Fn D f := by unfold f push; uniform
  have fine (i) (k : i ∈ I) := quasi_ultra m dc ta (mem_powers.mp (value h.fn k)).1
  have cover (i) (k : i ∈ I) : AE (quasi D (ev F i)) fun t => t ∈ CountableIn D Y :=
    AE.of_all (fine i k).measure fun _ t => small_mono t (mem_powers.mp (value h.fn k)).2
  have idfn : Fn D (fun x => x) := Tm.var ()
  refine ⟨_,family_graph m hi defn (fun i k =>
    push_measure m (fine i k).measure hj idfn (cover i k)),?_⟩
  intro i k p hp
  rw [ev_graph k]
  exact push_event m (fine i k).measure hj idfn (cover i k) hp

theorem row_sum (m : ModelsZF D) (u : IsMeasure D I U) (hj : J ∈ D)
    (q : Family D I J Q) :
    ∃ H, IsMeasure D (prod I J) H ∧ Rows D I J U H Q := by
  let S := rect m u hj q
  have eq : S.support = prod I J := rect_support m u hj q
  exact ⟨S.sum,eq ▸ S.sum_measure m,q,fun _ a => S.sum_iff (by rwa [eq])⟩

theorem second_measure (m : ModelsZF D) (hi : I ∈ D) (hj : J ∈ D)
    (h : IsMeasure D (prod I J) H) : ∃ V, IsMeasure D J V ∧ Second D I J H V := by
  let p := fun z y => ∃ i ∈ I, z = pair i y
  have one (z : Z) : ∀ x ∈ D, ∀ y ∈ D, p z x → p z y → x = y := by
    rintro x _ y _ ⟨i,_,rfl⟩ ⟨j,_,e⟩
    exact (pair_inj.mp e).2
  let f := fun z => pickValue D (p z)
  have code : Fn D f := Tm.pickValueOf (p := fun v : Unit → Z => p (v ())) m
    (by unfold p; model) (fun _ _ => one _)
  have eq (i) (a : i ∈ I) (y) (b : y ∈ J) : f (pair i y) = y :=
    pickValue_eq (one _) (m.trans _ hj b) ⟨_,a,rfl⟩
  have good : AE H fun z => f z ∈ J := by
    apply AE.of_all h
    intro z k
    obtain ⟨i,a,y,b,rfl⟩ := mem_prod.mp k
    rw [eq _ a _ b]
    exact b
  refine ⟨_,push_measure m h hj code good,?_⟩
  intro A a
  rw [push_iff a]
  have c := row_prod_right m hi a
  refine Iff.trans (b := AE H fun z => z ∈ prod I A) ⟨AE.of_mem,fun l => l.to_mem h c⟩ ?_
  apply AE.congr h
  intro z k
  obtain ⟨i,b,t,d,rfl⟩ := mem_prod.mp k
  rw [eq _ b _ d,pair_mem_prod,and_iff_right b]

theorem Rows.marginal (rows : Rows D I J U H Q) (m : ModelsZF D)
    (u : IsMeasure D I U) (v : Second D I J H V) (a : A ∈ powers D J) :
    (AE U fun i => AE (ev Q i) fun t => t ∈ A) ↔ A ∈ V := by
  rw [← v _ a,rows.2 _ (row_prod_right m (dom u) a)]
  exact AE.congr u fun _ hi => AE.congr (rows.1.atIndex hi) fun _ _ =>
    (pair_mem_prod.trans (and_iff_right hi)).symm

end
end UniversalDet.Intrinsic

