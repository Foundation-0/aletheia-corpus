import CutRanks.Uniform

namespace VerificationMaster.CutRanks
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Game Literature.CodesAD Literature.Propagation Literature.Pullback Literature.Pullback.CutTree Classical
variable {W D K L M N N₀ T I J X Y U V F G A B i j k H P Q f g x y z a b q r R E S s t : Z}
set_option maxHeartbeats 1900000

open Exclusion

/-- The smallness condition without any rank or order language. -/
def Thin (D K : Z) := ∀ i ∈ K, ¬ Emb D K (measures D i)

theorem Chart.inverse (m : ModelsZF D) (a : i ∈ D) (h : J ∈ D) (v : r ∈ D)
    (d : Chart D i J r) : Emb D J (measures D i) := by
  let q (j : Z) := ⋃₀ ((measures D i).sep fun P => ev r P = j)
  have b := measures_internal m a
  have fn : Fn D q := by unfold q; model
  have read (j) (l : j ∈ J) : q j ∈ measures D i ∧ ev r (q j) = j := by
    obtain ⟨P,p,rfl⟩ := d.2.1 _ l
    have z : q (ev r P) = P := by
      apply singleton_union p
      intro Q u
      refine ⟨fun t => ?_,by rintro rfl; rfl⟩
      have e := entry d.1.fn u
      rw [t] at e
      exact d.1.inj e (entry d.1.fn p)
    rw [z]
    exact ⟨p,rfl⟩
  apply emb_of_fn m h fn (fun _ u => (read _ u).1)
  intro x a y b e
  exact (read x a).2.symm.trans ((congrArg (ev r) e).trans (read y b).2)

theorem small_of_thin (m : ModelsZF D) (dc : DC D) (k : K ∈ D)
    (o : K.IsOrdinal) (d : Trichotomy D K) (s : Thin D K) : SmallOrders D K := by
  intro i e
  have a := m.trans _ k e
  obtain ⟨J,h,r,v,q⟩ := Exclusion.index m dc a (o.mem e) (trichotomy_below m k o d e)
  have w : Chart D i J r := q
  refine ⟨_,h,?_,_,v,q⟩
  apply (o.notMem_iff_subset w.1.ord).mp
  intro t
  exact s _ e ((w.inverse m a h v).down (w.1.ord.subset_of_mem t))

theorem below_point (m : ModelsZF D) (h : J ∈ D) (o : J.IsOrdinal) (e : i ∈ J)
    (p : IsMeasure D i P) : Ketonen D J (extendTo D J P) (point D J i) := by
  have v := extend_measure m h p (o.subset_of_mem e)
  apply (ComparisonStep.characterize m o (point_measure m h e) v).mpr
  let z := extendTo D J P
  let F := graphOn J fun _ => z
  have w := v.internal
  have b : Family D J J F :=
    ⟨graph_mem m h (q := fun _ => extendTo D J P) (by model),
      graph_fn (fun _ _ => measures_iff.mpr v)⟩
  refine ⟨_,⟨b,?_⟩,?_⟩
  · intro A _
    rw [point_event m h e]
    unfold F
    rw [ev_graph e]
  rw [point_event m h e]
  unfold F
  rw [ev_graph e]
  exact (extend_iff p (o.subset_of_mem e) (p.onAlgebra p.unit)).mpr p.unit

theorem thin_index (m : ModelsZF D) (k : K ∈ D) (o : K.IsOrdinal)
    (c : Initial D K) (s : SmallOrders D K) (e : i ∈ K) :
    ∃ b ∈ K, Emb D (measures D i) b := by
  obtain ⟨J,h,u,_⟩ := boxes_initial m k o c _ e
  obtain ⟨r,v,d⟩ := s.exists_rank h
  have j := m.trans _ k h
  have l := o.mem h
  have w := measures_iff.mpr (point_measure m j u)
  have p (P) (a : P ∈ measures D i) :=
    measures_iff.mpr (extend_measure m j (measures_iff.mp a) (l.subset_of_mem u))
  refine ⟨_,d.1.1 _ w,?_⟩
  apply emb_of_fn m (measures_internal m (m.trans _ k e))
    (q := fun P => ev r (extendTo D J P)) (by unfold extendTo push; zf)
  · exact fun _ a => (d.2.2 _ (p _ a) _ w).mp (below_point m j l u (measures_iff.mp a))
  intro P a Q b z
  have eq := d.1.2 _ (p _ a) _ (p _ b) z
  have y := measures_iff.mp a
  have x := measures_iff.mp b
  apply agree m y x
  intro A t
  have sub := l.subset_of_mem u
  have q := y.onAlgebra t
  rwa [← extend_iff x sub q,← eq,extend_iff y sub q]

theorem small_iff (m : ModelsZF D) (dc : DC D) (k : K ∈ D) (o : K.IsOrdinal)
    (c : Initial D K) (d : Trichotomy D K) :
    SmallOrders D K ↔ Thin D K := by
  refine ⟨?_,small_of_thin m dc k o d⟩
  rintro s i t ⟨f,h,p,q⟩
  obtain ⟨b,a,g,v,y,z⟩ := thin_index m k o c s t
  apply c.2 _ a
  exact emb_of_fn m k (q := fun x => ev g (ev f x)) (by model)
    (fun _ u => y _ (p _ u)) fun _ l _ r w => q _ l _ r (z _ (p _ l) _ (p _ r) w)

end
end VerificationMaster.CutRanks
