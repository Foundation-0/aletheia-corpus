import Literature.ConeScale

/-! An ambient path through the relation of earlier minima is impossible.
This allows ordinal ranks to be built in D without putting an ambient
selection of measures into D. -/
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace Reduction

open Search.Code.Foundation
variable {S : Z}

theorem external_no_path (w : ModelsZFC W) (lr : IsLR W D) (c : TA.Scale D I Q)
    (z : OuterComplete W (traces D I) Q) : NoPath W (measures D I) (descent D I Q) := by
  intro p hp step
  let F := steps omegaZ (measures D I) (traces D I) I Q (playZ p)
  have s := lr.1.2.1
  have old : F ∈ W := steps_internal w.1 (s (measures_internal c.zf c.dom))
    (s (countable_in c.zf (c.zf.power _ c.dom))) (s c.dom) (s c.ultra.internal) hp
  have un : UniqueValues F := by
    intro i A B a b
    have hi := (pair_mem_prod.mp (pair_filterPairs.mp a).1).1
    obtain ⟨n,rfl⟩ := omegaZ_cases hi
    exact (c.step_iff.mp a).2.trans (c.step_iff.mp b).2.symm
  have get (n : ℕ) : ev F (natZ n) ∈ Q ∧
      ev F (natZ n) = comparisonSet D I (p (n+1)).val (p n).val := by
    have e := (c.edge (p (n+1)).property (p n).property).mp (step n)
    have eq := ev_eq un ((c.step_iff (p := p) (n := n)).mpr ⟨e,rfl⟩)
    exact ⟨eq.symm ▸ e,eq⟩
  obtain ⟨a,t,k⟩ := z F old (by
    intro i h
    obtain ⟨n,rfl⟩ := omegaZ_cases h
    exact (get n).1)
  have all (n : ℕ) : earlier I (p (n+1)).val (p n).val a := by
    have b := k _ (natZ_in_omega n)
    rw [(get n).2] at b
    exact (mem_sep.mp b).2
  obtain ⟨x,xm⟩ := least_exists c.zf c.ord (measures_iff.mp (p 0).property) t
  obtain ⟨b,⟨i,u⟩,min⟩ := ZFSet.mem_wf.has_min
    {y | ∃ n : ℕ, Least I (p n).val a y} ⟨x,0,xm⟩
  obtain ⟨y,l⟩ := least_exists c.zf c.ord (measures_iff.mp (p (i+1)).property) t
  exact min y ⟨i+1,l⟩ ((earlier_iff c.ord l u).mp (all i))

theorem external_good (w : ModelsZFC W) (lr : RealInner W D)
    (hs : S ∈ D) (hr : R ∈ D) (h : NoPath W S R) : S ⊆ Good D S R := by
  have m := lr.1
  intro x hx
  by_contra bad
  let A := S \ Good D S R
  have ha := m.difference hs (good_in m hs hr)
  have total (y : Z) (hy : y ∈ A) : ∃ z ∈ A, pair y z ∈ R := by
    obtain ⟨e,q⟩ := mem_sdiff.mp hy
    obtain ⟨z,hz,r,t⟩ := bad_child m hs hr e q
    exact ⟨_,mem_sdiff.mpr ⟨hz,t⟩,r⟩
  obtain ⟨p,old,_,step⟩ := dependent_choice w.1 w.2 (lr.2.1 ha) (lr.2.1 hr)
    total ⟨x,mem_sdiff.mpr ⟨hx,bad⟩⟩
  exact h (fun n => ⟨_,(mem_sdiff.mp (p n).property).1⟩) old step

theorem internal_rank (m : ModelsZF D) (hs : S ∈ D) (hr : R ∈ D)
    (h : S ⊆ Good D S R) : ∃ G ∈ D, ∃ F ∈ D, Ranking S R G F := by
  obtain ⟨A,ha,eq⟩ := allLabels m hs hr
  have hg := m.rankOrdinal ha
  have e := fun {x k : Z} => rank_entry (S := S) (R := R) (x := x) (k := k) m hg
  refine ⟨_,hg,_,rankTable_mem m hs hr hg,isOrdinal_toZFSet _,⟨?_,?_⟩,?_⟩
  · unfold rankTable filterPairs
    exact sep_subset
  · intro x hx
    obtain ⟨u,hu,t⟩ := (good_iff.mp (h hx)).2
    have ub := Ordinal.toZFSet_mem_toZFSet_iff.mpr
      (rank_lt_of_mem ((eq u).mpr ⟨hu,x,h hx,t⟩))
    refine ⟨_,e.mpr ⟨⟨hx,ub⟩,u,hu,t,rfl⟩,?_⟩
    intro k hk
    obtain ⟨_,v,hv,p,rfl⟩ := e.mp hk
    rw [Label.unique m hx hv hu p t]
  intro x y a b t f g
  obtain ⟨⟨hx,_⟩,u,hu,p,rfl⟩ := e.mp f
  obtain ⟨⟨hy,_⟩,v,hv,q,rfl⟩ := e.mp g
  obtain ⟨z,hz,l⟩ := p.next hx hu hy t
  rw [Label.unique m hy hv (m.trans _ hu hz) q l]
  exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (rank_lt_of_mem hz)

theorem indices (w : ModelsZFC W) (lr : IsLR W D) (ad : AD D)
    (t : Theta D K) (hi : I ∈ K) (n : I.Nonempty) :
    ∃ Q, TA.Scale D I Q ∧ ∃ G ∈ D, ∃ d ∈ D, Index (measures D I) G d ∧
      ∀ {U V i j : Z}, pair U i ∈ d → pair V j ∈ d → (Before D I Q U V ↔ i ∈ j) := by
  obtain ⟨Q,c,z⟩ := scale w lr ad t hi n
  have e := measures_internal c.zf c.dom
  obtain ⟨G,hg,d,hd,r⟩ := internal_rank c.zf e c.descent_in
    (external_good w lr.1 e c.descent_in (external_no_path w lr c z))
  have idx : Index (measures D I) G d := by
    apply r.index
    intro U u V v ne
    rw [c.edge v u,c.edge u v]
    exact c.total (measures_iff.mp v) (measures_iff.mp u) (Ne.symm ne)
  refine ⟨_,c,G,hg,d,hd,idx,?_⟩
  intro U V i j a b
  have hu := (pair_mem_prod.mp (r.fn.1 a)).1
  have hv := (pair_mem_prod.mp (r.fn.1 b)).1
  refine ⟨fun k => r.decreases ((c.edge hu hv).mpr k) b a,?_⟩
  intro lt
  have ne : U ≠ V := by
    rintro rfl
    exact mem_irrefl _ ((isFunc_iff.mp r.fn).2.1 a b ▸ lt)
  exact (c.total (measures_iff.mp hu) (measures_iff.mp hv) ne).resolve_right
    (fun k => mem_asymm lt (r.decreases ((c.edge hv hu).mpr k) a b))

end Reduction

end
end UniversalDet.Literature
