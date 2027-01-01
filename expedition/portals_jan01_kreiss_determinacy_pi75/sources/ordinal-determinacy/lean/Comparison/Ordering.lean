import Comparison.Indexing

/-! Every fine countably complete ultrafilter on the trace space
suffices to get an internal ordinal index. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

variable {Q G : Z}

namespace Scale
variable (c : Scale D I Q)
include c

theorem step_iff {p : Play (Letter (measures D I))} {n : ℕ} :
    pair (natZ n) A ∈ steps omegaZ (measures D I) (traces D I) I Q (playZ p) ↔
      A ∈ Q ∧ A = comparisonSet D I (p (n+1)).val (p n).val := by
  rw [steps,pair_filterPairs,pair_mem_prod]
  constructor
  · rintro ⟨⟨_,ha⟩,j,_,e,V,_,U,_,a,b,k⟩
    obtain rfl := (succ_iff _ _).mp e
    obtain rfl := (seqZ_apply (fun i => (p i).val) n V).mp a
    obtain rfl := (seqZ_apply (fun i => (p i).val) (n+1) U).mp b
    exact ⟨ha,(decision_iff (c.ultra.parts ha).2).mp k⟩
  · rintro ⟨ha,e⟩
    exact ⟨⟨natZ_in_omega _,ha⟩,_,natZ_in_omega (n+1),(succ_iff _ _).mpr rfl,
      _,(p n).property,_,(p (n+1)).property,(seqZ_apply _ _ _).mpr rfl,
      (seqZ_apply _ _ _).mpr rfl,(decision_iff (c.ultra.parts ha).2).mpr e⟩

theorem no_path : NoPath D (measures D I) (descent D I Q) := by
  intro p hp step
  let F := steps omegaZ (measures D I) (traces D I) I Q (playZ p)
  have hF := steps_internal c.zf (measures_internal c.zf c.dom)
    (show traces D I ∈ D from countable_in c.zf (c.zf.power _ c.dom)) c.dom c.ultra.internal hp
  have un : UniqueValues F := by
    intro i A B a b
    have hi := (pair_mem_prod.mp (pair_filterPairs.mp a).1).1
    obtain ⟨n,rfl⟩ := omegaZ_cases hi
    exact (c.step_iff.mp a).2.trans (c.step_iff.mp b).2.symm
  obtain ⟨S,hS,h⟩ := c.ultra.meet_partial c.zf hF un
  obtain ⟨s,hs⟩ := c.ultra.nonempty hS
  have t := (c.ultra.parts hS).2 hs
  have all (n : ℕ) : earlier I (p (n+1)).val (p n).val s := by
    have e := (c.edge (p (n+1)).property (p n).property).mp (step n)
    have k := h _ e ⟨_,natZ_in_omega n,(c.step_iff (p := p) (n := n)).mpr ⟨e,rfl⟩⟩ hs
    exact (mem_sep.mp k).2
  obtain ⟨x,xm⟩ := least_exists c.zf c.ord (measures_iff.mp (p 0).property) t
  obtain ⟨a,⟨i,u⟩,min⟩ := ZFSet.mem_wf.has_min
    {y | ∃ n : ℕ, Least I (p n).val s y} ⟨x,0,xm⟩
  obtain ⟨y,q⟩ := least_exists c.zf c.ord (measures_iff.mp (p (i+1)).property) t
  exact min y ⟨i+1,q⟩ ((earlier_iff c.ord q u).mp (all i))

theorem asymmetric (u : IsMeasure D I U) (v : IsMeasure D I V)
    (e : Before D I Q U V) : ¬ Before D I Q V U := by
  intro h
  obtain ⟨s,t,k,l⟩ := c.ultra.somewhere e h
  obtain ⟨a,p⟩ := least_exists c.zf c.ord u t
  obtain ⟨b,q⟩ := least_exists c.zf c.ord v t
  exact mem_asymm ((earlier_iff c.ord p q).mp (mem_sep.mp k).2)
    ((earlier_iff c.ord q p).mp (mem_sep.mp l).2)

theorem index (dc : Forcing.DC D) :
    ∃ G ∈ D, ∃ d ∈ D, Index (measures D I) G d ∧
      ∀ {U V i j : Z}, pair U i ∈ d → pair V j ∈ d → (Before D I Q U V ↔ i ∈ j) := by
  obtain ⟨G,hg,d,hd,r⟩ :=
    rank_exists c.zf dc (measures_internal c.zf c.dom) c.descent_in c.no_path
  have idx : Index (measures D I) G d := by
    apply r.index
    intro U u V v ne
    rw [c.edge v u,c.edge u v]
    exact c.total (measures_iff.mp v) (measures_iff.mp u) (Ne.symm ne)
  refine ⟨G,hg,d,hd,idx,?_⟩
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

end Scale

end
end UniversalDet.TA
