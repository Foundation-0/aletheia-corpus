import MLMain
import Cutoffs.Normalize

/-! Measurability in the exterior and descent of the exact normal trace.
The ultrafilter formulation of Cutoffs.Measurable uses internal intersections
indexed by each ordinal strictly below the given uncountable cardinal. -/
namespace UniversalDet.Expanded.Normalize
noncomputable section
open ZFSet Forcing Iteration TA Measure MitchellChoice Cutoffs Boundary Search.Code Search.Code.Small
variable {D K W U I : Z} {κ : Ord} {Ω : Cardinal.{0}}

theorem measurable_of_normal (m : ModelsZF W) (big : Ordinal.omega0 < κ) (c : CardinalIn W κ)
    (u : OrdNormal W κ.toZFSet U) : Measurable W κ :=
  (Cutoffs.measurable_iff m).mpr ⟨big,c,U,u.toIsMeasure,fun _ hx => u.nonprincipal hx,
    u.complete_below m (isOrdinal_toZFSet κ)⟩

theorem cardinal (r : Integration.Joint Ω D K W) (c : CardinalIn W κ) : CardinalIn D κ := by
  refine ⟨r.construction.witness.ordinals κ c.1,?_⟩
  rintro α lt ⟨f,hf,h,s⟩
  exact c.2 α lt ⟨f,r.construction.witness.sub hf,h,s⟩

theorem inner_of_normal (r : Integration.Joint Ω D K W) (big : Ordinal.omega0 < κ)
    (c : CardinalIn W κ) (u : OrdNormal W κ.toZFSet U) : Measurable D κ :=
  measurable_of_normal r.zf big (cardinal r c) (traceNormal r c.1 u)

/-- Witness coverage supplies the strict tails. If a diagonal failed, the sets
of offending indices would be nonempty almost everywhere. A fixed hit would
then contradict membership in the measure of the corresponding row. -/
theorem normal_of_witness (m : ModelsZF W) (u : IsMeasure W I U)
    (w : Intrinsic.Witness W I U I (graphOn I id)) : OrdNormal W I U := by
  have hu := u.internal
  refine ⟨u,?_,?_⟩
  · intro x hx
    have k := m.trans _ (dom u) hx
    have e : AE U (fun i => x ∈ i) :=
      (w.cover _ hx).mono u fun _ h => by rw [ev_graph h]; exact id
    exact e.closed m u (by model)
  intro F hf fn
  have a : AE U fun i => ∀ x ∈ i, ∃ A ∈ U, pair x A ∈ F ∧ i ∈ A := by
    by_contra miss
    have t := AE.other miss m u (by model)
    let f (i : Z) := i.sep fun x => ¬ ∃ A ∈ U, pair x A ∈ F ∧ i ∈ A
    have hf' : Fn W f := by unfold f; model
    have ne : AE U fun i => (f i).Nonempty := by
      apply t.mono u
      intro i _ h
      by_contra e
      exact h fun x hx => Classical.byContradiction fun n => e ⟨_,mem_sep.mpr ⟨hx,n⟩⟩
    obtain ⟨x,hx,k⟩ := w.use m u hf' (fun _ h => by rw [ev_graph h]; exact sep_subset) ne
    obtain ⟨A,ha,_⟩ := fn.2 _ hx
    have tA := (pair_mem_prod.mp (fn.1 ha)).2
    obtain ⟨i,_,p,q⟩ := (k.and u (AE.of_mem tA)).get u
    exact (mem_sep.mp p).2 ⟨A,tA,ha,q⟩
  exact a.closed m u (by model)

/-- This argument only uses ZF and internal DC. -/
theorem normal_dc (m : ModelsZF W) (dc : DC W) (h : Measurable W κ) :
    ∃ U, OrdNormal W κ.toZFSet U := by
  obtain ⟨_,_,U,u,np,full⟩ := (Cutoffs.measurable_iff m).mp h
  obtain ⟨_,_,_,_,v,w⟩ :=
    Cutoffs.Normalize.normalized m dc (isOrdinal_toZFSet κ) u np full
  exact ⟨_,normal_of_witness m v w⟩

theorem normal (m : ModelsZFC W) (h : Measurable W κ) :
    ∃ U, OrdNormal W κ.toZFSet U := normal_dc m.1 (dc_zfc m) h

theorem measurable_iff (m : ModelsZFC W) :
    Measurable W κ ↔ Ordinal.omega0 < κ ∧ CardinalIn W κ ∧ ∃ U, OrdNormal W κ.toZFSet U :=
  ⟨fun h => ⟨h.1,h.2.1,normal m h⟩,fun ⟨big,c,_,u⟩ => measurable_of_normal m.1 big c u⟩

theorem regular (m : ModelsZFC W) (h : Measurable W κ) : RegularBound W κ := by
  obtain ⟨_,u⟩ := normal m h
  exact normal_regular m.1 u

theorem inner (r : Integration.Joint Ω D K W) (h : Measurable W κ) :
    Measurable D κ := by
  obtain ⟨_,u⟩ := normal r.zfc h
  exact inner_of_normal r h.1 h.2.1 u

end
end UniversalDet.Expanded.Normalize
