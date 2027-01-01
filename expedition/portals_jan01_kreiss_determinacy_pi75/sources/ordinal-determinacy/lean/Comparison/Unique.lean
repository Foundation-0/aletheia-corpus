import Comparison.Freeze

/-! Each positive set for any fine countably complete measure closed
under X-indexed diagonals contains the trace of every prepared hull. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

open Forcing Companion Tuples

namespace Enumeration

theorem Case.trace {S : Z} (c : Case D X U) (ta : Weak.Universal D)
    (hs : S ∈ U) : Prepare D (fun _ H => H ∩ X ∈ S) := by
  have d := arena c
  have m := c.zf
  have dc := c.dc
  have k := legal c hs
  have p := Prepare.both m dc (achieves d ta) (Prepare.named m (data k).1)
  have r := Prepare.both m dc (job_ready c) (read_ready c)
  apply (Prepare.both m dc p (Prepare.both m dc r (prepare_cones m c.base))).refine_of
  rintro _ _ _ H _ _ ⟨⟨h,z⟩,⟨jobs,reads⟩,cones⟩
  obtain ⟨b,f,v,hits⟩ := h _ z k
  have sub := exhaust_entries c v jobs reads
  have eq : b = H ∩ X := by
    ext x
    rw [mem_inter]
    refine ⟨fun t => ⟨sub t,(countable_parts v.index).2 t⟩,?_⟩
    intro e
    exact (mem_sep.mp (hits _ (cones _ e.2 e.1) (c.ultra.fine _ e.2))).2
  exact eq ▸ (read_initial v.start).1

end Enumeration

theorem IsMeasure.equal_of_subset (u : IsMeasure D I U) (v : IsMeasure D I V) (s : U ⊆ V) :
    U = V := by
  ext A
  exact ⟨fun h => s h,fun h => (u.decides _ (v.onAlgebra h)).resolve_right
    (fun k => v.excludes h (s k))⟩

theorem fine_eq_quasi (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D)
    (hx : X ∈ D) (u : FineMeasure D X U) : U = quasi D X := by
  have v := (quasi_ultra m dc ta hx).measure
  apply u.measure.equal_of_subset v
  intro S hs
  by_cases ne : X.Nonempty
  · have c : Enumeration.Case D X U := ⟨m,dc,hx,ne,u⟩
    exact Prepare.large m hx (u.measure.onAlgebra hs) (c.trace ta hs)
  · obtain ⟨a,ha⟩ := u.measure.nonempty hs
    have eq (a : Z) (ha : a ∈ CountableIn D X) : a = ∅ := by
      ext x
      exact ⟨fun h => (ne ⟨x,(countable_parts ha).2 h⟩).elim,fun h => (notMem_empty _ h).elim⟩
    apply v.upward _ v.unit _ (u.measure.onAlgebra hs)
    intro b hb
    rw [(eq _ hb).trans (eq _ ((u.measure.parts hs).2 ha)).symm]
    exact ha

theorem unique_fine (m : ModelsZF D) (dc : DC D) (ta : Weak.Universal D) (hx : X ∈ D) :
    ∃! U : Z, FineMeasure D X U :=
  ⟨_,quasi_ultra m dc ta hx,fun _ u => fine_eq_quasi m dc ta hx u⟩

end
end UniversalDet.TA
