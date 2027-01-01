import UniversalDet.HODFamilies

/-! Simultaneous normal measures in HOD at every regular uncountable
cardinal of the final W, with the exact ω-club trace from W. -/
namespace UniversalDet.HOD
noncomputable section
open ZFSet OrdinalDefinition Construction Omega
variable {W D : Z} {κ : Ord}

/-- Normal ultrafilter as a set in HOD with the indicated domain.
Regularity and the club witnesses in the trace refer to W.
The intersections and all indexing functions refer to HOD. -/
structure NormalUltra (W : Z) (κ : Ord) (U : Z) : Prop where
  regular : Big (HOD W) κ
  internal : U ∈ HOD W
  power : κ.toZFSet.powerset ∩ HOD W ∈ HOD W
  restriction : ∀ S, S ∈ U ↔ S ⊆ κ.toZFSet ∧ S ∈ HOD W ∧ Trace W κ S
  proper : ∅ ∉ U
  top : κ.toZFSet ∈ U
  mono : ∀ S ∈ U, ∀ T ∈ HOD W, S ⊆ T → T ⊆ κ.toZFSet → T ∈ U
  inter : ∀ S ∈ U, ∀ T ∈ U, S ∩ T ∈ U
  complement : ∀ S ∈ HOD W, S ⊆ κ.toZFSet → κ.toZFSet \ S ∈ HOD W
  decides : ∀ S ∈ HOD W, S ⊆ κ.toZFSet → (S ∈ U ↔ κ.toZFSet \ S ∉ U)
  nonprincipal : ∀ α < κ, ({α.toZFSet} : Z) ∉ U
  unbounded : ∀ S ∈ U, ∀ β < κ, ∃ a < κ, β < a ∧ a.toZFSet ∈ S
  complete : ∀ μ < κ, ∀ F ∈ HOD W, IsFunc μ.toZFSet U F → meet (HOD W) κ μ.toZFSet F ∈ U
  diagonal : ∀ F ∈ HOD W, IsFunc κ.toZFSet U F →
    Omega.diagonal (HOD W) κ κ.toZFSet F ∈ U

def Every (W : Z) := ∀ κ, Big W κ → ∃ U, NormalUltra W κ U

theorem ultra (w : Witness D W) (b : Big W κ) : NormalUltra W κ (measure W κ) := by
  have m := w.world.1
  have n := normal m b
  have a : κ.toZFSet.powerset ∩ HOD W = algebra W κ := by
    ext S
    rw [mem_inter,mem_powerset,mem_algebra w b]
  have unb : ∀ S ∈ measure W κ, ∀ β < κ, ∃ α < κ, β < α ∧ α.toZFSet ∈ S := by
    intro S h β hβ
    obtain ⟨α,ha,k,_,e⟩ := n.unbounded ((mem_measure w b).mp h).2.2 hβ
    exact ⟨α,ha,k,e⟩
  refine ⟨big m.1 b,measure_mem w b,a.symm ▸ algebra_mem w b,fun _ => mem_measure w b,
    fun h => n.proper ((mem_measure w b).mp h).2.2,
    (mem_measure w b).mpr ⟨fun _ h => h,(big m.1 b).card.1,n.top⟩,?_,?_,
    fun _ h _ => diff m.1 b h,fun _ h s => either w b s h,?_,unb,
    fun _ lt _ h => complete w b lt h,fun _ h => diag w b h⟩
  · intro S hs T ht s t
    exact (mem_measure w b).mpr ⟨t,ht,n.mono ((mem_measure w b).mp hs).2.2 s⟩
  · intro S hs T ht
    obtain ⟨s,h,g⟩ := (mem_measure w b).mp hs
    obtain ⟨_,k,t⟩ := (mem_measure w b).mp ht
    exact (mem_measure w b).mpr ⟨fun _ e => s (mem_inter.mp e).1,
      inter m.1 b s h k,n.inter g t⟩
  intro α ha e
  obtain ⟨β,_,lt,h⟩ := unb _ e α ha
  exact (ne_of_gt lt) (Ordinal.toZFSet_injective (mem_singleton.mp h))

theorem every (w : Witness D W) : Every W := fun _ b => ⟨_,ultra w b⟩

end
end UniversalDet.HOD
