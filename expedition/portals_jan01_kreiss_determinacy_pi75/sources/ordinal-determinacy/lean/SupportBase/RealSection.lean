import Literature.Indices
import Foundations.SectionZF

namespace VerificationMaster.Support
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Foundations Foundations.Construct Literature Literature.Reduction
variable {W D H X I K L F U A B C i j x y z f g : Z} {α β : Ord}
set_option maxHeartbeats 1300000

theorem cantor_trans (m : ModelsZF D) : (Cantor D).IsTransitive := by
  intro x hx y hy
  obtain ⟨h,k⟩ := mem_powers.mp hx
  exact mem_powers.mpr ⟨m.trans _ h hy,fun z hz => (isOrdinal_toZFSet Ordinal.omega0).1 _ (k hy) hz⟩

theorem canonical (w : ModelsZFC W) (lr : IsLR W D) :
    D = sectionL W (Cantor W) ∅ := by
  have r := cantor_mem w.1
  have t := cantor_trans w.1
  have ri : RealInner W (sectionL W (Cantor W) ∅) := by
    refine ⟨Construct.model w.1 r w.1.empty t,Construct.subset _ _ _,?_,?_⟩
    · intro i h o
      obtain ⟨α,rfl⟩ := isOrdinal_iff_mem_range_toZFSet.mp o
      exact Construct.ordinal w.1 r w.1.empty t h
    intro x hx
    exact (mem_section w.1 r w.1.empty).mpr ⟨0,by simpa using w.1.empty,mem_stage.mpr (.inl hx)⟩
  apply ZFSet.ext
  intro x
  refine ⟨fun h => lr.2 _ ri h,fun h => ?_⟩
  obtain ⟨α,a,b⟩ := (mem_section w.1 r w.1.empty).mp h
  rw [reals lr.1] at b
  have m := lr.1.1
  exact m.trans _ (stage_value m (cantor_mem m) m.empty (lr.1.2.2.1 _ a
    (isOrdinal_toZFSet α))).1 b

end
end VerificationMaster.Support
