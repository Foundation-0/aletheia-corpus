import Coding.Trace
import Foundations.SectionZF

namespace VerificationMaster.Coding
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Game Literature.CodesAD Classical
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 2100000

open Foundations Foundations.Construct

theorem same_ordinals (m : ModelsZF D) (a : A ∈ D) (o : i.IsOrdinal) :
    i ∈ sectionL D ∅ A ↔ i ∈ D := by
  obtain ⟨α,rfl⟩ := isOrdinal_iff_mem_range_toZFSet.mp o
  have h : (∅ : Z).IsTransitive := fun _ k => (notMem_empty _ k).elim
  exact ⟨fun t => Construct.subset _ _ _ t,Construct.ordinal m m.empty a h⟩

theorem code_mem (m : ModelsZF D) (a : A ∈ D) (k : K ∈ D) (o : K.IsOrdinal) (r : A ⊆ K) :
    A ∈ sectionL D ∅ A := by
  have h : (∅ : Z).IsTransitive := fun _ l => (notMem_empty _ l).elim
  have y := amenable m m.empty a h ((same_ordinals m a o).mpr k)
  have e : K ∩ A = A := by
    ext x
    exact ⟨fun t => (mem_inter.mp t).2,fun t => mem_inter.mpr ⟨r t,t⟩⟩
  rwa [e] at y

theorem inner (m : ModelsZF D) (a : A ∈ D) (k : K ∈ D) (o : K.IsOrdinal) (r : A ⊆ K) :
    let H := sectionL D ∅ A
    H ⊆ D ∧ ModelsZF H ∧ (∀ i, i.IsOrdinal → (i ∈ H ↔ i ∈ D)) ∧ A ∈ H ∧
      H = sectionL H ∅ A := by
  let H := sectionL D ∅ A
  have w : (∅ : Z).IsTransitive := fun _ l => (notMem_empty _ l).elim
  have h : ModelsZF H := Construct.model m m.empty a w
  have b := code_mem m a k o r
  refine ⟨Construct.subset _ _ _,h,fun _ p => same_ordinals m a p,b,?_⟩
  ext x
  constructor
  · intro t
    obtain ⟨α,e,v⟩ := (mem_section m m.empty a).mp t
    exact (mem_section h h.empty b).mpr ⟨_,(same_ordinals m a (isOrdinal_toZFSet α)).mpr e,v⟩
  exact fun t => Construct.subset _ _ _ t

end
end VerificationMaster.Coding
