import Foundations.SectionZF
import Foundations.Identify

/-! Every section contains its seed, has the full ordinals, and is
contained in the hierarchy union when indexed by an internal ordinal. -/
namespace UniversalDet.Foundations.Berkeley
noncomputable section
open ZFSet Construct
variable {M d a : Z} {η : Ord}

theorem component_sub (M d : Z) : component M d ⊆ M := subset _ _ _

theorem component_ordinal (m : ModelsZF M) (hd : d ∈ M)
    (h : η.toZFSet ∈ M) : η.toZFSet ∈ component M d :=
  ordinal m (base_in m (sets_in m hd)) (filter_in m hd) (base_trans M d) h

theorem component_sets (m : ModelsZF M) (hd : d ∈ M) : sets M d ∈ component M d := by
  have h : (0 : Ord).toZFSet ∈ M := by simpa using m.empty
  exact (mem_section m (base_in m (sets_in m hd)) (filter_in m hd)).mpr
    ⟨_,h,mem_stage.mpr (.inl (mem_insert _ _))⟩

theorem component_mem (m : ModelsZF M) : a ∈ (N M).carrier ↔
    ∃ η : Ord, η.toZFSet ∈ M ∧ a ∈ component M η.toZFSet := by
  rw [mem_iff m]
  exact exists_congr fun _ => and_congr_right fun h =>
    (mem_section m (base_in m (sets_in m h)) (filter_in m h)).symm

theorem into (m : ModelsZF M) (h : η.toZFSet ∈ M) : component M η.toZFSet ⊆ (N M).carrier :=
  fun _ k => (component_mem m).mpr ⟨_,h,k⟩

end
end UniversalDet.Foundations.Berkeley
