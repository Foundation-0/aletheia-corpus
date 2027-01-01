import Continuum.RestoredComparison
import Continuum.IntermediateTheorem
import Continuum.TagDefinition
import Continuum.Recipe
namespace V3Invariant.Degrees
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum CanonicalContinuum.Coding CanonicalContinuum.Matrix
open CanonicalContinuum.Definition CanonicalContinuum.Rebuild
open UniversalDet.Boundary
noncomputable section
variable {M V W I R F J L B X Y Q A K C D U p q z x y i j k b r t G H T : Z}
variable {κ β α : UniversalDet.Ord}
local notation "Λ" => κ.toZFSet
local notation "P₀" => poset M I R κ.toZFSet I
local notation "S₀" => inclusion P₀
local notation "V₀" => extension M G

/-- Nonzero complete join-irreducibility in the internal lower-set lattice.
Even the empty family is allowed. -/
def Irreducible (M I R J : Z) :=
  Region M I R J ∧ ∀ X ∈ M, (∀ Y ∈ X, Region M I R Y) →
    Join (Region M I R) inclusionLE X J → J ∈ X

theorem region_join (m : ModelsZF M) (a : X ∈ M) (h : ∀ Y ∈ X, Region M I R Y) :
    Join (Region M I R) inclusionLE X (⋃₀ X) := by
  refine ⟨⟨m.union _ a,?_,?_⟩,fun _ i _ j=>mem_sUnion_of_mem j i,?_⟩
  · intro x i
    obtain ⟨Y,y,b⟩ := mem_sUnion.mp i
    exact (h _ y).2.1 b
  · intro x j i r
    obtain ⟨Y,y,b⟩ := mem_sUnion.mp i
    exact mem_sUnion_of_mem ((h _ y).2.2 b r) y
  intro _ _ s _ i
  obtain ⟨Y,y,b⟩ := mem_sUnion.mp i
  exact s _ y b

theorem principal_cover (d : OrderData M I R) (j : Region M I R J) :
    im J (sectionOf I R) ∈ M ∧
      (∀ Y ∈ im J (sectionOf I R), Region M I R Y) ∧
      ⋃₀ im J (sectionOf I R) = J := by
  have m := d.base.model
  have y := d.base.order.conditions
  have r := d.base.order.order
  refine ⟨im_mem m j.1 (by unfold sectionOf relates; model),?_,?_⟩
  · intro Y h
    obtain ⟨i,w,rfl⟩ := im_iff.mp h
    exact d.section_mem (j.2.1 w)
  ext k
  constructor
  · intro l
    obtain ⟨Y,y,h⟩ := mem_sUnion.mp l
    obtain ⟨i,w,rfl⟩ := im_iff.mp y
    exact (d.section_le (j.2.1 w) j).mpr w h
  intro h
  exact mem_sUnion_of_mem (d.section_self (j.2.1 h)) (im_iff.mpr ⟨_,h,rfl⟩)

theorem irreducible (d : OrderData M I R) :
    Irreducible M I R J ↔ ∃ i ∈ I, J = sectionOf I R i := by
  constructor
  · rintro ⟨j,h⟩
    obtain ⟨a,v,w⟩ := principal_cover d j
    have u := region_join d.base.model a v
    rw [w] at u
    obtain ⟨i,l,e⟩ := im_iff.mp (h _ a v u)
    exact ⟨i,j.2.1 l,e.symm⟩
  rintro ⟨i,t,rfl⟩
  refine ⟨d.section_mem t,?_⟩
  intro X a v z
  have l := region_join d.base.model a v
  obtain ⟨Y,y,h⟩ := mem_sUnion.mp (z.least _ l.point l.upper (d.section_self t))
  have e := le_antisymm ((d.section_le t (v _ y)).mpr h) (z.upper _ y)
  exact e.symm ▸ y

theorem point_iff (d : OrderData M I R) :
    Point M (AllFilters M I R) inclusionLE F ↔
    ∃ J, Irreducible M I R J ∧ F = principal M I R J := by
  rw [d.point_iff]
  constructor
  · rintro ⟨i,a,rfl⟩
    exact ⟨_,(irreducible d).mpr ⟨_,a,rfl⟩,rfl⟩
  rintro ⟨J,j,rfl⟩
  obtain ⟨i,a,rfl⟩ := (irreducible d).mp j
  exact ⟨_,a,rfl⟩

theorem compact_order (d : OrderData M I R) :
    (∀ F, Compact M (AllFilters M I R) inclusionLE F ↔
      ∃! J, Region M I R J ∧ F = principal M I R J) ∧
    ∀ J H, Region M I R J → Region M I R H →
      (J ⊆ H ↔ principal M I R H ⊆ principal M I R J) := by
  refine ⟨?_,fun _ _ j h=>(d.reverse h j).symm⟩
  intro F
  rw [d.compact_iff]
  refine ⟨?_,fun t=>t.exists⟩
  rintro ⟨J,j,rfl⟩
  refine ⟨J,⟨j,rfl⟩,?_⟩
  rintro H ⟨h,e⟩
  exact le_antisymm ((d.reverse j h).mp (by rw [e])) ((d.reverse h j).mp (by rw [e]))

end
end V3Invariant.Degrees
