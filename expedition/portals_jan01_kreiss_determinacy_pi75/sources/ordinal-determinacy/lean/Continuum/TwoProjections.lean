import Continuum.ClosedRectangle
namespace CanonicalContinuum.Reflection
noncomputable section
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration
open UniversalDet.Search.Code UniversalDet.Search.Code.Small UniversalDet.Successor
variable {M D V W B F T U P R Q A C I S X Y x f g h i j t : Z}
variable {η α β δ ρ : UniversalDet.Ord}
variable {ι : Type} {κ : Type*}
local notation "E" => η.toZFSet
open CanonicalContinuum.Algebras CanonicalContinuum.Referee
open UniversalDet.Limit.Packing UniversalDet.Foundations
variable {d : Bool} {K y L : Z}
local notation "Λ" => α.toZFSet
open CanonicalContinuum.Positions
open UniversalDet.Foundations.Tower
open CanonicalContinuum.Seeds
variable {s : OrdinaryTower M δ} {e G H p q r u v z a b c L₁ J : Z}
local notation "Θ" => β.toZFSet
local notation "V₁" => extension M G
open UniversalDet.Search.Code.Collapse
open CanonicalContinuum.Intermediate
local notation "C₀" => prod P Q
local notation "S₀" => pairOrder P R Q C₀
local notation "π₁" => Validation.first
local notation "π₂" => Coding.second
local notation "G₁" => project P R H π₁
local notation "G₂" => project Q (reverse Q) H π₂
local notation "N₁" => extension M G₁
local notation "L₀" => readBits C₀ G₁ (graphOn C₀ π₁)
local notation "Z₁" => Intermediate.restricted S₀ L₀

theorem first (b : Base M P R) (d : Q ∈ M) : Exact M C₀ S₀ P R π₁ := by
  have o := (rectangle b d).order
  refine ⟨o,b,(graphs b d).1,?_,?_,?_⟩
  · intro p h
    obtain ⟨x,i,y,_,rfl⟩ := mem_prod.mp h
    rwa [Validation.first_pair]
  · intro p q h
    obtain ⟨x,_,y,_,rfl⟩ := mem_prod.mp (o.left h)
    obtain ⟨u,_,v,_,rfl⟩ := mem_prod.mp (o.right h)
    rw [Validation.first_pair,Validation.first_pair]
    exact ((rectangle_iff b d).mp h).1
  intro p q h k
  obtain ⟨x,_,y,j,rfl⟩ := mem_prod.mp h
  rw [Validation.first_pair] at k
  exact ⟨_,(rectangle_iff b d).mpr ⟨k,reverse_mem.mpr ⟨j,j,fun _ u => u⟩⟩,
    Validation.first_pair _ _⟩

theorem second (b : Base M P R) (d : Q ∈ M) (g : Forcing.Generic M C₀ S₀ H) :
    Exact N₁ L₀ Z₁ Q (reverse Q) π₂ := by
  have h := exact_data (first b d) g
  have o := h.base
  have m := o.model
  have v := b.ground h.part
  have z : L₀ ⊆ C₀ := fun _ w => (live.mp w).1
  refine ⟨o,⟨m,reverse_order m (v d)⟩,m.restrictGraph (v (graphs b d).2) o.order.conditions z,
    ?_,?_,?_⟩
  · intro p u
    obtain ⟨x,_,y,j,rfl⟩ := mem_prod.mp (z u)
    rwa [Coding.second_pair]
  · intro p q u
    obtain ⟨x,_,y,_,rfl⟩ := mem_prod.mp (z (o.left u))
    obtain ⟨r,_,s,_,rfl⟩ := mem_prod.mp (z (o.right u))
    rw [Coding.second_pair,Coding.second_pair]
    exact ((rectangle_iff b d).mp (mem_inter.mp u).1).2
  intro p q u k
  obtain ⟨x,i,y,_,rfl⟩ := mem_prod.mp (z u)
  rw [Coding.second_pair] at k
  have j := (live.mp u).2
  rw [Validation.first_pair] at j
  have l : pair x q ∈ L₀ := live.mpr
    ⟨pair_mem_prod.mpr ⟨i,(reverse_mem.mp k).1⟩,by rw [Validation.first_pair]; exact j⟩
  exact ⟨_,mem_inter.mpr ⟨(rectangle_iff b d).mpr ⟨b.reflexive i,k⟩,
    pair_mem_prod.mpr ⟨l,u⟩⟩,Coding.second_pair _ _⟩

theorem both_generics (b : Base M P R) (d : Q ∈ M) (g : Forcing.Generic M C₀ S₀ H) :
    Forcing.Generic M P R G₁ ∧ Forcing.Generic N₁ Q (reverse Q) G₂ :=
  ⟨(first b d).generic g,(second b d g).generic (exact_data (first b d) g).generic⟩

end
end CanonicalContinuum.Reflection
