import Continuum.TwoProjections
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

theorem projections (b : Base M P R) (d : Q ∈ M) (g : Forcing.Generic M C₀ S₀ H) :
    H = prod G₁ G₂ := by
  have h := first b d
  have u := second b d g
  have n := (exact_data h g).generic
  ext z
  constructor
  · intro l
    obtain ⟨x,_,y,_,rfl⟩ := mem_prod.mp (g.cond _ l)
    have i := h.image g l
    have j := u.image n l
    rw [Validation.first_pair] at i
    rw [Coding.second_pair] at j
    exact pair_mem_prod.mpr ⟨i,j⟩
  intro a
  obtain ⟨x,k,y,t,rfl⟩ := mem_prod.mp a
  obtain ⟨i,p,l,r⟩ := mem_sep.mp k
  obtain ⟨j,q,w,s⟩ := mem_sep.mp t
  obtain ⟨v,m,e,f⟩ := g.directed _ l _ w
  obtain ⟨x₁,_,y₁,_,rfl⟩ := mem_prod.mp (g.cond _ l)
  obtain ⟨x₂,_,y₂,_,rfl⟩ := mem_prod.mp (g.cond _ w)
  obtain ⟨x₃,_,y₃,_,rfl⟩ := mem_prod.mp (g.cond _ m)
  rw [Validation.first_pair] at r
  rw [Coding.second_pair] at s
  exact g.upward _ m _ (pair_mem_prod.mpr ⟨i,j⟩) ((rectangle_iff b d).mpr
    ⟨b.chain ((rectangle_iff b d).mp e).1 r,
      u.target.chain ((rectangle_iff b d).mp f).2 s⟩)

theorem double_extension (b : Base M P R) (d : Q ∈ M) (g : Forcing.Generic M C₀ S₀ H) :
    extension M H = extension N₁ G₂ := by
  have h := exact_data (first b d) g
  have u := second b d g
  have r := u.generic h.generic
  have k := u.target
  have i : N₁ ⊆ extension M H := extension_inside (h.source.zf g) (h.source.ground g) h.inside
  have z : G₂ ∈ extension M H := by
    rw [h.equation]
    exact u.inside h.generic
  have l : H ∈ extension N₁ G₂ := by
    have p := (k.zf r).product (k.ground r (b.generic_mem h.part)) (k.generic_mem r)
    rwa [← projections b d g] at p
  exact ZFSet.ext fun _ => ⟨fun t => extension_inside (k.zf r)
    (fun _ w => k.ground r (b.ground h.part w)) l t,
    fun t => extension_inside (h.source.zf g) i z t⟩

end
end CanonicalContinuum.Reflection
