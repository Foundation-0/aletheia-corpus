import Continuum.CoverPairs
namespace CanonicalContinuum.Recovery
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix CanonicalContinuum.Geology
noncomputable section
variable {M N W V B P R Q S I K A X Y F G H D E L U J T O C f x y z t p q r s i j k a b : Z}
variable {α β δ : UniversalDet.Ord}

variable {κ η θ : UniversalDet.Ord}
local notation "V₁" => extension M G
open UniversalDet.Limit.Packing
local notation "Λ" => κ.toZFSet
open UniversalDet.Foundations
variable {f₁ f₂ : Z → Z}
open CanonicalContinuum.Intermediate CanonicalContinuum.Gap
variable {φ : Form (Fin 2)} {ι : Type} {γ ζ ξ : UniversalDet.Ord}
open UniversalDet.Foundations.Preserve
open CanonicalContinuum.Width
local notation "Δ" => η.toZFSet
local notation "Γ" => γ.toZFSet
local notation "A₀" => α.toZFSet

local notation "M₀" => rankIn M θ
local notation "D₀" => rankIn M ζ
variable {μ ρ ν : UniversalDet.Ord}

open CanonicalContinuum.Stationary
variable {ξ₁ σ τ : UniversalDet.Ord}
local notation "Σ₀" => σ.toZFSet
local notation "Π₀" => ρ.toZFSet
local notation "Ω₀" => ξ₁.toZFSet

theorem row_value (u : UniqueValues F) (e : pair i A ∈ F) (h : i ∈ I)
    (s : A ⊆ X) : slot X (Intermediate.incidence I X F) i = A := by
  ext y
  constructor
  · intro w
    obtain ⟨_,a,_,b,_,r,Z,t,q⟩ := mem_sep.mp (mem_sep.mp w).2
    obtain ⟨rfl,rfl⟩ := pair_inj.mp r
    exact u t e ▸ q
  intro w
  exact mem_sep.mpr ⟨s w,mem_sep.mpr ⟨pair_mem_prod.mpr ⟨h,s w⟩,i,h,y,s w,rfl,A,e,w⟩⟩

theorem universal (m : ModelsZFC M) (k : K ∈ M) (n : K.Nonempty)
    (p : Π₀ ∈ M) (v : (Π₀).Nonempty) :
    ∃ σ : UniversalDet.Ord, σ.toZFSet ∈ M ∧ ∃ R ∈ Thin M Π₀ σ.toZFSet K,
    ∀ X ∈ M, X ⊆ K → Lists M Π₀ X → ∃ i ∈ σ.toZFSet, X ⊆ slot K R i := by
  have d := listed_mem m.1 k p
  obtain ⟨x,x'⟩ := n
  have s := m.1.sing (m.1.trans _ k x')
  have w : {x} ∈ listed M K Π₀ := by
    refine (listed_iff m.1 p v).mpr ⟨⟨fun _ h => mem_singleton.mp h ▸ x',s⟩,⟨x,mem_singleton.mpr rfl⟩,
      _,m.1.product p s,?_,?_⟩
    · exact fun {_ _ _} i j => (mem_singleton.mp (pair_mem_prod.mp i).2).trans
        (mem_singleton.mp (pair_mem_prod.mp j).2).symm
    obtain ⟨i,h⟩ := v
    exact fun _ j => ⟨i,h,pair_mem_prod.mpr ⟨h,j⟩⟩
  obtain ⟨β,a⟩ := Collapse.size_exists m d ⟨_,w⟩
  obtain ⟨F,b,⟨g,r⟩,_⟩ := a.bijection m d ⟨_,w⟩
  refine ⟨β,a.mem,Intermediate.incidence β.toZFSet K F,?_,?_⟩
  · refine (thin_iff m.1 p a.mem k ⟨_,x'⟩).mpr ⟨⟨by unfold Intermediate.incidence; exact sep_subset,
      Intermediate.incidence_mem m.1 a.mem k b⟩,?_⟩
    intro i i'
    obtain ⟨A,y,t⟩ := (isFunc_iff.mp g).2.2 _ i'
    obtain ⟨⟨h,_⟩,_,z⟩ := (listed_iff m.1 p v).mp y
    rw [row_value (isFunc_unique g) t i' h]
    exact z
  intro X h z j
  by_cases ne : X.Nonempty
  · obtain ⟨i,i',t⟩ := r X ((listed_iff m.1 p v).mpr ⟨⟨z,h⟩,ne,j⟩)
    refine ⟨i,i',?_⟩
    rw [row_value (isFunc_unique g) t i' z]
  obtain ⟨i,i',_⟩ := r _ w
  exact ⟨i,i',fun _ j => (ne ⟨_,j⟩).elim⟩

structure Survey (M I J K R : Z) : Prop where
  small : ∀ i ∈ J, Lists M I (slot K R i)
  spans : ∀ X ∈ M, X ⊆ K → Lists M I X → ∃ i ∈ J, X ⊆ slot K R i

theorem Aligned.survey (c : Aligned M N Δ) (p : Π₀ ∈ M) (v : Ordinal.omega0 ≤ ρ)
    (l : η ≤ ρ) (k : Λ ∈ M) (n : (Λ).Nonempty) :
    ∃ σ : UniversalDet.Ord, σ.toZFSet ∈ M ∧ ∃ R ∈ M, R ∈ N ∧ Survey M Π₀ σ.toZFSet Λ R := by
  have m := c.left
  have ne : (Π₀).Nonempty := ⟨_,sub v (natZ_in_omega 0)⟩
  obtain ⟨β,t,R,h,s⟩ := universal m k n p ne
  obtain ⟨F,b,_,u,r⟩ := lay m t p k h
  obtain ⟨H,d,e,z,j⟩ := c.double t p k b u
  have g := flat_thin m t p k v n d (fun _ y => (j _ y).adjust (sub l) (fun _ i => i))
  obtain ⟨⟨_,a⟩,w⟩ := (thin_iff m.1 p t k n).mp g
  refine ⟨β,t,_,a,flatten_mem c.right.1 (c.ord _ t) (c.ord _ p) (c.ord _ k) e,w,?_⟩
  intro X x' y q
  obtain ⟨i,i',b⟩ := s _ x' y q
  refine ⟨i,i',?_⟩
  intro x h
  obtain ⟨a,a',f⟩ := r _ _ (mem_sep.mp (b h)).2
  exact mem_sep.mpr ⟨y h,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨i',y h⟩,a,a',
    z _ (pair_mem_prod.mpr ⟨i',a'⟩) _ (y h) f⟩⟩

end
end CanonicalContinuum.Recovery
