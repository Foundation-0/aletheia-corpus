import Continuum.ReadSubset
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

def encoded (D A F : Z) := D.sep fun i => ∃ x ∈ A, pair i x ∈ F

theorem encoded_mem (m : ModelsZF M) (d : D ∈ M) (a : A ∈ M) (f : F ∈ M) :
    encoded D A F ∈ M := by
  have e : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      ∃ x ∈ v (some 0), pair (v none) x ∈ v (some 1)) := by firstOrder
  exact e.sep m d ![A,F] (by intro i; fin_cases i; exact a; exact f)

theorem square_code (m : ModelsZF M) (k : Λ ∈ M) (a : A ∈ M) (s : A ⊆ prod Λ Λ) :
    ∃ β : UniversalDet.Ord, β.toZFSet ∈ M ∧ ∃ Y ∈ M, Y ⊆ β.toZFSet ∧
      ∀ N, ModelsZF N → Λ ∈ N → Y ∈ N → A ∈ N := by
  obtain ⟨D,d,F,f,q⟩ := canonical_list m k (isOrdinal_toZFSet κ)
  refine ⟨D.rank,?_⟩
  rw [(Listing.ordinal_iff.mp q.1.1).toZFSet_rank_eq]
  let Y := encoded D A F
  refine ⟨d,Y,encoded_mem m d a f,sep_subset,?_⟩
  intro N n l y
  obtain ⟨E,_,G,g,r⟩ := canonical_list n l (isOrdinal_toZFSet κ)
  have b : F = G := ZFSet.ext fun _ => ⟨fun v => unique_list q r v,fun v => unique_list r q v⟩
  have u : F ∈ N := b.symm ▸ g
  have eq : A = seen Y (prod Λ Λ) F := by
    ext x
    constructor
    · intro h
      obtain ⟨i,i',p⟩ := q.2 _ (s h)
      exact mem_sep.mpr ⟨s h,i,mem_sep.mpr ⟨i',x,h,p⟩,p⟩
    intro h
    obtain ⟨_,i,w,p⟩ := mem_sep.mp h
    obtain ⟨_,z,t,r⟩ := mem_sep.mp w
    exact isFunc_unique q.1.2.1 r p ▸ t
  rw [eq]
  exact (observed n y (n.product l l) u (isFunc_unique q.1.2.1)).1

theorem by_ordinals (m : ModelsZFC M) (n : ModelsZFC N)
    (o : ∀ α : UniversalDet.Ord, α.toZFSet ∈ M → α.toZFSet ∈ N)
    (p : ∀ α : UniversalDet.Ord, α.toZFSet ∈ M → ∀ X ∈ M, X ⊆ α.toZFSet → X ∈ N) : M ⊆ N := by
  apply by_subsets m n o
  intro α h X a s
  obtain ⟨β,k,Y,y,t,f⟩ := square_code m.1 h a s
  exact f N n.1 (o _ h) (p β k _ y t)

theorem dictionary (m : ModelsZFC M) (d : δ.toZFSet ∈ M) :
    ∃ α : UniversalDet.Ord, α.toZFSet ∈ M ∧ ∃ U ∈ M,
      U ⊆ prod α.toZFSet δ.toZFSet ∧ Dictionary M α.toZFSet δ.toZFSet U := by
  have h : space M δ.toZFSet ∈ M := m.1.power _ d
  have n : (space M δ.toZFSet).Nonempty := ⟨_,empty_space m.1 _⟩
  obtain ⟨α,s⟩ := Collapse.size_exists m h n
  obtain ⟨F,f,⟨u,v⟩,_⟩ := s.bijection m h n
  refine ⟨α,s.mem,_,Intermediate.incidence_mem m.1 s.mem d f,
    by unfold Intermediate.incidence; exact sep_subset,?_⟩
  intro Y y t
  obtain ⟨i,i',q⟩ := v _ (in_space.mpr ⟨t,y⟩)
  exact ⟨_,i',row_value (isFunc_unique u) q i' t⟩

end
end CanonicalContinuum.Recovery
