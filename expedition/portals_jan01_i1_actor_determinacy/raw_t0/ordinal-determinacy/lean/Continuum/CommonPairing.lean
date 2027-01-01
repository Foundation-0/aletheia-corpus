import Continuum.CommonSlalom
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

open UniversalDet.Search.Code.Listing

def ListSquare (M K D F : Z) :=
  Portion M (prod K K) (picks M K) D F ∧ Iteration.Covers D (prod K K) F

theorem initial (p : ListSquare M K D F) (q : ListSquare N K E G)
    (h : i ∈ D) (k : i ∈ E) (r : pair i x ∈ F) (s : pair i y ∈ G) : x = y := by
  induction i using ZFSet.inductionOn generalizing x y with
  | _ i ih =>
    obtain ⟨A,_,a,_,b⟩ := p.1.have h r
    obtain ⟨B,_,c,_,d⟩ := q.1.have k s
    have eq : A = B := by
      apply Unused.unique _ c
      apply a.change
      intro j z t _
      have l := (Listing.ordinal_iff.mp p.1.1).mem_trans z h
      have m := (Listing.ordinal_iff.mp q.1.1).mem_trans z k
      obtain ⟨u,u',_⟩ := p.1.2.1.2 _ l
      obtain ⟨v,v',_⟩ := q.1.2.1.2 _ m
      exact ⟨fun w => (ih _ z l m w v').symm ▸ v',fun w => (ih _ z l m u' w) ▸ u'⟩
    subst B
    exact best_unique (pair_filterPairs.mp b).2 (pair_filterPairs.mp d).2

theorem reverse_unique (p : ListSquare M K D F) (h : pair i x ∈ F)
    (r : pair j x ∈ F) : i = j := by
  have a := (pair_mem_prod.mp (p.1.2.1.1 h)).1
  have b := (pair_mem_prod.mp (p.1.2.1.1 r)).1
  have o := Listing.ordinal_iff.mp p.1.1
  rcases (o.mem a).mem_trichotomous (o.mem b) with t|t|t
  · obtain ⟨_,_,u,k,_⟩ := p.1.have b r
    exact ((u.2 _ (u.1 _ k)).mp k _ t h).elim
  · exact t
  obtain ⟨_,_,u,k,_⟩ := p.1.have a h
  exact ((u.2 _ (u.1 _ k)).mp k _ t r).elim

theorem included (p : ListSquare M K D F) (q : ListSquare N K E G) : D ⊆ E := by
  have o := Listing.ordinal_iff.mp p.1.1
  have a := Listing.ordinal_iff.mp q.1.1
  rcases o.mem_trichotomous a with t|t|t
  · exact a.isTransitive _ t
  · exact fun _ j => t ▸ j
  obtain ⟨x,h,_⟩ := p.1.2.1.2 _ t
  obtain ⟨j,k,r⟩ := q.2 _ (pair_mem_prod.mp (p.1.2.1.1 h)).2
  have l := o.mem_trans k t
  obtain ⟨y,s,_⟩ := p.1.2.1.2 _ l
  have eq := reverse_unique p h (show pair j x ∈ F from initial p q l k s r ▸ s)
  exact (mem_irrefl _ (eq ▸ k : j ∈ j)).elim

theorem canonical_list (m : ModelsZF M) (k : K ∈ M) (o : K.IsOrdinal) :
    ∃ D ∈ M, ∃ F ∈ M, ListSquare M K D F := by
  obtain ⟨D,t,F,r,p,_,q⟩ := listing m (m.product k k) (selector m k o)
  exact ⟨D,t,F,r,p,q⟩

theorem unique_list (p : ListSquare M K D F) (q : ListSquare N K E G) : F ⊆ G := by
  intro z h
  obtain ⟨i,i',x,_,rfl⟩ := mem_prod.mp (p.1.2.1.1 h)
  have k := included p q i'
  obtain ⟨y,s,_⟩ := q.1.2.1.2 _ k
  exact (initial p q i' k h s).symm ▸ s

theorem pack_common (m : ModelsZF M) (n : ModelsZF N) (k : K ∈ M) (l : K ∈ N)
    (o : K.IsOrdinal) : ∃ α : UniversalDet.Ord, α.toZFSet ∈ M ∧
      ∃ F ∈ M, F ∈ N ∧ ListSquare M K α.toZFSet F := by
  obtain ⟨D,t,F,r,p⟩ := canonical_list m k o
  obtain ⟨E,u,G,s,q⟩ := canonical_list n l o
  have h : F = G := ZFSet.ext fun _ => ⟨fun v => unique_list p q v,fun v => unique_list q p v⟩
  refine ⟨D.rank,?_⟩
  rw [(Listing.ordinal_iff.mp p.1.1).toZFSet_rank_eq]
  exact ⟨t,F,r,h.symm ▸ s,p⟩

end
end CanonicalContinuum.Recovery
