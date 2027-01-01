import Continuum.Isolate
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

theorem append_list (m : ModelsZFC M) (l : Λ ∈ M) (u : Ordinal.omega0 ≤ κ)
    (k : K ∈ M) (x' : x ∈ K) (a : A ∈ M) (s : A ⊆ K) (q : Lists M Λ A) :
    Lists M Λ (insert x A) := by
  have b := m.1.trans _ k x'
  have v := m.1.sing b
  have i : Lists M Λ {x} := (two_list m.1 u b b).adjust (fun _ h => h)
    (fun _ h => mem_pair.mpr (.inl (mem_singleton.mp h)))
  by_cases ne : A.Nonempty
  · have n : (Λ).Nonempty := ⟨_,sub u (natZ_in_omega 0)⟩
    have z := (listed_iff (A := A) m.1 l n).mpr ⟨⟨s,a⟩,ne,q⟩
    have y : ({x} : Z) ∈ listed M K Λ := (listed_iff m.1 l n).mpr
      ⟨⟨fun _ h => mem_singleton.mp h ▸ x',v⟩,⟨x,mem_singleton.mpr rfl⟩,i⟩
    obtain ⟨F,f,t,e⟩ := two_list m.1 u a v
    have d := listed_mem m.1 k l
    apply (listed_union m k l u d (fun _ h => h) f t z).adjust (fun _ h => h)
    intro p w
    rcases mem_insert_iff.mp w with rfl|h
    · obtain ⟨j,j',p⟩ := e _ (mem_pair.mpr (.inr rfl))
      exact mem_sep.mpr ⟨x',j,j',_,y,p,mem_singleton.mpr rfl⟩
    obtain ⟨j,j',p⟩ := e _ (mem_pair.mpr (.inl rfl))
    exact mem_sep.mpr ⟨s h,j,j',_,z,p,h⟩
  apply i.adjust (fun _ h => h)
  exact fun _ h => mem_singleton.mpr ((mem_insert_iff.mp h).resolve_right (fun h => ne ⟨_,h⟩))

theorem Survey.extend (s : Survey M Π₀ J K R) (m : ModelsZFC M) (v : Π₀ ∈ M)
    (u : Ordinal.omega0 ≤ ρ) (j : J ∈ M) (k : K ∈ M) (r : R ∈ M)
    (i' : i ∈ J) (x' : x ∈ K) :
    ∃ a ∈ J, pair a x ∈ R ∧ ∀ z ∈ K, pair i z ∈ R → pair a z ∈ R := by
  have q := slot_mem m.1 k r (m.1.trans _ j i')
  have w := append_list m v u k x' q sep_subset (s.small _ i')
  have t : insert x (slot K R i) ⊆ K := fun _ h => (mem_insert_iff.mp h).elim
    (fun e => e ▸ x') (fun p => (mem_sep.mp p).1)
  obtain ⟨a,h,b⟩ := s.spans _ (m.1.adjoin (m.1.trans _ k x') q) t w
  exact ⟨a,h,(mem_sep.mp (b (mem_insert _ _))).2,
    fun _ z p => (mem_sep.mp (b (mem_insert_of_mem _ (mem_sep.mpr ⟨z,p⟩)))).2⟩

end
end CanonicalContinuum.Recovery
