import Continuum.BlockLevels
namespace CanonicalContinuum.Diagram
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing
open CanonicalContinuum.Definition
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ : UniversalDet.Ord} {ι : Type} {seat : Seat}
variable {x₁ x₂ : Play (Letter X)}
local notation "Λ" => κ.toZFSet
local notation "Δ" => η.toZFSet
local notation "Γ" => γ.toZFSet
local notation "A₀" => α.toZFSet
local notation "Ω₀" => Ordinal.omega0
local notation "V₁" => extension M G
open UniversalDet.OrdinalDefinition UniversalDet.Foundations.Levy
variable {C Q Z₁ Z₂ H₁ H₂ c d f h i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ : Z}
open CanonicalContinuum.Referee
variable {v q w l m₁ b₁ p₁ : Z}

namespace Blocks
open UniversalDet.Recurrence
variable {γ₀ : UniversalDet.Ord → UniversalDet.Ord}
variable {β₀ σ₀ : UniversalDet.Ord}
local notation "ℓ" => (fun i => Ordinal.toZFSet (γ₀ i))

open CanonicalContinuum.Matrix

def SmallPower (N I : Z) :=
  ∃ D ∈ N, Rows.NextTest N I D ∧ ∃ X ∈ N, (∀ x ∈ N, x ∈ X ↔ ∀ a ∈ x, a ∈ I) ∧ Lists N D X

def LargePower (N I J : Z) := ∃ F ∈ N, IsFunc J (space N I) F ∧ Collapse.One J F

theorem small_code (i : ι) : Expressible (fun N v => SmallPower N (v i)) := by
  unfold SmallPower
  apply Expressible.bound
  apply Expressible.conj (Rows.next_code _ _)
  apply Expressible.bound
  exact Expressible.conj (by firstOrder) (Rows.lists_code _ _)

theorem small_iff (n : ModelsZF N) (a : A₀ ∈ N) (b : Next N α β) :
    SmallPower N A₀ ↔ Lists N β.toZFSet (space N A₀) := by
  constructor
  · rintro ⟨D,d,v,X,x,u,f⟩
    have t := (Listing.ordinal_iff.mp v.1).toZFSet_rank_eq
    rw [← t] at d v f
    rw [Rows.next_unique ((Rows.next_iff d).mp v) b] at f
    have eq : X = space N A₀ := by
      ext y
      rw [in_space]
      exact ⟨fun h => ⟨fun _ i => (u _ (n.trans _ x h)).mp h _ i,n.trans _ x h⟩,
        fun h => (u _ h.2).mpr (fun _ i => h.1 i)⟩
    rwa [← eq]
  intro l
  refine ⟨_,b.mem,(Rows.next_iff b.mem).mpr b,_,n.power _ a,?_,l⟩
  intro y h
  change y ∈ space N A₀ ↔ _
  rw [in_space,and_iff_left h]
  exact ⟨fun t _ z => t z,fun t _ z => t _ z⟩

theorem conflict (n : ModelsZF N) (a : A₀ ∈ N) (b : Next N α β) (c : Next N β γ)
    (x : LargePower N A₀ Γ) : ¬ SmallPower N A₀ := by
  obtain ⟨F,f,h,u⟩ := x
  have d := n.power _ a
  have l : Lists N (space N A₀) Γ := reverse_list n c.mem d f
    (fun i j x e r => u i (pair_mem_prod.mp (h.1 e)).1 j (pair_mem_prod.mp (h.1 r)).1 x e r)
    (fun i j => by
      obtain ⟨x,p,_⟩ := h.2 _ j
      exact ⟨_,(pair_mem_prod.mp (h.1 p)).2,p⟩)
  exact fun t => c.large (((small_iff n a b).mp t).chain l n b.mem d c.mem)

def Read (N z i : Z) := Listing.OrdinalTest i ∧
  ∃ y ∈ N, Value choice N z i y ∧ ¬ SmallPower N y

theorem read_code (z i : ι) : Expressible (fun N v => Read N (v z) (v i)) := by
  unfold Read
  apply Expressible.conj (by unfold Listing.OrdinalTest; firstOrder)
  apply Expressible.bound
  exact (value_code choice_code _ _ _).conj (small_code _).neg

theorem read_iff (n : ModelsZF N) (g : Scheme N γ₀) (a : A₀ ∈ N) :
    Read N (ℓ 0) A₀ ↔ ¬ SmallPower N (ℓ α) := by
  constructor
  · rintro ⟨_,y,l,f,h⟩
    rwa [← (at_iff n g a l).mp f]
  exact fun h => ⟨Listing.ordinal_iff.mpr (isOrdinal_toZFSet _),_,g.present _ a,
    (at_iff n g a (g.present _ a)).mpr rfl,h⟩

end Blocks
end
end CanonicalContinuum.Diagram
