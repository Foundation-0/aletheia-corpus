import Continuum.LowNoNew
namespace CanonicalContinuum.Low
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
variable {v q l m₁ b₁ p₁ : Z}

open UniversalDet.Columns UniversalDet.Search.Code.Collapse CanonicalContinuum.Matrix
variable {g ε₀ a b c p : Z} {ε τ : UniversalDet.Ord}
local notation "E₀" => ε.toZFSet
local notation "P₀" => conditions M Γ E₀
local notation "R₀" => reverse P₀
variable (w : Ready M γ ε)

open UniversalDet.Foundations UniversalDet.Successor UniversalDet.Search.Code.Small
open CanonicalContinuum.Positions CanonicalContinuum.Algebras
open UniversalDet.Comparison.Hull

/-- D supplies old small sets. H need only contain each individual outer
subset of any such set. No power set or replacement scheme on H. -/
structure Bridge (D H V : Z) : Prop where
  inner : ModelsZF D
  outer : ModelsZF V
  up : D ⊆ H
  sub : H ⊆ V
  trans : H.IsTransitive
  take : ∀ {X x : Z}, X ∈ D → x ∈ V → x ⊆ X → x ∈ H

theorem interval (m : ModelsZFC M) (gen : Forcing.Generic M P₀ R₀ G)
    (d : ExtendibleIn M ε) (r : ModelsZF (rankIn M ε)) (u : Ready M γ ε) :
    Bridge (rankIn M ε) (Star.hereditary V₁ Γ) V₁ := by
  have v := (base u).zf gen
  have k := cut_inside u m gen d (K := M) (fun _ h => h)
  refine ⟨r,v,k,sep_subset,Star.hereditary_trans v,?_⟩
  intro X x a b e
  obtain ⟨T,t,f,j,l⟩ := (Star.member v).mp (k a)
  exact Star.Iterate.add_point v ((base u).ground gen u.row) u.infinite.le t f l b
    (fun _ i => f _ j (e i))

namespace Bridge
variable (h₀ : Bridge D H V)
include h₀

theorem lift : D ⊆ V := fun _ i => h₀.sub (h₀.up i)

theorem graph (a : A ∈ D) (b : B ∈ D) (f : F ∈ V) (s : X ⊆ A) (t : Y ⊆ B)
    (k : IsFunc X Y F) : F ∈ H := by
  apply h₀.take (h₀.inner.product a b) f
  intro z i
  obtain ⟨_,u,_,v,rfl⟩ := mem_prod.mp (k.1 i)
  exact pair_mem_prod.mpr ⟨s u,t v⟩

theorem counted (b : B ∈ D) (t : Y ⊆ B) : CountTest H omegaZ Y ↔ CountTest V omegaZ Y := by
  unfold CountTest
  refine or_congr_right ?_
  exact ⟨fun ⟨_,i,x⟩ => ⟨_,h₀.sub i,x⟩,
    fun ⟨_,i,x⟩ => ⟨_,h₀.graph h₀.inner.omega_mem b i (fun _ h => h) t x.1,x⟩⟩

theorem samples (b : B ∈ D) (x : X ∈ H) :
    ClubCode.Space H omegaZ B X ↔ X = CountableIn V B := by
  have eq : ∀ a ∈ H, a ∈ CountableIn V B ↔
      (∀ z ∈ a, z ∈ B) ∧ CountTest H omegaZ a := by
    intro a k
    rw [ClubCode.space V B a (h₀.sub k)]
    exact and_congr_right fun p => (h₀.counted b (fun {_} => p _)).symm
  constructor
  · intro s
    ext a
    constructor
    · intro i
      have t := h₀.trans _ x i
      exact (eq a t).mpr ((s a t).mp i)
    intro i
    obtain ⟨k,e⟩ := countable_parts i
    have t := h₀.take b k e
    exact (s a t).mpr ((eq a t).mp i)
  rintro rfl
  exact eq

end Bridge

end
end CanonicalContinuum.Low
