import Continuum.LowSamples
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

/-- Only the trace on subsets of I is needed for comparisons. -/
def Slice (H I C : Z) :=
  ∃ w ∈ H, Seed.Omega w ∧ ∃ Z₀ ∈ H, ClubCode.Space H w I Z₀ ∧
  ∀ S ∈ H, S ∈ C ↔ (∀ x ∈ S, x ∈ I) ∧ (∀ x ∈ S, x ∈ Z₀) ∧ ClubCode.Contains H w I S

theorem slice_code (i c : ι) : Expressible (fun M r => Slice M (r i) (r c)) := by
  unfold Slice
  apply Expressible.bound
  apply Expressible.conj (Seed.omega_code _)
  apply Expressible.bound
  apply Expressible.conj (ClubCode.space_code _ _ _)
  apply Expressible.univ
  apply Expressible.iff
  · firstOrder
  apply Expressible.conj
  · firstOrder
  apply Expressible.conj
  · firstOrder
  apply ClubCode.contains_code

namespace Bridge
variable (h₀ : Bridge D H V)
include h₀

theorem slice (i : I ∈ D) (a : CountableIn V I ∈ D) (c : C ∈ H) :
    Slice H I C ↔ C = trace V I := by
  have e : ∀ S ∈ H, S ∈ trace V I ↔ (∀ x ∈ S, x ∈ I) ∧
      (∀ x ∈ S, x ∈ CountableIn V I) ∧ ClubCode.Contains H omegaZ I S := by
    intro S u
    rw [trace_iff,club_iff,h₀.test_contains i a]
    exact ⟨fun ⟨⟨⟨b,_⟩,k⟩,t⟩ => ⟨fun _ x => t x,fun _ x => b x,k⟩,
      fun ⟨t,b,k⟩ => ⟨⟨⟨fun {_} => b _,h₀.sub u⟩,k⟩,fun {_} => t _⟩⟩
  constructor
  · rintro ⟨_,_,p,_,k,r,v⟩
    obtain rfl := Seed.omega_iff.mp p
    obtain rfl := (h₀.samples i k).mp r
    ext S
    constructor
    · intro l
      have u := h₀.trans _ c l
      exact (e S u).mpr ((v S u).mp l)
    intro l
    have j := trace_iff.mp l
    have u := h₀.take i (club_iff.mp j.1).1.2 j.2
    exact (v S u).mpr ((e S u).mp l)
  rintro rfl
  exact ⟨_,h₀.up h₀.inner.omega_mem,Seed.omega_iff.mpr rfl,_,h₀.up a,
    (h₀.samples i (h₀.up a)).mpr rfl,e⟩

theorem functions (i : I ∈ D) (y : Y ∈ D) (f : F ∈ H) :
    Functions H I Y F ↔ F = Long.lists V I Y := by
  constructor
  · intro p
    ext z
    rw [Long.lists_iff]
    constructor
    · intro l
      have j := h₀.trans _ f l
      exact ⟨h₀.sub j,(p z j).mp l⟩
    rintro ⟨l,t⟩
    exact (p z (h₀.graph i y l (fun _ h => h) (fun _ h => h) t)).mpr t
  rintro rfl
  exact fun _ j => Long.lists_iff.trans (and_iff_right (h₀.sub j))

theorem pass (f : F ∈ D) : Pass H F P R x ↔ Pass V F P R x := by
  exact ⟨fun ⟨_,j,k⟩ => ⟨_,h₀.sub j,k⟩,
    fun ⟨_,j,k,p⟩ => ⟨_,h₀.take f j (fun _ l => (p _ l).1),k,p⟩⟩

end Bridge

end
end CanonicalContinuum.Low
