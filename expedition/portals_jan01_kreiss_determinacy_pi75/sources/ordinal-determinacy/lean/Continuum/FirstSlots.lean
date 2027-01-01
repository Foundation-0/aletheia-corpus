import Continuum.RankListed
namespace CanonicalContinuum.Arithmetic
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
local notation "𝟚" => natZ 2

variable {ρ : UniversalDet.Ord}
local notation "Θ" => δ.toZFSet
open CanonicalContinuum.Arithmetic

variable {o u₁ v₁ r₁ s₁ L₁ : Z}

open UniversalDet.Limit.OrderTest
variable {μ : UniversalDet.Ord}

open CanonicalContinuum.ChainCondition

open CanonicalContinuum.Diagram.Blocks

open UniversalDet.Search.Code.Listing

def Earliest (I F A x : Z) :=
  x ∈ A ∧ ∃ i ∈ I, pair i x ∈ F ∧ ∀ j ∈ I, (∃ y ∈ A, pair j y ∈ F) → (j ∉ i)

def picksBy (M I X F : Z) :=
  filterPairs (prod (Matrix.space M X) X) (Earliest I F)

def selectBy (m : ModelsZF M) (i : I ∈ M) (x : X ∈ M) (f : F ∈ M) (o : I.IsOrdinal)
    (u : UniqueValues F) (c : Iteration.Covers I X F) : Selection M X where
  graph := picksBy M I X F
  member := by
    let v := fun t : Fin 2 => some (some (some t))
    have d : Expressible (fun _ (w : Forcing.Three (Fin 2) → Z) =>
        Earliest (w (v 0)) (w (v 1)) (w (some none)) (w none)) := by
      unfold Earliest; firstOrder
    have e : InModel M ![I,F] := by intro j; fin_cases j; exact i; exact f
    exact Long.filter_in m (m.product (m.power _ x) x) d e (fun _ _ _ => Iff.rfl)
  picks A a s ne := by
    obtain ⟨y,k⟩ := ne
    obtain ⟨j,t,l⟩ := c y (s k)
    obtain ⟨b,h,⟨z,r,q⟩,p⟩ := minimal o (fun i => ∃ z ∈ A, pair i z ∈ F) ⟨j,t,y,k,l⟩
    have w : Earliest I F A z := by
      refine ⟨r,b,h,q,?_⟩
      intro i v d
      rcases p i v d with e|rfl
      · exact ZFSet.mem_asymm e
      exact ZFSet.mem_irrefl _
    refine ⟨z,r,pair_filterPairs.mpr
      ⟨pair_mem_prod.mpr ⟨in_space.mpr ⟨s,a⟩,s r⟩,w⟩,?_⟩
    intro y g
    obtain ⟨_,y',i,d,t,n⟩ := pair_filterPairs.mp g
    rcases (o.mem h).mem_trichotomous (o.mem d) with e|rfl|e
    · exact (n b h ⟨z,r,q⟩ e).elim
    · exact u t q
    rcases p i d ⟨y,y',t⟩ with l|rfl
    · exact (ZFSet.mem_asymm l e).elim
    exact u t q

end
end CanonicalContinuum.Arithmetic
