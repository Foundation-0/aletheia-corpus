import Continuum.GraphBijection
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

variable {bit : Prop}

namespace Outcome
variable (w : Outcome M D γ δ ε bit)
include w

theorem below : γ < ε :=
  (w.low.above w.tgt w.start.cardinal.1).trans (w.high.above w.tgt w.low.mem)

theorem lasts (v : ShortLists D V ε) :
    ShortLists M V γ ∧ Next V γ δ ∧ Next V δ ε ∧
    (¬ bit → EqualSize V Θ (Matrix.space V Γ)) ∧
    (bit → LargePower V Γ E₀) ∧ (bit ↔ ¬ SmallPower V Γ) := by
  have l := w.high.above w.tgt w.low.mem
  have a := w.start.cardinal.1
  have b := v.next a w.low l.le
  have d := v.next w.low.mem w.high le_rfl
  have t := v.power w.high.mem w.below
  have g : ¬ bit → EqualSize V Θ (Matrix.space V Γ) := by
    intro n
    rw [t]
    obtain ⟨F,f,h⟩ := power_size w.tgt a (w.finish.dc _ l) w.low (w.zero n)
    exact ⟨F,v.sub f,h⟩
  have h : bit → LargePower V Γ E₀ := by
    intro i
    unfold LargePower
    rw [t]
    obtain ⟨F,f,k⟩ := w.one i
    exact ⟨F,v.sub f,k⟩
  refine ⟨w.toShortLists.compose v w.below.le,b,d,g,h,
    fun i => conflict v.tgt (v.sub a) b d (h i),?_⟩
  intro e
  by_contra z
  apply e
  obtain ⟨F,f,k,_⟩ := g z
  exact (small_iff v.tgt (v.sub a) b).mpr ⟨F,f,isFunc_unique k.1,k.2⟩

end Outcome

/-- A block with a trivial last stage interpreted by the identity. -/
def Last (V : Z) (γ ε : UniversalDet.Ord) (bit : Prop) (D : Z) :=
  (¬ bit ∧ D = V) ∨ (bit ∧ ∃ K, Added V γ ε K ∧ D = extension V K)

theorem single_block (m : ModelsZF M) (c : (M : Set Z).Countable)
    (l : Rows.Level M γ) (a : Θ ∈ M) (r : Seed.Permit M Γ Θ) (g : GenericRow M γ δ G)
    (b : E₀ ∈ V₁) (s : Seed.Permit V₁ Θ E₀) (h : GenericRow V₁ δ ε H)
    (u : Last (extension V₁ H) γ ε bit D) :
    (D : Set Z).Countable ∧ Outcome M D γ δ ε bit := by
  have t := two_rows m c l a r g b s h
  have v := extension_countable (extension_countable c G) H
  rcases u with ⟨n,rfl⟩ | ⟨i,K,k,rfl⟩
  · exact ⟨v,t.skip n⟩
  exact ⟨extension_countable v K,t.add v k i⟩

end
end CanonicalContinuum.Arithmetic
