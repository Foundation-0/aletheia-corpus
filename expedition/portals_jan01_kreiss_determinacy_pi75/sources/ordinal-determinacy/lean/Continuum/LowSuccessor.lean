import Continuum.LowChain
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

open CanonicalContinuum.Coding (Short PowerBound small_ordinal)
variable {o : Omega.Big M ε} {r₀ : PowerBound M ε}
local notation "C₀" => ε.toZFSet

theorem after (m : ModelsZFC M) (n : Next M τ γ) (t : τ.toZFSet ∈ M)
    (i : Ω₀ ≤ τ) (o : Omega.Big M ε) (l : γ < ε) : Ready M γ ε :=
  (Rows.after m.1 t i (Coding.history m t) n).ready m.1 o.card.1 l

include w

theorem literal : LiteralClosed M P₀ R₀ := by
  intro f m l
  have q : ∀ i j : ℕ, i ≤ j → (f i).val ⊆ (f j).val := by
    intro i j o
    induction o with
    | refl => exact fun _ v => v
    | step u ih => exact fun _ v => (reverse_mem.mp (l _)).2.2 (ih v)
  have d : Descends omegaZ P₀ R₀ (playZ f) := by
    intro i _ j k x s y t p r
    obtain ⟨a,u⟩ := mem_range.mp p
    obtain ⟨b,v⟩ := mem_range.mp r
    obtain ⟨rfl,rfl⟩ := pair_inj.mp u
    obtain ⟨rfl,rfl⟩ := pair_inj.mp v
    exact reverse_mem.mpr ⟨s,t,q _ _ (natZ_lt.mp k).le⟩
  obtain ⟨x,h,u⟩ := closed w w.infinite _ le_rfl _ m (play_isFunc f) d
  exact ⟨x,h,fun n => u _ (natZ_in_omega n) _ (f n).property (mem_range.mpr ⟨n,rfl⟩)⟩

variable (m : ModelsZFC M) (cnt : (M : Set Z).Countable) (gen : Forcing.Generic M (conditions M γ.toZFSet ε.toZFSet) (reverse (conditions M γ.toZFSet ε.toZFSet)) G)
include m gen

theorem lists (i : Ω₀ ≤ τ) (l : τ < γ) : ListsFrom M V₁ τ :=
  ⟨m.1,(base w).zfc gen m.2,(base w).ground gen,low m.1 w.row l,i,fun _ => old w gen l⟩

include cnt

theorem shared : Shared M V₁ :=
  step m cnt (base w).order (top w) (literal w) gen

theorem successor (o : Omega.Big M ε) (r : PowerBound M ε) :
    Next V₁ γ ε ∧ Omega.Big V₁ ε := by
  have a : ChainCondition.Control M P₀ R₀ ε :=
    ⟨base w,cnt,w.height,Ordinal.omega0_pos.trans o.uncountable,
      Coding.history m w.height,chain w m o r⟩
  have h : Rows.Level M ε := ⟨o.uncountable,o.card,o.reg,fun _ l => Coding.history m (o.low m.1 l)⟩
  have k := a.cardinal le_rfl h gen
  exact ⟨⟨k.1,fun j => j.contra ((base w).zf gen) k w.below,fun _ => covers w gen⟩,
    ⟨k,o.uncountable,a.regular le_rfl h gen⟩⟩

end
end CanonicalContinuum.Low
