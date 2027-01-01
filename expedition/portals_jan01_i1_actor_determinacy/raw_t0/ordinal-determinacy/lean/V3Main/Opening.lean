import V3Main.CohenHered
namespace V3Main
noncomputable section
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Limit.Packing UniversalDet.MitchellChoice UniversalDet.Companion
open CanonicalContinuum CanonicalContinuum.Collapse CanonicalContinuum.Definition
variable {D W G M P R B C X A I J F S H K p q r x y z i j t k a b : Z}
variable {α β γ δ κ ε η : UniversalDet.Ord} {Ω : Cardinal.{0}}
local notation "Ω₀" => Ordinal.omega0

open UniversalDet.Measure UniversalDet.TA UniversalDet.Foundations UniversalDet.Foundations.Berkeley
open UniversalDet.Expanded UniversalDet.OrdinalDefinition V3Transfer
variable {U V L E T : Z}
local notation "w₀" => omegaZ
open CanonicalContinuum.Binary hiding base top add unused separate generic_split large small_against union_small compatible chain
open UniversalDet.Columns UniversalDet.Search.Code.Collapse CanonicalContinuum.Matrix
local notation "E₀" => ε.toZFSet
local notation "𝟚" => natZ 2
local notation "P₀" => CanonicalContinuum.Binary.conditions M w₀ E₀
local notation "R₀" => reverse P₀
local notation "V₁" => extension M G

open V3Invariant

open UniversalDet.MitchellChoice.Descent UniversalDet.Search.Code.Foundation
local notation "J₀" => V3Invariant.J B

open V3Reflection CanonicalContinuum.Labels
local notation "JI" => V3Invariant.J
local notation "II" => V3Invariant.I
local notation "e₀" => V3Invariant.Two

open UniversalDet.Revised UniversalDet.Revised.Games

theorem binary_contrast (j : Integration.Joint Ω D K W) :
    ¬ ChoiceIn D ∧
    (∀ X ∈ D, X.Nonempty → ∀ A, IsPayoff D X A →
      ∃ b, Weak.Can D X A b ∧ Wins W X A b) ∧
    (∀ A, IsPayoff D Games.bits A → WinnerIn D Games.bits A ∧ WinnerIn W Games.bits A) ∧
    (∀ A, IsPayoff W Games.bits A → OD W A → WinnerIn W Games.bits A) ∧
    (∃ A, IsPayoff W Games.bits A ∧ ¬ OD W A ∧ ¬ WinnerIn W Games.bits A ∧ A ∉ D) := by
  have f := Games.agreement j
  have o : ∀ A, IsPayoff W Games.bits A → OD W A → WinnerIn W Games.bits A :=
    j.determinate 2 (bits_mem j.zfc.1) (by exact zero_lt_two)
  have r : Games.bits.Nonempty := ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr
    (show (0 : UniversalDet.Ord) < 2 by exact zero_lt_two)⟩
  obtain ⟨A,h,p,y⟩ := f.2.2.2.2.2
  refine ⟨fun e => TailGame.ByChoice.incompatible ⟨j.zf,e⟩ j.ad,?_,?_,o,
    A,h,fun d => p (o _ h d),p,y⟩
  · intro X x n B a
    have t := (Unified.sequenceGames j).2.1 X x n B a
    rcases j.ta X x n B a with l|l
    · exact ⟨_,l,t _ l⟩
    exact ⟨_,l,t _ l⟩
  intro B b
  have t := j.groundGames _ (bits_mem j.zf) r B b
  refine ⟨?_,t⟩
  rcases t with h|h
  · exact Or.inl ((f.2.2.2.1 B .first).mp h)
  exact Or.inr ((f.2.2.2.1 B .second).mp h)

end
end V3Main
