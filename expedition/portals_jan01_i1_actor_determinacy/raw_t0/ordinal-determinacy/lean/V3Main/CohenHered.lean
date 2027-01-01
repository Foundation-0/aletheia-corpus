import V3Main.Paper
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

theorem cohen_hereditary (j : Integration.Joint Ω D K W) (a : Actual D W G)
    (b : Bits.Cohen W δ ε H) (p : IsPayoff (JI W) e₀ A) :
    (∃ x ∈ Collapse.reals (extension W H), x ∉ W) ∧
    Next (extension W H) Ω₀ δ ∧
    ∃! A', Interprets W A (extension W H) A' ∧
      Hered (Hod W A) δ.toZFSet = Hered (Hod (extension W H) A') δ.toZFSet ∧
      ∃ η, Next (Hod W A) δ η ∧ Next (Hod (extension W H) A') δ η := by
  have t := V3Invariant.on_pair j (Validation.self j.zfc)
  have e := b.ground
  have m := e.zfc
  have u := (Bits.continuum b.model b.count b.first b.second b.generic
    (actual_ch a j.plays)).1
  obtain ⟨⟨A',h,o⟩,_⟩ := t.interprets p e
  have s := (t.first p (V3Invariant.FiniteSupport.first j.zfc.1 b.first)).2.2.2.2.2
  exact ⟨b.new_real,u,A',⟨h,s e h (V3Invariant.FiniteSupport.first m.1 u)⟩,fun _ l => o _ l.1⟩

end
end V3Main
