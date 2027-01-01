import V3Main.Combined
import V3Main.Row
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

namespace FinalTests
open UniversalDet.TA.Square
variable {Y : Z}
example (c : Context D I Y M) (s : Realizes I M U a)
    (hf : F ∈ M) (f : Family D I F) (r : R ∈ M) (v : pair a T ∈ F) :
    major D I F R ∈ M ∧ major D I F R ∈ powers D I ∧
    (major D I F R ∈ U ↔ I.sep (fun y => pair a y ∈ R) ∈ T) :=
  row_answer c s hf f r v

example (m : ModelsZFC M) (e : CardinalIn M ε) (h : Ω₀ < ε) :
    Size M (Binary.conditions M omegaZ ε.toZFSet) ε := poset_size m e h

example (j : Integration.Joint Ω D K W) :
    (∀ ⦃X⦄, Geology.Ground W X → ¬ ∃ κ, Cutoffs.Measurable (V3Invariant.I X ∅) κ) ↔
    (∀ ⦃X⦄, Geology.Ground W X → ∀ δ : UniversalDet.Ord, Boundary.OmegaOne X δ.toZFSet →
      ∀ κ < δ, ¬ Cutoffs.Measurable (HOD (V3Invariant.J X)) κ) := exact_remainder j

example (j : Integration.Joint Ω D K W) :
    BeckerLowerBound → ∀ ⦃X⦄, Geology.Ground W X → ¬ ∃ κ, Cutoffs.Measurable (V3Invariant.I X ∅) κ :=
  from_literature j

example (j : Integration.Joint Ω D K W) (a : Actual D W G) :
    BinaryResult D W ∧ (NoMeasures W ↔ LowerBound W) ∧
      ∀ δ ε H, Bits.Cohen W δ ε H → CohenFacts W δ ε H := further j a

example (v : Standard.StructureVopenka Ω) :
    ∃ D K W, Integration.Joint Ω D K W ∧
      ∃ G, Actual D W G ∧ Applications D W ∧
        BinaryResult D W ∧ (NoMeasures W ↔ LowerBound W) ∧
          ∀ δ ε H, Bits.Cohen W δ ε H → CohenFacts W δ ε H := by
  obtain ⟨D,K,W,j,all⟩ := (combined v).1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,G,a,_,_,h,u⟩ := all
  exact ⟨D,K,W,j,G,a,h,u⟩
end FinalTests
end
end V3Main
