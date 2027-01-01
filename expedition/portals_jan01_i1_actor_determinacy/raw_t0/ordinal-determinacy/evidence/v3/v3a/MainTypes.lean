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

namespace SignatureTests
open UniversalDet.Boundary hiding plus
open V3Main.Trace
local notation "Λ" => κ.toZFSet
local notation "V₂" => extension W H

example (m : ModelsZF D) (a : Boundary.AD D) :
    ¬ ∃ L ∈ D, L.IsOrdinal ∧ ∃ F ∈ D, IsFunc L (Cantor D) F ∧
      ∀ x ∈ Cantor D, ∃ i ∈ L, ev F i = x :=
  no_real_order m a

example (j : Integration.Joint Ω D K W) (a : Actual D W G) :
    CH W ∧ (∀ X ∈ W, X.IsOrdinal → ∀ A, IsPayoff W X A → OD W A → A ∈ D) :=
  ⟨actual_ch a j.plays, captured j (Unified.parameterGames j)⟩

example (j : Integration.Joint Ω D K W) :
    ¬ (∀ α : UniversalDet.Ord, α.toZFSet ∈ W →
      ∃ κ > α, Omega.Big W κ ∧ ¬ OmegaStrong W κ) :=
  (hod_failure j).2

example (j : Integration.Joint Ω D K W) (b : Omega.Big W κ) :
    Cutoffs.Measurable (HOD W) κ ∧
    (∀ S ∈ HOD W, ∀ T ∈ HOD W, StationaryOmega W κ S → StationaryOmega W κ T →
      ∃ α < κ, Omega.CofOmega W α ∧ α.toZFSet ∈ S ∩ T) ∧
    (¬ ∃ F, Splits W κ Ω₀ F) ∧ OmegaStrong W κ := by
  obtain ⟨_,u⟩ := j.construction.normal κ b
  obtain ⟨h,_,e,k⟩ := hod_at j.zfc b u
  exact ⟨h,fun _ i _ l p q => (e _ i _ l p q).2,k⟩

example (m : ModelsZFC W) (n : (W : Set Z).Countable) (i : Next W Ω₀ δ) (e : Next W δ ε)
    (g : Generic W (Binary.conditions W w₀ E₀) (reverse (Binary.conditions W w₀ E₀)) H) :
    (∃ A ∈ Collapse.reals V₂, A ∉ W) ∧
    (CH W → Canonical.ContinuumTwo V₂) ∧
    (UnboundedExtendibles W → UnboundedExtendibles V₂) :=
  let c : Bits.Cohen W δ ε H := ⟨m,n,i,e,g⟩
  ⟨c.new_real,c.two,c.large_cardinals⟩

example (j : Integration.Joint Ω D K W) (a : Actual D W G)
    (b : Bits.Cohen W δ ε H) (c : Chosen V₂ C) (h : Cutoffs.Measurable W κ)
    (u : OrdNormal W Λ U) (r : AtRank W Λ U x) :
    ∃ Y, U ∈ Y ∧ Expanded.Named.Defines D W Y ∧
      (NormalFamily W Λ Y ∧ ∃ F ∈ W, IsFunc (TA.powers W Λ) Y F ∧
        Bounds.Injects (TA.powers W Λ) Y F) ∧
      LargeFamily V₂ Λ (lifted W V₂ Λ Y) ∧
      LargeFamily C Λ (lifted V₂ C Λ (lifted W V₂ Λ Y)) ∧
      ∀ V ∈ Y, V ∩ TA.powers D Λ = U ∩ TA.powers D Λ ∧ AtRank W Λ V x ∧
        UniqueLift V₂ Λ V (plus V₂ Λ V) ∧
        UniqueLift C Λ (plus V₂ Λ V) (plus C Λ (plus V₂ Λ V)) ∧
        AtRank V₂ Λ (plus V₂ Λ V) x ∧ AtRank C Λ (plus C Λ (plus V₂ Λ V)) x ∧
        plus V₂ Λ V ∩ TA.powers (JI V₂) Λ = plus V₂ Λ U ∩ TA.powers (JI V₂) Λ ∧
        plus C Λ (plus V₂ Λ V) ∩ TA.powers (JI V₂) Λ = plus V₂ Λ U ∩ TA.powers (JI V₂) Λ :=
  (Trace.simultaneous j a b c h).2.2 U u x r

example (v : Standard.StructureVopenka Ω) :
    ∃ D K W, Integration.Joint Ω D K W ∧ Unified.ParameterGames D W ∧
    Unified.SequenceGames D W ∧ CH W ∧ Captured D W ∧
    ∃ δ ε H C, Bits.Cohen W δ ε H ∧
      let B := extension W H
      let J := JI B
      Canonical.ContinuumTwo B ∧ CH C ∧ J = JI C ∧ J ≠ D ∧
      PairProperties B C ∧ UnboundedExtendibles B ∧ UnboundedExtendibles C ∧
      (∀ X ∈ J, X.Nonempty → ∀ A, IsPayoff J X A → ∃ i, Wins B X A i ∧ Wins C X A i) ∧
      (∃ κ : UniversalDet.Ord, κ.toZFSet ∈ B ∧ κ.toZFSet ∈ C ∧ 0 < κ ∧
        ∃ A, IsPayoff B κ.toZFSet A ∧ OD B A ∧ ¬ WinnerIn B κ.toZFSet A ∧
          IsPayoff C κ.toZFSet A ∧ OD C A ∧ ¬ WinnerIn C κ.toZFSet A ∧ A ∉ J) ∧
      ∀ D' W', Five D' W' → W' ≠ B ∧ W' ≠ C := by
  obtain ⟨⟨D,K,W,j,p,s,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,apps⟩,_⟩ := V3Main.paper v
  obtain ⟨ch,_,_,_,_,_,h,_,_,⟨δ,ε,H,C,b,r,t⟩,_⟩ := apps
  have pp := r.properties
  exact ⟨D,K,W,j,p,s,ch,h,δ,ε,H,C,b,r.two,pp.ch,
    congrArg (fun x => x.carrier) pp.canonical.expanded,r.difference,
    pp,r.large,pp.unbounded,r.internal.2.2.2.2.2.2.1,r.escape,t⟩

end SignatureTests
end
end V3Main
