import V3Main.Opening
import V3Main.Swap
import V3Main.Poset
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

def NoMeasures (W : Z) :=
  ∀ ⦃X⦄, Geology.Ground W X → ¬ ∃ α, Cutoffs.Measurable (II X ∅) α

def LowerBound (W : Z) :=
  ∀ ⦃X⦄, Geology.Ground W X → ∀ δ : UniversalDet.Ord, Boundary.OmegaOne X δ.toZFSet →
    ∀ α < δ, ¬ Cutoffs.Measurable (HOD (JI X)) α

theorem exact_remainder (j : Integration.Joint Ω D K W) : NoMeasures W ↔ LowerBound W := by
  constructor
  · intro Xs X x δ l
    have t := V3Invariant.on_pair j x
    exact (first_measurable_candidate t.model t.canonical_ta l).2.2.2.mp (Xs x)
  intro h X x
  have t := V3Invariant.on_pair j x
  obtain ⟨δ,d⟩ := t.model.first_exists
  exact (first_measurable_candidate t.model t.canonical_ta d).2.2.2.mpr (h x δ d)

theorem from_literature (j : Integration.Joint Ω D K W) (h : BeckerLowerBound) :
    NoMeasures W :=
  fun _ x => let t := V3Invariant.on_pair j x
             invariant_from_becker h t.model t.canonical_ta

def BinaryResult (D W : Z) :=
  ¬ ChoiceIn D ∧
  (∀ X ∈ D, X.Nonempty → ∀ A, IsPayoff D X A →
    ∃ b, Weak.Can D X A b ∧ Wins W X A b) ∧
  (∀ A, IsPayoff D Games.bits A → WinnerIn D Games.bits A ∧ WinnerIn W Games.bits A) ∧
  (∀ A, IsPayoff W Games.bits A → OD W A → WinnerIn W Games.bits A) ∧
  (∃ A, IsPayoff W Games.bits A ∧ ¬ OD W A ∧ ¬ WinnerIn W Games.bits A ∧ A ∉ D)

def CohenFacts (W : Z) (δ ε : UniversalDet.Ord) (H : Z) :=
  let P := Binary.conditions W w₀ ε.toZFSet
  let B := extension W H
  Binary.Chain W P (reverse P) δ ∧
  Size W P ε ∧ (∀ κ, CardinalIn W κ ↔ CardinalIn B κ) ∧
  graphOn P (Exchange.flip w₀ ε.toZFSet) ∈ W ∧
  (∀ p ∈ P, Exchange.flip w₀ ε.toZFSet p ∈ Exchange.Pos W ε.toZFSet w₀) ∧
  (∀ q ∈ Exchange.Pos W ε.toZFSet w₀, ∃! p, p ∈ P ∧ Exchange.flip w₀ ε.toZFSet p = q) ∧
  (∀ p ∈ P, ∀ q ∈ P, p ⊆ q ↔ Exchange.flip w₀ ε.toZFSet p ⊆ Exchange.flip w₀ ε.toZFSet q) ∧
  (∃ x ∈ Collapse.reals B, x ∉ W) ∧ Next B Ω₀ δ ∧
  ∀ A, IsPayoff (JI W) e₀ A →
    ∃! A', V3Invariant.Interprets W A B A' ∧
      Hered (Hod W A) δ.toZFSet = Hered (Hod B A') δ.toZFSet ∧
      ∃ η, Next (Hod W A) δ η ∧ Next (Hod B A') δ η

theorem cohen_facts (j : Integration.Joint Ω D K W) (a : Actual D W G)
    (b : Bits.Cohen W δ ε H) : CohenFacts W δ ε H := by
  have n := b.first
  have e := b.second
  have m := j.zfc
  have l := (n.above m.1 m.1.omega_mem).trans (e.above m.1 n.mem)
  obtain ⟨r,s,t,u⟩ := Exchange.isomorphism m e.mem l
  exact ⟨Bits.ccc m n e,poset_size m (e.initial m.1 n.mem) l,Bits.cardinals m b.ctl n b.generic,
    r,s,t,u,b.new_real,(Bits.continuum m j.countable n e b.generic (actual_ch a j.plays)).1,
    fun _ p => (cohen_hereditary j a b p).2.2⟩

def Further (D W : Z) :=
  BinaryResult D W ∧ (NoMeasures W ↔ LowerBound W) ∧
  ∀ δ ε H, Bits.Cohen W δ ε H → CohenFacts W δ ε H

theorem further (j : Integration.Joint Ω D K W) (a : Actual D W G) : Further D W :=
  ⟨binary_contrast j,exact_remainder j,fun _ _ _ b => cohen_facts j a b⟩

end
end V3Main
