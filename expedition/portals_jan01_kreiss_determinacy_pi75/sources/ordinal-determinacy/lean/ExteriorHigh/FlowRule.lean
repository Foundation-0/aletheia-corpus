import ExteriorHigh.Exterior

/-! The continuations in this variant of Foundations.Race are total in the visible letter. The ordinal is a fixed completeness bound. There is no decreasing rank in the rule. -/
namespace UniversalDet.ExteriorHigh.Flow
noncomputable section
open Foundations ZFSet Search.Code Search.Code.Small Iteration Order Preserve
open Foundations.Tower Foundations.Stretch Companion Successor Forcing
open Foundations.Program Foundations.Auxiliary
open Foundations.Race (Deck Ready Frame Bid Stream Can Landing Landed Answer Answered Past Stored
  State Linked Request Motion FromParent Route Round map_root search_child stay reply shift query
  length_eq common below init)
variable {M P X Y Z' : Z} {α β κ δ η ζ : Ord} {ι : Type} {n : ℕ}
variable {j k : Z → Z} {Λ Γ : Type 1}

def Update (Q ω K B F p a v w x q b : Z) :=
  q ∈ B ∧ b = a ∧ (∃ y ∈ Q, y = pair B q ∧ pair y b ∈ F) ∧
    ∃ z ∈ K, Record K v w x z ∧ Arena.Extend Q ω K p z q

def Down (Q ω K B F p a v w x : Z) :=
  ∃ q ∈ B, ∃ b ∈ Q, Update Q ω K B F p a v w x q b

def Options (Q ω _zero K X B F p a v : Z) :=
  ∀ w ∈ K, Response K v w →
    (∃ x ∈ X, Down Q ω K B F p a v w x) ∧
    ∀ x ∈ X, Down Q ω K B F p a v w x

def Challenge (Q ω zero K X D R B F p a v : Z) :=
  v ∈ K ∧ (∃ t ∈ Q, t = pair zero zero ∧ ∃ U ∈ Q,
    IsRow K D t U ∧ Legal Q ω zero K X R U p v) ∧
    (∀ i ∈ ω, ∀ k ∈ ω, ∀ I ∈ K, ∀ A ∈ K, ∀ d ∈ K, d = pair I A → Tag K i k d v → a ∈ I) ∧
    Options Q ω zero K X B F p a v

def Rule (Q ω zero K X D R B F : Z) :=
  ∀ p ∈ B, ∀ a ∈ Q, (∃ y ∈ Q, y = pair B p ∧ pair y a ∈ F) →
    Listing.OrdinalTest a ∧ ∃ v ∈ K, Challenge Q ω zero K X D R B F p a v

theorem update_code (o k d f p a v w x q b : ι) :
    Expressible (fun M r => Update M (r o) (r k) (r d) (r f)
      (r p) (r a) (r v) (r w) (r x) (r q) (r b)) := by
  unfold Update Auxiliary.Record Arena.Extend Succ
  firstOrder

theorem down_code (o k d f p a v w x : ι) :
    Expressible (fun M r => Down M (r o) (r k) (r d) (r f) (r p) (r a) (r v) (r w) (r x)) := by
  unfold Down
  apply Expressible.bounded
  apply Expressible.bound
  apply update_code

theorem options_code (o z k x d f p a v : ι) :
    Expressible (fun M r => Options M (r o) (r z) (r k) (r x) (r d) (r f)
      (r p) (r a) (r v)) := by
  unfold Options
  apply Expressible.boundedAll
  apply Expressible.impl (by unfold Response; firstOrder)
  apply Expressible.conj
  · apply Expressible.bounded
    apply down_code
  apply Expressible.boundedAll
  apply down_code

theorem challenge_code (o z k x d r b f p a v : ι) :
    Expressible (fun M j => Challenge M (j o) (j z) (j k) (j x) (j d) (j r)
      (j b) (j f) (j p) (j a) (j v)) := by
  unfold Challenge
  apply Expressible.conj (by firstOrder)
  apply Expressible.conj
  · apply Expressible.bound
    apply Expressible.conj (by firstOrder)
    apply Expressible.bound
    apply Expressible.conj (by unfold IsRow; firstOrder)
    apply legal_code
  apply Expressible.conj (by unfold Auxiliary.Tag; firstOrder)
  apply options_code

theorem rule_code (o z k x d r b f : ι) :
    Expressible (fun M j => Rule M (j o) (j z) (j k) (j x) (j d) (j r) (j b) (j f)) := by
  unfold Rule
  apply Expressible.boundedAll
  apply Expressible.univ
  apply Expressible.impl (by firstOrder)
  apply Expressible.conj (by unfold Listing.OrdinalTest; firstOrder)
  apply Expressible.bounded
  apply challenge_code

end
end UniversalDet.ExteriorHigh.Flow
