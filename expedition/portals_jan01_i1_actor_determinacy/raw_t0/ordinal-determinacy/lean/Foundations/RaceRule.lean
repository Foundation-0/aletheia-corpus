import Foundations.RaceBoard

/-! Transfer exactly the part of the ranked game needed by a strategy.
One legal challenge suffices. With any admissible response the second
player has a letter, and every first-player letter works on that turn. -/
namespace UniversalDet.Foundations.Race
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion Successor Forcing
variable {M Q I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}
variable {σ τ π ρ φ ψ : Z → Z} {n : ℕ}
variable {α' β' : Type}
open Program Auxiliary

def Update (Q ω K B F p a v w x q b : Z) :=
  q ∈ B ∧ b ∈ a ∧ (∃ y ∈ Q, y = pair B q ∧ pair y b ∈ F) ∧
    ∃ z ∈ K, Record K v w x z ∧ Arena.Extend Q ω K p z q

def Down (Q ω K B F p a v w x : Z) :=
  ∃ q ∈ B, ∃ b ∈ a, Update Q ω K B F p a v w x q b

def Options (Q ω zero K X B F p a v : Z) :=
  ∀ w ∈ K, Response K v w →
    (∃ x ∈ X, Down Q ω K B F p a v w x) ∧
    ∀ n ∈ ω, IsFunc n K p → Weak.Own .first Q ω zero n →
      ∀ x ∈ X, Down Q ω K B F p a v w x

def Challenge (Q ω zero K X D R B F p a v : Z) :=
  v ∈ K ∧ (∃ t ∈ Q, t = pair zero zero ∧ ∃ U ∈ Q,
    IsRow K D t U ∧ Legal Q ω zero K X R U p v) ∧ Options Q ω zero K X B F p a v

def RankedRule (Q ω zero K X D R B F : Z) :=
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
  iterate 2 apply Expressible.bounded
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
  apply Expressible.impl (by firstOrder)
  apply Expressible.impl (by unfold Weak.Own Match.alt; simp only [Weak.Outcome]; firstOrder)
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
  apply options_code

theorem rule_code (o z k x d r b f : ι) :
    Expressible (fun M j => RankedRule M (j o) (j z) (j k) (j x) (j d) (j r) (j b) (j f)) := by
  unfold RankedRule
  apply Expressible.boundedAll
  apply Expressible.univ
  apply Expressible.impl (by firstOrder)
  apply Expressible.conj (by unfold Listing.OrdinalTest; firstOrder)
  apply Expressible.bounded
  apply challenge_code

end
end UniversalDet.Foundations.Race
