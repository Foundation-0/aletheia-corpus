import Unified.Result

/-! Test the signatures independently of the construction proofs.
The model, the ordinary ordinal payoffs and the unrestricted comparison
failure are specified here without an input concerning any tower or game. -/
open UniversalDet UniversalDet.Foundations UniversalDet.Search.Code
open UniversalDet.Construction UniversalDet.Forcing UniversalDet.Measure
open UniversalDet.TA UniversalDet.Search.Code.Small
open UniversalDet.Integration UniversalDet.Boundary ZFSet

example : ∀ Ω : Cardinal.{0}, Vopenka Ω → ∃ D K W,
    Joint Ω D K W ∧ Unified.ParameterGames D W ∧ Unified.SequenceGames D W :=
  @Unified.paper

example : ∀ Ω : Cardinal.{0}, Vopenka Ω → ∃ D K W, Joint Ω D K W :=
  @Unified.joint

example : ∀ Ω : Cardinal.{0}, Vopenka Ω → ∃ D K W, Joint Ω D K W ∧ Limit.Basis D :=
  @Unified.jointWithBasis

example : ∀ Ω : Cardinal.{0}, Vopenka Ω →
    ∃ D K W, D = (Berkeley.N W).carrier ∧ Global D K W ∧
      (W : Set Z).Countable ∧ W.IsTransitive ∧ ModelsZFC W ∧
      (∀ α : Ord, α.toZFSet ∈ W → ∃ κ > α, ExtendibleIn W κ) ∧
      (∀ lam : Ord, lam.toZFSet ∈ W → 0 < lam →
        ∀ A, IsPayoff W lam.toZFSet A → OD W A →
          (worldGames W lam.toZFSet).Determined (fun x => playZ x ∈ A)) ∧
      AllGroundGames D W ∧ HOD.Every W ∧ Bound.Uniform D W ∧ Bound.AllOrdinalPairs W ∧
      (D : Set Z).Countable ∧ D.IsTransitive ∧ ModelsZF D ∧ DC D ∧ Weak.Universal D ∧
      TA.Application.Inner W D ∧ OldPlays D W ∧
      (∀ X ∈ D, CountableIn W X = CountableIn D X) ∧ TA.Exterior.AllTests W ∧
      Core D ∧ TA.UA D ∧
      (∀ I ∈ D, I.IsOrdinal → ∀ U V, IsMeasure D I U → IsMeasure D I V →
        Boundary.Square D I I U V) ∧
      (∃ A, ClassTower D A) ∧ ¬ ArbitraryUA D ∧ Joint Ω D K W :=
  @Unified.canonical

example : ∀ Ω : Cardinal.{0}, Vopenka Ω →
    ∃ W D : Z, D = (Berkeley.N W).carrier ∧ UniversalOD W ∧
      (∀ I J U V : Z, I.IsOrdinal → J.IsOrdinal → IsMeasure D I U → IsMeasure D J V →
        ∃ (N : Type 1) (R : N → N → Prop) (r : Raw D I U) (s : Raw D J V)
          (a : Upper R r) (b : Upper R s),
          ∀ (x : Z) (h : x ∈ D), a.arrow (Unary.ground h) = b.arrow (Unary.ground h)) ∧
      (∃ S ∈ D, ∃ A B, IsMeasure D S A ∧ IsMeasure D S B ∧
        ¬ ProductTest D S S A B ∧ ¬ Boundary.Square D S S A B) := by
  intro Ω v
  obtain ⟨D,_,W,r⟩ := Unified.joint v
  obtain ⟨_,_,ord,_,_,_,_,_,_,_,_,counter,_⟩ := r.comparisons
  exact ⟨W,D,r.identity,r.determinate,ord,counter⟩

example : ∀ {Ω : Cardinal.{0}} {D K W : Z}, Joint Ω D K W →
    ∀ X ∈ D, X.Nonempty → ∀ A, IsPayoff W X A →
      ∀ (n : ℕ) (φ : Form (Option (Fin n))) (v : Fin n → Z), (∀ i, v i ∈ D) →
        (∀ x ∈ W, Holds W φ (bindVar x v) ↔ x = A) →
        A ∈ D ∧ (worldGames W X).Determined (fun x => playZ x ∈ A) :=
  @Unified.parameterGames

example : ∀ {Ω : Cardinal.{0}} {D K W : Z}, Joint Ω D K W →
    ∀ s : ℕ → Z, seqZ s ∈ W → (∀ n, s n ∈ D) → seqZ s ∈ D :=
  @Unified.lists

example : ∀ {Ω : Cardinal.{0}} {D K W : Z}, Joint Ω D K W →
    (∀ s : ℕ → Z, seqZ s ∈ W → (∀ n, s n ∈ D) → seqZ s ∈ D) ∧
    (∀ X ∈ D, X.Nonempty → ∀ A, IsPayoff D X A →
      ∀ b, Weak.Can D X A b → Companion.Wins W X A b) ∧
    ∀ lam : Ord, lam.toZFSet ∈ W → 0 < lam → ∀ A, IsPayoff W lam.toZFSet A →
      ∀ s : ℕ → Z, seqZ s ∈ W → (∀ j, s j ∈ W ∧ (s j).IsOrdinal) →
      ∀ (n : ℕ) (φ : Form (Option (Fin n))) (v : Fin n → Z), (∀ i, v i ∈ W) →
        (∀ i, (v i).IsOrdinal ∨ v i = seqZ s) →
        (∀ x ∈ W, Holds W φ (bindVar x v) ↔ x = A) →
          A ∈ D ∧ (worldGames W lam.toZFSet).Determined (fun x => playZ x ∈ A) :=
  @Unified.sequenceGames

/- Compare the actual checked kernel types after dropping exactly the
two extraneous universal hypotheses of the prior implication. -/
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  for (a,b) in [(``Integration.joint,``Unified.joint),
                (``Integration.canonical,``Unified.canonical)] do
    let some (.thmInfo old) := env.checked.get.find? a | throwError "missing {a}"
    let some (.thmInfo tgt) := env.checked.get.find? b | throwError "missing {b}"
    let .forallE n ty (.forallE v vo (.forallE _ _ (.forallE _ _ c _) _) vi) ni :=
      old.type | throwError "unexpected binder structure for {a}"
    if c.hasLooseBVar 0 || c.hasLooseBVar 1 then
      throwError "conclusion of {a} depends on the removed premises"
    let expected := Expr.forallE n ty (.forallE v vo (c.lowerLooseBVars 2 2) vi) ni
    unless tgt.type == expected do
      throwError "type of {b} differs from {a} after removing inputs"
    logInfo m!"{b} matches {a} with exactly two premises removed"
