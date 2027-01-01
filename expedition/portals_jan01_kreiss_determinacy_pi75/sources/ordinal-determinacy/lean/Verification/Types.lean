import Verification.PriorTypes
import Strengthening.Result
import Integration.Release

/-! Independent signature tests, including the enlarged support and every gap. -/
open UniversalDet UniversalDet.Foundations UniversalDet.Search.Code
open UniversalDet.Construction UniversalDet.Forcing UniversalDet.Measure
open UniversalDet.TA UniversalDet.Search.Code.Small
open UniversalDet.Integration UniversalDet.Boundary ZFSet

example : ∀ D, ModelsZF D → AD D → ∀ L ∈ D, L.IsOrdinal → ∀ F ∈ D,
    IsFunc L (powers D (Cantor D)) F → (∀ i ∈ L, Meager D (ev F i)) →
      ¬ ∀ x ∈ Cantor D, ∃ i ∈ L, x ∈ ev F i :=
  Stronger.Category.union

example : ∀ D, ModelsZF D → AD D → ∀ A ∈ powers D (Cantor D), ¬ Meager D A →
    ∃ n ∈ omegaZ, ∀ z ∈ Cantor D, (∀ i ∈ n, i ∉ z) →
      ∃ x ∈ A, ∃ y ∈ A, ∀ i ∈ omegaZ, i ∈ z ↔ ¬ (i ∈ x ↔ i ∈ y) :=
  Stronger.Category.difference

example : ∀ D, ModelsZF D → AD D → ∀ A ∈ powers D (degrees D),
    A ∈ martin D ∨ degrees D \ A ∈ martin D :=
  Stronger.Cone.proved

example : ∀ {D : Z}, ModelsZF D → AD D →
    IsMeasure D (degrees D) (martin D) ∧
    (∀ I U, Wellorderable D I → IsMeasure D I U →
      Criterion D I U (Cantor D) (degrees D) (martin D) ∧
      (∀ V, FineMeasure D (Cantor D) V →
        Criterion D I U (Cantor D) (CountableIn D (Cantor D)) V ∧
        (Boundary.Square D I (degrees D) U (martin D) ↔
          Boundary.Square D I (CountableIn D (Cantor D)) U V))) ∧
      ∃ K, Theta D K ∧ ∀ I ∈ K, ∀ U, IsMeasure D I U → ¬ Principal D I U →
        ¬ Boundary.Square D I (degrees D) U (martin D) ∧
        ¬ ProductTest D I (degrees D) U (martin D) ∧
        ∀ V, FineMeasure D (Cantor D) V →
          ¬ Boundary.Square D I (CountableIn D (Cantor D)) U V :=
  @UniversalDet.Stronger.martin_part

example {D I J U V : Z} : Criterion D I U (Cantor D) J V ↔
    (Boundary.Square D I J U V ↔ ProductTest D I J U V) ∧
    (ProductTest D I J U V ↔ ClosedUnder D I U (Cantor D)) ∧
    (ClosedUnder D I U (Cantor D) ↔ AllCommute D I U (Cantor D)) ∧
    (AllCommute D I U (Cantor D) ↔ AllCompare D I U (Cantor D)) ∧
    (AllCompare D I U (Cantor D) ↔ Boundary.Square D I J U V) := Iff.rfl

example : ∀ {D : Z}, ModelsZF D → DC D → Weak.Universal D →
    ∃ K, OmegaOne D K ∧ ∃ U,
      U = (powers D K).sep (fun A => AE (quasi D K) fun s => ⋃₀ (s ∩ K) ∈ A) ∧
      IsMeasure D K U ∧ ¬ Principal D K U ∧
      let J := CountableIn D (Cantor D)
      let V := quasi D (Cantor D)
      let S := K ∪ J
      let A := enlargeTo D S U
      let B := enlargeTo D S V
      FineMeasure D (Cantor D) V ∧ ¬ Boundary.Square D K J U V ∧
        ¬ ProductTest D K J U V ∧ ImageOf D (Cantor D) S ∧ S ∈ D ∧
        IsMeasure D S A ∧ IsMeasure D S B ∧ ¬ ProductTest D S S A B ∧ ¬ Boundary.Square D S S A B :=
  @UniversalDet.Stronger.example_on_reals

example {D K W : Z} {Ω : Cardinal.{0}} {δ : Ord} (r : Joint Ω D K W)
    (d : ExtendibleIn W δ) (small : ∃ κ < δ, ExtendibleIn W κ) :
    TA.Application.Inaccessible W δ ∧
    (∀ σ ∈ W, σ ⊆ D → (∃ β < δ, ∃ t ∈ W, Approx.Surjects (rankIn W β) σ t) →
      ∃ τ ∈ D, (∃ β < δ, ∃ t ∈ D, Approx.Surjects (rankIn D β) τ t) ∧ σ ⊆ τ) ∧
    (∀ A ∈ W, A ⊆ D → (∀ σ ∈ D, Approx.SmallIn D δ σ → A ∩ σ ∈ D) → A ∈ D) ∧
    (∀ η > δ, ExtendibleIn W η → ExtendibleIn D η) ∧
    (∀ α : Ord, α.toZFSet ∈ D → ∃ κ > α, ExtendibleIn D κ) :=
  Stronger.transfer_at r d small

example : ∀ Ω : Cardinal.{0}, Vopenka Ω → ∃ D K W,
    Joint Ω D K W ∧ Unified.ParameterGames D W ∧ Unified.SequenceGames D W ∧
    MartinPart D ∧ Stronger.ExampleOnReals D ∧
    (¬ ∀ X ∈ D, ImageOf D (Cantor D) X → ∀ U V, IsMeasure D X U → IsMeasure D X V →
      Boundary.Square D X X U V) ∧ UnboundedExtendibles D ∧
    ∃ δ, ExtendibleIn W δ ∧ TA.Application.Inaccessible W δ ∧
      TA.Application.Cover W D δ ∧ Approx.Property W D δ ∧
      ∀ η > δ, ExtendibleIn W η → ExtendibleIn D η :=
  @UniversalDet.Stronger.paper

example (Ω : Cardinal.{0}) (v : Vopenka Ω) :
    ∃ D K W, D = (Berkeley.N W).carrier ∧
      Joint Ω D K W ∧ Unified.ParameterGames D W ∧ Unified.SequenceGames D W ∧
      ModelsZFC W ∧ UnboundedExtendibles W ∧ UniversalOD W ∧
      ModelsZF D ∧ DC D ∧ Weak.Universal D ∧ AD D ∧ Core D ∧ MartinPart D ∧
      Stronger.ExampleOnReals D ∧ ¬ RealUA D ∧ UnboundedExtendibles D := by
  obtain ⟨D,K,W,r,a,b,c,t,u,l,_⟩ := Stronger.paper v
  exact ⟨D,K,W,r.identity,r,a,b,r.zfc,r.exteriorLarge,r.determinate,r.zf,r.dc,r.ta,
    r.ad,r.comparisons,c,t,u,l⟩

/- Compare original expressions after removing precisely the listed binders.
Indices count implicit parameters, starting at zero. No re-elaboration
or definitional reduction is used during this comparison. -/
open Lean in
private def stripPremises (xs : List Nat) (i : Nat) (e : Expr) : Except String Expr :=
  match e with
  | .forallE n d b bi => do
    let rest ← stripPremises xs (i+1) b
    if xs.contains i then
      if rest.hasLooseBVar 0 then throw "dependent premise"
      return rest.lowerLooseBVars 1 1
    else return .forallE n d rest bi
  | _ => do
    if xs.any (· ≥ i) then throw "missing binder"
    return e

open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  for (a,b,xs) in [
      (``Integration.martin_part, ``Stronger.martin_part, [3,4,5]),
      (``Boundary.fine_criterion, ``Stronger.fine_criterion, [4,5]),
      (``Integration.fine_failure, ``Stronger.fine_failure, [4,5]),
      (``Integration.projection, ``Stronger.club, [3,4,5]),
      (``Integration.relative, ``Stronger.relative, [6,7,8]),
      (``Integration.Joint.transfer, ``Stronger.transfer, [5,6]),
      (``Integration.with_extendibles, ``Stronger.with_extendibles, [2,3,4,5])] do
    let some (.thmInfo old) := env.checked.get.find? a | throwError "missing {a}"
    let some (.thmInfo now) := env.checked.get.find? b | throwError "missing {b}"
    let .ok expected := stripPremises xs 0 old.type | throwError "cannot strip {xs} from {a}"
    unless now.type == expected && now.levelParams == old.levelParams do
      throwError "signature mismatch {b} expected {expected}, got {now.type}"
    logInfo m!"MATCH {b} from {a} removing {xs}"
  for (name,arity) in [(``Stronger.paper,2),(``Stronger.with_extendibles,2),
      (``Stronger.martin_part,3),(``Stronger.fine_failure,4),(``Stronger.example_on_reals,4),
      (``Stronger.on_pair,5),(``Stronger.transfer_at,8),(``Stronger.Cover.proved,8),
      (``Stronger.Transfer.proved,11)] do
    let some (.thmInfo th) := env.checked.get.find? name | throwError "missing {name}"
    unless th.type.getForallArity == arity do throwError "extra or missing binder in {name}"
    logInfo m!"ARITY {name} {arity}"
