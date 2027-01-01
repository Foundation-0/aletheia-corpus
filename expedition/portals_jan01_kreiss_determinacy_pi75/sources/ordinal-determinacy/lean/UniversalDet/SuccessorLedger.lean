import UniversalDet.SuccessorInverse

/-!
# External inputs for comparison alone

The manuscript input is Berkeley Inner Model Theory Group, *A canonical
model of set theory*, 28 December 2026, as identified in SearchLedger.
These are premises, not checked proofs of the quoted theorems.

* The hidden support in Theorem 2.15 has cardinality below δ, not
  necessarily rank below δ. An ordinal enumeration witnesses that fact.
  We use just representation, dropping hereditary canonicity. The
  ordinal τ bounding the range of one set-sized function is unrestricted.
  The seed equation is the one in Definition 2.12.
* Theorems 2.3(2), 2.7, 2.13 and 2.25 give the forward preservation
  of the images of canonical ordinal sets, and the implication from
  constant image in a small extension to old membership. Here the
  independent image may first be chosen in the exterior. The elementary
  intersection argument in OrdinaryTower.common_old recovers it inside.
* Theorems 2.13 and 2.28 give preservation of representation, only for
  supports and ordinal codomains of rank below δ. The value may be
  above δ. Bounded ordinal codomain is obtained separately by reindexing.
* In the specialization below the base has unbounded extendibles.
  The usual implications to supercompactness and inaccessibility and
  preservation of supercompactness by small forcing are external as in
  SearchLedger. The set orders have a top and are literally countably
  closed, a special case of countably distributive proper forcing.
  The carrier and relation are both in the rank below δ.
* An OrdinaryTower has the standard meaning in SearchOrdinary. We
  quantify existentially over these systems. No result for arbitrary
  collections of elementary maps satisfying only the seed clauses
  is attributed to the manuscript.

There is no assumption here about two restorations, shared sets,
stationarity preservation, choice of common heights, or a descent.
-/
namespace UniversalDet.Successor
noncomputable section
open ZFSet Search.Code Search.Code.Small Forcing
variable {M V D Y X P R g t S : Z} {δ : Ord} {N : Z → Expanded}

def RepresentsAll (s : OrdinaryTower M δ) :=
  ∀ ξ : Ord, ξ.toZFSet ∈ M →
    ∃ X ∈ M, ∃ η < δ, ∃ e ∈ M, Onto η.toZFSet X e ∧
    ∃ τ : Ord, τ.toZFSet ∈ M ∧ ∃ f ∈ M,
      IsFunc (CountableIn M X) τ.toZFSet f ∧ Represents s X f ξ.toZFSet

def Fixed (s : OrdinaryTower M δ) (S : Z) :=
  ∀ k l, (s.images k).map S = (s.images l).map S

structure Persists (s : OrdinaryTower M δ) (u : OrdinaryTower V δ)
    (N : Z → Expanded) : Prop where
  image : ∀ S, OrdSet (N M).carrier S → ∀ k l,
    (u.images k).map S = (s.images l).map S
  descent : ∀ S, OrdSet V S → (∃ T ∈ V, ∀ k, (u.images k).map S = T) → S ∈ M
  rep : ∀ X ∈ M, X.rank < δ → ∀ Y ∈ M, Y.IsOrdinal → Y.rank < δ →
    ∀ f ∈ M, IsFunc (CountableIn M X) Y f →
    ∀ ξ : Ord, ξ.toZFSet ∈ M → Represents s X f ξ.toZFSet → Represents u X f ξ.toZFSet

structure CanonicalAt (s : OrdinaryTower M δ) (N : Z → Expanded) : Prop where
  reps : RepresentsAll s
  fixed : ∀ S, OrdSet (N M).carrier S → Fixed s S
  small : ∀ P R t g, Base M P R → IsTop P R t → LiteralClosed M P R →
    max P.rank R.rank < δ → Generic M P R g →
      ∃ u : OrdinaryTower (extension M g) δ, Persists s u N

def ComparisonInput (M : Z) (N : Z → Expanded) :=
  ∀ δ, ExtendibleIn M δ → ∃ s : OrdinaryTower M δ, CanonicalAt s N

theorem towers_of_small (large : UnboundedExtendibles M) (paper : ComparisonInput M N)
    (b : Base M P R) (ht : IsTop P R t) (cl : LiteralClosed M P R)
    (gen : Generic M P R g) : Towers (extension M g) := by
  intro a ha
  have m := b.model
  have high : (max a (max P.rank R.rank)).toZFSet ∈ M := by
    rcases le_total a (max P.rank R.rank) with l|l
    · rw [max_eq_right l]
      rcases le_total P.rank R.rank with h|h
      · rw [max_eq_right h]
        exact m.rankOrdinal b.order.order
      rw [max_eq_left h]
      exact m.rankOrdinal b.order.conditions
    rw [max_eq_left l]
    exact old_ordinal b ha
  obtain ⟨δ,lt,ext⟩ := large _ high
  obtain ⟨v,d⟩ := paper _ ext
  obtain ⟨l,h⟩ := max_lt_iff.mp lt
  obtain ⟨u,_⟩ := d.small _ _ _ _ b ht cl h gen
  exact ⟨δ,l,⟨u⟩⟩

end
end UniversalDet.Successor
