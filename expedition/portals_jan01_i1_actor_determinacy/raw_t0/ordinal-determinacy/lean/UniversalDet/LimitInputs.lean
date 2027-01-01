import UniversalDet.LimitCofinal

/-!
# Inputs from the iteration to the bounded-rank argument

G is the actual generic at the cut with carrier A. These are properties
of this particular iteration, not general consequences of the set-order
forcing theorem or of the chain condition.
-/
namespace UniversalDet.Limit
open ZFSet Search.Code Forcing
noncomputable section

/-- Every bounded ground set is covered by an ordinal in the generic
extension. No bound on the covering ordinal is needed for choice. -/
def Columns (D G : Z) (b : Ord) : Prop :=
  ∀ L ∈ rankIn D b, L.Nonempty →
    ∃ i : Ord, i.toZFSet ∈ extension D G ∧
      ∃ f ∈ extension D G, Approx.Surjects i.toZFSet L f

/-- All subsets of one bounded ground set L appear at a single smaller
prefix. Neither uniformity in L nor agreement on all names is required. -/
def LocalSubsets (D G : Z) (b : Ord) : Prop :=
  ∀ L ∈ rankIn D b, ∃ B ∈ rankIn D b, ∃ T : Z, GroundOrder D B T ∧
    Generic D B T (G ∩ B) ∧
    ∀ X ∈ extension D G, X ⊆ L → X ∈ extension D (G ∩ B)

end
end UniversalDet.Limit
