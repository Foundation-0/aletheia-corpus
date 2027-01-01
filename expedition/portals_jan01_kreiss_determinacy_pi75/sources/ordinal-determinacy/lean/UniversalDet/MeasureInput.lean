import UniversalDet.SearchLedger
import UniversalDet.LimitPacking

/-!
# §8 only. The additional external hypotheses

Berkeley Inner Model Theory Group, *A canonical model of set theory*,
28 December 2026, pp. 15–16, Propositions 3.1 and 3.2.
https://math.berkeley.edu/~goldberg/Papers/CanonicalModel.pdf
SHA-256 17fd4321ed9e91a99fad8a692cd6fb0c8f9fd7fa44a46cde23b69def5b3a2a57

`Measures.absorb` uses Proposition 3.1 in W. The algebra C is the
internal powerset in J. Countable completeness refers to *all* lists
present in W. `Measures.enumerate` uses just the well-orderability in J
from Proposition 3.2, expressed as the inverse of the order-type map.
The measured set B in that clause uses J's own list quantifier.
No uniform definition of a well-ordering is required.

As in SearchLedger we specialize the manuscript's standing hypothesis
of a proper class of supercompact cardinals using a proper class of
extendibles. These are external premises for the optional identification
of the two carriers. No closure under arbitrary lists and no embedding
graph conclusions are assumed.
-/
namespace UniversalDet.Measure
noncomputable section
open ZFSet Search.Code

/-- The nontrivial inclusion in (8.2). -/
def OrdinalEquality (D J : Z) : Prop :=
  ∀ η : Ord, η.toZFSet ∈ D → ∀ A ∈ D, A ⊆ η.toZFSet → A ∈ J

def Algebra (J I C : Z) : Prop := ∀ A : Z, A ∈ C ↔ A ∈ J ∧ A ⊆ I

def meet (I : Z) (x : ℕ → Z) := I.sep (fun z => ∀ n, z ∈ x n)

/-- A countably complete ultrafilter on the algebra C of subsets of I.
The list code is an actual set of ordered pairs in the ambient model. -/
structure Ultra (V I C U : Z) : Prop where
  onAlgebra : U ⊆ C
  unit : I ∈ U
  proper : ∅ ∉ U
  upward : ∀ A ∈ U, ∀ B ∈ C, A ⊆ B → B ∈ U
  inter : ∀ A ∈ U, ∀ B ∈ U, A ∩ B ∈ U
  decides : ∀ A ∈ C, A ∈ U ∨ I \ A ∈ U
  complete : ∀ x : ℕ → Z, seqZ x ∈ V → (∀ n, x n ∈ U) → meet I x ∈ U

theorem Ultra.down {W J I C U : Z} (h : Ultra W I C U) (sub : J ⊆ W) :
    Ultra J I C U where
  onAlgebra := h.onAlgebra
  unit := h.unit
  proper := h.proper
  upward := h.upward
  inter := h.inter
  decides := h.decides
  complete := fun x hx => h.complete x (sub hx)

/-- Only the indicated individual absorption and ordinal enumeration.
The two versions of the completeness condition are kept distinct. -/
structure Measures (W J : Z) : Prop where
  absorb : ∀ η : Ord, η.toZFSet ∈ J → ∀ C ∈ J, Algebra J η.toZFSet C →
    ∀ U ∈ W, Ultra W η.toZFSet C U → U ∈ J
  enumerate : ∀ η : Ord, η.toZFSet ∈ J → ∀ C ∈ J, Algebra J η.toZFSet C →
    ∃ μ : Ord, μ.toZFSet ∈ J ∧ ∃ B ∈ J, ∃ F ∈ J,
      (∀ U : Z, U ∈ B ↔ U ∈ J ∧ Ultra J η.toZFSet C U) ∧
      Onto μ.toZFSet B F ∧ ∀ i k U : Z, pair i U ∈ F → pair k U ∈ F → i = k

def Literature (N : Z → Expanded) :=
  ∀ W : Z, ModelsZFC W → (W : Set Z).Countable → UnboundedExtendibles W →
    Measures W (N W).carrier

end
end UniversalDet.Measure
