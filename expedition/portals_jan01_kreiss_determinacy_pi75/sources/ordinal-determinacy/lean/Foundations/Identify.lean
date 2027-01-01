import Foundations.Detection
import Foundations.Section
import UniversalDet.MeasureInput

/-! Relating the internal algebra and the canonical subsets, and
extracting independence of the ordinal maps from comparison data. -/
namespace UniversalDet.Foundations.Berkeley
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor
variable {M S : Z} {δ η : Ord} {s : OrdinaryTower M δ}

theorem ordinal_fixed (m : ModelsZF M) (h : CanonicalAt s N) (hs : S ∈ M)
    (o : S.IsOrdinal) : Fixed s S :=
  h.fixed S ⟨ordinals m hs o,fun _ k => o.mem k⟩

theorem ordinal_set_iff (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
    (unb : UnboundedSupercompacts M) (sc : SupercompactIn M δ)
    (h : CanonicalAt s N) (hs : OrdSet M S) :
    S ∈ (N M).carrier ↔ GHCode.Canonical M S := by
  constructor
  · intro k
    have t := GHCode.height_of_fixed s m cnt (sc.2.1.limit m.1 sc.1.le) sc.2.1.1 h.reps
      hs.1 (h.fixed _ ⟨k,hs.2⟩)
    exact ⟨fun _ a => Search.Code.Listing.ordinal_iff.mpr (hs.2 _ a),
      _,sc.2.1.1,CardinalCode.complete m.1 unb sc,t⟩
  exact canonical_mem m.1 hs.1

theorem algebra (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
    (unb : UnboundedSupercompacts M) (sc : SupercompactIn M δ) (h : CanonicalAt s N)
    (η : Ord) : Measure.Algebra (N M).carrier η.toZFSet (sets M η.toZFSet) := by
  intro A
  rw [mem_sets]
  constructor
  · rintro ⟨⟨u,k⟩,t⟩
    exact ⟨canonical_mem m.1 k t,u⟩
  rintro ⟨k,u⟩
  have km := sub M k
  exact ⟨⟨u,km⟩,(ordinal_set_iff m cnt unb sc h
    ⟨km,fun _ l => (isOrdinal_toZFSet _).mem (u l)⟩).mp k⟩

theorem alphabet (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
    (large : UnboundedExtendibles M) (c : ComparisonInput M N) (hi : η.toZFSet ∈ M) :
    Alphabet (N M).carrier (sets M η.toZFSet) := by
  obtain ⟨δ,_,d⟩ := large _ hi
  obtain ⟨_,h⟩ := c δ d
  exact ⟨η,ordinals m.1 hi (isOrdinal_toZFSet _),
    algebra m cnt (unbounded_supercompacts m.1 large) (supercompact_of_extendible m.1 d) h η⟩

end
end UniversalDet.Foundations.Berkeley
