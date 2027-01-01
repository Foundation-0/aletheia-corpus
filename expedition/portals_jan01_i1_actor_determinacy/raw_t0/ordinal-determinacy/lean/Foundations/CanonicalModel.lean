import Foundations.SequenceClosure

/-! Derive the actual canonical-model interface from the representation
and ordinal and collapse comparisons. In particular the fixedness
of general ordinal sets in the hierarchy is a consequence. -/
namespace UniversalDet.Foundations.Berkeley
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor
variable {M A : Z} {δ : Ord} (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
    (unb : UnboundedSupercompacts M) (supply : Cross.Supply M)
    (sc : SupercompactIn M δ) (s : OrdinaryTower M δ) (r : RepresentsAll s)
    (ord : ∀ a ∈ M, a.IsOrdinal → Fixed s a) (cmp : Comparison s)
include m cnt unb supply sc s r ord cmp

theorem canonical_iff_inner (ha : OrdSet M A) :
    GHCode.Canonical M A ↔ A ∈ (N M).carrier := by
  refine ⟨canonical_mem m.1 ha.1,fun k => ?_⟩
  exact (Cross.canonical_iff m cnt unb supply sc s r ha).mpr
    (fixed_inner m cnt unb supply sc s r ord cmp ⟨k,ha.2⟩)

theorem algebra_at (η : Ord) :
    Measure.Algebra (N M).carrier η.toZFSet (sets M η.toZFSet) := by
  intro A
  rw [mem_sets]
  constructor
  · rintro ⟨⟨l,k⟩,c⟩
    exact ⟨canonical_mem m.1 k c,l⟩
  rintro ⟨h,l⟩
  exact ⟨⟨l,sub M h⟩,(canonical_iff_inner m cnt unb supply sc s r ord cmp
    ⟨sub M h,fun _ t => (isOrdinal_toZFSet _).mem (l t)⟩).mpr h⟩

theorem canonical_model : Canonical M N language where
  describes := describes m.1
  zf := model m cnt unb supply sc s r ord
  ordinals := fun _ => ordinals m.1
  closed := closed m (abundant m.1 unb supply) (large_sections m cnt unb supply sc s r ord)
    (algebra_at m cnt unb supply sc s r ord cmp) (surjection_at m cnt unb supply sc s r ord)
  surj := surjection_at m cnt unb supply sc s r ord
  parameter := by
    intro A h
    obtain ⟨T,k,_,d⟩ := parameter_at m cnt unb supply sc s r ord h
    exact ⟨T,k,formula,d⟩

end
end UniversalDet.Foundations.Berkeley
