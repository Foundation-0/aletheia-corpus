import Intrinsic.Reindex
import Intrinsic.TraceTarget

/-! Decode the measure captured at a single ordinal above the selected
first point. The decoded family and every reflected test are internal. -/
namespace UniversalDet.Intrinsic
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing
variable {D I J U V X Y A B F G H P Q E i t x y z : Z}

namespace Reverse
variable {L Z₀ p d M W K T f a r : Z}


theorem zero_mem (o : L.IsOrdinal) (ne : L.Nonempty) : (∅ : Z) ∈ L := by
  obtain ⟨x,h⟩ := ne
  obtain ⟨y,hy,k⟩ := ZFSet.mem_wf.has_min {z | z ∈ L} ⟨x,h⟩
  have e : y = ∅ := by
    ext z
    exact ⟨fun l => (k z (o.mem_trans l hy) l).elim,fun l => (notMem_empty _ l).elim⟩
  exact e ▸ hy

theorem read_point (m : ModelsZF D) (hw : W ∈ D) (w : Hull M W)
    (hj : J ∈ M) (hl : measures D L ∈ M) (hg : G ∈ M) (hd : d ∈ M)
    (hu : U ∈ M) (mu : IsMeasure D L U) (box : powers D (prod J (measures D L)) ∈ M)
    (idx : Index (measures D L) G d)
    (b : Hull B X) (db : d ∈ B) (ht : T ∈ B) (meas : IsMeasure D L T)
    (ctl : ∀ z ∈ B, z ∈ G → ∃ f ∈ M, IsFunc J G f ∧ pair t z ∈ f)
    (tj : t ∈ J) :
    ∃ F ∈ M, Family D J L F ∧ ev F t = T := by
  have tL := measures_iff.mpr meas
  have code := entry idx.fn tL
  have inB := b.entry db ht (isFunc_iff.mp idx.fn).2.1 code
  obtain ⟨f,hf,fn,e⟩ := ctl _ inB (value idx.fn tL)
  have old := w.decode_mem m (m.trans _ hw) hj hl hg hd hf hu box
  have q := idx.decode_fn (I := J) (isFunc_iff.mp fn).2.1 (measures_iff.mpr mu)
  have val := decode_value (U := U) tj tL
    (show Reads G d f t T from ⟨_,value idx.fn tL,e,code⟩)
  exact ⟨_,old,⟨m.trans _ hw (w.sub old),q⟩,ev_eq (isFunc_iff.mp q).2.1 val⟩

theorem local_test (b : Hull B X) (table : sections J L p A ∈ B)
    (ax : A ∈ X) (inc : M ∩ X ⊆ B) (tj : t ∈ J) (tb : t ∈ B)
    (hit : ∀ E ∈ M, E ∈ A → (E ∈ H ↔ pair (ev p a) t ∈ E))
    (tests : ∀ E ∈ M, E ∈ powers D J → (E ∈ V ↔ t ∈ E))
    (cap : Realizes L B T a) (atT : ev F t = T)
    (inside : ∀ E ∈ M, E ∈ A → event J L p F E ∈ M ∧ event J L p F E ∈ powers D J) :
    ∀ E ∈ M, E ∈ A → (E ∈ H ↔ event J L p F E ∈ V) := by
  intro E em ea
  have eb := inc (mem_inter.mpr ⟨em,b.trans _ ax ea⟩)
  have cut := section_in b table eb ea tb tj
  obtain ⟨z,k⟩ := inside E em ea
  rw [hit E em ea,tests _ z k,event,mem_sep,and_iff_right tj,atT,
    ← cap.2 _ cut sep_subset,sectionAt,mem_sep,and_iff_right cap.1]

end Reverse

end
end UniversalDet.Intrinsic
