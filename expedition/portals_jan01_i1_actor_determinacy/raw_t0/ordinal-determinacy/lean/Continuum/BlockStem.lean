import Continuum.BlockPoint
import UniversalDet.StageSupport

/- Adapted from UniversalDet.StageStem for mixed row types. -/
namespace CanonicalContinuum.Flat.Block.Layer
noncomputable section
open UniversalDet UniversalDet.Iteration UniversalDet.Forcing UniversalDet.Search.Code ZFSet
open UniversalDet.Stages (Series Data Table Background Fits Cut Tidy Over over_iff Limits
  limits_code limits_iff line in_line line_mem Fiber fiber_iff tidy_code tidy_take line_take
  twice terms entries entries_mem take_sub joinAt join_low join_high join_take)
local notation "Ord" => UniversalDet.Ord
variable {M H P R p q : Z} {S : Series} {i j k : Ord}
    {d : Layer M S i H P R} {v u : d.Labels} {a b : d.Point}

theorem Represents.take (h : d.Represents k p v) (le : j ≤ k) (hi : k ≤ i) :
    d.Represents j (takeBelow j.toZFSet p) v := by
  have r := h.1
  have h' := take_mem d.model (d.ordinal (le.trans hi)) r.mem
  refine ⟨⟨h',tidy_take,?_,r.fits.mono le take_sub⟩,?_⟩
  · intro b hb
    rw [line_take (Ordinal.toZFSet_mem_toZFSet_iff.mpr hb)]
    exact r.rows _ (hb.trans_le le)
  · intro b hb
    rw [← h.2 _ (hb.trans_le le)]
    ext e
    change _ ∈ line b.toZFSet (takeBelow j.toZFSet p) ↔ _ ∈ line b.toZFSet p
    rw [line_take (Ordinal.toZFSet_mem_toZFSet_iff.mpr hb)]

theorem Point.read (a : d.Point) : d.Represents i a.code (d.decode a.code) :=
  ⟨a.cond.raw,fun _ _ => rfl⟩

theorem Point.output (a : d.Point) : d.Output i (d.decode a.code) a :=
  ⟨a.cond.tidy,a.code,a.read,fun _ l => (a.cond.fixed d.toBackground l).symm⟩

theorem Native.output (h : d.Native k v) (hi : k ≤ i) : d.Output k v (d.stem k v) := by
  obtain ⟨_,r⟩ := h
  obtain ⟨a,s⟩ := r.output hi
  rw [s.stem_eq hi]
  exact s

theorem Output.line_eq (h : d.Output k v a) (r : d.Represents k p v) (hi : k ≤ i)
    (lt : j < k) : line j.toZFSet a.code = normAt (S j) M (line j.toZFSet p) := by
  obtain ⟨_,_,t,w⟩ := h
  obtain rfl := t.unique r hi
  exact w j lt

theorem Output.initial (h : d.Output k v a) (le : j ≤ k) (hi : k ≤ i) :
    (d.stem j v).code = takeBelow j.toZFSet a.code := by
  obtain ⟨_,p,r,w⟩ := h
  have hj := le.trans hi
  have y := a.cond.take d.toBackground hj
  let b : d.Point := ⟨_,(d.ident.carrier _).mpr (y.extend d.toBackground hj)⟩
  have z : d.Output j v b := by
    refine ⟨y.tidy,_,r.take le hi,?_⟩
    intro l hl
    change line l.toZFSet (takeBelow j.toZFSet a.code) =
      normAt (S l) M (line l.toZFSet (takeBelow j.toZFSet p))
    rw [line_take (Ordinal.toZFSet_mem_toZFSet_iff.mpr hl),
      line_take (Ordinal.toZFSet_mem_toZFSet_iff.mpr hl)]
    exact w l (hl.trans_le le)
  rw [z.stem_eq hj]

theorem Point.project (a : d.Point) (le : k ≤ i) :
    (d.stem k (d.decode a.code)).code = takeBelow k.toZFSet a.code :=
  a.output.initial le le_rfl

theorem Point.earlier (a : d.Point) (l : k < i) :
    d.stem k (d.decode a.code) = a ↔ a.code ∈ (S k).P := by
  constructor
  · intro eq
    have h := d.projects a.cond l
    rwa [← a.project l.le,eq] at h
  · intro h
    exact Point.inj ((a.project l.le).trans (((d.prev k l).carrier _).mp h).tidy.fixed)

theorem Point.le_iff (a b : d.Point) : a ≤ b ↔ Strong M S i a.code b.code :=
  (d.ident.rel a.code b.code).trans ((and_iff_right a.mem).trans (and_iff_right b.mem))

theorem Point.le_proj (a b : d.Point) (le : k ≤ i) :
    a ≤ d.stem k (d.decode b.code) ↔ Strong M S k a.code b.code := by
  rw [Point.le_iff,b.project le,through_cut le]

theorem Point.mono (le : j ≤ k) (hi : k ≤ i) (h : a ≤ d.stem j (d.decode b.code)) :
    d.stem k (d.decode a.code) ≤ d.stem j (d.decode b.code) := by
  have hj := le.trans hi
  rw [Point.le_proj _ _ hj] at h ⊢
  rw [a.project hi]
  intro u hu
  have x := hu.trans_le le
  rw [twice x.le,line_take (Ordinal.toZFSet_mem_toZFSet_iff.mpr x)]
  exact h u hu

end
end CanonicalContinuum.Flat.Block.Layer
