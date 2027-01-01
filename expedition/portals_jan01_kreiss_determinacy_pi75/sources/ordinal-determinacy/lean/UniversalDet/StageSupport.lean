import UniversalDet.StageSpace

/-! Restriction and concatenation preserve every required support
bound, whether or not the final index is direct. -/
namespace UniversalDet.Stages
noncomputable section
open ZFSet Iteration Forcing
variable {M H I p q j L x : Z} {S : Series} {i b h : Ord}

theorem Fits.mono (f : Fits M S i p) (le : b ≤ i) (sub : q ⊆ p) : Fits M S b q := by
  intro h hh k
  obtain ⟨a,ha,t⟩ := f _ (hh.trans le) k
  exact ⟨a,ha,fun j hj ⟨_,e⟩ => t j hj ⟨_,sub e⟩⟩

theorem Fits.union (f : Fits M S i p) (g : Fits M S i q) : Fits M S i (p ∪ q) := by
  intro h hh k
  obtain ⟨a,ha,t⟩ := f _ hh k
  obtain ⟨b,hb,u⟩ := g _ hh k
  refine ⟨max a b,max_lt ha hb,?_⟩
  rintro j hj ⟨x,e⟩
  rcases mem_union.mp e with e|e
  · exact (t j hj ⟨x,e⟩).trans_le (le_max_left _ _)
  · exact (u j hj ⟨x,e⟩).trans_le (le_max_right _ _)

theorem Fits.extend (f : Fits M S b p) (a : Tidy b.toZFSet p) : Fits M S i p := by
  intro h _ k
  rcases le_or_gt h b with le|lt
  · exact f _ le k
  · exact ⟨b,lt,fun _ _ ⟨_,e⟩ => Ordinal.toZFSet_mem_toZFSet_iff.mp (a.index e)⟩

theorem take_sub : takeBelow I p ⊆ p := by
  unfold takeBelow filterPairs; exact sep_subset

theorem Condition.take (r : Condition M S i p) (c : Background M S i) (le : b ≤ i) :
    Condition M S b (takeBelow b.toZFSet p) := by
  refine ⟨take_mem c.model (c.ordinal le) r.mem,tidy_take,?_,r.fits.mono le take_sub⟩
  intro j hj
  rw [line_take (Ordinal.toZFSet_mem_toZFSet_iff.mpr hj)]
  exact r.rows _ (hj.trans_le le)

theorem Condition.extend (r : Condition M S b p) (c : Background M S i) (le : b ≤ i) :
    Condition M S i p := by
  refine ⟨r.mem,r.tidy.mono le,?_,r.fits.extend r.tidy⟩
  intro j hj
  rcases lt_or_ge j b with lt|ge
  · exact r.rows _ lt
  · rw [r.tidy.missing ge]
    exact Row.canonical_empty (c.ctx _ hj) (c.terms _ hj)

theorem empty (c : Background M S i) : Condition M S i ∅ := by
  refine ⟨c.model.empty,fun _ h => (notMem_empty _ h).elim,?_,?_⟩
  · intro j hj
    have e : line j.toZFSet ∅ = ∅ :=
      (show Tidy (0 : Ord).toZFSet ∅ from fun _ h => (notMem_empty _ h).elim).missing zero_le
    rw [e]
    exact Row.canonical_empty (c.ctx _ hj) (c.terms _ hj)
  · intro h _ k
    exact ⟨0,k.1.limit.pos,fun _ _ ⟨_,e⟩ => (notMem_empty _ e).elim⟩

def joinAt (b : Ord) (q p : Z) := q ∪ (p \ takeBelow b.toZFSet p)

theorem join_low (hj : h < b) : line h.toZFSet (joinAt b q p) = line h.toZFSet q := by
  ext x
  rw [in_line,in_line,joinAt,mem_union,mem_sdiff,take_pair]
  exact or_iff_left (fun k => k.2 ⟨k.1,Ordinal.toZFSet_mem_toZFSet_iff.mpr hj⟩)

theorem join_high (a : Tidy b.toZFSet q) (hj : b ≤ h) :
    line h.toZFSet (joinAt b q p) = line h.toZFSet p := by
  ext x
  rw [in_line,in_line,joinAt,mem_union,mem_sdiff,take_pair]
  have no := mt Ordinal.toZFSet_mem_toZFSet_iff.mp hj.not_gt
  exact ⟨fun e => (e.resolve_left (fun u => no (a.index u))).1,fun e =>
    .inr ⟨e,fun u => no u.2⟩⟩

theorem Tidy.join (a : Tidy b.toZFSet q) (u : Tidy i.toZFSet p) (le : b ≤ i) :
    Tidy i.toZFSet (joinAt b q p) := by
  intro z hz
  rcases mem_union.mp hz with v|v
  · exact a.mono le _ v
  · exact u _ (mem_sdiff.mp v).1

theorem join_take (a : Tidy b.toZFSet q) :
    takeBelow b.toZFSet (joinAt b q p) = q := by
  apply Tidy.ext tidy_take a
  intro j hj
  rw [line_take (Ordinal.toZFSet_mem_toZFSet_iff.mpr hj),join_low hj]

theorem Condition.join (r : Condition M S i p) (c : Background M S i) (le : b ≤ i)
    (a : Condition M S b q) : Condition M S i (joinAt b q p) := by
  refine ⟨c.model.un a.mem (c.model.difference r.mem (take_mem c.model (c.ordinal le) r.mem)),
    a.tidy.join r.tidy le,?_,?_⟩
  · intro j hj
    rcases lt_or_ge j b with lt|ge
    · rw [join_low lt]; exact a.rows _ lt
    · rw [join_high a.tidy ge]; exact r.rows _ hj
  · exact (a.fits.extend a.tidy).union (r.fits.mono le_rfl fun _ e => (mem_sdiff.mp e).1)

end
end UniversalDet.Stages
