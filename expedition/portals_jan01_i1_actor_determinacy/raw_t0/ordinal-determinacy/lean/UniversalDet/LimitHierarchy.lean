import UniversalDet.TransitiveBound
import UniversalDet.Tagged

/-!
# Internal rank hierarchy, with first-order definition

For a transitive ZF model M and ordinal i in M, the actual restricted
rank V_i ∩ M is in M. A witness for the defining formula consists of
the graph of the earlier ranks. Replacement collects the graph entries
and the internal power sets, separately.
-/

namespace UniversalDet.Limit.Hierarchy
open ZFSet
noncomputable section

def Row (M G i x : Z) : Prop :=
  ∀ y ∈ M, y ∈ x ↔ ∃ j ∈ i, ∃ z ∈ M, pair j z ∈ G ∧ ∀ w ∈ y, w ∈ z

def History (M G i : Z) : Prop :=
  ∀ j ∈ i, ∃ z ∈ M, pair j z ∈ G ∧ Row M G j z ∧
    ∀ w ∈ M, pair j w ∈ G → w = z

def Value (M i x : Z) : Prop :=
  ∃ G ∈ M, History M G i ∧ Row M G i x

def Entry (M i p : Z) : Prop :=
  ∃ x ∈ M, Value M i x ∧ p = pair i x

def Power (M i u : Z) : Prop :=
  ∃ x ∈ M, Value M i x ∧ ∀ y ∈ M, y ∈ u ↔ ∀ w ∈ y, w ∈ x

variable {α : Type} {M G x y : Z} {i : Ord}

theorem code_row (g i x : α) :
    Expressible (fun W v => Row W (v g) (v i) (v x)) := by
  unfold Row
  firstOrder

theorem code_history (g i : α) :
    Expressible (fun W v => History W (v g) (v i)) := by
  unfold History
  apply Expressible.boundedAll
  apply Expressible.bound
  apply Expressible.conj
  · firstOrder
  apply Expressible.conj
  · apply code_row
  · firstOrder

theorem code_value (i x : α) :
    Expressible (fun W v => Value W (v i) (v x)) := by
  unfold Value
  apply Expressible.bound
  apply Expressible.conj
  · apply code_history
  · apply code_row

theorem code_entry (i p : α) :
    Expressible (fun W v => Entry W (v i) (v p)) := by
  unfold Entry
  apply Expressible.bound
  apply Expressible.conj
  · apply code_value
  · firstOrder

theorem code_power (i u : α) :
    Expressible (fun W v => Power W (v i) (v u)) := by
  unfold Power
  apply Expressible.bound
  apply Expressible.conj
  · apply code_value
  · firstOrder

/-- The graph can be arbitrary outside the earlier ordinals.
Only the restriction on M-values affects Row. -/
def Correct (M G : Z) (i : Ord) : Prop :=
  ∀ j < i, rankIn M j ∈ M ∧ ∀ z ∈ M, pair j.toZFSet z ∈ G ↔ z = rankIn M j

theorem subset_rank (m : M.IsTransitive) (hy : y ∈ M) :
    (∀ w ∈ y, w ∈ rankIn M i) ↔ y.rank ≤ i := by
  rw [rank_le_iff]
  exact ⟨fun h w hw => (rankIn_iff.mp (h _ hw)).2,
    fun h _ hw => rankIn_iff.mpr ⟨m _ hy hw, h hw⟩⟩

theorem row_iff (m : M.IsTransitive) (h : Correct M G i) (hx : x ∈ M) :
    Row M G i.toZFSet x ↔ x = rankIn M i := by
  have aux (y : Z) (hy : y ∈ M) :
      (∃ j ∈ i.toZFSet, ∃ z ∈ M, pair j z ∈ G ∧ ∀ w ∈ y, w ∈ z) ↔ y ∈ rankIn M i := by
    rw [rankIn_iff, and_iff_right hy]
    constructor
    · rintro ⟨j,hj,z,hz,hp,hsub⟩
      obtain ⟨k,hk,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hj
      obtain rfl := ((h k hk).2 z hz).mp hp
      exact ((subset_rank m hy).mp hsub).trans_lt hk
    · intro lt
      obtain ⟨hr,e⟩ := h y.rank lt
      exact ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr lt,_,hr,(e _ hr).mpr rfl,
        (subset_rank m hy).mpr le_rfl⟩
  constructor
  · intro r
    ext y
    constructor
    · intro hy
      have ym := m _ hx hy
      exact (aux y ym).mp ((r y ym).mp hy)
    · intro hy
      have ym := (rankIn_iff.mp hy).1
      exact (r y ym).mpr ((aux y ym).mpr hy)
  · rintro rfl y hy
    exact (aux y hy).symm

theorem correct (m : M.IsTransitive) (h : History M G i.toZFSet) :
    Correct M G i := by
  intro j hj
  induction j using WellFounded.induction (wellFounded_lt : WellFounded ((· < ·) : Ord → Ord → Prop)) with
  | h j ih =>
    obtain ⟨z,hz,hp,row,uniq⟩ := h _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr hj)
    have prev : Correct M G j := fun k hk => ih k hk (hk.trans hj)
    obtain rfl := (row_iff m prev hz).mp row
    exact ⟨hz, fun w hw => ⟨uniq w hw, fun e => e.symm ▸ hp⟩⟩

theorem value_eq (m : M.IsTransitive) (hx : x ∈ M) (h : Value M i.toZFSet x) :
    x = rankIn M i := by
  obtain ⟨_,_,hist,row⟩ := h
  exact (row_iff m (correct m hist) hx).mp row

theorem history (m : M.IsTransitive) (h : Correct M G i) : History M G i.toZFSet := by
  intro j hj
  obtain ⟨k,hk,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hj
  obtain ⟨hr,e⟩ := h k hk
  have prev : Correct M G k := fun j hj => h _ (hj.trans hk)
  exact ⟨_,hr,(e _ hr).mpr rfl,(row_iff m prev hr).mpr rfl,fun w hw => (e w hw).mp⟩

end
end UniversalDet.Limit.Hierarchy
