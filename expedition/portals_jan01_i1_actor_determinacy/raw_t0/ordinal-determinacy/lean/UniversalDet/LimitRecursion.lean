import UniversalDet.LimitHistory

/-!
# Correctness of the internal history predicate

The earlier model M may have no set containing the desired sequence U.
First every internally valid history is correct by ordinal induction.
A second induction constructs at time t a history by Separation using
the single reachability formula for all earlier times. This proves
existence without choosing a sequence from outside M.
-/

namespace UniversalDet.Limit
noncomputable section
open ZFSet

/-- U is the proposed bounded sequence, only specified on [b,a].
R is its initial bound. -/
structure Recursion (M R : Z) (φ : Rule) (U : Ord → Z) (b a : Ord) : Prop where
  model : ModelsZF M
  bound : R ∈ M
  start : b.toZFSet ∈ M
  finish : a.toZFSet ∈ M
  small : ∀ t, b ≤ t → t ≤ a → U t ⊆ R
  rule : ∀ t, b ≤ t → t ≤ a → ∀ x ∈ R,
    (x ∈ U t ↔ ∀ i < t, b ≤ i → x ∈ U i ∧ Holds (U i) φ (fun _ => x))

def Matches (R : Z) (U : Ord → Z) (b : Ord) (G : Z) (t : Ord) : Prop :=
  ∀ i < t, b ≤ i → ∀ x ∈ R, pair i.toZFSet x ∈ G ↔ x ∈ U i

namespace Recursion

variable {M R G : Z} {φ : Rule} {U : Ord → Z} {b a t i : Ord}
  (c : Recursion M R φ U b a)
include c

theorem time_in (ht : t ≤ a) : t.toZFSet ∈ M := by
  rcases ht.eq_or_lt with rfl | h
  · exact c.finish
  · exact c.model.trans _ c.finish (Ordinal.toZFSet_mem_toZFSet_iff.mpr h)

theorem slice_eq (ht : t ≤ a) (matchG : Matches R U b G t)
    (hi : i < t) (hb : b ≤ i) :
    R.sep (fun y => pair i.toZFSet y ∈ G) = U i := by
  ext y
  rw [mem_sep]
  exact ⟨fun hy => (matchG i hi hb y hy.1).mp hy.2,
    fun hy => have hr := c.small i hb (hi.le.trans ht) hy
              ⟨hr, (matchG i hi hb y hr).mpr hy⟩⟩

theorem next_iff (ht : t ≤ a) (hb : b ≤ t) (hg : G ∈ M)
    (matchG : Matches R U b G t) {x : Z} (hx : x ∈ R) :
    Next φ M R b.toZFSet G t.toZFSet x ↔ x ∈ U t := by
  rw [c.rule t hb ht x hx]
  constructor
  · intro hn i hi hbi
    have ti := Ordinal.toZFSet_mem_toZFSet_iff.mpr hi
    have bi : i.toZFSet ∉ b.toZFSet :=
      fun h => (not_lt.mpr hbi) (Ordinal.toZFSet_mem_toZFSet_iff.mp h)
    obtain ⟨V, hv, hV, hxv, hp⟩ := hn i.toZFSet ti bi
    have eq : V = U i := by
      rw [← c.slice_eq ht matchG hi hbi]
      ext y
      rw [mem_sep]
      exact ⟨fun hy => (hV y (c.model.trans _ hv hy)).mp hy,
        fun hy => (hV y (c.model.trans _ c.bound hy.1)).mpr hy⟩
    exact eq ▸ (show x ∈ V ∧ Holds V φ (fun _ => x) from ⟨hxv, hp⟩)
  · intro hn j hj hbj
    obtain ⟨i, hi, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hj
    have hbi : b ≤ i := not_lt.mp fun h => hbj (Ordinal.toZFSet_mem_toZFSet_iff.mpr h)
    have he := c.slice_eq ht matchG hi hbi
    have hu : U i ∈ M := he ▸ slice_mem c.model c.bound hg (c.time_in (hi.le.trans ht))
    refine ⟨U i, hu, ?_, hn i hi hbi⟩
    intro y _
    rw [← he, mem_sep]

/-- Any valid history in M agrees with U on its whole stated domain. -/
theorem sound (ht : t ≤ a) (hg : G ∈ M)
    (valid : Valid φ M R b.toZFSet G t.toZFSet) : Matches R U b G t := by
  intro j hj
  induction j using WellFounded.induction (wellFounded_lt : WellFounded ((· < ·) : Ord → Ord → Prop)) with
  | h j ih =>
    intro hbj x hx
    have htj := Ordinal.toZFSet_mem_toZFSet_iff.mpr hj
    have hnb : j.toZFSet ∉ b.toZFSet :=
      fun h => (not_lt.mpr hbj) (Ordinal.toZFSet_mem_toZFSet_iff.mp h)
    have smaller : Matches R U b G j := fun i hi => ih i hi (hi.trans hj)
    exact (valid _ htj hnb x hx).trans (c.next_iff (hj.le.trans ht) hbj hg smaller hx)

/-- Conversely a correct restriction is a valid history. -/
theorem valid_of_matches (ht : t ≤ a) (hg : G ∈ M) (mg : Matches R U b G t) :
    Valid φ M R b.toZFSet G t.toZFSet := by
  intro j hj hbj x hx
  obtain ⟨i, hi, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hj
  have hbi : b ≤ i := not_lt.mp fun h => hbj (Ordinal.toZFSet_mem_toZFSet_iff.mpr h)
  have smaller : Matches R U b G i := fun k hk => mg k (hk.trans hi)
  exact (mg i hi hbi x hx).trans (c.next_iff (hi.le.trans ht) hbi hg smaller hx).symm

/-- Existence and uniqueness of the values of the recurrence, by a single
internal Separation at each external induction step. -/
theorem reach_iff (t : Ord) (ht : t ≤ a) (hb : b ≤ t) :
    ∀ x ∈ R, Reach φ M R b.toZFSet t.toZFSet x ↔ x ∈ U t := by
  induction t using WellFounded.induction (wellFounded_lt : WellFounded ((· < ·) : Ord → Ord → Prop)) with
  | h t ih =>
    intro x hx
    constructor
    · rintro ⟨g, hg, valid, hn⟩
      exact (c.next_iff ht hb hg (c.sound ht hg valid) hx).mp hn
    · intro hx'
      let g := history φ M R b.toZFSet t.toZFSet
      have hg : g ∈ M := history_mem φ c.model c.bound c.start (c.time_in ht)
      have mg : Matches R U b g t := by
        intro i hi hbi y hy
        have him := Ordinal.toZFSet_mem_toZFSet_iff.mpr hi
        exact (history_entry φ him hy).trans (ih i hi (hi.le.trans ht) hbi y hy)
      exact ⟨g, hg, c.valid_of_matches ht hg mg, (c.next_iff ht hb hg mg hx).mpr hx'⟩

theorem value_mem (ht : t ≤ a) (hb : b ≤ t) : U t ∈ M := by
  have he : R.sep (Reach φ M R b.toZFSet t.toZFSet) = U t := by
    ext x
    rw [mem_sep]
    exact ⟨fun h => (c.reach_iff t ht hb x h.1).mp h.2,
      fun h => ⟨c.small t hb ht h, (c.reach_iff t ht hb x (c.small t hb ht h)).mpr h⟩⟩
  rw [← he]
  exact reachable_mem φ c.model c.bound c.start (c.time_in ht)

end Recursion
end
end UniversalDet.Limit
