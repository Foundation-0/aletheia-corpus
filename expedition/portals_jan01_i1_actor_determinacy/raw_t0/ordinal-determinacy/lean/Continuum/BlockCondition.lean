import Continuum.LabelNormal
import UniversalDet.StageSupport

/- Adapted from UniversalDet.StageRows, StageSpace and StageSupport for mixed row types. -/
namespace CanonicalContinuum.Flat.Block
noncomputable section
open UniversalDet UniversalDet.Iteration UniversalDet.Forcing UniversalDet.Search.Code ZFSet
open UniversalDet.Stages (Series Data Table Background Fits Cut Tidy Over over_iff Limits
  limits_code limits_iff line in_line line_mem Fiber fiber_iff tidy_code tidy_take line_take
  twice terms entries entries_mem take_sub joinAt join_low join_high join_take)
local notation "Ord" => UniversalDet.Ord
variable {M H I p q j L x P : Z} {S : Series} {i b h : Ord} {α : Type}

def inOrder (d : Data) (M L : Z) :=
  Label.Canonical M d.P d.R d.γ.toZFSet d.δ.toZFSet d.U L

structure Condition (M : Z) (S : Series) (i : Ord) (p : Z) : Prop where
  mem : p ∈ M
  tidy : Tidy i.toZFSet p
  rows : ∀ j < i, inOrder (S j) M (line j.toZFSet p)
  fits : Fits M S i p

def ConditionTest (M H I p : Z) :=
  Tidy I p ∧ Limits M H I p ∧ ∀ j ∈ I, Over M H j fun P R K D U =>
    ∃ L ∈ M, Fiber M j p L ∧ Label.Canonical M P R K D U L

theorem condition_code (h i p : α) :
    Expressible (fun W v => ConditionTest W (v h) (v i) (v p)) := by
  unfold ConditionTest
  apply Expressible.conj
  · apply tidy_code
  apply Expressible.conj
  · apply limits_code
  apply Expressible.boundedAll
  openStage
  apply Expressible.bound
  apply Expressible.conj
  · unfold Fiber; firstOrder
  · apply Label.canonical_code

theorem condition_iff (c : Background M S i) (t : Table M S i H) (hp : p ∈ M) :
    ConditionTest M H i.toZFSet p ↔ Condition M S i p := by
  rw [ConditionTest,limits_iff c t hp]
  constructor
  · rintro ⟨a,f,k⟩
    refine ⟨hp,a,?_,f⟩
    intro j hj
    obtain ⟨L,hl,e,r⟩ := (over_iff c t hj _).mp (k _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr hj))
    rwa [(fiber_iff c.model hp hl).mp e] at r
  · intro h
    refine ⟨h.tidy,h.fits,?_⟩
    intro j hj
    obtain ⟨k,l,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hj
    have a := line_mem c.model (c.ordinal l.le) hp
    exact (over_iff c t l _).mpr ⟨_,a,(fiber_iff c.model hp a).mpr rfl,h.rows _ l⟩
theorem Condition.bound (r : Condition M S i p) (m : ModelsZF M) (t : Table M S i H) :
    p ⊆ prod i.toZFSet (entries M H) := by
  intro z hz
  obtain ⟨j,hj,w,rfl⟩ := r.tidy _ hz
  obtain ⟨b,hb,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hj
  exact pair_mem_prod.mpr ⟨hj,t.contains m hb (r.rows b hb).1 (in_line.mpr hz)⟩

def carrier (M H I : Z) :=
  ((prod I (entries M H)).powerset ∩ M).sep (ConditionTest M H I)

def CarrierTest (M H I P : Z) := ∀ p ∈ M, p ∈ P ↔ ConditionTest M H I p

theorem carrier_code (h i p : α) :
    Expressible (fun W v => CarrierTest W (v h) (v i) (v p)) := by
  unfold CarrierTest
  apply Expressible.univ
  apply Expressible.iff
  · apply Expressible.member
  · apply condition_code

theorem carrier_mem (c : Background M S i) (t : Table M S i H) : carrier M H i.toZFSet ∈ M :=
  (condition_code (some 0) (some 1) none).sep c.model
    (c.model.power _ (c.model.product c.height (entries_mem c.model t)))
      ![H,i.toZFSet] (by intro j; fin_cases j; exact t.mem; exact c.height)

theorem in_carrier (c : Background M S i) (t : Table M S i H) :
    p ∈ carrier M H i.toZFSet ↔ Condition M S i p := by
  rw [carrier,mem_sep,mem_inter,mem_powerset]
  exact ⟨fun h => (condition_iff c t h.1.2).mp h.2,fun h =>
    ⟨⟨h.bound c.model t,h.mem⟩,(condition_iff c t h.mem).mpr h⟩⟩

theorem carrier_iff (c : Background M S i) (t : Table M S i H) (hp : P ∈ M) :
    CarrierTest M H i.toZFSet P ↔ ∀ p, p ∈ P ↔ Condition M S i p := by
  constructor
  · intro k p
    exact ⟨fun h => let u := c.model.trans _ hp h
                    (condition_iff c t u).mp ((k _ u).mp h),
      fun h => (k _ h.mem).mpr ((condition_iff c t h.mem).mpr h)⟩
  · exact fun k p h => (k p).trans (condition_iff c t h).symm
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
    exact Label.canonical_empty (c.ctx _ hj) (c.terms _ hj)

theorem empty (c : Background M S i) : Condition M S i ∅ := by
  refine ⟨c.model.empty,fun _ h => (notMem_empty _ h).elim,?_,?_⟩
  · intro j hj
    have e : line j.toZFSet ∅ = ∅ :=
      (show Tidy (0 : Ord).toZFSet ∅ from fun _ h => (notMem_empty _ h).elim).missing zero_le
    rw [e]
    exact Label.canonical_empty (c.ctx _ hj) (c.terms _ hj)
  · intro h _ k
    exact ⟨0,k.1.limit.pos,fun _ _ ⟨_,e⟩ => (notMem_empty _ e).elim⟩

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
end CanonicalContinuum.Flat.Block
