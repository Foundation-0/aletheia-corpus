import Continuum.BlockRaw
import UniversalDet.StageSupport

/- Adapted from UniversalDet.StagePoint for mixed row types. -/
namespace CanonicalContinuum.Flat.Block
noncomputable section
open UniversalDet UniversalDet.Iteration UniversalDet.Forcing UniversalDet.Search.Code ZFSet
open UniversalDet.Stages (Series Data Table Background Fits Cut Tidy Over over_iff Limits
  limits_code limits_iff line in_line line_mem Fiber fiber_iff tidy_code tidy_take line_take
  twice terms entries entries_mem take_sub joinAt join_low join_high join_take)
local notation "Ord" => UniversalDet.Ord
variable {M H P R p q : Z} {S : Series} {i j k : Ord}

structure Layer (M : Z) (S : Series) (i : Ord) (H P R : Z) : Prop extends Prior M S i where
  tab : Table M S i H
  ident : Identifies M S i P R
  carrier : P ∈ M
  relation : R ∈ M

namespace Layer

theorem build (c : Prior M S i) (t : Table M S i H) :
    Layer M S i H (Block.carrier M H i.toZFSet)
      (Block.relation M H i.toZFSet (Block.carrier M H i.toZFSet)) :=
  ⟨c,t,actual c t,carrier_mem c.toBackground t,
    relation_mem c.model t.mem c.height (carrier_mem c.toBackground t)⟩

variable (d : Layer M S i H P R)

include d in
theorem base : Base M P R := d.ident.base d.toPrior d.carrier d.relation

structure Point (_d : Layer M S i H P R) where
  code : Z
  mem : code ∈ P

instance : Preorder d.Point where
  le a b := relates R a.code b.code
  le_refl a := d.base.reflexive a.mem
  le_trans _ _ _ := d.base.chain

variable {d}

theorem Point.inj {a b : d.Point} (h : a.code = b.code) : a = b := by
  cases a; cases b; congr

theorem Point.cond (a : d.Point) : Condition M S i a.code :=
  (d.ident.carrier _).mp a.mem

abbrev Labels (d : Layer M S i H P R) := Plan Ord d.Point Z Z

def decode (d : Layer M S i H P R) (p : Z) : d.Labels :=
  fun j => {e | Row.triple e.1.code e.2.1 e.2.2 ∈ line j.toZFSet p}

def Represents (d : Layer M S i H P R) (k : Ord) (p : Z) (v : d.Labels) :=
  Raw M S k p ∧ ∀ j < k, d.decode p j = v j

def Native (d : Layer M S i H P R) (k : Ord) (v : d.Labels) :=
  ∃ p, d.Represents k p v

def Output (d : Layer M S i H P R) (k : Ord) (v : d.Labels) (a : d.Point) :=
  Tidy k.toZFSet a.code ∧ ∃ p, d.Represents k p v ∧
    ∀ j < k, line j.toZFSet a.code = normAt (S j) M (line j.toZFSet p)

variable {v u : d.Labels} {a b : d.Point}

theorem Represents.unique (h : d.Represents k p v) (l : d.Represents k q v)
    (le : k ≤ i) : p = q := by
  apply h.1.tidy.ext l.1.tidy
  intro j hj
  have e := (h.2 j hj).trans (l.2 j hj).symm
  have f (a : Z) (ha : a ∈ (S j).P) (x y : Z) :
      Row.triple a x y ∈ line j.toZFSet p ↔ Row.triple a x y ∈ line j.toZFSet q := by
    let t : d.Point := ⟨a,d.ident.sub d.toPrior (hj.trans_le le) ha⟩
    change (t,x,y) ∈ d.decode p j ↔ (t,x,y) ∈ d.decode q j
    rw [e]
  apply Row.typed_ext (h.1.rows _ hj) (l.1.rows _ hj)
  intro r x y
  exact ⟨fun z => (f r (Row.Typed.types (h.1.rows _ hj) z).1 x y).mp z,
    fun z => (f r (Row.Typed.types (l.1.rows _ hj) z).1 x y).mpr z⟩

theorem Output.unique (h : d.Output k v a) (l : d.Output k v b) (le : k ≤ i) : a = b := by
  obtain ⟨r,p,f,s⟩ := h
  obtain ⟨t,q,g,u⟩ := l
  obtain rfl := f.unique g le
  exact Point.inj (r.ext t fun j hj => (s j hj).trans (u j hj).symm)

theorem Represents.output (h : d.Represents k p v) (le : k ≤ i) : ∃ a, d.Output k v a := by
  have c := d.toBackground.below le
  have t := d.tab.below le
  have r := h.1.condition c t
  exact ⟨⟨_,(d.ident.carrier _).mpr (r.extend d.toBackground le)⟩,
    r.tidy,p,h,fun j hj => normalized_line c t h.1.mem hj⟩

def top (d : Layer M S i H P R) : d.Point :=
  ⟨∅,(d.ident.top d.toBackground).1⟩

open Classical in
def stem (d : Layer M S i H P R) (k : Ord) (v : d.Labels) :=
  if h : ∃ a, d.Output k v a then h.choose else d.top

theorem Output.stem_eq (h : d.Output k v a) (le : k ≤ i) : d.stem k v = a := by
  have u : ∃ b, d.Output k v b := ⟨a,h⟩
  rw [stem,dite_eq_left u]
  exact u.choose_spec.unique h le

theorem stem_congr (e : ∀ j < k, u j = v j) : d.stem k u = d.stem k v := by
  have eq (p : Z) : d.Represents k p u = d.Represents k p v := by
    unfold Represents
    exact propext (and_congr_right fun _ => forall_congr' fun j => forall_congr' fun hj => by
      rw [e j hj])
  have f : d.Output k u = d.Output k v := by
    funext a
    unfold Output
    simp only [eq]
  unfold stem
  rw [f]

end Layer
end
end CanonicalContinuum.Flat.Block
