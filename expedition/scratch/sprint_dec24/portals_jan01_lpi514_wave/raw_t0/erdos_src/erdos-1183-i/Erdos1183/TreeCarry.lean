import Erdos1183.TreeGate
import Erdos1183.TerminalCarry

/-! The support seen by the terminal estimates is the actual sumset
of the active and carried rank sets. The number of items is bounded
by the cardinality of either rank set separately. -/

namespace Erdos1183.Tree
open Finset Terminal Erdos1183.Tree.Dyadic
open scoped Classical BigOperators

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
    {P : Node α} {wt : α → ℕ} {w : ℕ → Bool} {b : Bool} {N x y : ℕ}
    {S : Finset ℕ}

omit [DecidableEq α] in
theorem rank_count (hw : ∀ i, 0 < wt i)
    (hs : ∀ I, IsIdeal I → weight wt I ∈ S) :
    Fintype.card α + 1 ≤ S.card := by
  obtain ⟨J⟩ := extension_exists α
  have hi {a c : ℕ} (ha : a < c) (hc : c ≤ Fintype.card α) :
      weight wt (J.J a) < weight wt (J.J c) := by
    apply weight_strict wt hw (J.inc ha.le)
    by_contra! hh
    have he := card_le_card (show J.J c ⊆ J.J a from fun z hz => hh z hz)
    rw [J.size _ hc,J.size _ (ha.le.trans hc)] at he
    exact ha.not_ge he
  rw [← card_range (Fintype.card α+1)]
  refine card_le_card_of_injOn (fun t => weight wt (J.J t))
    (fun t ht => hs _ (J.ideal t (Nat.lt_succ_iff.mp (mem_range.mp ht)))) ?_
  intro a ha c hc he
  exact le_antisymm
    (le_of_not_gt (fun hh => (hi hh (Nat.lt_succ_iff.mp (mem_range.mp ha))).ne' he))
    (le_of_not_gt (fun hh => (hi hh (Nat.lt_succ_iff.mp (mem_range.mp hc))).ne he))

namespace Node

def carrywt (P : Node α) (wt : α → ℕ) (x : ↥P.carry) := wt x.val

noncomputable def levels (P : Node α) (wt : α → ℕ) :=
  (traces P.active).image (weight wt)

noncomputable def places (P : Node α) (wt : α → ℕ) :=
  (P.shifts wt ×ˢ P.levels wt).image (fun a => P.base+a.1+a.2)

omit [PartialOrder α] [Fintype α] [DecidableEq α] in
theorem carrywt_pos (P : Node α) (hw : ∀ x, 0 < wt x) : ∀ x, 0 < P.carrywt wt x :=
  fun x => hw x.val

theorem copy_count (P : Node α) : P.copies = (ideals ↥P.carry).card :=
  card_traces_ideals _

theorem active_count (P : Node α) :
    (traces P.active).card = (ideals ↥P.active).card := card_traces_ideals _

theorem level_mem (I : Finset ↥P.active) (hi : IsIdeal I) :
    weight (P.subwt wt) I ∈ P.levels wt :=
  mem_image.mpr ⟨_,extend_ideal hi,extend_weight wt I⟩

theorem carry_mem (J : Finset ↥P.carry) (hj : IsIdeal J) :
    weight (P.carrywt wt) J ∈ P.shifts wt :=
  mem_image.mpr ⟨_,extend_ideal hj,extend_weight wt J⟩

theorem active_le (P : Node α) (hw : ∀ i, 0 < wt i) :
    Fintype.card ↥P.active+1 ≤ (P.levels wt).card :=
  rank_count (P.subwt_pos hw) level_mem

theorem carry_le (P : Node α) (hw : ∀ i, 0 < wt i) :
    Fintype.card ↥P.carry+1 ≤ (P.shifts wt).card :=
  rank_count (P.carrywt_pos hw) carry_mem

theorem level_lt (hx : x ∈ P.levels wt) : x < P.length wt := by
  obtain ⟨I,hi,rfl⟩ := mem_image.mp hx
  exact Nat.lt_succ_of_le (weight_mono wt (mem_traces.mp hi).1)

theorem place (hx : x ∈ P.shifts wt) (hy : y ∈ P.levels wt) :
    P.base+x+y ∈ P.places wt :=
  mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩

theorem placed (P : Node α) (wt : α → ℕ) (I : Finset ↥P.active) (J : Finset ↥P.carry)
    (hi : IsIdeal I) (hj : IsIdeal J) :
    P.base+weight (P.carrywt wt) J + weight (P.subwt wt) I ∈ P.places wt :=
  place (carry_mem J hj) (level_mem I hi)

theorem combined (P : Node α) (wt : α → ℕ) :
    ∀ U, IsIdeal U →
      P.base+weight (Run.combined (P.subwt wt) (P.carrywt wt)) U ∈ P.places wt :=
  Run.disj_support (P.placed wt)

theorem Feasible.homogeneous (h : P.Feasible wt w b N) :
    P.places wt ⊆ (P.footprint wt).filter fun z => w z = b := by
  intro z hz
  obtain ⟨⟨x,y⟩,hh,rfl⟩ := mem_image.mp hz
  obtain ⟨hx,hy⟩ := mem_product.mp hh
  have hl := level_lt hy
  obtain ⟨J,hj,rfl⟩ := mem_image.mp hx
  obtain ⟨I,hi,rfl⟩ := mem_image.mp hy
  exact mem_filter.mpr ⟨mem_footprint.mpr ⟨J,hj,_,hl,rfl⟩,(h J hj I hi).2⟩

theorem Feasible.level (h : P.Feasible wt w b N)
    (hx : x ∈ P.shifts wt) (hy : y ∈ P.levels wt) :
    P.base+x+y ∈ colour w b (P.base+x) (P.length wt) :=
  mem_filter.mpr ⟨mem_image.mpr ⟨y,mem_range.mpr (level_lt hy),rfl⟩,
    (mem_filter.mp (h.homogeneous (place hx hy))).2⟩

theorem Feasible.combined (h : P.Feasible wt w b N) :
    ∀ U, IsIdeal U → P.base+weight (Run.combined (P.subwt wt) (P.carrywt wt)) U ∈
      (P.footprint wt).filter fun z => w z = b :=
  fun U hu => h.homogeneous (P.combined wt U hu)

end Node
end Erdos1183.Tree

