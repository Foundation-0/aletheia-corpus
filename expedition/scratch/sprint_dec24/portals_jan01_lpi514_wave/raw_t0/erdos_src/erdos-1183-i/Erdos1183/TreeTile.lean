import Erdos1183.TreeClock

/-! Decomposition of a time tile at a clean scale.
We require the endpoint test in a two-length neighbourhood so the decomposition
also controls the nearest preceding and following tiles in a given grid. -/

namespace Erdos1183.Tree
open Finset
open scoped Classical BigOperators

structure Tile where
  b : ℕ
  D : ℕ
  pos : 0 < D
  deriving DecidableEq

namespace Tile

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
variable {T : Tile} {i j t A : ℕ} {x y : α} {X : Finset α}

def c (T : Tile) : ℕ := T.b + T.D - 1

theorem width (T : Tile) : T.c + 1 = T.b + T.D := by
  have := T.pos
  unfold c
  omega

theorem ordered (T : Tile) : T.b ≤ T.c := by
  have := T.pos
  have := T.width
  omega

def Contains (T : Tile) (t : ℕ) : Prop := T.b ≤ t ∧ t ≤ T.c

def Whole (α : Type*) [Fintype α] (T : Tile) : Prop := T.c ≤ Fintype.card α

def Good (α : Type*) [PartialOrder α] [Fintype α] (t D : ℕ) : Prop :=
  ∀ x : α, D ≤ span x →
     (first x + 3*D < t ∨ t + 3*D < first x) ∧
     (last x + 3*D < t ∨ t + 3*D < last x)

def Clean (α : Type*) [PartialOrder α] [Fintype α] (T : Tile) : Prop :=
  ∀ x : α, T.D ≤ span x → first x ≤ T.c + 2*T.D → T.b ≤ last x + 2*T.D →
    first x + T.D ≤ T.b ∧ T.c + T.D ≤ last x

omit [DecidableEq α] in
theorem Good.clean (hg : Good α t T.D) (ht : T.Contains t) : T.Clean α := by
  intro x hs hf hl
  obtain ⟨hb,hc⟩ := ht
  obtain ⟨h1,h2⟩ := hg x hs
  have := T.width
  omega

noncomputable def window (α : Type*) [PartialOrder α] [Fintype α] [DecidableEq α] (T : Tile) :=
  possible α T.c \ required α T.b

noncomputable def fixedPart (α : Type*) [PartialOrder α] [Fintype α] [DecidableEq α] (T : Tile) :=
  (T.window α).filter (fun x => T.D ≤ span x)

noncomputable def moving (α : Type*) [PartialOrder α] [Fintype α] [DecidableEq α] (T : Tile) :=
  T.window α \ T.fixedPart α

@[simp] theorem mem_window : x ∈ T.window α ↔ first x ≤ T.c ∧ T.b ≤ last x := by
  simp [window]

@[simp] theorem mem_fixedPart :
    x ∈ T.fixedPart α ↔ first x ≤ T.c ∧ T.b ≤ last x ∧ T.D ≤ span x := by
  simp [fixedPart,and_assoc]

@[simp] theorem mem_moving :
    x ∈ T.moving α ↔ first x ≤ T.c ∧ T.b ≤ last x ∧ span x < T.D := by
  simp only [moving,mem_sdiff,mem_window,mem_fixedPart]
  omega

theorem Clean.margin (h : T.Clean α) (hx : x ∈ T.fixedPart α) :
    first x + T.D ≤ T.b ∧ T.c + T.D ≤ last x := by
  obtain ⟨hf,hl,hs⟩ := mem_fixedPart.mp hx
  exact h x hs (by omega) (by omega)

theorem Clean.fixed_optional (h : T.Clean α) (ht : T.Contains t) :
    T.fixedPart α ⊆ optional α t := by
  intro x hx
  obtain ⟨hf,hl⟩ := h.margin hx
  obtain ⟨hb,hc⟩ := ht
  exact mem_optional.mpr (by omega)

theorem Clean.apart (h : T.Clean α) : Apart (T.fixedPart α) (T.moving α) := by
  intro x y hx hy
  obtain ⟨hf,hl⟩ := h.margin hx
  obtain ⟨hf',hl',hs⟩ := mem_moving.mp hy
  unfold span at hs
  constructor
  · intro he
    have := last_strict.monotone he
    omega
  · intro he
    have := first_strict.monotone he
    omega

theorem Clean.factor (h : T.Clean α) :
    Factor (required α T.b) (possible α T.c) (T.fixedPart α) :=
  ⟨required_ideal _ _,possible_ideal _ _,required_possible α T.ordered,
    filter_subset _ _,h.apart⟩

theorem Clean.factor_at (h : T.Clean α) (ht : T.Contains t) :
    Factor (required α t) (possible α t) (T.fixedPart α) := by
  refine ⟨required_ideal _ _,possible_ideal _ _,required_possible α le_rfl,
          h.fixed_optional ht,?_⟩
  intro x y hx hy
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hy
  obtain ⟨hu,hl⟩ := mem_sdiff.mp ha
  exact h.apart hx (mem_sdiff.mpr ⟨mem_sdiff.mpr
    ⟨possible_mono α ht.2 hu,fun hr => hl (required_mono α ht.1 hr)⟩,hb⟩)

theorem Clean.product (h : T.Clean α) :
    (box (required α T.b) (possible α T.c)).card =
      (traces (T.fixedPart α)).card * (traces (T.moving α)).card :=
  h.factor.card

omit [DecidableEq α] in
theorem in_window (ht : T.Contains t) (hx : X ∈ box (required α t) (possible α t)) :
    X ∈ box (required α T.b) (possible α T.c) := by
  obtain ⟨hi,h1,h2⟩ := mem_box.mp hx
  exact mem_box.mpr ⟨hi,(required_mono α ht.1).trans h1,h2.trans (possible_mono α ht.2)⟩



theorem Clean.sizes (h : T.Clean α) (hw : T.Whole α) (ha : Cap α A) :
    T.D ≤ (T.window α).card + 1 ∧ (T.window α).card + 1 ≤ T.D + 2*A ∧
    (T.fixedPart α).card ≤ A ∧ T.D ≤ (T.moving α).card + 1 + A ∧
    (T.moving α).card + 1 ≤ T.D + 2*A := by
  have hb := T.ordered.trans hw
  have h1 := card_required α hb
  have h2 := card_possible α hw
  have h3 := (ha.gap hb)
  have h4 := (ha.gap hw)
  have h5 := card_required α hw
  have h6 := card_possible α hb
  have h0 := T.pos
  have h10 := card_le_card (required_possible α T.ordered)
  have h7 := (card_le_card (h.fixed_optional ⟨le_rfl,T.ordered⟩)).trans (ha _ hb)
  have h8 : (T.window α).card =
      (possible α T.c).card - (required α T.b).card :=
    card_sdiff_of_subset (required_possible α T.ordered)
  have h9 : (T.moving α).card = (T.window α).card - (T.fixedPart α).card :=
    card_sdiff_of_subset (filter_subset _ _)
  have := T.width
  omega

/-- The translated copy arising from the trace R on the fixed part. -/
noncomputable def low (T : Tile) (R : Finset α) := required α T.b ∪ R
noncomputable def high (T : Tile) (R : Finset α) := T.low R ∪ T.moving α

theorem Clean.copy (h : T.Clean α) (hX : X ∈ traces (T.fixedPart α))
    {Y : Finset α} (hY : Y ∈ traces (T.moving α)) :
    T.low X ∪ Y ∈ box (required α T.b) (possible α T.c) := by
  rw [low,union_assoc]
  apply trace_box h.factor.low h.factor.high h.factor.le
  have hp := h.apart.trace_pair hX hY
  rw [show T.fixedPart α ∪ T.moving α = T.window α from h.factor.parts] at hp
  exact hp

theorem Clean.low_inside (h : T.Clean α) (hX : X ∈ traces (T.fixedPart α)) :
    T.low X ∈ box (required α T.b) (possible α T.c) := by
  simpa using h.copy hX (trace_empty _)

theorem Clean.high_inside (h : T.Clean α) (hX : X ∈ traces (T.fixedPart α)) :
    T.high X ∈ box (required α T.b) (possible α T.c) :=
  h.copy hX (trace_full _)

theorem Clean.low_disjoint (h : T.Clean α) (hX : X ∈ traces (T.fixedPart α)) :
    Disjoint (T.low X) (T.moving α) := by
  refine disjoint_left.mpr ?_
  intro x hx hy
  rcases mem_union.mp hx with hm|hm
  · exact (mem_sdiff.mp (mem_sdiff.mp hy).1).2 hm
  · exact (h.apart ((mem_traces.mp hX).1 hm) hy).1 le_rfl

theorem Clean.copy_weight (h : T.Clean α) (hX : X ∈ traces (T.fixedPart α))
    {Y : Finset α} (hY : Y ∈ traces (T.moving α)) (wt : α → ℕ) :
    weight wt (T.low X ∪ Y) = weight wt (T.low X) + weight wt Y :=
  sum_union (Disjoint.mono_right (mem_traces.mp hY).1 (h.low_disjoint hX))

theorem Clean.high_weight (h : T.Clean α) (hX : X ∈ traces (T.fixedPart α)) (wt : α → ℕ) :
    weight wt (T.high X) = weight wt (T.low X) + weight wt (T.moving α) :=
  h.copy_weight hX (trace_full _) wt

theorem Clean.cover (h : T.Clean α) (hX : X ∈ box (required α T.b) (possible α T.c)) :
    ∃ R ∈ traces (T.fixedPart α), ∃ Y ∈ traces (T.moving α), X = T.low R ∪ Y := by
  have hx := mem_box.mp hX
  refine ⟨_,trace_of_ideal (T.fixedPart α) hx.1,_,trace_of_ideal (T.moving α) hx.1,?_⟩
  rw [low,union_assoc,← inter_union_distrib_left,
      show T.fixedPart α ∪ T.moving α = T.window α from h.factor.parts]
  ext x
  simp only [mem_union,mem_required,mem_inter,mem_window]
  constructor
  · intro he
    have hu := mem_possible.mp (hx.2.2 he)
    exact (lt_or_ge (last x) T.b).imp id (fun h => ⟨he,hu,h⟩)
  · rintro (he|he)
    · exact hx.2.1 (mem_required.mpr he)
    · exact he.1

end Tile
end Erdos1183.Tree


