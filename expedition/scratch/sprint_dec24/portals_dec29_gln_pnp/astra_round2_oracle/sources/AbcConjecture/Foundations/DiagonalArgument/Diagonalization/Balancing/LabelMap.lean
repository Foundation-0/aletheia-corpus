module

public import AbcConjecture.Foundations.DiagonalArgument.Diagonalization.Defs

@[expose] public section

namespace AbcFoundations.Diagonal
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit nv vn nv_vn_of_lt_two_pow nv_lt_two_pow binaryValue_injective binaryValue_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
attribute [local instance] Val.nil

namespace WindowBalancing
variable {𝓛 : CellLayout} {Lg Tg : Type}

abbrev In (𝓛 : CellLayout) := Bits 𝓛.T × (𝓛.StrandWordIndex ⊕ Fin 𝓛.qa)
abbrev Pos (𝓛 : CellLayout) := Bits 𝓛.T × Fin 𝓛.Rt

structure IsTagOccurrence {Wi Sl I : Type} (tg : Wi → Sl → Option (Lg ⊕ Tg × Bool)) (occ : I → Option Tg) : Prop where
  inj : ∀ i i' t, occ i = some t → occ i' = some t → i = i'
  used : ∀ t, (∃ i, occ i = some t) ↔ ∃ j s, tg j s = some (.inr (t, true))

variable (ν : Lg ≃ In 𝓛) (occ : Pos 𝓛 → Option Tg)
def item (n : 𝓛.SlotSourceLabel) : Option (Lg ⊕ Tg × Bool) :=
  n.2.elim (fun q => some (.inl (ν.symm (n.1, .inl q)))) (Sum.elim
    (fun r => (occ (n.1, r.1)).map fun t => .inr (t, r.2)) fun a => some (.inl (ν.symm (n.1, .inr a))))
def nameOf (z : Lg ⊕ Tg × Bool) : Option 𝓛.SlotSourceLabel :=
  if h : ∃ n, item ν occ n = some z then some h.choose else none
def windowPlan (ls : 𝓛.WindowIndex₃ → 𝓛.Ls → F) (tg : 𝓛.WindowIndex₃ → 𝓛.Sl → Option (Lg ⊕ Tg × Bool)) : SlotAssignment 𝓛 :=
  ⟨ls, fun j s => (tg j s).bind (nameOf ν occ)⟩
def strand (o : Option Lg) : F := ind (∃ w : Bits 𝓛.T × 𝓛.StrandWordIndex, o = some (ν.symm (w.1, .inl w.2)))
def inN (o : In 𝓛) : 𝓛.SlotSourceLabel := (o.1, o.2.map id .inr)

lemma item_inN_eq_some_inl (o : Lg) : item ν occ (inN (ν o)) = some (.inl o) := by
  obtain ⟨⟨g, q | a⟩, rfl⟩ := ν.symm.surjective o <;> simp [item, inN]
lemma inN_injective : (inN (𝓛 := 𝓛)).Injective := by
  rintro ⟨g, q | a⟩ ⟨g', q' | a'⟩ <;> simp [inN]

variable {ν occ} {ls : 𝓛.WindowIndex₃ → 𝓛.Ls → F} {tg : 𝓛.WindowIndex₃ → 𝓛.Sl → Option (Lg ⊕ Tg × Bool)} (ho : IsTagOccurrence tg occ)
include ho

lemma item_eq_some_injective {n n' z} (h : item ν occ n = some z) (h' : item ν occ n' = some z) : n = n' := by
  rw [← h'] at h
  have hz : item ν occ n' ≠ none := by simp [h']
  obtain ⟨g, q | ⟨r, b⟩ | a⟩ := n <;> obtain ⟨g', q' | ⟨r', b'⟩ | a'⟩ := n' <;>
    simp only [item, Sum.elim_inl, Sum.elim_inr] at h hz
  case inr.inl.inr.inl =>
    rcases e : occ (g, r) with _ | t <;> rcases e' : occ (g', r') with _ | t' <;> simp [e, e'] at h hz
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ho.inj _ _ _ e e')
    rfl
  all_goals first | (simp at h; done) | simpa using h

lemma nameOf_eq {z n} : nameOf ν occ z = some n ↔ item ν occ n = some z := by
  unfold nameOf
  split_ifs with h
  · exact ⟨fun e => Option.some.inj e ▸ h.choose_spec, fun e => congrArg _ (item_eq_some_injective ho h.choose_spec e)⟩
  · simpa using fun e => h ⟨n, e⟩

lemma src_eq {j s n} : (windowPlan ν occ ls tg).src j s = some n ↔ ∃ z, tg j s = some z ∧ item ν occ n = some z := by
  simp only [windowPlan, Option.bind_eq_some_iff, nameOf_eq ho]

lemma nameOf_inl (o : Lg) : nameOf ν occ (.inl o) = some (inN (ν o)) := (nameOf_eq ho).2 (item_inN_eq_some_inl ..)
lemma nameOf_inr {i t} (h : occ i = some t) (b) :
    nameOf ν occ (.inr (t, b)) = some (i.1, .inr (.inl (i.2, b))) := (nameOf_eq ho).2 (by simp [item, h])

variable [Fintype Tg] {E : (𝓛.WindowVariable → F) → WeightRing} {v : (Lg → BitWord (𝓛.l + 1)) → WeightRing} (hw : IsValidWindowSystem E ls tg v)
include hw

omit ho in
lemma slot_uniq {j s j' s' z} (h : tg j s = some z) (h' : tg j' s' = some z) : j = j' ∧ s = s' := by
  refine Prod.mk.inj (?_ : (j, s) = (j', s'))
  rcases z with o | ⟨t, b⟩
  · exact (hw.1 o).unique h h'
  · exact ((hw.2.1 t).resolve_right (fun o => o b j s h) b).unique h h'

lemma used_iff (t b) : (∃ i, occ i = some t) ↔ ∃ j s, tg j s = some (.inr (t, b)) := by
  have k : ∀ b b', (∃ j s, tg j s = some (.inr (t, b))) → ∃ j s, tg j s = some (.inr (t, b')) :=
    fun b b' ⟨j, s, h⟩ => let ⟨p, e, _⟩ := (hw.2.1 t).resolve_right (fun o => o b j s h) b'; ⟨p.1, p.2, e⟩
  exact (ho.used t).trans ⟨k _ _, k _ _⟩

lemma exists_tag_eq_of_item_eq_some {n z} (h : item ν occ n = some z) : ∃ j s, tg j s = some z := by
  rcases z with o | ⟨t, b⟩
  · exact let ⟨p, e, _⟩ := hw.1 o; ⟨p.1, p.2, e⟩
  · refine (used_iff ho hw t b).1 ?_
    obtain ⟨g, q | ⟨r, b⟩ | a⟩ := n <;> simp [item] at h
    exact ⟨_, h.1⟩

lemma cellOf_src {j s n} (h : (windowPlan ν occ ls tg).src j s = some n) :
    (windowPlan ν occ ls tg).cellOf n = some j.2.1 := by
  have e : ∃ p : 𝓛.WindowIndex₃ × 𝓛.Sl, (windowPlan ν occ ls tg).src p.1 p.2 = some n := ⟨(j, s), h⟩
  obtain ⟨z, a, b⟩ := (src_eq ho).1 h
  obtain ⟨z', a', b'⟩ := (src_eq ho).1 e.choose_spec
  obtain rfl : z = z' := Option.some.inj (b.symm.trans b')
  rw [SlotAssignment.cellOf, dite_eq_left e, (slot_uniq hw a a').1]

lemma cellOf_none {n} : (windowPlan ν occ ls tg).cellOf n = none ↔ item ν occ n = none := by
  rcases e : item ν occ n with _ | z
  · simp [SlotAssignment.cellOf, src_eq ho, e]
  · obtain ⟨j, s, h⟩ := exists_tag_eq_of_item_eq_some ho hw e
    simp [cellOf_src ho hw ((src_eq ho).2 ⟨z, h, e⟩)]

lemma cellOf_some {n c} (h : (windowPlan ν occ ls tg).cellOf n = some c) :
    ∃ j s, j.2.1 = c ∧ tg j s = item ν occ n := by
  obtain ⟨z, e⟩ := Option.ne_none_iff_exists'.1 (mt (cellOf_none (ν := ν) (n := n) ho hw).2 (by simp [h]))
  obtain ⟨j, s, a⟩ := exists_tag_eq_of_item_eq_some ho hw e
  exact ⟨j, s, Option.some.inj ((cellOf_src ho hw ((src_eq ho).2 ⟨z, a, e⟩)).symm.trans h), a.trans e.symm⟩

omit ho in
lemma strand_total : ∑ p, wt (fun s => strand ν ((tg p s).bind Sum.getLeft?)) ≤ 2 ^ 𝓛.T * ((𝓛.H + 1) * 𝓛.π) := by
  have e : ∑ p, wt (fun s => strand ν ((tg p s).bind Sum.getLeft?)) =
      #{p : 𝓛.WindowIndex₃ × 𝓛.Sl | strand ν ((tg p.1 p.2).bind Sum.getLeft?) = 1} := by
    simp only [wt, card_filter, Fintype.sum_prod_type (α₁ := 𝓛.WindowIndex₃)]
  have k : ∀ p : 𝓛.WindowIndex₃ × 𝓛.Sl, ∃ w : Option (Bits 𝓛.T × 𝓛.StrandWordIndex), strand ν ((tg p.1 p.2).bind Sum.getLeft?) = 1 →
      ∃ u, w = some u ∧ tg p.1 p.2 = some (.inl (ν.symm (u.1, .inl u.2))) := fun p => by
    by_cases h : strand ν ((tg p.1 p.2).bind Sum.getLeft?) = 1
    · obtain ⟨u, hu⟩ := ind_eq_one.1 h
      exact ⟨some u, fun _ => ⟨u, rfl, by simpa [Option.bind_eq_some_iff] using hu⟩⟩
    · exact ⟨none, (absurd · h)⟩
  choose w hw' using k
  rw [e]
  refine (card_le_card_of_injOn (t := univ.map .some) w (fun p hp => ?_) fun p hp p' hp' o => ?_).trans (by simp)
  · obtain ⟨u, a, -⟩ := hw' p (by simpa using hp)
    simp [a]
  · obtain ⟨u, a, b⟩ := hw' p (by simpa using hp)
    obtain ⟨u', a', b'⟩ := hw' p' (by simpa using hp')
    obtain rfl : u = u' := Option.some.inj (a.symm.trans (o.trans a'))
    exact Prod.ext (slot_uniq hw b b').1 (slot_uniq hw b b').2

lemma strand_cell (c) : #{o : Bits 𝓛.T × 𝓛.StrandWordIndex | (windowPlan ν occ ls tg).cellOf (o.1, .inl o.2) = some c} ≤
    ∑ a : Bits 𝓛.T × 𝓛.Wc, wt fun s => strand ν ((tg (a.1, c, a.2) s).bind Sum.getLeft?) := by
  have e : ∑ a : Bits 𝓛.T × 𝓛.Wc, wt (fun s => strand ν ((tg (a.1, c, a.2) s).bind Sum.getLeft?)) =
      #{p : (Bits 𝓛.T × 𝓛.Wc) × 𝓛.Sl | strand ν ((tg (p.1.1, c, p.1.2) p.2).bind Sum.getLeft?) = 1} := by
    simp only [wt, card_filter, Fintype.sum_prod_type (α₁ := Bits 𝓛.T × 𝓛.Wc)]
  rw [e, ← card_image_of_injective _ (f := fun o : Bits 𝓛.T × 𝓛.StrandWordIndex =>
    (some (.inl (ν.symm (o.1, .inl o.2))) : Option (Lg ⊕ Tg × Bool))) (fun o o' h => by simpa [Prod.ext_iff] using h)]
  refine le_trans (card_le_card fun z hz => ?_) (card_image_le (f := fun p => tg (p.1.1, c, p.1.2) p.2))
  obtain ⟨o, h, rfl⟩ := mem_image.1 hz
  obtain ⟨j, s, rfl, a⟩ := cellOf_some ho hw (mem_filter.1 h).2
  refine mem_image.2 ⟨((j.1, j.2.2), s), mem_filter.2 ⟨mem_univ _, ?_⟩, a⟩
  exact ind_eq_one.2 ⟨o, by rw [show tg _ _ = _ from a]; rfl⟩

lemma windowPlan_admissible (h4 : card 𝓛.Sl ≤ 2 ^ 𝓛.T) (hb : ∀ c, (𝓛.H + 1) *
      ∑ a : Bits 𝓛.T × 𝓛.Wc, wt (fun s => strand ν ((tg (a.1, c, a.2) s).bind Sum.getLeft?)) ≤
      ∑ p, wt (fun s => strand ν ((tg p s).bind Sum.getLeft?)) + (𝓛.H + 1) * card 𝓛.Sl) :
    (windowPlan ν occ ls tg).IsBalancedSlotAssignment := by
  refine ⟨fun n j s j' s' h h' => ?_, fun g q => ?_, fun g a => ?_, fun g r => ?_, fun c => ?_⟩
  · obtain ⟨z, a, b⟩ := (src_eq ho).1 h
    obtain ⟨z', a', b'⟩ := (src_eq ho).1 h'
    obtain rfl : z = z' := Option.some.inj (b.symm.trans b')
    exact slot_uniq hw a a'
  · simp [cellOf_none ho hw, item]
  · simp [cellOf_none ho hw, item]
  · simp [cellOf_none ho hw, item]
  · refine (strand_cell ho hw c).trans (Nat.le_of_mul_le_mul_left ((hb c).trans ?_) 𝓛.H.succ_pos)
    have := strand_total (ν := ν) hw
    nlinarith [Nat.mul_le_mul_left (𝓛.H + 1) h4]

lemma windowPlan_val_eq (w : In 𝓛 → BitWord (𝓛.l + 1)) : (windowPlan ν occ ls tg).val E w = v fun o => w (ν o) := by
  have un : ∀ t, (∀ b j s, tg j s ≠ some (.inr (t, b))) ↔ ∀ i, occ i ≠ some t := fun t =>
    ⟨fun h i e => let ⟨j, s, a⟩ := (used_iff ho hw t true).1 ⟨i, e⟩; h _ j s a,
      fun h b j s a => let ⟨i, e⟩ := (used_iff ho hw t b).2 ⟨j, s, a⟩; h i e⟩
  have cn : ∀ i : Pos 𝓛, (windowPlan ν occ ls tg).cellOf (i.1, .inr (.inl (i.2, false))) = none ↔ occ i = none :=
    fun i => by simp [cellOf_none ho hw, item]
  rw [hw.2.2, SlotAssignment.val]
  simp only [un, cn]
  refine (sum_ind_bij' (fun y i => (occ i).elim 0 y) (fun y _ => ⟨fun i e => by simp [e], ?_⟩)
    (fun y y' h h' e => funext fun t => ?_) fun y h => ?_).symm
  · refine prod_congr rfl fun j _ => congrArg E (congrArg _ (funext fun s => congrFun ?_ s.2))
    simp only [windowPlan]
    rcases e : tg j s.1 with _ | o | ⟨t, b⟩
    · rfl
    · rw [Option.bind_some, nameOf_inl ho]
      simp only [Option.elim_some, Sum.elim_inl]
      obtain ⟨g, q | a⟩ := ν o <;> rfl
    · obtain ⟨i, hi⟩ := (used_iff ho hw t b).2 ⟨_, _, e⟩
      rw [Option.bind_some, nameOf_inr ho hi]
      simp [hi]
  · by_cases q : ∃ i, occ i = some t
    · obtain ⟨i, hi⟩ := q
      simpa [hi] using congrFun e i
    · rw [h t (not_exists.1 q), h' t (not_exists.1 q)]
  · refine ⟨fun t => if q : ∃ i, occ i = some t then y q.choose else 0, fun t q => dite_eq_right (not_exists.2 q),
      funext fun i => ?_⟩
    rcases e : occ i with _ | t
    · exact (h i e).symm
    · have q : ∃ i, occ i = some t := ⟨i, e⟩
      rw [Option.elim_some, dite_eq_left q, ho.inj _ _ _ q.choose_spec e]

end WindowBalancing
end
end AbcFoundations.Diagonal
