import Erdos1183.TreeBranch

/-! A saturated reference extension, with exact entry labels and their
location relative to optional intervals, including deterministic entries. -/

namespace Erdos1183.Tree
open Finset
open scoped Classical BigOperators

variable {α : Type*} [PartialOrder α] [Fintype α]
    {x y : α} {a b t u : ℕ}

structure Extension (α : Type*) [PartialOrder α] [Fintype α] where
  J : ℕ → Finset α
  entry : α → ℕ
  inc : Monotone J
  ideal : ∀ t, t ≤ Fintype.card α → IsIdeal (J t)
  size : ∀ t, t ≤ Fintype.card α → (J t).card = t
  valid : ∀ x, Entry x (entry x)
  mem : ∀ x t, t ≤ Fintype.card α → (x ∈ J t ↔ entry x ≤ t)

theorem extension_exists (α : Type*) [PartialOrder α] [Fintype α] : Nonempty (Extension α) := by
  obtain ⟨J,hj,he⟩ := reference α
  have hb (t : ℕ) (ht : t ≤ Fintype.card α) :=
    mem_box.mp (ideal_in_box (he t ht).1 (he t ht).2)
  have hu (x : α) : x ∈ J (last x + 1) :=
    (hb _ (last_lt x)).2.1 (mem_required.mpr (Nat.lt_succ_self _))
  have hm (x : α) : ∃ t, x ∈ J t := ⟨_,hu x⟩
  let e (x : α) := Nat.find (hm x)
  have hu' (x : α) : e x ≤ last x + 1 := Nat.find_min' (hm x) (hu x)
  have hh (x : α) : x ∈ J (e x) := Nat.find_spec (hm x)
  refine ⟨J,e,hj,fun t ht => (he t ht).1,fun t ht => (he t ht).2,?_,?_⟩
  · intro x
    have ht : e x ≤ Fintype.card α := (hu' x).trans (last_lt x)
    exact ⟨mem_possible.mp ((hb _ ht).2.2 (hh x)),hu' x⟩
  · exact fun x t _ => ⟨Nat.find_min' (hm x),fun h => hj h (hh x)⟩

theorem first_pos (x : α) : 0 < first x :=
  card_pos.mpr ⟨x,mem_down.mpr le_rfl⟩

namespace Extension

variable (J : Extension α)

theorem bounds (x : α) : 0 < J.entry x ∧ J.entry x ≤ Fintype.card α :=
  ⟨(first_pos x).trans_le (J.valid x).1,(J.valid x).2.trans (last_lt x)⟩

theorem step_card (ht : 0 < t) (hu : t ≤ Fintype.card α) :
    (J.J t \ J.J (t-1)).card = 1 := by
  rw [card_sdiff_of_subset (J.inc (Nat.sub_le _ _)),J.size t hu,
      J.size (t-1) (by omega)]
  omega

theorem entry_iff (hu : t ≤ Fintype.card α) :
    J.entry x = t ↔ x ∈ J.J t \ J.J (t-1) := by
  rw [mem_sdiff,J.mem x t hu,J.mem x (t-1) (by omega)]
  have := J.bounds x
  omega

theorem injective : Function.Injective J.entry := by
  intro x y he
  have hb := J.bounds y
  have hs := (J.step_card hb.1 hb.2).le
  exact card_le_one_iff.mp hs ((J.entry_iff hb.2).mp he) ((J.entry_iff hb.2).mp rfl)

theorem at_time (ht : 0 < t) (hu : t ≤ Fintype.card α) : ∃ x, J.entry x = t := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (J.J t \ J.J (t-1)).card by
    rw [J.step_card ht hu]; decide)
  exact ⟨x,(J.entry_iff hu).mpr hx⟩

theorem between (ha : a ≤ b) (hb : b ≤ Fintype.card α) :
    J.J b \ J.J a = univ.filter fun x => a < J.entry x ∧ J.entry x ≤ b := by
  ext x
  rw [mem_sdiff,J.mem x b hb,J.mem x a (ha.trans hb),mem_filter]
  simp [and_comm]

end Extension

variable [DecidableEq α] {T : Tile}

theorem Tile.near_entry (hx : x ∈ T.moving α) (ht : T.Contains t) (he : Entry x u) :
    u ≤ t+2*T.D ∧ t ≤ u+2*T.D := by
  obtain ⟨hf,hl,hs⟩ := mem_moving.mp hx
  obtain ⟨hb,hc⟩ := ht
  have := T.width
  unfold Entry at he
  unfold span at hs
  omega


variable {H L M : ℕ} {wt : α → ℕ}

def heavy {α : Type*} [Fintype α] (wt : α → ℕ) (H : ℕ) :=
  univ.filter fun x => H < wt x

omit [PartialOrder α] [DecidableEq α] in
theorem heavy_count (wt : α → ℕ) (H : ℕ) :
    (heavy wt H).card * (H+1) ≤ weight wt univ := by
  calc
    _ = ∑ _x ∈ heavy wt H, (H+1) := by simp
    _ ≤ ∑ x ∈ heavy wt H, wt x :=
      sum_le_sum fun _ hx => (mem_filter.mp hx).2
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)

def nearHeavy {α : Type*} [Fintype α] (wt e : α → ℕ) (H L : ℕ) :=
  (heavy wt H).biUnion fun x =>
    (range (4*L+1)).image fun i => e x - 2*L + i

omit [PartialOrder α] [DecidableEq α] in
theorem nearHeavy_card (wt e : α → ℕ) (H L : ℕ) :
    (nearHeavy wt e H L).card ≤ (heavy wt H).card * (4*L+1) :=
  union_cost _ _ (fun _ _ => card_image_le.trans (card_range _).le)

theorem nearHeavy_mem {e : α → ℕ} (he : ∀ x, Entry x (e x))
    (hw : H < wt x) (hx : x ∈ T.moving α) (ht : T.Contains t) (hL : T.D ≤ L) :
    t ∈ nearHeavy wt e H L := by
  have h1 := Tile.near_entry hx ht (he x)
  exact mem_biUnion.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hw⟩,mem_image.mpr
    ⟨t-(e x - 2*L),mem_range.mpr (by omega),by omega⟩⟩

def edges (h L : ℕ) :=
  range L ∪ (range L).image (fun i => h-i)

theorem edges_card (h L : ℕ) : (edges h L).card ≤ 2*L := by
  rw [two_mul]
  exact (card_union_le _ _).trans
    (Nat.add_le_add (card_range _).le (card_image_le.trans (card_range _).le))

theorem away_edges {h : ℕ} (ht : t ≤ h) (he : t ∉ edges h L) : L ≤ t ∧ t+L ≤ h := by
  have h1 : ¬t < L := fun h => he (mem_union_left _ (mem_range.mpr h))
  have h2 : ¬h-t < L := fun hh =>
    he (mem_union_right _ (mem_image.mpr ⟨h-t,mem_range.mpr hh,by omega⟩))
  omega

def Eligible (wt : α → ℕ) (M H : ℕ) (T : Tile) : Prop :=
  (traces (T.fixedPart α)).card ≤ M ∧ ∀ x ∈ T.moving α, wt x ≤ H

theorem Eligible.width (he : Eligible wt M H T) (hc : T.Clean α) (hw : T.Whole α)
    {A : ℕ} (ha : Cap α A) (hwt : ∀ x, 0 < wt x) :
    T.D ≤ childLength wt T + A ∧ childLength wt T ≤ (T.D+2*A)*H+1 := by
  obtain ⟨_,_,_,hl,hu⟩ := hc.sizes hw ha
  have h1 := weight_card hwt (T.moving α)
  have h2 : weight wt (T.moving α) ≤ (T.D+2*A)*H := by
    calc
      _ ≤ ∑ _x ∈ T.moving α, H := sum_le_sum he.2
      _ = (T.moving α).card * H := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  unfold childLength
  omega

theorem Tile.Clean.active {m : ℕ} (hc : T.Clean α) (ht : T.Contains t) (hm : m ≤ T.D) :
    T.fixedPart α ⊆ Nest.busy α m t := by
  intro x hx
  obtain ⟨hf,hl⟩ := mem_optional.mp (hc.fixed_optional ht hx)
  exact mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_univ _,hm.trans (Tile.mem_fixedPart.mp hx).2.2⟩,hf,hl⟩

theorem usable {m : ℕ} {e : α → ℕ} (he : ∀ x, Entry x (e x))
    (hc : T.Clean α) (ht : T.Contains t) (hm : m ≤ T.D) (hL : T.D ≤ L)
    (ht' : t ∉ nearHeavy wt e H L) (hM : (traces (Nest.busy α m t)).card ≤ M) :
    Eligible wt M H T := by
  refine ⟨(trace_card_mono (hc.active ht hm)).trans hM,?_⟩
  intro x hx
  exact le_of_not_gt fun hw => ht' (nearHeavy_mem he hw hx ht hL)


end Erdos1183.Tree
