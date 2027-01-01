import Erdos1183.TerminalExtract
import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Data.Nat.Choose.Bounds

/-! Deterministic trace and shattering estimates. -/

namespace Erdos1183.Terminal

open Finset
open scoped Classical

theorem large_branch {β ι : Type*} [DecidableEq β] (F : Finset β) (R : Finset ι)
    (B : ι → Finset β) (hn : F.Nonempty) (hc : ∀ b ∈ F, ∃ i ∈ R, b ∈ B i) :
    ∃ i ∈ R, (B i).Nonempty ∧ F.card ≤ R.card * (B i).card := by
  obtain ⟨b,hb⟩ := hn
  obtain ⟨j,hj,hj'⟩ := hc b hb
  obtain ⟨i,hi,hmax⟩ := exists_max_image R (fun i => (B i).card) ⟨j,hj⟩
  have hsub : F ⊆ R.biUnion B := fun b hb => mem_biUnion.mpr (hc b hb)
  refine ⟨i,hi,card_pos.mp ((card_pos.mpr ⟨b,hj'⟩).trans_le (hmax j hj)),?_⟩
  calc
    F.card ≤ (R.biUnion B).card := card_le_card hsub
    _ ≤ ∑ j ∈ R, (B j).card := card_biUnion_le
    _ ≤ ∑ _j ∈ R, (B i).card := sum_le_sum hmax
    _ = R.card * (B i).card := by rw [sum_const,Nat.nsmul_eq_mul]

variable {α : Type*} [DecidableEq α]
variable {F : Finset (Finset α)} {Y W : Finset α} {g v : ℕ}

omit [DecidableEq α] in
theorem one_more_le_pow (v : ℕ) : v+1 ≤ 2^v := by
  induction v with
  | zero => exact le_rfl
  | succ v ih => rw [Nat.pow_succ]; omega

/-- The logarithmic dimension charge for variable positions. -/
theorem small_records_on (hg : W.card ≤ 2^g) (hw : ∀ Y ∈ F, Y ⊆ W)
    (hv : ∀ Y ∈ F, Y.card ≤ v) : F.card ≤ 2^((g+1)*v) := by
  let P := fun i => powersetCard i W
  have h : F ⊆ (range (v+1)).biUnion P := by
    intro Y hy
    exact mem_biUnion.mpr ⟨Y.card,mem_range.mpr (Nat.lt_succ_of_le (hv Y hy)),
      mem_powersetCard.mpr ⟨hw Y hy, rfl⟩⟩
  have h' : ∀ i ∈ range (v+1), (P i).card ≤ 2^(g*v) := by
    intro i hi
    calc
      (P i).card = W.card.choose i := card_powersetCard _ _
      _ ≤ W.card ^ i := Nat.choose_le_pow _ _
      _ ≤ (2^g)^i := Nat.pow_le_pow_left hg _
      _ ≤ (2^g)^v := Nat.pow_le_pow_right (Nat.pow_pos (by decide)) (Nat.le_of_lt_succ (mem_range.mp hi))
      _ = 2^(g*v) := (Nat.pow_mul _ _ _).symm
  calc
    F.card ≤ ((range (v+1)).biUnion P).card := card_le_card h
    _ ≤ ∑ i ∈ range (v+1), (P i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ range (v+1), 2^(g*v) := sum_le_sum h'
    _ = (v+1)*2^(g*v) := by rw [sum_const,card_range,Nat.nsmul_eq_mul]
    _ ≤ 2^v*2^(g*v) := Nat.mul_le_mul_right _ (one_more_le_pow v)
    _ = 2^((g+1)*v) := by rw [← Nat.pow_add,Nat.succ_mul,Nat.add_comm v]

theorem small_records [Fintype α] (hg : Fintype.card α ≤ 2^g)
    (hv : ∀ Y ∈ F, Y.card ≤ v) : F.card ≤ 2^((g+1)*v) :=
  small_records_on (W := univ) (by simpa using hg) (fun _ _ => subset_univ _) hv

theorem shatter_count [Fintype α] (hg : Fintype.card α ≤ 2^g)
    (hv : ∀ Y, F.Shatters Y → Y.card ≤ v) : F.card ≤ 2^((g+1)*v) :=
  (card_le_card_shatterer F).trans
    (small_records hg fun Y hY => hv Y (mem_shatterer.mp hY))

def traces (F : Finset (Finset α)) (W : Finset α) : Finset (Finset α) :=
  F.image (W ∩ ·)

theorem traces_shatter (h : (traces F W).Shatters Y) : Y ⊆ W ∧ F.Shatters Y := by
  obtain ⟨U,hu,hy⟩ := h.exists_superset
  obtain ⟨I,_,rfl⟩ := mem_image.mp hu
  have hY : Y ⊆ W := hy.trans inter_subset_left
  refine ⟨hY,?_⟩
  intro T ht
  obtain ⟨V,hV,heq⟩ := h ht
  obtain ⟨J,hJ,rfl⟩ := mem_image.mp hV
  rw [← inter_assoc,inter_eq_left.mpr hY] at heq
  exact ⟨J,hJ,heq⟩

theorem trace_count_on (hg : W.card ≤ 2^g)
    (hv : ∀ Y ⊆ W, F.Shatters Y → Y.card ≤ v) :
    (traces F W).card ≤ 2^((g+1)*v) := by
  apply (card_le_card_shatterer (traces F W)).trans
  apply small_records_on hg
  · exact fun _ h => (traces_shatter (mem_shatterer.mp h)).1
  · intro Y h
    obtain ⟨hw,hy⟩ := traces_shatter (mem_shatterer.mp h)
    exact hv Y hw hy

theorem trace_count [Fintype α] (hg : Fintype.card α ≤ 2^g)
    (hv : ∀ Y ⊆ W, F.Shatters Y → Y.card ≤ v) :
    (traces F W).card ≤ 2^((g+1)*v) :=
  shatter_count hg fun Y h => hv Y (traces_shatter h).1 (traces_shatter h).2


def fibre (F : Finset (Finset α)) (W T : Finset α) : Finset (Finset α) :=
  F.filter fun I => W ∩ I = T

@[simp] theorem mem_fibre {I T : Finset α} : I ∈ fibre F W T ↔ I ∈ F ∧ W ∩ I = T :=
  mem_filter

@[simp] theorem mem_traces {T : Finset α} : T ∈ traces F W ↔ ∃ I ∈ F, W ∩ I = T :=
  mem_image

theorem traces_branch (W : Finset α) (hn : F.Nonempty) :
    ∃ T ∈ traces F W, (fibre F W T).Nonempty ∧ F.card ≤ (traces F W).card * (fibre F W T).card := by
  apply large_branch F (traces F W) (fibre F W) hn
  intro I hI
  exact ⟨W ∩ I,mem_traces.mpr ⟨I,hI,rfl⟩,mem_fibre.mpr ⟨hI,rfl⟩⟩

theorem shatter_anti [PartialOrder α] (hf : ∀ I ∈ F, IsIdeal I) (hy : F.Shatters Y)
    {x y : α} (hx : x ∈ Y) (hy' : y ∈ Y) (hxy : x ≤ y) : x = y := by
  obtain ⟨I,hi,h⟩ := hy.exists_inter_eq_singleton hy'
  have hyi : y ∈ Y ∩ I := h.symm ▸ mem_singleton_self y
  have hxi := mem_inter.mpr ⟨hx,hf _ hi hxy (mem_inter.mp hyi).2⟩
  exact mem_singleton.mp (h ▸ hxi : x ∈ ({y} : Finset α))

theorem fixed_count (hW : W ⊆ Y) (hF : F ⊆ Y.powerset)
    (hfix : ∀ I ∈ F, ∀ J ∈ F, ∀ x ∈ W, x ∈ I → x ∈ J) (hg : g ≤ W.card) :
    F.card * 2^g ≤ 2^Y.card := by
  have hv : Varies F (Y \ W) := by
    intro I hi J hj x hx hn
    exact mem_sdiff.mpr ⟨mem_powerset.mp (hF hi) hx,fun h => hn (hfix I hi J hj x h hx)⟩
  calc
    F.card * 2^g ≤ 2^(Y \ W).card * 2^W.card :=
      Nat.mul_le_mul hv.card (Nat.pow_le_pow_right (by decide) hg)
    _ = 2^Y.card := by rw [← Nat.pow_add,card_sdiff_add_card_eq_card hW]

end Erdos1183.Terminal
