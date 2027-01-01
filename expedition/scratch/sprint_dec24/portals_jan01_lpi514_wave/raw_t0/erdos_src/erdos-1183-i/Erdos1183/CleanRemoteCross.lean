import Erdos1183.TreeClaims

/-! A fast match between two arbitrary rows has a fixed list of
possible horizontal starts. This list requires no truncation or
restriction on the steps. -/

namespace Erdos1183.Tree.Remote.Shelf
open Finset Growth Growth.Design Word Terminal
open scoped Classical
noncomputable section

variable {U : Layout} {m e n j x y Z : ℕ} {v u : RunRow} (T : Shelf U m e)

def across (i n : ℕ) (v u : RunRow) : Finset ℕ :=
  if h : i ∈ U.hidden m e then
    (v.sites 0 ×ˢ u.sites 0).biUnion (starts (T.channel ⟨i,h⟩) (T.Y i) n)
  else ∅

def thinStarts (n : ℕ) (v u : RunRow) : Finset ℕ := T.near.biUnion fun i => T.across i n v u

theorem thinStarts_mem (hj : j < n) (hx : x ∈ v.sites j) (hy : y ∈ u.sites j)
    (ht : (T.slots n).thin x y) :
    j ∈ T.thinStarts n v u := by
  obtain ⟨i,hi,hh,hf⟩ := ht
  obtain ⟨a,ha,rfl⟩ := role hx
  obtain ⟨b,hb,rfl⟩ := role hy
  refine mem_biUnion.mpr ⟨i,hi,?_⟩
  rw [across,dite_eq_left hh]
  exact mem_biUnion.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,mem_filter.mpr ⟨mem_range.mpr hj,hf⟩⟩

theorem across_count (hz : ∀ i ≥ e, Z ≤ T.Y i) (i n : ℕ) (v u : RunRow) :
    (T.across i n v u).card * Z ≤ (v.gaps+1)*(u.gaps+1)*(128*n) := by
  unfold across
  split
  · rename_i h
    let I := v.sites 0 ×ˢ u.sites 0
    let F := starts (T.channel ⟨i,h⟩) (T.Y i) n
    have hs : I.card ≤ (v.gaps+1)*(u.gaps+1) := by
      rw [card_product]
      apply Nat.mul_le_mul <;> unfold RunRow.sites row <;>
        exact card_image_le.trans (card_range _).le
    refine (Nat.mul_le_mul card_biUnion_le (hz i (Layout.mem_hidden.mp h).2.1)).trans ?_
    rw [sum_mul]
    have hh : (∑ a ∈ I, (F a).card*T.Y i) ≤ ∑ _a ∈ I,128*n :=
      sum_le_sum fun a _ => starts_count (T.margins ⟨i,h⟩) n a
    simp only [sum_const,smul_eq_mul] at hh
    exact hh.trans (Nat.mul_le_mul_right _ hs)
  · simp

theorem thinStarts_count (hz : ∀ i ≥ e, Z ≤ T.Y i) (n : ℕ) (v u : RunRow) :
    (T.thinStarts n v u).card * Z ≤ T.near.card*((v.gaps+1)*(u.gaps+1)*(128*n)) := by
  unfold thinStarts
  refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
  rw [sum_mul]
  have h : (∑ i ∈ T.near, (T.across i n v u).card*Z) ≤
      ∑ _i ∈ T.near,(v.gaps+1)*(u.gaps+1)*(128*n) :=
    sum_le_sum fun i _ => T.across_count hz i n v u
  simpa only [sum_const,smul_eq_mul] using h

end
end Erdos1183.Tree.Remote.Shelf
