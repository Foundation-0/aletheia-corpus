import Erdos1183.TerminalConicTest

/-! A maximal family of disjoint columns controls the number of
physical sites, with no condition on either spacing. -/

namespace Erdos1183.Terminal.Conic
open Finset
open scoped Classical

variable {a b d x K r s y : ℕ}

def expanded (b d r : ℕ) :=
  Erdos1183.Terminal.row b d (2*r) ∪ (range (r+1)).image fun i => b-i*d

theorem expanded_card (b d r : ℕ) : (expanded b d r).card ≤ 3*r+2 := by
  unfold expanded Erdos1183.Terminal.row
  refine (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans ?_)
  rw [card_range,card_range]
  omega

theorem expands (h : ¬ Disjoint (Erdos1183.Terminal.row a d r)
    (Erdos1183.Terminal.row b d r)) :
    Erdos1183.Terminal.row a d r ⊆ expanded b d r := by
  obtain ⟨z,hz,hz'⟩ := not_disjoint_iff.mp h
  obtain ⟨i,hi,he⟩ := mem_row.mp hz
  obtain ⟨j,hj,he'⟩ := mem_row.mp hz'
  intro y hy
  obtain ⟨t,ht,rfl⟩ := mem_row.mp hy
  rcases le_total i (j+t) with hh|hh
  · refine mem_union_left _ (mem_row.mpr ⟨j+t-i,by omega,?_⟩)
    rw [Nat.sub_mul,add_mul]
    have := Nat.mul_le_mul_right d hh
    rw [add_mul] at this
    omega
  refine mem_union_right _ (mem_image.mpr ⟨i-(j+t),mem_range.mpr (by omega),?_⟩)
  rw [Nat.sub_mul,add_mul]
  have := Nat.mul_le_mul_right d hh
  rw [add_mul] at this
  omega

theorem covered_columns (a x d K r : ℕ) :
    ∃ D ⊆ range (K+1), D.Nonempty ∧
      (D : Set ℕ).PairwiseDisjoint (column a x d r) ∧
      (rectangle a x d K r).card ≤ D.card*(3*r+2) := by
  let C := column a x d r
  let L := (range (K+1)).powerset.filter fun I : Finset ℕ => (I : Set ℕ).PairwiseDisjoint C
  have he : L.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp⟩⟩
  obtain ⟨D,hD,hmax⟩ := exists_max_image L Finset.card he
  obtain ⟨hs,hd⟩ := mem_filter.mp hD
  have hsub := mem_powerset.mp hs
  have hcov : ∀ i ∈ range (K+1), ∃ j ∈ D, ¬Disjoint (C i) (C j) := by
    intro i hi
    by_contra! hu
    have hn : i ∉ D := fun h => disjoint_left.mp (hu _ h) row_first row_first
    have hh : insert i D ∈ L := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hi hsub),?_⟩
      rw [coe_insert]
      exact hd.insert (fun j hj _ => hu j hj)
    have := hmax _ hh
    rw [card_insert_of_notMem hn] at this
    omega
  obtain ⟨j,hj,_⟩ := hcov 0 (mem_range.mpr (Nat.succ_pos _))
  refine ⟨D,hsub,⟨j,hj⟩,hd,?_⟩
  let E (j : ℕ) := expanded (a+j*x) d r
  have h : rectangle a x d K r ⊆ D.biUnion E := by
    intro y hy
    obtain ⟨i,hi,hy⟩ := mem_biUnion.mp hy
    obtain ⟨j,hj,h⟩ := hcov i hi
    exact mem_biUnion.mpr ⟨j,hj,expands h hy⟩
  exact (card_le_card h).trans (card_biUnion_le_card_mul _ _ _ (fun _ _ => expanded_card ..))

end Erdos1183.Terminal.Conic
