import Ising.Shared.Lattice.Currents.SourceDefs
import Ising.Shared.Lattice.Graphs.EvenDirCount

/-!
# Edge recursion for the source sums `W_G^A`
-/

namespace Ising3D

/-- Every site meets at most six bonds of a bond set. -/
theorem bondDegree_le_six (G : Finset Bond) (x : Site) : bondDegree G x ≤ 6 := by
  have hsub : G.filter (fun b ↦ b.1 = x ∨ b.1 + unitVec b.2 = x) ⊆
      (Finset.univ : Finset (Fin 3)).image (fun d ↦ (x, d)) ∪
        (Finset.univ : Finset (Fin 3)).image (fun d ↦ (x - unitVec d, d)) := by
    intro b hb
    obtain ⟨-, h | h⟩ := Finset.mem_filter.mp hb
    · subst h
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨b.2, Finset.mem_univ _, rfl⟩)
    · subst h
      exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨b.2, Finset.mem_univ _, by simp⟩)
  unfold bondDegree
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ 3 + 3 := Nat.add_le_add (Finset.card_image_le.trans (by simp))
        (Finset.card_image_le.trans (by simp))

/-- Removing a bond lowers the degree of each of its two endpoints by one and leaves the other
degrees unchanged. -/
theorem bondDegree_erase (G : Finset Bond) (b : Bond) (hb : b ∈ G) (x : Site) :
    bondDegree G x =
      bondDegree (G.erase b) x + if x = b.1 ∨ x = b.1 + unitVec b.2 then 1 else 0 := by
  unfold bondDegree
  rw [Finset.filter_erase]
  split_ifs with h
  · exact (Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨hb, h.imp Eq.symm Eq.symm⟩)).symm
  · rw [Finset.erase_eq_of_notMem fun hm ↦ h ((Finset.mem_filter.mp hm).2.imp Eq.symm Eq.symm),
      add_zero]

/-- A site is odd in `E` iff its degree in `E` is odd. -/
theorem mem_oddSites (E : Finset Bond) (x : Site) : x ∈ oddSites E ↔ Odd (bondDegree E x) := by
  unfold oddSites sitesOf
  rw [Finset.mem_filter]
  refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
  obtain ⟨b, hb⟩ : (E.filter fun b ↦ b.1 = x ∨ b.1 + unitVec b.2 = x).Nonempty := by
    rw [← Finset.card_pos]
    exact h.pos
  obtain ⟨hbE, h1 | h2⟩ := Finset.mem_filter.mp hb
  · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨b, hbE, h1⟩)
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, hbE, h2⟩)

/-- Adding a new bond toggles the oddness of its two endpoints. -/
theorem oddSites_insert (E : Finset Bond) (b : Bond) (hb : b ∉ E) :
    oddSites (insert b E) = symmDiff (oddSites E) {b.1, b.1 + unitVec b.2} := by
  ext x
  have hdeg := bondDegree_erase (insert b E) b (Finset.mem_insert_self b E) x
  rw [Finset.erase_insert hb] at hdeg
  rw [mem_oddSites, Finset.mem_symmDiff, mem_oddSites, hdeg, Finset.mem_insert,
    Finset.mem_singleton]
  split_ifs with h
  · rw [Nat.odd_add_one]
    tauto
  · rw [add_zero]
    tauto

/-- A site of degree zero is never an odd site: if `x ∈ A` has degree `0` in `G`, no
sub-bond-set of `G` has odd-site set `A`. -/
theorem sourceSum_eq_zero_of_bondDegree_eq_zero (G : Finset Bond) (A : Finset Site) (x : Site)
    (hx : x ∈ A) (h : bondDegree G x = 0) (v : ℂ) : sourceSum G A v = 0 := by
  unfold sourceSum
  refine Finset.sum_eq_zero fun E hE ↦ ?_
  exfalso
  obtain ⟨hEG, hEA⟩ := Finset.mem_filter.mp hE
  have hle : bondDegree E x ≤ bondDegree G x :=
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.mem_powerset.mp hEG))
  rw [← hEA, mem_oddSites] at hx
  have h0 : bondDegree E x = 0 := by omega
  rw [h0] at hx
  exact Nat.not_odd_zero hx

/-- The empty bond set has the single sub-bond-set `∅`, which has no odd site. -/
theorem sourceSum_empty_empty (v : ℂ) : sourceSum ∅ ∅ v = 1 := by
  rw [sourceSum, Finset.powerset_empty, Finset.sum_filter, Finset.sum_singleton]
  simp [oddSites, sitesOf]

/-- Edge recursion: split the sub-bond-sets of `G` according to whether they contain `b`. -/
theorem sourceSum_erase (G : Finset Bond) (b : Bond) (hb : b ∈ G) (A : Finset Site) (v : ℂ) :
    sourceSum G A v = sourceSum (G.erase b) A v +
      v * sourceSum (G.erase b) (symmDiff A {b.1, b.1 + unitVec b.2}) v := by
  simp only [sourceSum, Finset.sum_filter]
  conv_lhs => rw [← Finset.insert_erase hb]
  rw [Finset.sum_powerset_insert (Finset.notMem_erase b G), Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun E hE ↦ ?_
  have hbE : b ∉ E := fun h ↦ Finset.notMem_erase b G (Finset.mem_powerset.mp hE h)
  have hiff : symmDiff (oddSites E) {b.1, b.1 + unitVec b.2} = A ↔
      oddSites E = symmDiff A {b.1, b.1 + unitVec b.2} := by
    constructor
    · rintro rfl
      rw [symmDiff_symmDiff_cancel_right]
    · rintro h
      rw [h, symmDiff_symmDiff_cancel_right]
  rw [oddSites_insert E b hbE, Finset.card_insert_of_notMem hbE, pow_succ]
  simp only [hiff]
  split_ifs <;> ring

end Ising3D
