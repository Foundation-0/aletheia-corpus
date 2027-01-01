import Ising.Shared.Criticality.BoundaryConditions.Lattice

/-!
# FV-ADCS, lattice layer: boxes, lattice paths, cores, the boundary of a cube

* `adcsBox lo hi` is the box `∏_i [lo i, hi i] ⊆ ℤ³`; centred cubes (`adcsBox_cube_eq`) and
  cores (`adcsCore_eq_adcsBox`) are boxes.
* `adcs_box_walk`: two points of a box are joined by a walk of lattice bonds of the box whose
  length is the `ℓ¹` distance.
* The cores `adcsCore n a` are connected by their lattice bonds
  (`adcsCore_conn`), have `|cube n|` sites (`adcsCore_card`), are pairwise disjoint
  (`adcsCore_disjoint`) and lie in `cube ((2n+1) k + n)` for `a ∈ cube k`
  (`adcsCore_subset_cube`); a region has at most `3 |Λ|` lattice bonds
  (`adcs_card_latticeEdges_le`); the inner boundary of `cube M` has at most `6 (2M+1)²` sites
  (`adcs_card_adcsBdry_cube_le`).
-/

open Finset

namespace Ising3D

/-- The box `∏_i [lo i, hi i]` of `ℤ³`. -/
def adcsBox (lo hi : Site) : Finset Site := Fintype.piFinset fun i ↦ Finset.Icc (lo i) (hi i)

/-- Membership in a box. -/
theorem adcsBox_mem_iff {lo hi x : Site} : x ∈ adcsBox lo hi ↔ ∀ i, lo i ≤ x i ∧ x i ≤ hi i := by
  simp only [adcsBox, Fintype.mem_piFinset, Finset.mem_Icc]

/-- A centred cube is a box. -/
theorem adcsBox_cube_eq (M : ℕ) : cube M = adcsBox (fun _ ↦ -(M : ℤ)) (fun _ ↦ (M : ℤ)) := rfl

/-- A core is a box. -/
theorem adcsCore_eq_adcsBox (n : ℕ) (a : Site) :
    adcsCore n a = adcsBox (fun i ↦ (2 * (n : ℤ) + 1) * a i - n)
      (fun i ↦ (2 * (n : ℤ) + 1) * a i + n) := by
  ext y
  rw [adcsBox_mem_iff, adcsCore, Finset.mem_image]
  constructor
  · rintro ⟨c, hc, rfl⟩
    rw [mem_cube_iff_abs_le] at hc
    intro i
    have h := abs_le.1 (hc i)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    constructor <;> linarith [h.1, h.2]
  · intro h
    refine ⟨y - (2 * (n : ℤ) + 1) • a, ?_, sub_add_cancel _ _⟩
    rw [mem_cube_iff_abs_le]
    intro i
    have hi := h i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [abs_le]
    constructor <;> linarith [hi.1, hi.2]

/-- A lattice vector of `ℓ¹` norm zero vanishes. -/
theorem adcsL1_eq_zero {d : Site} (h : adcsL1 d = 0) : d = 0 := by
  funext i
  have h' := (Finset.sum_eq_zero_iff.1 h) i (Finset.mem_univ i)
  simpa using h'

/-- A unit step against a positive coordinate decreases the `ℓ¹` norm by one. -/
theorem adcsL1_sub_unitVec {d : Site} {i : Fin 3} (h : 0 < d i) :
    adcsL1 d = adcsL1 (d - unitVec i) + 1 := by
  unfold adcsL1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun j ↦ ((d - unitVec i) j).natAbs) (Finset.mem_univ i)]
  have h1 : ∀ j ∈ Finset.univ.erase i, ((d - unitVec i) j).natAbs = (d j).natAbs := by
    intro j hj
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    simp only [Pi.sub_apply, unitVec, Pi.single_eq_of_ne hji, sub_zero]
  rw [Finset.sum_congr rfl h1]
  have h2 : ((d - unitVec i) i).natAbs + 1 = (d i).natAbs := by
    simp only [Pi.sub_apply, unitVec, Pi.single_eq_same]
    omega
  omega

/-- A unit step against a negative coordinate decreases the `ℓ¹` norm by one. -/
theorem adcsL1_add_unitVec {d : Site} {i : Fin 3} (h : d i < 0) :
    adcsL1 d = adcsL1 (d + unitVec i) + 1 := by
  unfold adcsL1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun j ↦ ((d + unitVec i) j).natAbs) (Finset.mem_univ i)]
  have h1 : ∀ j ∈ Finset.univ.erase i, ((d + unitVec i) j).natAbs = (d j).natAbs := by
    intro j hj
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    simp only [Pi.add_apply, unitVec, Pi.single_eq_of_ne hji, add_zero]
  rw [Finset.sum_congr rfl h1]
  have h2 : ((d + unitVec i) i).natAbs + 1 = (d i).natAbs := by
    simp only [Pi.add_apply, unitVec, Pi.single_eq_same]
    omega
  omega

/-- **Lattice paths in a box.** Two points `y, z` of a box are joined by a walk of lattice
bonds of the box of length `‖z - y‖₁`: move one unit step at a time in a coordinate where the
two points differ; the walk stays in the box and the `ℓ¹` distance drops by one at each step.
-/
theorem adcs_box_walk (lo hi : Site) {y z : Site} (hy : y ∈ adcsBox lo hi)
    (hz : z ∈ adcsBox lo hi) :
    ∃ w : (SimpleGraph.fromEdgeSet (latticeEdges (adcsBox lo hi) : Set (Sym2 Site))).Walk y z,
      w.length = adcsL1 (z - y) := by
  induction' hN : adcsL1 (z - y) with N ih generalizing y
  · have hzy : y = z := (sub_eq_zero.1 (adcsL1_eq_zero hN)).symm
    subst hzy
    exact ⟨SimpleGraph.Walk.nil, rfl⟩
  · have hne : z - y ≠ 0 := by
      intro h0
      rw [h0] at hN
      simp [adcsL1] at hN
    obtain ⟨i, hzi⟩ : ∃ i, (z - y) i ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hne (funext hcon)
    rcases lt_or_gt_of_ne hzi with hneg | hpos
    · -- `z i < y i`: step down
      have hy'box : y - unitVec i ∈ adcsBox lo hi := by
        rw [adcsBox_mem_iff] at hy hz ⊢
        intro j
        by_cases hji : j = i
        · subst hji
          have h1 := hy j
          have h2 := hz j
          simp only [Pi.sub_apply, unitVec, Pi.single_eq_same] at hneg ⊢
          constructor <;> omega
        · simp only [Pi.sub_apply, unitVec, Pi.single_eq_of_ne hji, sub_zero]
          exact hy j
      have hL : adcsL1 (z - (y - unitVec i)) = N := by
        have h1 := adcsL1_add_unitVec hneg
        have e : z - (y - unitVec i) = z - y + unitVec i := by abel
        rw [e]
        omega
      obtain ⟨w, hw⟩ := ih hy'box hL
      have hadj : (SimpleGraph.fromEdgeSet
          (latticeEdges (adcsBox lo hi) : Set (Sym2 Site))).Adj y (y - unitVec i) := by
        rw [SimpleGraph.fromEdgeSet_adj]
        refine ⟨Finset.mem_coe.2 (mk_mem_latticeEdges_iff.2
          ⟨hy, hy'box, mem_bubbleNbrs.2 ⟨i, Or.inr rfl⟩⟩), fun h ↦ ?_⟩
        have h' := congrFun h i
        simp only [Pi.sub_apply, unitVec, Pi.single_eq_same] at h'
        omega
      exact ⟨SimpleGraph.Walk.cons hadj w, by rw [SimpleGraph.Walk.length_cons, hw]⟩
    · -- `y i < z i`: step up
      have hy'box : y + unitVec i ∈ adcsBox lo hi := by
        rw [adcsBox_mem_iff] at hy hz ⊢
        intro j
        by_cases hji : j = i
        · subst hji
          have h1 := hy j
          have h2 := hz j
          simp only [Pi.sub_apply, Pi.add_apply, unitVec, Pi.single_eq_same] at hpos ⊢
          constructor <;> omega
        · simp only [Pi.add_apply, unitVec, Pi.single_eq_of_ne hji, add_zero]
          exact hy j
      have hL : adcsL1 (z - (y + unitVec i)) = N := by
        have h1 := adcsL1_sub_unitVec hpos
        have e : z - (y + unitVec i) = z - y - unitVec i := by abel
        rw [e]
        omega
      obtain ⟨w, hw⟩ := ih hy'box hL
      have hadj : (SimpleGraph.fromEdgeSet
          (latticeEdges (adcsBox lo hi) : Set (Sym2 Site))).Adj y (y + unitVec i) := by
        rw [SimpleGraph.fromEdgeSet_adj]
        refine ⟨Finset.mem_coe.2 (mk_mem_latticeEdges_iff.2
          ⟨hy, hy'box, mem_bubbleNbrs.2 ⟨i, Or.inl rfl⟩⟩), fun h ↦ ?_⟩
        have h' := congrFun h i
        simp only [Pi.add_apply, unitVec, Pi.single_eq_same] at h'
        omega
      exact ⟨SimpleGraph.Walk.cons hadj w, by rw [SimpleGraph.Walk.length_cons, hw]⟩

/-- Two points of a box are connected by the lattice bonds of the box. -/
theorem adcsBox_conn (lo hi : Site) {y z : Site} (hy : y ∈ adcsBox lo hi)
    (hz : z ∈ adcsBox lo hi) : adcsConn (latticeEdges (adcsBox lo hi)) y z := by
  obtain ⟨w, -⟩ := adcs_box_walk lo hi hy hz
  exact ⟨w⟩

/-- A core is connected by its own lattice bonds. -/
theorem adcsCore_conn (n : ℕ) (a : Site) {y z : Site} (hy : y ∈ adcsCore n a)
    (hz : z ∈ adcsCore n a) : adcsConn (latticeEdges (adcsCore n a)) y z := by
  rw [adcsCore_eq_adcsBox] at hy hz ⊢
  exact adcsBox_conn _ _ hy hz

/-- Two points of a cube are joined by a walk of lattice bonds of the cube of length the `ℓ¹`
distance. -/
theorem adcs_cube_walk (M : ℕ) {y z : Site} (hy : y ∈ cube M) (hz : z ∈ cube M) :
    ∃ w : (SimpleGraph.fromEdgeSet (latticeEdges (cube M) : Set (Sym2 Site))).Walk y z,
      w.length = adcsL1 (z - y) :=
  adcs_box_walk _ _ hy hz

/-- A core has as many sites as the cube `cube n`. -/
theorem adcsCore_card (n : ℕ) (a : Site) : #(adcsCore n a) = #(cube n) :=
  Finset.card_image_of_injective _ (add_left_injective _)

/-- Distinct cores are disjoint. -/
theorem adcsCore_disjoint (n : ℕ) {a a' : Site} (h : a ≠ a') :
    Disjoint (adcsCore n a) (adcsCore n a') := by
  rw [Finset.disjoint_left]
  intro y hy hy'
  rw [adcsCore_eq_adcsBox, adcsBox_mem_iff] at hy hy'
  refine h (funext fun i ↦ ?_)
  have h1 := hy i
  have h2 := hy' i
  have hn : (0 : ℤ) ≤ n := Int.natCast_nonneg n
  rcases lt_trichotomy (a i) (a' i) with hlt | heq | hgt
  · exfalso
    have h3 : a i + 1 ≤ a' i := hlt
    nlinarith [mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℤ) ≤ 2 * (n : ℤ) + 1)]
  · exact heq
  · exfalso
    have h3 : a' i + 1 ≤ a i := hgt
    nlinarith [mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℤ) ≤ 2 * (n : ℤ) + 1)]

/-- The cores indexed by `cube k` lie in the cube of radius `(2n+1) k + n`. -/
theorem adcsCore_subset_cube (n k : ℕ) {a : Site} (ha : a ∈ cube k) :
    adcsCore n a ⊆ cube ((2 * n + 1) * k + n) := by
  intro y hy
  rw [adcsCore_eq_adcsBox, adcsBox_mem_iff] at hy
  rw [mem_cube_iff_abs_le] at ha ⊢
  intro i
  have h1 := hy i
  have h2 := abs_le.1 (ha i)
  have hn : (0 : ℤ) ≤ 2 * (n : ℤ) + 1 := by positivity
  rw [abs_le]
  push_cast
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h2.1 hn]
  · nlinarith [mul_le_mul_of_nonneg_left h2.2 hn]

/-- A finite region has at most three lattice bonds per site. -/
theorem adcs_card_latticeEdges_le (Λ : Finset Site) : #(latticeEdges Λ) ≤ 3 * #Λ := by
  refine Finset.card_image_le.trans ?_
  refine (Finset.card_le_card (Finset.filter_subset _ _)).trans ?_
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]

/-- The inner boundary of the cube `cube M` has at most `6 (2M+1)²` sites. -/
theorem adcs_card_adcsBdry_cube_le (M : ℕ) : #(adcsBdry (cube M)) ≤ 6 * (2 * M + 1) ^ 2 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · refine (Finset.card_le_card (adcsBdry_subset _)).trans ?_
    rw [bubble_card_cube]
    norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
    have hsub : adcsBdry (cube (m + 1)) ⊆ cube (m + 1) \ cube m := by
      intro x hx
      obtain ⟨hxΛ, hpos⟩ := adcsBdry_mem_iff.1 hx
      refine Finset.mem_sdiff.2 ⟨hxΛ, fun hxm ↦ ?_⟩
      have h0 : adcsNExt (cube (m + 1)) x = 0 := by
        rw [adcsNExt, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
        exact bubbleNbrs_subset_cube hxm
      omega
    refine (Finset.card_le_card hsub).trans ?_
    rw [Finset.card_sdiff, Finset.inter_eq_left.2 (cube_subset_cube (Nat.le_succ m)),
      bubble_card_cube, bubble_card_cube]
    refine Nat.sub_le_of_le_add ?_
    nlinarith [sq_nonneg m]

end Ising3D
