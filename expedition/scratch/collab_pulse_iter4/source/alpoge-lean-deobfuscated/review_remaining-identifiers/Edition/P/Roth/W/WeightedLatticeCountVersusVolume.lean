/- Reading edition
Compares the number of nonnegative integer points under a positive weighted linear
constraint with the volume of the corresponding real region, by covering lattice points
with unit half-open cubes.
-/

module
public import P.Roth.W.WeightedSimplexLatticeAndVolume

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2

private def unitCube {N : ℕ} (m : Fin N → ℕ) : Set (Fin N → ℝ) :=
  Set.univ.pi fun j => Set.Ico (m j : ℝ) (m j + 1)

private theorem mem_unitCube_iff {N : ℕ} {m : Fin N → ℕ} {u : Fin N → ℝ} :
    u ∈ unitCube m ↔ ∀ j, (m j : ℝ) ≤ u j ∧ u j < m j + 1 := by
  simp [unitCube]

private theorem measurableSet_unitCube {N : ℕ} (m : Fin N → ℕ) : MeasurableSet (unitCube m) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

private theorem volume_unitCube {N : ℕ} (m : Fin N → ℕ) :
    MeasureTheory.volume (unitCube m) = 1 := by
  rw [unitCube, Real.volume_pi_Ico]
  simp

private theorem volume_biUnion_unitCube {N : ℕ} (S : Finset (Fin N → ℕ)) :
    MeasureTheory.volume (⋃ m ∈ S, unitCube m) = S.card := by
  have hdisj : (S : Set (Fin N → ℕ)).PairwiseDisjoint unitCube := by
    intro a _ b _ hANeB
    refine Set.disjoint_left.mpr fun u hu hu' => hANeB (funext fun j => ?_)
    obtain ⟨h₁, h₂⟩ := mem_unitCube_iff.mp hu j
    obtain ⟨h₃, h₄⟩ := mem_unitCube_iff.mp hu' j
    have h₅ : a j < b j + 1 := by exact_mod_cast h₁.trans_lt h₄
    have h₆ : b j < a j + 1 := by exact_mod_cast h₃.trans_lt h₂
    omega
  rw [MeasureTheory.measure_biUnion_finset hdisj fun m _ => measurableSet_unitCube m]
  simp [volume_unitCube]

private theorem weighted_term_le_sum {N : ℕ} {w u : Fin N → ℝ} (hw : ∀ j, 0 < w j) (hu : ∀ j, 0 ≤ u j)
    (j : Fin N) : w j * u j ≤ ∑ k, w k * u k :=
  Finset.single_le_sum (f := fun k => w k * u k) (fun k _ => mul_nonneg (hw k).le (hu k))
    (Finset.mem_univ j)

private theorem finite_weighted_lattice_points {N : ℕ} {w : Fin N → ℝ} (hw : ∀ j, 0 < w j) (E : ℝ) :
    {m : Fin N → ℕ | ∑ j, w j * m j ≤ E}.Finite := by
  refine (Set.Finite.pi' fun j => Set.finite_Iic ⌈E / w j⌉₊).subset fun m hm j => ?_
  have h : w j * m j ≤ E :=
    (weighted_term_le_sum (u := fun k => (m k : ℝ)) hw (fun k => Nat.cast_nonneg _) j).trans hm
  have h' : (m j : ℝ) ≤ E / w j := by
    rw [le_div_iff₀ (hw j)]
    linarith
  exact Nat.cast_le.mp (h'.trans (Nat.le_ceil _))

private theorem volume_weighted_region_ne_top {N : ℕ} {w : Fin N → ℝ} (hw : ∀ j, 0 < w j) (E : ℝ)
    (P : (Fin N → ℝ) → Prop) :
    MeasureTheory.volume {u : Fin N → ℝ | (∀ j, 0 ≤ u j) ∧ ∑ j, w j * u j ≤ E ∧ P u} ≠ ⊤ := by
  refine ne_top_of_le_ne_top
    (isCompact_univ_pi fun j => isCompact_Icc (a := (0 : ℝ)) (b := E / w j)).measure_lt_top.ne
    (MeasureTheory.measure_mono fun u hu => ?_)
  refine Set.mem_univ_pi.mpr fun j => ⟨hu.1 j, ?_⟩
  rw [le_div_iff₀ (hw j), mul_comm]
  exact (weighted_term_le_sum hw hu.1 j).trans hu.2.1

theorem simplex_volume_le_lattice_count (N : ℕ) (w : Fin N → ℝ) (E : ℝ) (hw : ∀ j, 0 < w j) :
    (MeasureTheory.volume {u : Fin N → ℝ | (∀ j, 0 ≤ u j) ∧ ∑ j, w j * u j ≤ E}).toReal ≤
      ({m : Fin N → ℕ | ∑ j, w j * m j ≤ E}.ncard : ℝ) := by
  have hfin := finite_weighted_lattice_points hw E
  rw [Set.ncard_eq_toFinset_card _ hfin]
  have hle : MeasureTheory.volume {u : Fin N → ℝ | (∀ j, 0 ≤ u j) ∧ ∑ j, w j * u j ≤ E} ≤
      (hfin.toFinset.card : ENNReal) := by
    rw [← volume_biUnion_unitCube]
    refine MeasureTheory.measure_mono fun u hu => ?_
    have hm : ∀ j, ((⌊u j⌋₊ : ℕ) : ℝ) ≤ u j ∧ u j < (⌊u j⌋₊ : ℕ) + 1 := fun j =>
      ⟨Nat.floor_le (hu.1 j), Nat.lt_floor_add_one _⟩
    have hmem : (fun j => ⌊u j⌋₊) ∈ hfin.toFinset := by
      rw [Set.Finite.mem_toFinset]
      exact (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hm j).1 (hw j).le).trans hu.2
    exact Set.mem_biUnion hmem (mem_unitCube_iff.mpr hm)
  simpa using ENNReal.toReal_mono (ENNReal.natCast_ne_top _) hle

theorem restricted_lattice_count_le_volume (N : ℕ) (w : Fin N → ℝ) (X : Finset (Fin N)) (E V : ℝ)
    (hw : ∀ j, 0 < w j) :
    ({m : Fin N → ℕ | ∑ j, w j * m j ≤ E ∧ ∑ j ∈ X, w j * m j < V}.ncard : ℝ) ≤
      (MeasureTheory.volume {u : Fin N → ℝ | (∀ j, 0 ≤ u j) ∧ ∑ j, w j * u j ≤ E + ∑ j, w j ∧
        ∑ j ∈ X, w j * u j < V + ∑ j ∈ X, w j}).toReal := by
  have hfin : {m : Fin N → ℕ | ∑ j, w j * m j ≤ E ∧ ∑ j ∈ X, w j * m j < V}.Finite :=
    (finite_weighted_lattice_points hw E).subset fun m hm => hm.1
  rw [Set.ncard_eq_toFinset_card _ hfin]
  have hle : (hfin.toFinset.card : ENNReal) ≤ MeasureTheory.volume {u : Fin N → ℝ |
      (∀ j, 0 ≤ u j) ∧ ∑ j, w j * u j ≤ E + ∑ j, w j ∧
        ∑ j ∈ X, w j * u j < V + ∑ j ∈ X, w j} := by
    rw [← volume_biUnion_unitCube]
    refine MeasureTheory.measure_mono (Set.iUnion₂_subset fun m hm u hu => ?_)
    rw [Set.Finite.mem_toFinset] at hm
    have hc := mem_unitCube_iff.mp hu
    have hWeightedCoordLe : ∀ j, w j * u j ≤ w j * m j + w j := fun j => by
      have := mul_le_mul_of_nonneg_left (hc j).2.le (hw j).le
      linarith
    refine ⟨fun j => (Nat.cast_nonneg _).trans (hc j).1, ?_, ?_⟩
    · calc ∑ j, w j * u j ≤ ∑ j, (w j * m j + w j) := Finset.sum_le_sum fun j _ => hWeightedCoordLe j
        _ = ∑ j, w j * m j + ∑ j, w j := Finset.sum_add_distrib
        _ ≤ E + ∑ j, w j := by linarith [hm.1]
    · calc ∑ j ∈ X, w j * u j ≤ ∑ j ∈ X, (w j * m j + w j) :=
            Finset.sum_le_sum fun j _ => hWeightedCoordLe j
        _ = ∑ j ∈ X, w j * m j + ∑ j ∈ X, w j := Finset.sum_add_distrib
        _ < V + ∑ j ∈ X, w j := by linarith [hm.2]
  have hVolumeNeTop := volume_weighted_region_ne_top hw (E + ∑ j, w j) fun u => ∑ j ∈ X, w j * u j < V + ∑ j ∈ X, w j
  simpa using ENNReal.toReal_mono hVolumeNeTop hle

theorem lattice_count_volume_comparison : WeightedSimplexLatticeBounds := fun N w X E V hw =>
  ⟨simplex_volume_le_lattice_count N w E hw, restricted_lattice_count_le_volume N w X E V hw⟩

end ArithmeticCore.Roth2
