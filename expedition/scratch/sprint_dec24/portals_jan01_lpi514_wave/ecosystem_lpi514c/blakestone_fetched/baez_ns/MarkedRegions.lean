import ControlCost

/-!
# From marked cells to a lower bound on the number of singular sites

Finite deterministic part of the proof. The history may depend on both the
forcing and the initial data. We assume an analytic bound on its selected
energy, a cutoff identity on the unmarked region, and the local alternative.
No probability or fluid equation is encoded here.
-/

noncomputable section
open scoped BigOperators
namespace MarkedRegions
variable {ι : Type*} [DecidableEq ι]

/-- Subtract the exact balance on the complement. The sign for the defect
is essential. An inequality in the other direction would not suffice. -/
theorem subtract_identity {whole interior work left mu rem err : ℝ}
    (total : whole + mu ≤ work) (rest : interior + rem = left + err)
    (nonneg : rem ≤ mu) :
    whole - interior ≤ work - left - err := by
  linarith only [total, rest, nonneg]

/-- The term for marked cells is not charged to their disjoint neighborhoods
again when estimating energy. The parameters allow either zero marks or all
cells touching the interior singular set. -/
theorem absorb {marks large energy m Q Z D C : ℝ}
    (hc : 0 ≤ C)
    (count : large ≤ C*marks + energy + C*m + C*Q + (large+energy)/16 + D)
    (flux : energy ≤ C*m + C*Q + (large+energy)/16 + D)
    (initial : C*m ≤ (large+energy)/16 + C*Z)
    (nm : 0 ≤ marks) (nq : 0 ≤ Q) (nz : 0 ≤ Z) (nd : 0 ≤ D) :
    large + energy ≤ 2*C*marks + 6*(C*Z+C*Q+D) := by
  linarith only [count, flux, initial, mul_nonneg hc nm, mul_nonneg hc nq,
    mul_nonneg hc nz, nd]

/-- The set of cells is covered by neighborhoods of the separated sites.
There is no injectivity assumption for the map from cells to sites. -/
theorem marked_cover {α : Type*} [DecidableEq α] (marks : Finset ι)
    (points : Finset α) (touching : α → Finset ι) (A : ℕ)
    (covers : ∀ i ∈ marks, ∃ x ∈ points, i ∈ touching x)
    (bound : ∀ x ∈ points, (touching x).card ≤ A) :
    marks.card ≤ points.card * A := by
  have h : marks ⊆ points.biUnion touching := by
    intro i hi
    exact Finset.mem_biUnion.mpr (covers i hi)
  calc
    marks.card ≤ (points.biUnion touching).card := Finset.card_le_card h
    _ ≤ ∑ x ∈ points, (touching x).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ points, A := Finset.sum_le_sum bound
    _ = points.card * A := by simp

/-- Sites or control, uniformly over histories. X and g are normalized
local energy and squared force. The estimate on the marks can be obtained
by marked_cover, or trivially with no marks. -/
theorem sites_or_control (hits bad marks : Finset ι) (k : ι → ι → ℝ)
    (X g : ι → ℝ) (K I Q C Y m Z D A sites : ℝ)
    (hI : 0 ≤ I) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hQ : 0 ≤ Q) (hZ : 0 ≤ Z) (hD : 0 ≤ D)
    (hx : ∀ j ∈ bad, 0 ≤ X j) (hg : ∀ i ∈ hits, 0 ≤ g i)
    (hk : ∀ i ∈ hits, ∀ j ∈ bad, 0 ≤ k i j)
    (col : ∀ j ∈ bad, ∑ i ∈ hits, k i j ≤ K)
    (total : ∑ i ∈ hits, g i ≤ Q)
    (localTest : ∀ i ∈ hits, i ∉ bad → (∑ j ∈ bad, k i j * X j) ≤ 1 → 1 ≤ I * g i)
    (energy : (∑ j ∈ bad, X j) ≤ Y)
    (count : (bad.card : ℝ) ≤ C*marks.card + Y + C*m + C*Q +
      ((bad.card : ℝ)+Y)/16 + D)
    (flux : Y ≤ C*m + C*Q + ((bad.card : ℝ)+Y)/16 + D)
    (initial : C*m ≤ ((bad.card : ℝ)+Y)/16 + C*Z)
    (packing : (marks.card : ℝ) ≤ A * sites) :
    (hits.card : ℝ) - 6*(1+K)*(C*Z+D) ≤
      2*(1+K)*C*A*sites + (6*(1+K)*C+I)*Q := by
  have billed := ControlCost.cover hits bad k X g K I Q hI hx hg hk col total localTest
  have size := absorb hC count flux initial (Nat.cast_nonneg _) hQ hZ hD
  have a : (bad.card : ℝ) + K * (∑ j ∈ bad, X j) ≤
      (1+K)*((bad.card : ℝ)+Y) := by
    linarith only [mul_le_mul_of_nonneg_left energy hK, energy,
      Finset.sum_nonneg hx, mul_nonneg hK (Nat.cast_nonneg (α := ℝ) bad.card)]
  have b := mul_le_mul_of_nonneg_left size (add_nonneg zero_le_one hK)
  have c := mul_le_mul_of_nonneg_left packing (mul_nonneg (add_nonneg zero_le_one hK) hC)
  linarith only [a,b,c,billed]

/-- For admissible histories, remove hits leading to singular sites inside
the chosen window. Surviving hits need no marked-cell estimate. -/
theorem window (hits leads : Finset ι) (base force : ℝ)
    (rest : ((hits \ leads).card : ℝ) ≤ base + force) :
    (hits.card : ℝ) - base ≤ (leads.card : ℝ) + force := by
  have c : hits ⊆ (hits \ leads) ∪ leads := by
    intro i hi
    by_cases h : i ∈ leads
    · exact Finset.mem_union_right _ h
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi,h⟩)
  have card : (hits.card : ℝ) ≤ ((hits \ leads).card : ℝ) + (leads.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card c).trans (Finset.card_union_le _ _)
  linarith

#print axioms subtract_identity
#print axioms absorb
#print axioms marked_cover
#print axioms sites_or_control
#print axioms window
end MarkedRegions
