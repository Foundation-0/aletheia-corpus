/- Reading edition
Show that monomial domination passes to subsets and binary unions. Away from edge roots the Newton step either
gives domination on a sector or decreases both the positive slope and the trailing degree of its edge polynomial.
-/

module
public import P.Arithmetic.P.PolynomialValueSetsOnIntegerLattice
public import P.Arithmetic.M.MonomialDominationOnSectors

@[expose] public section

noncomputable section
namespace ArithmeticCore.Deduction2.BinaryValues2
open MvPolynomial

namespace SectorDomination

theorem monomial_dominant_of_subset {f : BinaryPolynomial2} {S S' : Set (ℚ × ℚ)} (h : S ⊆ S') (hS' : IsMonomialDominant f S') :
    IsMonomialDominant f S := by
  obtain ⟨c, hc, hc'⟩ := hS'
  exact ⟨c, hc, fun z hz => hc' z (h hz)⟩

theorem monomial_domination_union {f : BinaryPolynomial2} {S S' : Set (ℚ × ℚ)} (hS : IsMonomialDominant f S) (hS' : IsMonomialDominant f S') :
    IsMonomialDominant f (S ∪ S') := by
  obtain ⟨c, hc, h⟩ := hS
  obtain ⟨c', hc', h'⟩ := hS'
  refine ⟨min c c', lt_min hc hc', fun z hz m hm => ?_⟩
  have hmono : 0 ≤ |z.1| ^ m 0 * |z.2| ^ m 1 := by positivity
  rcases hz with hz | hz
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hmono).trans (h z hz m hm)
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hmono).trans (h' z hz m hm)

end SectorDomination

open SectorDomination in
theorem domination_of_away_root_bound : OffRootImpliesNewtonStep := by
  intro hHyp f lam μ htop hMuProp
  obtain ⟨m₀, hm₀, hw₀, ht₀, hTrail⟩ := exists_trailing_support htop
  have hWtLe : ∀ m ∈ f.support, wt lam m ≤ wt lam m₀ := by
    intro m hm
    rw [hw₀]
    exact htop.1 m hm
  by_cases hDominated5 : ∃ m ∈ f.support, m 0 < m₀ 0 ∧ m₀ 1 < m 1
  · right
    obtain ⟨m₁, hmOneMem, hmax⟩ := Finset.exists_max_image
      (f.support.filter fun m => m 0 < m₀ 0 ∧ m₀ 1 < m 1)
      (fun m => ((m 1 : ℚ) - m₀ 1) / ((m₀ 0 : ℚ) - m 0))
      (by
        obtain ⟨m, hm, h⟩ := hDominated5
        exact ⟨m, Finset.mem_filter.2 ⟨hm, h⟩⟩)
    obtain ⟨hm₁, hm1Prop, hm1Aux⟩ := Finset.mem_filter.1 hmOneMem
    set slope : ℚ := ((m₁ 1 : ℚ) - m₀ 1) / ((m₀ 0 : ℚ) - m₁ 0) with hAlphaDef
    have hd : (0 : ℚ) < (m₀ 0 : ℚ) - m₁ 0 := sub_pos.2 (by exact_mod_cast hm1Prop)
    have hn : (0 : ℚ) < (m₁ 1 : ℚ) - m₀ 1 := sub_pos.2 (by exact_mod_cast hm1Aux)
    have hpos : 0 < slope := div_pos hn hd
    have hAlphaMulDiff : slope * ((m₀ 0 : ℚ) - m₁ 0) = (m₁ 1 : ℚ) - m₀ 1 := div_mul_cancel₀ _ hd.ne'
    have hlt : slope < lam := by
      have hw1 : wt lam m₁ < wt lam m₀ := by
        refine lt_of_le_of_ne (hWtLe m₁ hm₁) fun h => ?_
        have := hTrail m₁ hm₁ (h.trans hw₀)
        omega
      simp only [wt] at hw1
      rw [hAlphaDef, div_lt_iff₀ hd]
      linarith
    have hleft : ∀ m ∈ f.support, m 0 < m₀ 0 → (m 1 : ℚ) ≤ m₀ 1 + slope * (m₀ 0 - m 0) := by
      intro m hm h0
      have hd' : (0 : ℚ) < (m₀ 0 : ℚ) - m 0 := sub_pos.2 (by exact_mod_cast h0)
      by_cases h1 : m₀ 1 < m 1
      · have hle : ((m 1 : ℚ) - m₀ 1) / ((m₀ 0 : ℚ) - m 0) ≤ slope :=
          hmax m (Finset.mem_filter.2 ⟨hm, h0, h1⟩)
        rw [div_le_iff₀ hd'] at hle
        linarith
      · push Not at h1
        have hm1Le : (m 1 : ℚ) ≤ m₀ 1 := by exact_mod_cast h1
        linarith [mul_pos hpos hd']
    have hright : ∀ m ∈ f.support, m₀ 0 < m 0 → wt slope m < wt slope m₀ := by
      intro m hm h0
      have hw := hWtLe m hm
      simp only [wt] at hw ⊢
      have hd' : (0 : ℚ) < (m 0 : ℚ) - m₀ 0 := sub_pos.2 (by exact_mod_cast h0)
      linarith [mul_pos (sub_pos.2 hlt) hd']
    have hTopWeight : IsMaxWeight f slope (wt slope m₀) := by
      refine ⟨fun m hm => ?_, m₀, hm₀, rfl⟩
      rcases lt_trichotomy (m 0) (m₀ 0) with h | h | h
      · have := hleft m hm h
        simp only [wt]
        linarith
      · have hw := hWtLe m hm
        simp only [wt] at hw ⊢
        rw [h] at hw ⊢
        linarith
      · exact (hright m hm h).le
    have hw₁ : wt slope m₁ = wt slope m₀ := by
      simp only [wt]
      linarith
    refine ⟨slope, wt slope m₀, hpos, hlt, hTopWeight, ?_, ?_, ?_⟩
    · rw [← ht₀]
      apply le_antisymm
      · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro N hN
        by_contra hNonzero
        obtain ⟨m, hm, hw, h0⟩ := exists_support_of_slice_coeff hNonzero
        have := hright m hm (by omega)
        linarith
      · apply Polynomial.le_natDegree_of_ne_zero
        rw [sliceEdge_coeff_of_mem hm₀ rfl]
        exact mem_support_iff.1 hm₀
    · rw [← ht₀]
      calc _ ≤ m₁ 0 := by
            apply Polynomial.natTrailingDegree_le_of_ne_zero
            rw [sliceEdge_coeff_of_mem hm₁ hw₁]
            exact mem_support_iff.1 hm₁
        _ < m₀ 0 := hm1Prop
    · obtain ⟨κ, C, hκ, hC, hdom⟩ := dominant_on_truncated_sector hm₀ hWtLe hleft
      refine ⟨κ, hκ, fun κ' hκ' => ?_⟩
      obtain ⟨c₀, hc₀, hD⟩ := hHyp f slope (wt slope m₀) κ' C hTopWeight hpos hκ'
      refine ⟨max C c₀, lt_of_lt_of_le (by linarith) (le_max_left _ _), ?_⟩
      refine monomial_dominant_of_subset ?_ (monomial_domination_union (hdom C (max C c₀) le_rfl (le_max_left _ _)) hD)
      intro z hz
      simp only [powerSector, rootStrips, curveNeighborhood, sectorRegion, Set.mem_sdiff, Set.mem_union, Set.mem_ofPred_eq] at hz ⊢
      obtain ⟨⟨hzInS, hzPowerUpper, hcLtZ2⟩, hnot⟩ := hz
      have hcZeroLtSnd : c₀ < (z.2 : ℝ) := lt_of_le_of_lt (le_max_right _ _) hcLtZ2
      by_cases hA : C * (z.2 : ℝ) ^ (slope : ℝ) ≤ z.1
      · exact Or.inl ⟨hzInS, hzPowerUpper, hcLtZ2, hA⟩
      · refine Or.inr ⟨⟨hzInS, (not_le.1 hA).le, hcZeroLtSnd⟩, ?_⟩
        rintro (⟨-, h2, -⟩ | ⟨a, ha, hm, h1, -⟩)
        · exact hnot (Or.inl ⟨hzInS, h2, hcLtZ2⟩)
        · exact hnot (Or.inr ⟨a, ha, hm, h1, hcLtZ2⟩)
  · left
    push Not at hDominated5
    obtain ⟨κ, C, hκ, hC, hdom⟩ := dominant_on_truncated_sector (slope := 0) hm₀ hWtLe fun m hm h0 => by
      have h1 : (m 1 : ℚ) ≤ m₀ 1 := by exact_mod_cast hDominated5 m hm h0
      linarith
    refine ⟨(⌈C⌉₊ : ℚ), κ, C, hκ, by linarith, ?_⟩
    change IsMonomialDominant f (powerSector lam κ C ∩ {z | ((⌈C⌉₊ : ℕ) : ℚ) < z.1})
    refine monomial_dominant_of_subset ?_ (hdom ((⌈C⌉₊ : ℕ) : ℚ) C ?_ le_rfl)
    · intro z hz
      simp only [powerSector, sectorRegion, Set.mem_inter_iff, Set.mem_ofPred_eq] at hz ⊢
      obtain ⟨⟨hzInS, hzPowerUpper, hcLtZ2⟩, hzRest⟩ := hz
      refine ⟨hzInS, hzPowerUpper, hcLtZ2, ?_⟩
      have hCeilLt : (((⌈C⌉₊ : ℕ) : ℚ) : ℝ) < (z.1 : ℝ) := by exact_mod_cast hzRest
      simp only [Rat.cast_zero, Real.rpow_zero, mul_one]
      exact hCeilLt.le
    · simp only [Rat.cast_natCast]
      exact Nat.le_ceil C

end ArithmeticCore.Deduction2.BinaryValues2
