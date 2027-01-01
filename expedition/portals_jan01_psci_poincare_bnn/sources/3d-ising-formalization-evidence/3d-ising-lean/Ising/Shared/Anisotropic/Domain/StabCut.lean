import Ising.Shared.Lattice.Clusters.ClusterDirDegree
import Ising.Shared.Lattice.Clusters.ClusterExtent

/-!
# Cut degree of the cluster weights and the sharp extent of a cluster

For a bond set `U` and a direction `d`, `combT_levels U d` is the set of levels `c` such that `U`
has a bond `{x, x + e_d}` with `x d = c`, i.e. the set of the cuts `x d = c + 1/2` crossed by `U`,
and `combT_cutCount U d` is the number of these cuts.

* An even bond set crosses every cut an even number of times (`combT_even_card_level`), so
  `2 · combT_cutCount E d ≤ dirCount E d` (`combT_two_mul_cutCount_le_dirCount`).
* The coefficient of `m` in `clusterWeight G` vanishes as soon as `G` crosses more than `m d`
  cuts in the direction `d` (`combT_coeff_clusterWeight_eq_zero_of_cutCount`): the coefficient
  is a combination of products of even-subgraph monomials whose union is `G`, and every cut
  crossed by `G` is crossed at least twice in total.
* Hence two sites of a bond set with a nonzero coefficient at `m` differ by at most `m d` in the
  coordinate `d` (`combT_clusterWeight_dirExtent`): a cluster contributing at transverse order
  `u^j` spans at most `j + 1` levels. This halves the bound `2 m d` of `clusterWeight_dirExtent`.

The Möbius argument is that of `ClusterDirDegree.lean`, with the number of bonds in direction `d`
replaced by the number of cuts crossed in direction `d`.
-/

open Classical

namespace Ising3D

/-- The levels of the cuts in the direction `d` crossed by `U`: the values `x d` over the bonds
`(x, d)` of `U` in the direction `d`. -/
def combT_levels (U : Finset Bond) (d : Fin 3) : Finset ℤ :=
  (U.filter fun b ↦ b.2 = d).image fun b ↦ b.1 d

/-- The number of cuts `x d = c + 1/2` crossed by the bond set `U`. -/
def combT_cutCount (U : Finset Bond) (d : Fin 3) : ℕ := (combT_levels U d).card

/-- The levels crossed by a bond set grow with the bond set. -/
theorem combT_levels_mono {U V : Finset Bond} (h : U ⊆ V) (d : Fin 3) :
    combT_levels U d ⊆ combT_levels V d :=
  Finset.image_subset_image (Finset.filter_subset_filter _ h)

/-- The levels crossed by a union are the union of the levels crossed. -/
theorem combT_levels_union (U V : Finset Bond) (d : Fin 3) :
    combT_levels (U ∪ V) d = combT_levels U d ∪ combT_levels V d := by
  rw [combT_levels, Finset.filter_union, Finset.image_union]
  rfl

/-- The cut count is subadditive under unions. -/
theorem combT_cutCount_union_le (U V : Finset Bond) (d : Fin 3) :
    combT_cutCount (U ∪ V) d ≤ combT_cutCount U d + combT_cutCount V d := by
  rw [combT_cutCount, combT_levels_union]
  exact Finset.card_union_le _ _

/-- The empty bond set crosses no cut. -/
theorem combT_cutCount_empty (d : Fin 3) : combT_cutCount ∅ d = 0 := by
  simp [combT_cutCount, combT_levels]

/-- An even bond set crosses every cut an even number of times: the number of its bonds
`(x, d)` with `x d = c` is even. -/
theorem combT_even_card_level (E : Finset Bond) (hE : IsEvenSet E) (d : Fin 3) (c : ℤ) :
    Even (E.filter fun b ↦ b.2 = d ∧ b.1 d = c).card := by
  have key := sum_endpoints_eq_sum_bondDegree E fun x : Site ↦ if x d ≤ c then (1 : ℕ) else 0
  have h1 : ∀ b ∈ E, ((if b.1 d ≤ c then (1 : ℕ) else 0) +
      if (b.1 + unitVec b.2) d ≤ c then 1 else 0) =
      (if b.2 = d ∧ b.1 d = c then 1 else 0) +
        2 * (if (b.1 + unitVec b.2) d ≤ c then 1 else 0) := by
    intro b _
    rw [add_unitVec_apply]
    by_cases hb : b.2 = d
    · simp only [hb, true_and, ↓reduceIte]
      split_ifs <;> omega
    · simp only [hb, false_and, ↓reduceIte, add_zero]
      split_ifs <;> omega
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.card_filter] at key
  have h2 : Even (∑ x ∈ sitesOf E, bondDegree E x • if x d ≤ c then (1 : ℕ) else 0) :=
    Finset.even_sum _ fun x _ ↦ (hE x).nsmul_left _
  rw [← key, Nat.even_add] at h2
  exact h2.mpr (even_two_mul _)

/-- An even bond set has at least two bonds at every level it crosses:
`2 · combT_cutCount E d ≤ dirCount E d`. -/
theorem combT_two_mul_cutCount_le_dirCount (E : Finset Bond) (hE : IsEvenSet E) (d : Fin 3) :
    2 * combT_cutCount E d ≤ dirCount E d := by
  rw [dirCount, Finset.card_eq_sum_card_image (fun b ↦ b.1 d) (E.filter fun b ↦ b.2 = d),
    combT_cutCount, combT_levels, Finset.card_eq_sum_ones, Finset.mul_sum]
  refine Finset.sum_le_sum fun c hc ↦ ?_
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hc
  have hpos : 0 < ((E.filter fun b ↦ b.2 = d).filter fun a ↦ a.1 d = b.1 d).card :=
    Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, rfl⟩⟩
  have hev : Even ((E.filter fun b ↦ b.2 = d).filter fun a ↦ a.1 d = b.1 d).card := by
    rw [Finset.filter_filter]
    exact combT_even_card_level E hE d _
  obtain ⟨r, hr⟩ := hev
  omega

/-! ### The Möbius argument with the cut count -/

/-- The functions of bond sets spanned by the indicators `H ↦ [U ⊆ H]` of the bond sets `U`
crossing at most `n` cuts in the direction `d`. -/
def combT_lowCut (d : Fin 3) (n : ℕ) : Submodule ℚ (Finset Bond → ℚ) :=
  Submodule.span ℚ
    {f | ∃ U : Finset Bond, combT_cutCount U d ≤ n ∧ (fun H ↦ if U ⊆ H then 1 else 0) = f}

/-- The product of functions of cut degree `≤ n` and `≤ n'` has cut degree `≤ n + n'`. -/
theorem combT_mul_mem_lowCut {d : Fin 3} {n n' : ℕ} {f f' : Finset Bond → ℚ}
    (hf : f ∈ combT_lowCut d n) (hf' : f' ∈ combT_lowCut d n') :
    f * f' ∈ combT_lowCut d (n + n') := by
  have key : combT_lowCut d n * combT_lowCut d n' ≤ combT_lowCut d (n + n') := by
    rw [combT_lowCut, combT_lowCut, Submodule.span_mul_span]
    refine Submodule.span_mono (Set.mul_subset_iff.2 ?_)
    rintro _ ⟨U, hU, rfl⟩ _ ⟨U', hU', rfl⟩
    refine ⟨U ∪ U', (combT_cutCount_union_le U U' d).trans (by omega), ?_⟩
    funext H
    simp only [Finset.union_subset_iff, Pi.mul_apply]
    split_ifs <;> simp_all
  exact key (Submodule.mul_mem_mul hf hf')

/-- The Möbius transform at `G` of a function of cut degree `< combT_cutCount G d` vanishes. -/
theorem combT_sum_powerset_eq_zero_of_lowCut {d : Fin 3} {n : ℕ} {f : Finset Bond → ℚ}
    (hf : f ∈ combT_lowCut d n) {G : Finset Bond} (hG : n < combT_cutCount G d) :
    ∑ H ∈ G.powerset, (-1 : ℚ) ^ (G \ H).card * f H = 0 := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨U, hU, rfl⟩ := hf
    obtain ⟨b, hbG, hbU⟩ : ∃ b ∈ G, b ∉ U := by
      by_contra! hGU
      have hle : combT_cutCount G d ≤ combT_cutCount U d :=
        Finset.card_le_card (combT_levels_mono hGU d)
      omega
    obtain ⟨G', hb', rfl⟩ : ∃ G', b ∉ G' ∧ G = insert b G' :=
      ⟨G.erase b, Finset.notMem_erase b G, (Finset.insert_erase hbG).symm⟩
    rw [Finset.sum_powerset_insert hb', ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun H hH ↦ ?_
    dsimp only
    have hbH : b ∉ H := fun h ↦ hb' (Finset.mem_powerset.1 hH h)
    rw [Finset.insert_sdiff_of_notMem _ hbH, Finset.insert_sdiff_insert,
      Finset.sdiff_insert_of_notMem hb', Finset.card_insert_of_notMem (by simp [hb'])]
    simp only [Finset.subset_insert_iff_of_notMem hbU]
    ring
  | zero => simp
  | add f g _ _ hf hg => simp [mul_add, Finset.sum_add_distrib, hf, hg]
  | smul c f _ hf =>
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum, hf, mul_zero]

/-- On the subsets of `G`, `H ↦ coeff m (halfSeries H - 1)` has cut degree `≤ m d`: an even
bond set with `2 m d` bonds in the direction `d` crosses at most `m d` cuts. -/
theorem combT_exists_lowCut_coeff_halfSeries_sub_one (G : Finset Bond) (d : Fin 3)
    (m : Fin 3 →₀ ℕ) :
    ∃ f ∈ combT_lowCut d (m d),
      ∀ H ⊆ G, MvPowerSeries.coeff m (halfSeries H - 1) = f H := by
  refine ⟨(∑ E ∈ G.powerset, if IsEvenSet E ∧ halfMonomial E = m then
      (fun H ↦ if E ⊆ H then 1 else 0) else 0) -
      (if m = 0 then 1 else 0) • fun H ↦ if (∅ : Finset Bond) ⊆ H then 1 else 0,
    Submodule.sub_mem _ (Submodule.sum_mem _ fun E _ ↦ ?_)
      (Submodule.smul_mem _ _
        (Submodule.subset_span ⟨∅, by simp [combT_cutCount_empty], rfl⟩)),
    fun H hH ↦ ?_⟩
  · split_ifs with hE
    · have h1 : dirCount E d = 2 * halfMonomial E d := by
        simp only [halfMonomial, Finsupp.coe_equivFunOnFinite_symm]
        exact (Nat.two_mul_div_two_of_even (even_dirCount E hE.1 d)).symm
      have h2 := combT_two_mul_cutCount_le_dirCount E hE.1 d
      rw [h1, hE.2] at h2
      exact Submodule.subset_span ⟨E, by omega, rfl⟩
    · exact Submodule.zero_mem _
  · have hc : MvPowerSeries.coeff m (halfSeries H) =
        ∑ E ∈ H.powerset, if IsEvenSet E ∧ halfMonomial E = m then 1 else 0 := by
      simp only [halfSeries, halfPoly, evenSubsets, MvPolynomial.coeff_coe, map_sum,
        MvPolynomial.coeff_sum, Finset.sum_filter, ite_and]
      refine Finset.sum_congr rfl fun E _ ↦ ?_
      split_ifs <;> simp_all [MvPolynomial.coeff_monomial]
    rw [map_sub, hc, MvPowerSeries.coeff_one, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply]
    rw [← Finset.sum_subset (Finset.powerset_mono.2 hH) fun E _ hE ↦ by
      split_ifs <;> simp [Finset.mem_powerset.not.1 hE]]
    refine congrArg₂ _ (Finset.sum_congr rfl fun E hE ↦ ?_) (by simp)
    split_ifs <;> simp [Finset.mem_powerset.1 hE]

/-- On the subsets of `G`, `H ↦ coeff m ((halfSeries H - 1) ^ k)` has cut degree `≤ m d`. -/
theorem combT_exists_lowCut_coeff_pow (G : Finset Bond) (d : Fin 3) (k : ℕ) :
    ∀ m : Fin 3 →₀ ℕ, ∃ f ∈ combT_lowCut d (m d),
      ∀ H ⊆ G, MvPowerSeries.coeff m ((halfSeries H - 1) ^ k) = f H := by
  induction k with
  | zero =>
    intro m
    refine ⟨(if m = 0 then 1 else 0) • fun H ↦ if (∅ : Finset Bond) ⊆ H then 1 else 0,
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨∅, by simp [combT_cutCount_empty], rfl⟩),
      fun H _ ↦ ?_⟩
    simp [MvPowerSeries.coeff_one]
  | succ k ih =>
    intro m
    choose F hF hFH using ih
    choose g hg hgH using combT_exists_lowCut_coeff_halfSeries_sub_one G d
    refine ⟨∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, F p.1 * g p.2,
      Submodule.sum_mem _ fun p hp ↦ ?_, fun H hH ↦ ?_⟩
    · have hdeg : m d = p.1 d + p.2 d := by
        rw [← (Finset.HasAntidiagonal.mem_antidiagonal.1 hp), Finsupp.add_apply]
      rw [hdeg]
      exact combT_mul_mem_lowCut (hF _) (hg _)
    · rw [pow_succ, MvPowerSeries.coeff_mul, Finset.sum_apply]
      exact Finset.sum_congr rfl fun p _ ↦ by rw [hFH _ H hH, hgH _ H hH, Pi.mul_apply]

/-- **Cut-degree vanishing.** The coefficient of `m` in the cluster weight of `G` vanishes as
soon as `G` crosses more than `m d` cuts in some direction `d`. -/
theorem combT_coeff_clusterWeight_eq_zero_of_cutCount (G : Finset Bond) (m : Fin 3 →₀ ℕ)
    (d : Fin 3) (h : m d < combT_cutCount G d) :
    MvPowerSeries.coeff m (clusterWeight G) = 0 := by
  have hY : ∀ H : Finset Bond, MvPowerSeries.constantCoeff (halfSeries H - 1) = 0 := by
    intro H
    rw [map_sub, map_one, sub_eq_zero, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp only [halfSeries, halfPoly, MvPolynomial.coeff_coe, map_sum, MvPolynomial.coeff_sum,
      MvPolynomial.coeff_map, MvPolynomial.coeff_monomial]
    have h0 : halfMonomial ∅ = 0 := by
      ext i
      simp [halfMonomial, dirCount]
    rw [Finset.sum_eq_single_of_mem ∅ ?_ fun E hE hne ↦ ?_]
    · simp [h0]
    · simp [evenSubsets, IsEvenSet, bondDegree]
    · have hE' : IsEvenSet E := (Finset.mem_filter.1 hE).2
      have hcard := card_eq_two_mul_degree_halfMonomial E hE'
      have hne' : halfMonomial E ≠ 0 := fun h' ↦
        hne (Finset.card_eq_zero.1 (by simp [hcard, h']))
      simp [hne']
  have hlog : ∀ H : Finset Bond, MvPowerSeries.coeff m (logSeries H) =
      ∑ k ∈ Finset.range (m.degree + 1), PowerSeries.coeff k (PowerSeries.log ℚ) •
        MvPowerSeries.coeff m ((halfSeries H - 1) ^ k) := by
    intro H
    rw [logSeries, PowerSeries.coeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero (hY H))]
    refine finsum_eq_sum_of_support_subset _ fun k hk ↦ ?_
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hk'
    apply hk
    dsimp only
    rw [MvPowerSeries.coeff_of_lt_order, smul_zero]
    exact lt_of_lt_of_le (by exact_mod_cast (by omega : m.degree < k))
      (MvPowerSeries.le_order_pow_of_constantCoeff_eq_zero k (hY H))
  choose F hF hFH using combT_exists_lowCut_coeff_pow G d
  have hmem : (∑ k ∈ Finset.range (m.degree + 1),
      PowerSeries.coeff k (PowerSeries.log ℚ) • F k m) ∈ combT_lowCut d (m d) :=
    Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (hF k m)
  rw [← combT_sum_powerset_eq_zero_of_lowCut hmem h, clusterWeight, map_sum]
  refine Finset.sum_congr rfl fun H hH ↦ ?_
  rw [map_smul, smul_eq_mul, hlog, Finset.sum_apply]
  simp only [Pi.smul_apply, hFH _ _ H (Finset.mem_powerset.1 hH)]

/-! ### The sharp extent -/

/-- If `clusterWeight G ≠ 0`, the `d`-coordinates of two sites of `G` differ by at most the
number of cuts in the direction `d` crossed by `G`. -/
theorem combT_sub_le_cutCount {G : Finset Bond} (hG : clusterWeight G ≠ 0) (d : Fin 3)
    {x y : Site} (hx : x ∈ sitesOf G) (hy : y ∈ sitesOf G) : y d - x d ≤ combT_cutCount G d := by
  have hsub : Finset.Ico (x d) (y d) ⊆ combT_levels G d := by
    intro c hc
    rw [Finset.mem_Ico] at hc
    obtain ⟨b, hb, hbd, hbc⟩ := exists_crossing_bond hG d hx hy hc.1 hc.2
    exact Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, hbd⟩, hbc⟩
  have h₁ := Finset.card_le_card hsub
  rw [Int.card_Ico] at h₁
  rw [combT_cutCount]
  omega

/-- **Sharp extent.** If the coefficient of `q^{m 0} u^{m 1} v^{m 2}` in `clusterWeight G` is
nonzero, then any two sites of `G` differ by at most `m d` in the coordinate `d`. -/
theorem combT_clusterWeight_dirExtent (G : Finset Bond) (m : Fin 3 →₀ ℕ)
    (h : MvPowerSeries.coeff m (clusterWeight G) ≠ 0) (d : Fin 3) (x y : Site)
    (hx : x ∈ sitesOf G) (hy : y ∈ sitesOf G) : |x d - y d| ≤ (m d : ℤ) := by
  have hG : clusterWeight G ≠ 0 := fun h0 ↦ h (by rw [h0, map_zero])
  have hcut : combT_cutCount G d ≤ m d := by
    by_contra hlt
    exact h (combT_coeff_clusterWeight_eq_zero_of_cutCount G m d (not_le.mp hlt))
  have k₁ := combT_sub_le_cutCount hG d hx hy
  have k₂ := combT_sub_le_cutCount hG d hy hx
  rw [abs_le]
  constructor <;> omega

end Ising3D
