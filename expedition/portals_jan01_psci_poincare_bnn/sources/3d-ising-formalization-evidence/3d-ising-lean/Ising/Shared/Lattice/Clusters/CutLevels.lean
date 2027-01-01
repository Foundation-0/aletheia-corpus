import Ising.Shared.Lattice.Clusters.ClusterDirDegree
import Ising.Shared.Lattice.Clusters.ClusterExtent
import Ising.Shared.Lattice.Coefficients.RectangleCoeff

/-!
# A sharp extent bound for cluster weights

An even bond set crosses every level of a direction an even number of times, so a cluster that
contributes to the monomial `m` spans at most `m d` levels in direction `d`.
-/

namespace Ising3D

/-- The levels of the direction-`d` bonds of `E`: the `d`-coordinates of their base points. -/
def dirLevels (E : Finset Bond) (d : Fin 3) : Finset ℤ :=
  (E.filter fun b ↦ b.2 = d).image fun b ↦ b.1 d

/-- An even bond set has at least two direction-`d` bonds at each of its levels. -/
theorem two_mul_card_dirLevels_le_dirCount {E : Finset Bond} (hE : IsEvenSet E) (d : Fin 3) :
    2 * (dirLevels E d).card ≤ dirCount E d := by
  rw [dirCount, Finset.card_eq_sum_card_image (fun b : Bond ↦ b.1 d) (E.filter fun b ↦ b.2 = d),
    ← dirLevels, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun c hc ↦ ?_
  have hfib : ((E.filter fun b ↦ b.2 = d).filter fun b ↦ b.1 d = c) =
      E.filter fun b ↦ ¬(b.1 d ≤ c ↔ (b.1 + unitVec b.2) d ≤ c) := by
    ext b
    simp only [Finset.mem_filter, add_unitVec_apply, and_assoc]
    refine and_congr_right fun _ ↦ ?_
    by_cases h : b.2 = d
    · simp only [h, ↓reduceIte, true_and]
      omega
    · simp [h]
  obtain ⟨k, hk⟩ := even_card_filter_cross hE fun x : Site ↦ x d ≤ c
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hc
  have hpos : 0 < ((E.filter fun b ↦ b.2 = d).filter fun b' ↦ b'.1 d = b.1 d).card :=
    Finset.card_pos.2 ⟨b, Finset.mem_filter.2 ⟨hb, rfl⟩⟩
  rw [hfib] at hpos ⊢
  omega

open Classical

/-- The functions of bond sets spanned by the indicators `H ↦ [U ⊆ H]` such that the
direction-`d` bonds of `U` occupy at most `n` levels. -/
def lowLevelDegree (d : Fin 3) (n : ℕ) : Submodule ℚ (Finset Bond → ℚ) :=
  Submodule.span ℚ
    {f | ∃ U : Finset Bond, (dirLevels U d).card ≤ n ∧ (fun H ↦ if U ⊆ H then 1 else 0) = f}

/-- The number of direction-`d` levels is subadditive under unions. -/
theorem card_dirLevels_union_le (U U' : Finset Bond) (d : Fin 3) :
    (dirLevels (U ∪ U') d).card ≤ (dirLevels U d).card + (dirLevels U' d).card := by
  rw [dirLevels, dirLevels, dirLevels, Finset.filter_union, Finset.image_union]
  exact Finset.card_union_le _ _

/-- The product of functions of level degree `≤ n` and `≤ n'` has level degree `≤ n + n'`. -/
theorem mul_mem_lowLevelDegree {d : Fin 3} {n n' : ℕ} {f f' : Finset Bond → ℚ}
    (hf : f ∈ lowLevelDegree d n) (hf' : f' ∈ lowLevelDegree d n') :
    f * f' ∈ lowLevelDegree d (n + n') := by
  have key : lowLevelDegree d n * lowLevelDegree d n' ≤ lowLevelDegree d (n + n') := by
    rw [lowLevelDegree, lowLevelDegree, Submodule.span_mul_span]
    refine Submodule.span_mono (Set.mul_subset_iff.2 ?_)
    rintro _ ⟨U, hU, rfl⟩ _ ⟨U', hU', rfl⟩
    refine ⟨U ∪ U', (card_dirLevels_union_le U U' d).trans (by omega), ?_⟩
    funext H
    simp only [Finset.union_subset_iff, Pi.mul_apply]
    split_ifs <;> simp_all
  exact key (Submodule.mul_mem_mul hf hf')

/-- The Möbius transform at `G` of a function of level degree `< |dirLevels G d|` vanishes. -/
theorem sum_powerset_neg_one_pow_mul_eq_zero_of_lowLevelDegree {d : Fin 3} {n : ℕ}
    {f : Finset Bond → ℚ} (hf : f ∈ lowLevelDegree d n) {G : Finset Bond}
    (hG : n < (dirLevels G d).card) :
    ∑ H ∈ G.powerset, (-1 : ℚ) ^ (G \ H).card * f H = 0 := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨U, hU, rfl⟩ := hf
    obtain ⟨b, hbG, hbU⟩ : ∃ b ∈ G, b ∉ U := by
      by_contra! hGU
      have hle : (dirLevels G d).card ≤ (dirLevels U d).card :=
        Finset.card_le_card (Finset.image_subset_image (Finset.filter_subset_filter _ hGU))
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

/-- On the subsets of `G`, `H ↦ coeff m (halfSeries H - 1)` has level degree `≤ m d`. -/
theorem exists_lowLevelDegree_coeff_halfSeries_sub_one (G : Finset Bond) (d : Fin 3)
    (m : Fin 3 →₀ ℕ) :
    ∃ f ∈ lowLevelDegree d (m d),
      ∀ H ⊆ G, MvPowerSeries.coeff m (halfSeries H - 1) = f H := by
  refine ⟨(∑ E ∈ G.powerset, if IsEvenSet E ∧ halfMonomial E = m then
      (fun H ↦ if E ⊆ H then 1 else 0) else 0) -
      (if m = 0 then 1 else 0) • fun H ↦ if (∅ : Finset Bond) ⊆ H then 1 else 0,
    Submodule.sub_mem _ (Submodule.sum_mem _ fun E _ ↦ ?_)
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨∅, by simp [dirLevels], rfl⟩)),
    fun H hH ↦ ?_⟩
  · split_ifs with hE
    · have h1 : dirCount E d = 2 * halfMonomial E d := by
        simp only [halfMonomial, Finsupp.coe_equivFunOnFinite_symm]
        exact (Nat.two_mul_div_two_of_even (even_dirCount E hE.1 d)).symm
      have h2 := two_mul_card_dirLevels_le_dirCount hE.1 d
      exact Submodule.subset_span ⟨E, by rw [← hE.2]; omega, rfl⟩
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

/-- On the subsets of `G`, `H ↦ coeff m ((halfSeries H - 1) ^ k)` has level degree `≤ m d`. -/
theorem exists_lowLevelDegree_coeff_pow (G : Finset Bond) (d : Fin 3) (k : ℕ) :
    ∀ m : Fin 3 →₀ ℕ, ∃ f ∈ lowLevelDegree d (m d),
      ∀ H ⊆ G, MvPowerSeries.coeff m ((halfSeries H - 1) ^ k) = f H := by
  induction k with
  | zero =>
    intro m
    refine ⟨(if m = 0 then 1 else 0) • fun H ↦ if (∅ : Finset Bond) ⊆ H then 1 else 0,
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨∅, by simp [dirLevels], rfl⟩),
      fun H _ ↦ ?_⟩
    simp [MvPowerSeries.coeff_one]
  | succ k ih =>
    intro m
    choose F hF hFH using ih
    choose g hg hgH using exists_lowLevelDegree_coeff_halfSeries_sub_one G d
    refine ⟨∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, F p.1 * g p.2,
      Submodule.sum_mem _ fun p hp ↦ ?_, fun H hH ↦ ?_⟩
    · have hdeg : m d = p.1 d + p.2 d := by
        rw [← (Finset.HasAntidiagonal.mem_antidiagonal.1 hp), Finsupp.add_apply]
      rw [hdeg]
      exact mul_mem_lowLevelDegree (hF _) (hg _)
    · rw [pow_succ, MvPowerSeries.coeff_mul, Finset.sum_apply]
      exact Finset.sum_congr rfl fun p _ ↦ by rw [hFH _ H hH, hgH _ H hH, Pi.mul_apply]

/-- The coefficient of `m` in the cluster weight of `G` vanishes if the direction-`d` bonds of
`G` occupy more than `m d` levels. -/
theorem coeff_clusterWeight_eq_zero_of_dirLevels (G : Finset Bond) (m : Fin 3 →₀ ℕ) (d : Fin 3)
    (h : m d < (dirLevels G d).card) : MvPowerSeries.coeff m (clusterWeight G) = 0 := by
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
  choose F hF hFH using exists_lowLevelDegree_coeff_pow G d
  have hmem : (∑ k ∈ Finset.range (m.degree + 1),
      PowerSeries.coeff k (PowerSeries.log ℚ) • F k m) ∈ lowLevelDegree d (m d) :=
    Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (hF k m)
  rw [← sum_powerset_neg_one_pow_mul_eq_zero_of_lowLevelDegree hmem h, clusterWeight, map_sum]
  refine Finset.sum_congr rfl fun H hH ↦ ?_
  rw [map_smul, smul_eq_mul, hlog, Finset.sum_apply]
  simp only [Pi.smul_apply, hFH _ _ H (Finset.mem_powerset.1 hH)]

/-- Sharp direction-wise extent: if the cluster weight of `G` has a non-zero coefficient at `m`,
two sites of `G` differ by at most `m d` in the coordinate `d`. -/
theorem clusterWeight_dirExtent_tight (G : Finset Bond) (m : Fin 3 →₀ ℕ)
    (h : MvPowerSeries.coeff m (clusterWeight G) ≠ 0) (d : Fin 3) (x y : Site)
    (hx : x ∈ sitesOf G) (hy : y ∈ sitesOf G) : |x d - y d| ≤ (m d : ℤ) := by
  have hG : clusterWeight G ≠ 0 := fun h0 ↦ h (by rw [h0, map_zero])
  have hcard : (dirLevels G d).card ≤ m d := by
    by_contra hlt
    exact h (coeff_clusterWeight_eq_zero_of_dirLevels G m d (not_le.mp hlt))
  have key : ∀ {x y : Site}, x ∈ sitesOf G → y ∈ sitesOf G → y d - x d ≤ (m d : ℤ) := by
    intro x y hx hy
    have hsub : Finset.Ico (x d) (y d) ⊆ dirLevels G d := by
      intro c hc
      rw [Finset.mem_Ico] at hc
      obtain ⟨b, hb, hbd, hbc⟩ := exists_crossing_bond hG d hx hy hc.1 hc.2
      exact Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, hbd⟩, hbc⟩
    have h₁ := Finset.card_le_card hsub
    rw [Int.card_Ico] at h₁
    omega
  have k₁ := key hx hy
  have k₂ := key hy hx
  rw [abs_le]
  constructor <;> omega

end Ising3D
