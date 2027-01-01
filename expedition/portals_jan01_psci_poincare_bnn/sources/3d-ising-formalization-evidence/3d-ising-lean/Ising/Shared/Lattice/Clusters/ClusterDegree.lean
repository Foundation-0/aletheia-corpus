import Ising.Shared.Lattice.Clusters.ClusterDefs
import Ising.Shared.Lattice.Graphs.EvenDirCount

/-!
# The cluster weight of `G` has order at least `|G| / 2`
-/

open Classical

namespace Ising3D

/-- An even bond set has `|E| = 2 · deg (halfMonomial E)`. -/
theorem card_eq_two_mul_degree_halfMonomial (E : Finset Bond) (hE : IsEvenSet E) :
    E.card = 2 * (halfMonomial E).degree := by
  rw [Finsupp.degree_eq_sum, Finset.mul_sum,
    Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  simp only [halfMonomial, Finsupp.coe_equivFunOnFinite_symm]
  exact (Nat.two_mul_div_two_of_even (even_dirCount E hE d)).symm

/-- The functions of bond sets spanned by the indicators `H ↦ [U ⊆ H]` with `|U| ≤ n`. -/
def lowDegree (n : ℕ) : Submodule ℚ (Finset Bond → ℚ) :=
  Submodule.span ℚ
    {f | ∃ U : Finset Bond, U.card ≤ n ∧ (fun H ↦ if U ⊆ H then 1 else 0) = f}

/-- The product of functions of bond-degree `≤ n` and `≤ n'` has bond-degree `≤ n + n'`. -/
theorem mul_mem_lowDegree {n n' : ℕ} {f f' : Finset Bond → ℚ} (hf : f ∈ lowDegree n)
    (hf' : f' ∈ lowDegree n') : f * f' ∈ lowDegree (n + n') := by
  have key : lowDegree n * lowDegree n' ≤ lowDegree (n + n') := by
    rw [lowDegree, lowDegree, Submodule.span_mul_span]
    refine Submodule.span_mono (Set.mul_subset_iff.2 ?_)
    rintro _ ⟨U, hU, rfl⟩ _ ⟨U', hU', rfl⟩
    refine ⟨U ∪ U', (Finset.card_union_le U U').trans (by omega), ?_⟩
    funext H
    simp only [Finset.union_subset_iff, Pi.mul_apply]
    split_ifs <;> simp_all
  exact key (Submodule.mul_mem_mul hf hf')

/-- The Möbius transform at `G` of a function of bond-degree `< |G|` vanishes. -/
theorem sum_powerset_neg_one_pow_mul_eq_zero {n : ℕ} {f : Finset Bond → ℚ}
    (hf : f ∈ lowDegree n) {G : Finset Bond} (hG : n < G.card) :
    ∑ H ∈ G.powerset, (-1 : ℚ) ^ (G \ H).card * f H = 0 := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨U, hU, rfl⟩ := hf
    obtain ⟨b, hbG, hbU⟩ : ∃ b ∈ G, b ∉ U := by
      by_contra! hGU
      exact absurd (Finset.card_le_card hGU) (by omega)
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

/-- On the subsets of `G`, `H ↦ coeff m (halfSeries H - 1)` has bond-degree `≤ 2 · deg m`. -/
theorem exists_lowDegree_coeff_halfSeries_sub_one (G : Finset Bond) (m : Fin 3 →₀ ℕ) :
    ∃ f ∈ lowDegree (2 * m.degree),
      ∀ H ⊆ G, MvPowerSeries.coeff m (halfSeries H - 1) = f H := by
  refine ⟨(∑ E ∈ G.powerset, if IsEvenSet E ∧ halfMonomial E = m then
      (fun H ↦ if E ⊆ H then 1 else 0) else 0) -
      (if m = 0 then 1 else 0) • fun H ↦ if (∅ : Finset Bond) ⊆ H then 1 else 0,
    Submodule.sub_mem _ (Submodule.sum_mem _ fun E _ ↦ ?_)
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨∅, by simp, rfl⟩)), fun H hH ↦ ?_⟩
  · split_ifs with hE
    · exact Submodule.subset_span
        ⟨E, (card_eq_two_mul_degree_halfMonomial E hE.1).trans (by rw [hE.2]) |>.le, rfl⟩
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

/-- On the subsets of `G`, `H ↦ coeff m ((halfSeries H - 1) ^ k)` has bond-degree
`≤ 2 · deg m`. -/
theorem exists_lowDegree_coeff_pow (G : Finset Bond) (k : ℕ) :
    ∀ m : Fin 3 →₀ ℕ, ∃ f ∈ lowDegree (2 * m.degree),
      ∀ H ⊆ G, MvPowerSeries.coeff m ((halfSeries H - 1) ^ k) = f H := by
  induction k with
  | zero =>
    intro m
    refine ⟨(if m = 0 then 1 else 0) • fun H ↦ if (∅ : Finset Bond) ⊆ H then 1 else 0,
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨∅, by simp, rfl⟩), fun H _ ↦ ?_⟩
    simp [MvPowerSeries.coeff_one]
  | succ k ih =>
    intro m
    choose F hF hFH using ih
    choose g hg hgH using exists_lowDegree_coeff_halfSeries_sub_one G
    refine ⟨∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, F p.1 * g p.2,
      Submodule.sum_mem _ fun p hp ↦ ?_, fun H hH ↦ ?_⟩
    · have hdeg : m.degree = p.1.degree + p.2.degree := by
        rw [← (Finset.HasAntidiagonal.mem_antidiagonal.1 hp), map_add]
      rw [hdeg, mul_add]
      exact mul_mem_lowDegree (hF _) (hg _)
    · rw [pow_succ, MvPowerSeries.coeff_mul, Finset.sum_apply]
      exact Finset.sum_congr rfl fun p _ ↦ by rw [hFH _ H hH, hgH _ H hH, Pi.mul_apply]

/-- The coefficient of `q^a u^b v^c` in `clusterWeight G` vanishes unless `|G| ≤ 2 (a + b + c)`:
a monomial of `clusterWeight G` comes from a family of even sub-bond-sets whose union is `G`. -/
theorem coeff_clusterWeight_eq_zero_of_card (G : Finset Bond) (m : Fin 3 →₀ ℕ)
    (h : 2 * m.degree < G.card) : MvPowerSeries.coeff m (clusterWeight G) = 0 := by
  have hY : ∀ H : Finset Bond, MvPowerSeries.constantCoeff (halfSeries H - 1) = 0 := by
    intro H
    rw [map_sub, map_one, sub_eq_zero, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp only [halfSeries, halfPoly, MvPolynomial.coeff_coe, map_sum, MvPolynomial.coeff_sum,
      MvPolynomial.coeff_map, MvPolynomial.coeff_monomial]
    have h0 : halfMonomial ∅ = 0 := by
      ext d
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
  choose F hF hFH using exists_lowDegree_coeff_pow G
  have hmem : (∑ k ∈ Finset.range (m.degree + 1),
      PowerSeries.coeff k (PowerSeries.log ℚ) • F k m) ∈ lowDegree (2 * m.degree) :=
    Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (hF k m)
  rw [← sum_powerset_neg_one_pow_mul_eq_zero hmem h, clusterWeight, map_sum]
  refine Finset.sum_congr rfl fun H hH ↦ ?_
  rw [map_smul, smul_eq_mul, hlog, Finset.sum_apply]
  simp only [Pi.smul_apply, hFH _ _ H (Finset.mem_powerset.1 hH)]

end Ising3D
