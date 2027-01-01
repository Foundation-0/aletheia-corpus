import Ising.Shared.HighField.LatticeGas.GasClusterDefs

/-!
# Degree bound for lattice-gas cluster weights
-/

open scoped Polynomial PowerSeries

namespace Ising3D

/-- The real functions of site sets spanned by the indicators `T ↦ [U ⊆ T]` with `|U| ≤ n`. -/
def siteLowDegree (n : ℕ) : Submodule ℝ (Finset Site → ℝ) :=
  Submodule.span ℝ
    {f | ∃ U : Finset Site, U.card ≤ n ∧ (fun T ↦ if U ⊆ T then 1 else 0) = f}

/-- The product of functions of site-degree `≤ n` and `≤ n'` has site-degree `≤ n + n'`. -/
theorem mul_mem_siteLowDegree {n n' : ℕ} {f f' : Finset Site → ℝ} (hf : f ∈ siteLowDegree n)
    (hf' : f' ∈ siteLowDegree n') : f * f' ∈ siteLowDegree (n + n') := by
  have key : siteLowDegree n * siteLowDegree n' ≤ siteLowDegree (n + n') := by
    rw [siteLowDegree, siteLowDegree, Submodule.span_mul_span]
    refine Submodule.span_mono (Set.mul_subset_iff.2 ?_)
    rintro _ ⟨U, hU, rfl⟩ _ ⟨U', hU', rfl⟩
    refine ⟨U ∪ U', (Finset.card_union_le U U').trans (by omega), ?_⟩
    funext T
    simp only [Finset.union_subset_iff, Pi.mul_apply]
    split_ifs <;> simp_all
  exact key (Submodule.mul_mem_mul hf hf')

/-- The Möbius transform at `T` of a function of site-degree `< |T|` vanishes. -/
theorem sum_powerset_neg_one_pow_mul_eq_zero_of_siteLowDegree {n : ℕ} {f : Finset Site → ℝ}
    (hf : f ∈ siteLowDegree n) {T : Finset Site} (hT : n < T.card) :
    ∑ T' ∈ T.powerset, (-1 : ℝ) ^ (T \ T').card * f T' = 0 := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨U, hU, rfl⟩ := hf
    obtain ⟨b, hbT, hbU⟩ : ∃ b ∈ T, b ∉ U := by
      by_contra! hTU
      exact absurd (Finset.card_le_card hTU) (by omega)
    obtain ⟨T₀, hb', rfl⟩ : ∃ T₀, b ∉ T₀ ∧ T = insert b T₀ :=
      ⟨T.erase b, Finset.notMem_erase b T, (Finset.insert_erase hbT).symm⟩
    rw [Finset.sum_powerset_insert hb', ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun T' hT' ↦ ?_
    dsimp only
    have hbT' : b ∉ T' := fun h ↦ hb' (Finset.mem_powerset.1 hT' h)
    rw [Finset.insert_sdiff_of_notMem _ hbT', Finset.insert_sdiff_insert,
      Finset.sdiff_insert_of_notMem hb', Finset.card_insert_of_notMem (by simp [hb'])]
    simp only [Finset.subset_insert_iff_of_notMem hbU]
    ring
  | zero => simp
  | add f g _ _ hf hg => simp [mul_add, Finset.sum_add_distrib, hf, hg]
  | smul c f _ hf =>
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum, hf, mul_zero]

/-- The coefficient of `zʲ` in `subGasPoly Λ K T`. -/
theorem coeff_subGasPoly (Λ : Finset Site) (K : ℝ) (T : Finset Site) (j : ℕ) :
    PowerSeries.coeff j (subGasPoly Λ K T : ℝ⟦X⟧) =
      ∑ S ∈ T.powerset, if S.card = j then Real.exp (-2 * K * (cutCount Λ S : ℝ)) else 0 := by
  rw [subGasPoly, Polynomial.coeff_coe, Polynomial.finsetSum_coeff]
  exact Finset.sum_congr rfl fun S _ ↦ Polynomial.coeff_monomial_apply

/-- On the subsets of `T`, `T' ↦ coeff j (subGasPoly T' - 1)` has site-degree `≤ j`. -/
theorem exists_siteLowDegree_coeff_subGasPoly_sub_one (Λ : Finset Site) (K : ℝ)
    (T : Finset Site) (j : ℕ) :
    ∃ f ∈ siteLowDegree j, ∀ T' ⊆ T,
      PowerSeries.coeff j ((subGasPoly Λ K T' : ℝ⟦X⟧) - 1) = f T' := by
  refine ⟨(∑ S ∈ T.powerset, if S.card = j then
      Real.exp (-2 * K * (cutCount Λ S : ℝ)) • (fun T' ↦ if S ⊆ T' then 1 else 0) else 0) -
      (if j = 0 then 1 else 0) • fun T' ↦ if (∅ : Finset Site) ⊆ T' then 1 else 0,
    Submodule.sub_mem _ (Submodule.sum_mem _ fun S _ ↦ ?_)
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨∅, by simp, rfl⟩)), fun T' hT' ↦ ?_⟩
  · split_ifs with hS
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨S, hS.le, rfl⟩)
    · exact Submodule.zero_mem _
  · rw [map_sub, coeff_subGasPoly, PowerSeries.coeff_one, Pi.sub_apply, Finset.sum_apply,
      Pi.smul_apply]
    rw [← Finset.sum_subset (Finset.powerset_mono.2 hT') fun S _ hS ↦ by
      split_ifs <;> simp [Finset.mem_powerset.not.1 hS]]
    refine congrArg₂ _ (Finset.sum_congr rfl fun S hS ↦ ?_) (by simp)
    split_ifs <;> simp [Finset.mem_powerset.1 hS]

/-- On the subsets of `T`, `T' ↦ coeff j ((subGasPoly T' - 1) ^ k)` has site-degree `≤ j`. -/
theorem exists_siteLowDegree_coeff_pow (Λ : Finset Site) (K : ℝ) (T : Finset Site) (k : ℕ) :
    ∀ j : ℕ, ∃ f ∈ siteLowDegree j, ∀ T' ⊆ T,
      PowerSeries.coeff j (((subGasPoly Λ K T' : ℝ⟦X⟧) - 1) ^ k) = f T' := by
  induction k with
  | zero =>
    intro j
    refine ⟨(if j = 0 then 1 else 0) • fun T' ↦ if (∅ : Finset Site) ⊆ T' then 1 else 0,
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨∅, by simp, rfl⟩), fun T' _ ↦ ?_⟩
    simp [PowerSeries.coeff_one]
  | succ k ih =>
    intro j
    choose F hF hFH using ih
    choose g hg hgH using exists_siteLowDegree_coeff_subGasPoly_sub_one Λ K T
    refine ⟨∑ p ∈ Finset.HasAntidiagonal.antidiagonal j, F p.1 * g p.2,
      Submodule.sum_mem _ fun p hp ↦ ?_, fun T' hT' ↦ ?_⟩
    · rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hp]
      exact mul_mem_siteLowDegree (hF _) (hg _)
    · rw [pow_succ, PowerSeries.coeff_mul, Finset.sum_apply]
      exact Finset.sum_congr rfl fun p _ ↦ by rw [hFH _ T' hT', hgH _ T' hT', Pi.mul_apply]

/-- The coefficient of `zⁿ` in the cluster weight of `T` vanishes when `n < |T|`: a monomial of
the cluster weight comes from a family of sets of minus spins whose union is `T`. -/
theorem coeff_gasClusterWeight_eq_zero_of_card (Λ : Finset Site) (K : ℝ) (T : Finset Site)
    (n : ℕ) (h : n < T.card) : PowerSeries.coeff n (gasClusterWeight Λ K T) = 0 := by
  have hY : ∀ T' : Finset Site,
      PowerSeries.constantCoeff ((subGasPoly Λ K T' : ℝ⟦X⟧) - 1) = 0 := by
    intro T'
    rw [map_sub, map_one, sub_eq_zero, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      coeff_subGasPoly, Finset.sum_eq_single_of_mem ∅ (Finset.empty_mem_powerset T')
        fun S _ hS ↦ by simp [Finset.card_eq_zero, hS]]
    simp [cutCount]
  have hlog : ∀ T' : Finset Site, PowerSeries.coeff n (subGasLog Λ K T') =
      ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k (PowerSeries.log ℝ) •
        PowerSeries.coeff n (((subGasPoly Λ K T' : ℝ⟦X⟧) - 1) ^ k) := by
    intro T'
    rw [subGasLog, PowerSeries.coeff_subst'
      (PowerSeries.HasSubst.of_constantCoeff_zero' (hY T'))]
    refine finsum_eq_sum_of_support_subset _ fun k hk ↦ ?_
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hk'
    apply hk
    dsimp only
    rw [PowerSeries.coeff_of_lt_order (φ := ((subGasPoly Λ K T' : ℝ⟦X⟧) - 1) ^ k) n,
      smul_zero]
    exact lt_of_lt_of_le (by exact_mod_cast (by omega : n < k))
      (PowerSeries.le_order_pow_of_constantCoeff_eq_zero k (hY T'))
  choose F hF hFH using exists_siteLowDegree_coeff_pow Λ K T
  have hmem : (∑ k ∈ Finset.range (n + 1),
      PowerSeries.coeff k (PowerSeries.log ℝ) • F k n) ∈ siteLowDegree n :=
    Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (hF k n)
  rw [← sum_powerset_neg_one_pow_mul_eq_zero_of_siteLowDegree hmem h, gasClusterWeight, map_sum]
  refine Finset.sum_congr rfl fun T' hT' ↦ ?_
  rw [map_rat_smul, hlog, Finset.sum_apply, Rat.smul_def]
  simp only [Pi.smul_apply, hFH _ _ T' (Finset.mem_powerset.1 hT')]
  push_cast
  rfl

end Ising3D
