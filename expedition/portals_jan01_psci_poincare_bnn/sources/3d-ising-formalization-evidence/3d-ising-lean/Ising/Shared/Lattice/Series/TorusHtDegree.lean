import Ising.Shared.Foundations.Prelude

/-!
# Low-degree set functions and the order of a Möbius-transformed logarithm

A generic form, for finite subsets of an arbitrary type `α` and power series in one variable, of
the degree bound of the linked-cluster expansion.

* `torusHtLowDeg α n` is the space of functions `Finset α → ℚ` spanned by the indicators
  `H ↦ [U ⊆ H]` with `|U| ≤ n`.
* `torusHt_mul_mem_lowDeg`: the product of functions of degree `≤ n` and `≤ n'` has degree
  `≤ n + n'`.
* `torusHt_moebius_lowDeg_eq_zero`: the Möbius transform `Σ_{H ⊆ G} (-1)^{|G \ H|} f(H)` of a
  function of degree `< |G|` vanishes.
* `torusHt_coeff_moebius_log_eq_zero`: if `Y(H)` is a family of power series without constant
  term whose `j`-th coefficient has degree `≤ j` as a function of `H ⊆ G`, then the `j`-th
  coefficient of the Möbius transform of `H ↦ log (1 + Y(H))` at `G` vanishes for `j < |G|`.
-/

open PowerSeries

namespace Ising3D

/-- The functions of finite subsets of `α` spanned by the indicators `H ↦ [U ⊆ H]` with
`|U| ≤ n`. -/
def torusHtLowDeg (α : Type*) [DecidableEq α] (n : ℕ) : Submodule ℚ (Finset α → ℚ) :=
  Submodule.span ℚ
    {f | ∃ U : Finset α, U.card ≤ n ∧ (fun H ↦ if U ⊆ H then 1 else 0) = f}

/-- The product of set functions of degree `≤ n` and `≤ n'` has degree `≤ n + n'`. -/
theorem torusHt_mul_mem_lowDeg {α : Type*} [DecidableEq α] {n n' : ℕ} {f f' : Finset α → ℚ}
    (hf : f ∈ torusHtLowDeg α n) (hf' : f' ∈ torusHtLowDeg α n') :
    f * f' ∈ torusHtLowDeg α (n + n') := by
  have key : torusHtLowDeg α n * torusHtLowDeg α n' ≤ torusHtLowDeg α (n + n') := by
    rw [torusHtLowDeg, torusHtLowDeg, Submodule.span_mul_span]
    refine Submodule.span_mono (Set.mul_subset_iff.2 ?_)
    rintro _ ⟨U, hU, rfl⟩ _ ⟨U', hU', rfl⟩
    refine ⟨U ∪ U', (Finset.card_union_le U U').trans (by omega), ?_⟩
    funext H
    simp only [Finset.union_subset_iff, Pi.mul_apply]
    split_ifs <;> simp_all
  exact key (Submodule.mul_mem_mul hf hf')

/-- The Möbius transform at `G` of a set function of degree `< |G|` vanishes. -/
theorem torusHt_moebius_lowDeg_eq_zero {α : Type*} [DecidableEq α] {n : ℕ}
    {f : Finset α → ℚ} (hf : f ∈ torusHtLowDeg α n) {G : Finset α} (hG : n < G.card) :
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

/-- If the `j`-th coefficient of `Y(H)` has degree `≤ j` as a function of `H ⊆ G`, for every
`j`, then so has the `j`-th coefficient of every power `Y(H) ^ k`. -/
theorem torusHt_lowDeg_coeff_pow {α : Type*} [DecidableEq α] (G : Finset α)
    (Y : Finset α → ℚ⟦X⟧)
    (hY : ∀ j : ℕ, ∃ f ∈ torusHtLowDeg α j, ∀ H ⊆ G, coeff j (Y H) = f H) (k : ℕ) :
    ∀ j : ℕ, ∃ f ∈ torusHtLowDeg α j, ∀ H ⊆ G, coeff j (Y H ^ k) = f H := by
  induction k with
  | zero =>
    intro j
    refine ⟨(if j = 0 then 1 else 0) • fun H ↦ if (∅ : Finset α) ⊆ H then 1 else 0,
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨∅, by simp, rfl⟩), fun H _ ↦ ?_⟩
    simp [PowerSeries.coeff_one]
  | succ k ih =>
    intro j
    choose F hF hFH using ih
    choose g hg hgH using hY
    refine ⟨∑ p ∈ Finset.HasAntidiagonal.antidiagonal j, F p.1 * g p.2,
      Submodule.sum_mem _ fun p hp ↦ ?_, fun H hH ↦ ?_⟩
    · rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hp]
      exact torusHt_mul_mem_lowDeg (hF _) (hg _)
    · rw [pow_succ, PowerSeries.coeff_mul, Finset.sum_apply]
      exact Finset.sum_congr rfl fun p _ ↦ by rw [hFH _ H hH, hgH _ H hH, Pi.mul_apply]

/-- **Degree bound of the linked-cluster expansion.** Let `Y(H)` be power series without
constant term such that, for every `j`, the `j`-th coefficient of `Y(H)` is a function of
degree `≤ j` of `H ⊆ G`. Then the `j`-th coefficient of the Möbius transform at `G` of
`H ↦ log (1 + Y(H))` vanishes as soon as `j < |G|`. -/
theorem torusHt_coeff_moebius_log_eq_zero {α : Type*} [DecidableEq α] (G : Finset α)
    (Y : Finset α → ℚ⟦X⟧) (hY0 : ∀ H, constantCoeff (Y H) = 0)
    (hY : ∀ j : ℕ, ∃ f ∈ torusHtLowDeg α j, ∀ H ⊆ G, coeff j (Y H) = f H)
    (j : ℕ) (hj : j < G.card) :
    ∑ H ∈ G.powerset, (-1 : ℚ) ^ (G \ H).card * coeff j ((log ℚ).subst (Y H)) = 0 := by
  have hlog : ∀ H, coeff j ((log ℚ).subst (Y H)) =
      ∑ k ∈ Finset.range (j + 1), coeff k (log ℚ) • coeff j (Y H ^ k) := by
    intro H
    rw [PowerSeries.coeff_subst' (HasSubst.of_constantCoeff_zero' (hY0 H))]
    refine finsum_eq_sum_of_support_subset _ fun k hk ↦ ?_
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hk'
    apply hk
    have h0 : coeff j (Y H ^ k) = 0 :=
      PowerSeries.coeff_of_lt_order j (lt_of_lt_of_le (by exact_mod_cast (by omega : j < k))
        (PowerSeries.le_order_pow_of_constantCoeff_eq_zero k (hY0 H)))
    simp only [h0, smul_zero]
  choose F hF hFH using fun k ↦ torusHt_lowDeg_coeff_pow G Y hY k
  have hmem : (∑ k ∈ Finset.range (j + 1), coeff k (log ℚ) • F k j) ∈ torusHtLowDeg α j :=
    Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (hF k j)
  rw [← torusHt_moebius_lowDeg_eq_zero hmem hj]
  refine Finset.sum_congr rfl fun H hH ↦ ?_
  rw [hlog, Finset.sum_apply]
  simp only [Pi.smul_apply, hFH _ _ H (Finset.mem_powerset.1 hH)]

end Ising3D
