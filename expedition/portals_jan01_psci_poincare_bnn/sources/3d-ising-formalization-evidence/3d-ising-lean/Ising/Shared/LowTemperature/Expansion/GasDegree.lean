import Ising.Shared.LowTemperature.Expansion.GasBasic
import Ising.Shared.HighField.LatticeGas.GasClusterDegree

/-!
# The low-temperature spin gas: cluster locality and the top coefficient
(`LT-FORMAL-MAYER`, `LT-CLUSTER-LOCALITY`)

Write `X(T) = Ξ(T) - 1 = Σ_{∅ ≠ S ⊆ T} q^{A(S)} u^{B(S)}`. A monomial `q^a u^m` of `X(T)^k` comes
from an ordered `k`-tuple of nonempty minus sets with exponents adding to `(a, m)`; since
`B(S) ≥ 2` and `A(S) ≤ |S| ≤ d(B(S))` (`lowT_allSet_bounds`), superadditivity of `d` gives:

* site locality: on the subsets of a fixed set, `T' ↦ [q^a u^m] X(T')^k` is a combination of the
  indicators `T' ↦ [U ⊆ T']` with `|U| ≤ d(m)` (the library's `siteLowDegree`), so the cluster
  weight of `T` has no `q^a u^m` term unless `|T| ≤ d(m)`;
* support: `[q^a u^m] X(T)^k ≠ 0` forces `m ≥ 2k`, `a ≤ d(m)`, and `a + 2 ≤ d(m)` when `k ≥ 2`
  (strict superadditivity, `lowT_quad_superadd`), so `log Ξ(T)` and the cluster weights have no
  term `q^a u^m` unless `m ≥ 2` and `a ≤ d(m)`;
* top degree: `[q^{d(m)} u^m] log Ξ(T) = [q^{d(m)} u^m] X(T)`, and Möbius inversion gives
  `[q^{d(m)} u^m] w(T) = 1` if `T` is nonempty of exponent `(d(m), m)` and `0` otherwise;
* extent: a cluster with a nonzero `q^a u^m` term spans fewer than `d(m)` levels in each
  direction (slab argument).
-/

namespace Ising3D

/-! ### Arithmetic of `d` -/

/-- Superadditivity `d(a) + d(b) ≤ d(a + b)` for all natural numbers. -/
theorem lowTM_d_add_le (a b : ℕ) : lowT_d a + lowT_d b ≤ lowT_d (a + b) := by
  unfold lowT_d
  calc a ^ 2 / 4 + b ^ 2 / 4 ≤ (a ^ 2 + b ^ 2) / 4 := Nat.div_add_div_le_add_div
    _ ≤ (a + b) ^ 2 / 4 := Nat.div_le_div_right (by
        rw [add_sq]
        exact Nat.add_le_add_right (Nat.le_add_right _ _) _)

/-- `d` is monotone. -/
theorem lowTM_d_mono {a b : ℕ} (h : a ≤ b) : lowT_d a ≤ lowT_d b := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  exact (Nat.le_add_right _ _).trans (lowTM_d_add_le a c)

/-- The total degree of an exponent on two variables is `e_0 + e_1`. -/
theorem lowTM_degree_eq (e : Fin 2 →₀ ℕ) : e.degree = e 0 + e 1 := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]

/-! ### Site locality -/

/-- `siteLowDegree` is monotone in the degree. -/
theorem lowTM_siteLowDegree_mono {n n' : ℕ} (h : n ≤ n') :
    siteLowDegree n ≤ siteLowDegree n' :=
  Submodule.span_mono fun _ ⟨U, hU, hf⟩ ↦ ⟨U, hU.trans h, hf⟩

/-- On the subsets of `T`, `T' ↦ [x^e] (Ξ(T') - 1)` has site-degree `≤ d(e_1)`: it counts the
nonempty minus sets `S ⊆ T'` of exponent `e`, and `|S| ≤ d(B(S))`. -/
theorem lowTM_lowDeg_ser_sub_one (T : Finset Site) (e : Fin 2 →₀ ℕ) :
    ∃ f ∈ siteLowDegree (lowT_d (e 1)), ∀ T' ⊆ T,
      ((MvPowerSeries.coeff e (lowTM_ser T' - 1) : ℚ) : ℝ) = f T' := by
  refine ⟨∑ S ∈ T.powerset, if S.Nonempty ∧ lowTM_expo S = e then
      (fun T' ↦ if S ⊆ T' then 1 else 0) else 0,
    Submodule.sum_mem _ fun S _ ↦ ?_, fun T' hT' ↦ ?_⟩
  · split_ifs with hS
    · refine Submodule.subset_span ⟨S, ?_, rfl⟩
      rw [← hS.2, lowTM_expo_one]
      exact (lowT_allSet_bounds S hS.1).2
    · exact Submodule.zero_mem _
  · rw [lowTM_coeff_ser_sub_one, Finset.sum_apply]
    rw [← Finset.sum_subset (Finset.powerset_mono.2 hT') fun S _ hS ↦ by
      split_ifs <;> simp [Finset.mem_powerset.not.1 hS]]
    push_cast
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    split_ifs <;> simp_all [Finset.mem_powerset.1 hS]

/-- On the subsets of `T`, `T' ↦ [x^e] (Ξ(T') - 1)^k` has site-degree `≤ d(e_1)`. -/
theorem lowTM_lowDeg_pow (T : Finset Site) (k : ℕ) :
    ∀ e : Fin 2 →₀ ℕ, ∃ f ∈ siteLowDegree (lowT_d (e 1)), ∀ T' ⊆ T,
      ((MvPowerSeries.coeff e ((lowTM_ser T' - 1) ^ k) : ℚ) : ℝ) = f T' := by
  induction k with
  | zero =>
    intro e
    refine ⟨(if e = 0 then 1 else 0) • fun T' ↦ if (∅ : Finset Site) ⊆ T' then 1 else 0,
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨∅, by simp, rfl⟩), fun T' _ ↦ ?_⟩
    simp only [pow_zero, MvPowerSeries.coeff_one, Pi.smul_apply, Finset.empty_subset,
      ↓reduceIte, smul_eq_mul, mul_one]
    split_ifs <;> simp
  | succ k ih =>
    intro e
    choose F hF hFH using ih
    choose g hg hgH using lowTM_lowDeg_ser_sub_one T
    refine ⟨∑ p ∈ Finset.HasAntidiagonal.antidiagonal e, F p.1 * g p.2,
      Submodule.sum_mem _ fun p hp ↦ ?_, fun T' hT' ↦ ?_⟩
    · have he : p.1 1 + p.2 1 = e 1 := by
        rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hp, Finsupp.add_apply]
      exact lowTM_siteLowDegree_mono (he ▸ lowTM_d_add_le _ _)
        (mul_mem_siteLowDegree (hF _) (hg _))
    · rw [pow_succ, MvPowerSeries.coeff_mul, Finset.sum_apply]
      push_cast
      exact Finset.sum_congr rfl fun p _ ↦ by rw [hFH _ T' hT', hgH _ T' hT', Pi.mul_apply]

/-- **Cluster locality.** The cluster weight of `T` has no `q^a u^m` term when `d(m) < |T|`. -/
theorem lowTM_coeff_w_eq_zero_of_card (T : Finset Site) (e : Fin 2 →₀ ℕ)
    (h : lowT_d (e 1) < T.card) : MvPowerSeries.coeff e (lowTM_w T) = 0 := by
  choose F hF hFH using lowTM_lowDeg_pow T
  have hmem : (∑ k ∈ Finset.range (e.degree + 1),
      ((PowerSeries.coeff k (PowerSeries.log ℚ) : ℚ) : ℝ) • F k e) ∈
        siteLowDegree (lowT_d (e 1)) :=
    Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (hF k e)
  have h0 := sum_powerset_neg_one_pow_mul_eq_zero_of_siteLowDegree hmem h
  have key : ((MvPowerSeries.coeff e (lowTM_w T) : ℚ) : ℝ) = 0 := by
    rw [← h0, lowTM_w, map_sum]
    push_cast
    refine Finset.sum_congr rfl fun T' hT' ↦ ?_
    rw [map_smul, smul_eq_mul, lowTM_coeff_log, Finset.sum_apply]
    simp only [smul_eq_mul, Pi.smul_apply]
    push_cast
    simp only [hFH _ _ T' (Finset.mem_powerset.1 hT')]
  exact_mod_cast key

/-! ### Support of the coefficients -/

/-- The admissible exponents `e = (a, m)` of `(Ξ - 1)^k`: `m ≥ 2k`, `a ≤ d(m)`, and
`a + 2 ≤ d(m)` when `k ≥ 2`. -/
def lowTM_Adm (k : ℕ) (e : Fin 2 →₀ ℕ) : Prop :=
  2 * k ≤ e 1 ∧ e 0 ≤ lowT_d (e 1) ∧ (2 ≤ k → e 0 + 2 ≤ lowT_d (e 1))

/-- Every exponent of `(Ξ(T) - 1)^k` is admissible. -/
theorem lowTM_adm_of_coeff_pow_ne_zero (T : Finset Site) (k : ℕ) :
    ∀ e : Fin 2 →₀ ℕ, MvPowerSeries.coeff e ((lowTM_ser T - 1) ^ k) ≠ 0 → lowTM_Adm k e := by
  induction k with
  | zero =>
    intro e he
    rw [pow_zero, MvPowerSeries.coeff_one] at he
    have h0 : e = 0 := by
      by_contra h
      simp [h] at he
    subst h0
    simp [lowTM_Adm, lowT_d]
  | succ k ih =>
    intro e he
    rw [pow_succ, MvPowerSeries.coeff_mul] at he
    obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
    obtain ⟨h11, h12, h13⟩ := ih p.1 (left_ne_zero_of_mul hne)
    have h2 : MvPowerSeries.coeff p.2 (lowTM_ser T - 1) ≠ 0 := right_ne_zero_of_mul hne
    rw [lowTM_coeff_ser_sub_one] at h2
    obtain ⟨S, -, hS⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
    have hS' : S.Nonempty ∧ lowTM_expo S = p.2 := by
      by_contra h
      simp [h] at hS
    have hAB := (lowT_A_B_bounds S).2 hS'.1
    have hall := lowT_allSet_bounds S hS'.1
    have he : e = p.1 + p.2 := (Finset.HasAntidiagonal.mem_antidiagonal.1 hp).symm
    have e0 : e 0 = p.1 0 + lowT_A S := by
      rw [he, Finsupp.add_apply, ← hS'.2, lowTM_expo_zero]
    have e1 : e 1 = p.1 1 + lowT_B S := by
      rw [he, Finsupp.add_apply, ← hS'.2, lowTM_expo_one]
    have hd := lowTM_d_add_le (p.1 1) (lowT_B S)
    unfold lowTM_Adm
    rw [e0, e1]
    refine ⟨by omega, by omega, fun hk ↦ ?_⟩
    have := lowT_quad_superadd (p.1 1) (lowT_B S) (by omega) hAB.2
    have := h12
    omega

/-- `log Ξ(T)` has no term `q^a u^m` unless `m ≥ 2` and `a ≤ d(m)`. -/
theorem lowTM_coeff_log_eq_zero (T : Finset Site) {e : Fin 2 →₀ ℕ}
    (he : ¬(2 ≤ e 1 ∧ e 0 ≤ lowT_d (e 1))) : MvPowerSeries.coeff e (lowTM_log T) = 0 := by
  rw [lowTM_coeff_log]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rcases k with _ | k
  · simp
  · by_cases h : MvPowerSeries.coeff e ((lowTM_ser T - 1) ^ (k + 1)) = 0
    · rw [h, smul_zero]
    · obtain ⟨h1, h2, -⟩ := lowTM_adm_of_coeff_pow_ne_zero T (k + 1) e h
      exact absurd ⟨by omega, h2⟩ he

/-- The cluster weights have no term `q^a u^m` unless `m ≥ 2` and `a ≤ d(m)`. -/
theorem lowTM_coeff_w_eq_zero_of_not (T : Finset Site) {e : Fin 2 →₀ ℕ}
    (he : ¬(2 ≤ e 1 ∧ e 0 ≤ lowT_d (e 1))) : MvPowerSeries.coeff e (lowTM_w T) = 0 := by
  rw [lowTM_w, map_sum]
  refine Finset.sum_eq_zero fun T' _ ↦ ?_
  rw [map_smul, lowTM_coeff_log_eq_zero T' he, smul_zero]

/-! ### The top coefficient -/

/-- At the top `q`-degree only the linear term of the logarithm contributes:
`[q^{d(m)} u^m] log Ξ(T) = [q^{d(m)} u^m] (Ξ(T) - 1)` for `m ≥ 2`. -/
theorem lowTM_coeff_log_top (T : Finset Site) {e : Fin 2 →₀ ℕ} (h2 : 2 ≤ e 1)
    (htop : e 0 = lowT_d (e 1)) :
    MvPowerSeries.coeff e (lowTM_log T) = MvPowerSeries.coeff e (lowTM_ser T - 1) := by
  rw [lowTM_coeff_log, Finset.sum_eq_single 1]
  · simp
  · intro k _ hk
    rcases k with _ | _ | k
    · simp
    · exact absurd rfl hk
    · by_cases h : MvPowerSeries.coeff e ((lowTM_ser T - 1) ^ (k + 2)) = 0
      · rw [h, smul_zero]
      · have := (lowTM_adm_of_coeff_pow_ne_zero T (k + 2) e h).2.2 (by omega)
        omega
  · intro h1
    exfalso
    apply h1
    rw [Finset.mem_range, lowTM_degree_eq]
    omega

/-- Dual Möbius inversion: `Σ_{T' ⊆ T} (-1)^{|T \ T'|} Σ_{S ⊆ T'} g(S) = g(T)`. -/
theorem lowTM_moebius_dual {α : Type*} [DecidableEq α] (g : Finset α → ℚ) (T : Finset α) :
    ∑ T' ∈ T.powerset, (-1 : ℚ) ^ (T \ T').card * ∑ S ∈ T'.powerset, g S = g T := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm' (t' := T.powerset) (s' := fun S ↦ Finset.Icc S T) (fun T' S ↦ by
      simp only [Finset.mem_powerset, Finset.mem_Icc]
      exact ⟨fun h ↦ ⟨⟨h.2, h.1⟩, h.2.trans h.1⟩, fun h ↦ ⟨h.1.2, h.1.1⟩⟩)]
  have h : ∀ S ∈ T.powerset, ∑ T' ∈ Finset.Icc S T, (-1 : ℚ) ^ (T \ T').card * g S =
      if S = T then g T else 0 := by
    intro S hS
    rw [← Finset.sum_mul]
    have hsign : ∀ T' ∈ Finset.Icc S T, (-1 : ℚ) ^ (T \ T').card =
        (-1 : ℚ) ^ (T \ S).card * (-1 : ℚ) ^ (T' \ S).card := by
      intro T' hT'
      rw [Finset.mem_Icc] at hT'
      have hc : (T \ S).card = (T \ T').card + (T' \ S).card := by
        rw [Finset.card_sdiff_of_subset (hT'.1.trans hT'.2), Finset.card_sdiff_of_subset hT'.2,
          Finset.card_sdiff_of_subset hT'.1]
        have := Finset.card_le_card hT'.1
        have := Finset.card_le_card hT'.2
        omega
      rw [hc, pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul]
      simp
    rw [Finset.sum_congr rfl hsign, ← Finset.mul_sum,
      sum_Icc_neg_one_pow_card_sdiff (Finset.mem_powerset.1 hS)]
    split_ifs with hST
    · subst hST
      simp
    · simp
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq']
  simp

/-- **Top coefficient of a cluster weight.** For `m ≥ 2`, `[q^{d(m)} u^m] w(T)` is `1` if `T` is
nonempty with `(A(T), B(T)) = (d(m), m)` and `0` otherwise. -/
theorem lowTM_coeff_w_top (T : Finset Site) {e : Fin 2 →₀ ℕ} (h2 : 2 ≤ e 1)
    (htop : e 0 = lowT_d (e 1)) :
    MvPowerSeries.coeff e (lowTM_w T) = if T.Nonempty ∧ lowTM_expo T = e then 1 else 0 := by
  rw [lowTM_w, map_sum]
  simp only [map_smul, lowTM_coeff_log_top _ h2 htop, lowTM_coeff_ser_sub_one, smul_eq_mul]
  exact lowTM_moebius_dual (fun S ↦ if S.Nonempty ∧ lowTM_expo S = e then 1 else 0) T

/-! ### Extent -/

/-- If the cluster weight of `T` has a nonzero `q^a u^m` term, any two sites of `T` differ by less
than `d(m)` in each coordinate. -/
theorem lowTM_w_extent (T : Finset Site) (e : Fin 2 →₀ ℕ)
    (h : MvPowerSeries.coeff e (lowTM_w T) ≠ 0) (d : Fin 3) (x y : Site)
    (hx : x ∈ T) (hy : y ∈ T) : |x d - y d| < (lowT_d (e 1) : ℤ) := by
  have hT : lowTM_w T ≠ 0 := fun h0 ↦ h (by rw [h0, map_zero])
  have hcard : T.card ≤ lowT_d (e 1) := by
    by_contra hlt
    exact h (lowTM_coeff_w_eq_zero_of_card T e (not_le.mp hlt))
  have key : ∀ u ∈ T, ∀ w ∈ T, w d - u d < lowT_d (e 1) := by
    intro u hu w hw
    have hsub : Finset.Icc (u d) (w d) ⊆ T.image fun z ↦ z d := by
      intro c hc
      rw [Finset.mem_Icc] at hc
      rcases hc.2.lt_or_eq with hlt | heq
      · obtain ⟨z, hz, hzc⟩ := lowTM_exists_mem_level hT d hu hw hc.1 hlt
        exact Finset.mem_image.mpr ⟨z, hz, hzc⟩
      · exact Finset.mem_image.mpr ⟨w, hw, heq.symm⟩
    have h₁ := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Int.card_Icc] at h₁
    omega
  have k₁ := key x hx y hy
  have k₂ := key y hy x hx
  rw [abs_lt]
  constructor <;> omega

end Ising3D
