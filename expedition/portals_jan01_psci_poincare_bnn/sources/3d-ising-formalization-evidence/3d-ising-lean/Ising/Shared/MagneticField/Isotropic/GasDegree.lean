import Ising.Shared.MagneticField.Isotropic.GasBasic
import Ising.Shared.MagneticField.Isotropic.Geometry
import Ising.Shared.LowTemperature.Expansion.GasDegree

/-!
# The isotropic model in a field: cluster locality and the top coefficient

Write `X(T) = Ξ(T) - 1 = Σ_{∅ ≠ S ⊆ T} μ^{|S|} w^{|∂S|/2}`. A monomial `μ^n w^m` of `X(T)^k` comes
from an ordered `k`-tuple of nonempty minus sets with exponents adding to `(n, m)`. Since the
`μ`-exponent of a set is its number of sites and every nonempty `S` has `27 |S|² ≤ (|∂S|/2)³`
(`isoFld_card_sq_le`), superadditivity of `x ↦ x^{3/2}` gives:

* site locality: on the subsets of a fixed set, `T' ↦ [μ^n w^m] X(T')^k` is a combination of the
  indicators `T' ↦ [U ⊆ T']` with `|U| ≤ n`, so the cluster weight of `T` has no `μ^n w^m` term
  unless `|T| ≤ n`;
* support: `[μ^n w^m] X(T)^k ≠ 0` with `k ≥ 1` forces `n ≥ 1` and `27 n² ≤ m³`, strictly when
  `k ≥ 2`, so `log Ξ(T)` and the cluster weights have no term `μ^n w^m` unless `n ≥ 1` and
  `27 n² ≤ m³`;
* top degree: when `27 n² = m³`, `[μ^n w^m] log Ξ(T) = [μ^n w^m] X(T)`, and Möbius inversion gives
  `[μ^n w^m] w(T) = 1` if `T` is nonempty of exponent `(n, m)` and `0` otherwise;
* extent: a cluster with a nonzero `μ^n w^m` term spans fewer than `n` levels in each direction.
-/

namespace Ising3D

/-! ### Arithmetic: strict superadditivity of `x ↦ x^{3/2}` -/

/-- If `27 n₁² ≤ m₁³`, `27 n₂² ≤ m₂³` and `m₁, m₂ ≥ 1`, then `27 (n₁ + n₂)² < (m₁ + m₂)³`. -/
theorem isoFldM_superadd_lt {n₁ m₁ n₂ m₂ : ℕ} (h₁ : 27 * n₁ ^ 2 ≤ m₁ ^ 3)
    (h₂ : 27 * n₂ ^ 2 ≤ m₂ ^ 3) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) :
    27 * (n₁ + n₂) ^ 2 < (m₁ + m₂) ^ 3 := by
  have hP : 1 ≤ m₁ * m₂ := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have hprod : (27 * (n₁ * n₂)) ^ 2 ≤ (m₁ * m₂) ^ 3 := by
    have := Nat.mul_le_mul h₁ h₂
    calc (27 * (n₁ * n₂)) ^ 2 = 27 * n₁ ^ 2 * (27 * n₂ ^ 2) := by ring
      _ ≤ m₁ ^ 3 * m₂ ^ 3 := this
      _ = (m₁ * m₂) ^ 3 := by ring
  have hamgm : 4 * (m₁ * m₂) ≤ (m₁ + m₂) ^ 2 := by
    zify
    nlinarith [sq_nonneg ((m₁ : ℤ) - m₂)]
  have hcross : 18 * (n₁ * n₂) < m₁ * m₂ * (m₁ + m₂) := by
    by_contra hle
    push Not at hle
    have hsq : (m₁ * m₂ * (m₁ + m₂)) ^ 2 ≤ (18 * (n₁ * n₂)) ^ 2 := Nat.pow_le_pow_left hle 2
    have h36 : 36 * (m₁ * m₂) ^ 3 ≤ 4 * (m₁ * m₂) ^ 3 := by
      calc 36 * (m₁ * m₂) ^ 3 = 9 * ((4 * (m₁ * m₂)) * (m₁ * m₂) ^ 2) := by ring
        _ ≤ 9 * ((m₁ + m₂) ^ 2 * (m₁ * m₂) ^ 2) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hamgm)
        _ = 9 * (m₁ * m₂ * (m₁ + m₂)) ^ 2 := by ring
        _ ≤ 9 * (18 * (n₁ * n₂)) ^ 2 := Nat.mul_le_mul_left _ hsq
        _ = 4 * (27 * (n₁ * n₂)) ^ 2 := by ring
        _ ≤ 4 * (m₁ * m₂) ^ 3 := Nat.mul_le_mul_left _ hprod
    have hpos : 1 ≤ (m₁ * m₂) ^ 3 := Nat.one_le_pow _ _ hP
    omega
  have e1 : 27 * (n₁ + n₂) ^ 2 = 27 * n₁ ^ 2 + 27 * n₂ ^ 2 + 3 * (18 * (n₁ * n₂)) := by ring
  have e2 : (m₁ + m₂) ^ 3 = m₁ ^ 3 + m₂ ^ 3 + 3 * (m₁ * m₂ * (m₁ + m₂)) := by ring
  rw [e1, e2]
  omega

/-- Superadditivity: `27 n₁² ≤ m₁³` and `27 n₂² ≤ m₂³` give `27 (n₁ + n₂)² ≤ (m₁ + m₂)³`. -/
theorem isoFldM_superadd_le {n₁ m₁ n₂ m₂ : ℕ} (h₁ : 27 * n₁ ^ 2 ≤ m₁ ^ 3)
    (h₂ : 27 * n₂ ^ 2 ≤ m₂ ^ 3) : 27 * (n₁ + n₂) ^ 2 ≤ (m₁ + m₂) ^ 3 := by
  rcases Nat.eq_zero_or_pos m₁ with rfl | hm₁
  · have : n₁ = 0 := by simpa using h₁
    subst this
    simpa using h₂
  rcases Nat.eq_zero_or_pos m₂ with rfl | hm₂
  · have : n₂ = 0 := by simpa using h₂
    subst this
    simpa using h₁
  exact (isoFldM_superadd_lt h₁ h₂ hm₁ hm₂).le

/-! ### Site locality -/

/-- On the subsets of `T`, `T' ↦ [x^e] (Ξ(T') - 1)` has site-degree `≤ e_0`: it counts the
nonempty minus sets `S ⊆ T'` of exponent `e`, and `|S| = e_0`. -/
theorem isoFldM_lowDeg_ser_sub_one (T : Finset Site) (e : Fin 2 →₀ ℕ) :
    ∃ f ∈ siteLowDegree (e 0), ∀ T' ⊆ T,
      ((MvPowerSeries.coeff e (isoFldM_ser T' - 1) : ℚ) : ℝ) = f T' := by
  refine ⟨∑ S ∈ T.powerset, if S.Nonempty ∧ isoFldM_expo S = e then
      (fun T' ↦ if S ⊆ T' then 1 else 0) else 0,
    Submodule.sum_mem _ fun S _ ↦ ?_, fun T' hT' ↦ ?_⟩
  · split_ifs with hS
    · refine Submodule.subset_span ⟨S, ?_, rfl⟩
      rw [← hS.2, isoFldM_expo_zero]
    · exact Submodule.zero_mem _
  · rw [isoFldM_coeff_ser_sub_one, Finset.sum_apply]
    rw [← Finset.sum_subset (Finset.powerset_mono.2 hT') fun S _ hS ↦ by
      split_ifs <;> simp [Finset.mem_powerset.not.1 hS]]
    push_cast
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    split_ifs <;> simp_all [Finset.mem_powerset.1 hS]

/-- On the subsets of `T`, `T' ↦ [x^e] (Ξ(T') - 1)^k` has site-degree `≤ e_0`. -/
theorem isoFldM_lowDeg_pow (T : Finset Site) (k : ℕ) :
    ∀ e : Fin 2 →₀ ℕ, ∃ f ∈ siteLowDegree (e 0), ∀ T' ⊆ T,
      ((MvPowerSeries.coeff e ((isoFldM_ser T' - 1) ^ k) : ℚ) : ℝ) = f T' := by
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
    choose g hg hgH using isoFldM_lowDeg_ser_sub_one T
    refine ⟨∑ p ∈ Finset.HasAntidiagonal.antidiagonal e, F p.1 * g p.2,
      Submodule.sum_mem _ fun p hp ↦ ?_, fun T' hT' ↦ ?_⟩
    · have he : p.1 0 + p.2 0 = e 0 := by
        rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hp, Finsupp.add_apply]
      exact he ▸ mul_mem_siteLowDegree (hF _) (hg _)
    · rw [pow_succ, MvPowerSeries.coeff_mul, Finset.sum_apply]
      push_cast
      exact Finset.sum_congr rfl fun p _ ↦ by rw [hFH _ T' hT', hgH _ T' hT', Pi.mul_apply]

/-- **Cluster locality.** The cluster weight of `T` has no `μ^n w^m` term when `n < |T|`. -/
theorem isoFldM_coeff_w_eq_zero_of_card (T : Finset Site) (e : Fin 2 →₀ ℕ)
    (h : e 0 < T.card) : MvPowerSeries.coeff e (isoFldM_w T) = 0 := by
  choose F hF hFH using isoFldM_lowDeg_pow T
  have hmem : (∑ k ∈ Finset.range (e.degree + 1),
      ((PowerSeries.coeff k (PowerSeries.log ℚ) : ℚ) : ℝ) • F k e) ∈ siteLowDegree (e 0) :=
    Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (hF k e)
  have h0 := sum_powerset_neg_one_pow_mul_eq_zero_of_siteLowDegree hmem h
  have key : ((MvPowerSeries.coeff e (isoFldM_w T) : ℚ) : ℝ) = 0 := by
    rw [← h0, isoFldM_w, map_sum]
    push_cast
    refine Finset.sum_congr rfl fun T' hT' ↦ ?_
    rw [map_smul, smul_eq_mul, isoFldM_coeff_log, Finset.sum_apply]
    simp only [smul_eq_mul, Pi.smul_apply]
    push_cast
    simp only [hFH _ _ T' (Finset.mem_powerset.1 hT')]
  exact_mod_cast key

/-! ### Support of the coefficients -/

/-- The admissible exponents `e = (n, m)` of `(Ξ - 1)^k`: `e = 0` when `k = 0`; `n ≥ 1` and
`27 n² ≤ m³` when `k ≥ 1`; and `27 n² < m³` when `k ≥ 2`. -/
def isoFldM_Adm (k : ℕ) (e : Fin 2 →₀ ℕ) : Prop :=
  (k = 0 → e = 0) ∧ (1 ≤ k → 1 ≤ e 0 ∧ 27 * e 0 ^ 2 ≤ e 1 ^ 3) ∧
    (2 ≤ k → 27 * e 0 ^ 2 < e 1 ^ 3)

/-- Every exponent of `(Ξ(T) - 1)^k` is admissible. -/
theorem isoFldM_adm_of_coeff_pow_ne_zero (T : Finset Site) (k : ℕ) :
    ∀ e : Fin 2 →₀ ℕ, MvPowerSeries.coeff e ((isoFldM_ser T - 1) ^ k) ≠ 0 →
      isoFldM_Adm k e := by
  induction k with
  | zero =>
    intro e he
    rw [pow_zero, MvPowerSeries.coeff_one] at he
    have h0 : e = 0 := by
      by_contra h
      simp [h] at he
    exact ⟨fun _ ↦ h0, fun h ↦ absurd h (by omega), fun h ↦ absurd h (by omega)⟩
  | succ k ih =>
    intro e he
    rw [pow_succ, MvPowerSeries.coeff_mul] at he
    obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
    obtain ⟨h10, h11, h12⟩ := ih p.1 (left_ne_zero_of_mul hne)
    have h2 : MvPowerSeries.coeff p.2 (isoFldM_ser T - 1) ≠ 0 := right_ne_zero_of_mul hne
    rw [isoFldM_coeff_ser_sub_one] at h2
    obtain ⟨S, -, hS⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
    have hS' : S.Nonempty ∧ isoFldM_expo S = p.2 := by
      by_contra h
      simp [h] at hS
    have hcard : 1 ≤ S.card := hS'.1.card_pos
    have hsq := isoFld_card_sq_le S
    have hhalf : 1 ≤ isoFld_half S := by
      by_contra h0
      have : isoFld_half S = 0 := by omega
      rw [this] at hsq
      have : S.card ^ 2 = 0 := by omega
      simp only [pow_eq_zero_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true] at this
      omega
    have he : e = p.1 + p.2 := (Finset.HasAntidiagonal.mem_antidiagonal.1 hp).symm
    have e0 : e 0 = p.1 0 + S.card := by
      rw [he, Finsupp.add_apply, ← hS'.2, isoFldM_expo_zero]
    have e1 : e 1 = p.1 1 + isoFld_half S := by
      rw [he, Finsupp.add_apply, ← hS'.2, isoFldM_expo_one]
    have hp1 : 27 * p.1 0 ^ 2 ≤ p.1 1 ^ 3 := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp [h10 rfl]
      · exact (h11 hk).2
    refine ⟨fun h ↦ absurd h (by omega), fun _ ↦ ?_, fun hk ↦ ?_⟩
    · rw [e0, e1]
      exact ⟨by omega, isoFldM_superadd_le hp1 hsq⟩
    · obtain ⟨hn1, -⟩ := h11 (by omega)
      have hm1 : 1 ≤ p.1 1 := by
        by_contra h0
        have : p.1 1 = 0 := by omega
        rw [this] at hp1
        have : p.1 0 ^ 2 = 0 := by omega
        simp only [pow_eq_zero_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true] at this
        omega
      rw [e0, e1]
      exact isoFldM_superadd_lt hp1 hsq hm1 hhalf

/-- `log Ξ(T)` has no term `μ^n w^m` unless `n ≥ 1` and `27 n² ≤ m³`. -/
theorem isoFldM_coeff_log_eq_zero (T : Finset Site) {e : Fin 2 →₀ ℕ}
    (he : ¬(1 ≤ e 0 ∧ 27 * e 0 ^ 2 ≤ e 1 ^ 3)) : MvPowerSeries.coeff e (isoFldM_log T) = 0 := by
  rw [isoFldM_coeff_log]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rcases k with _ | k
  · simp
  · by_cases h : MvPowerSeries.coeff e ((isoFldM_ser T - 1) ^ (k + 1)) = 0
    · rw [h, smul_zero]
    · exact absurd ((isoFldM_adm_of_coeff_pow_ne_zero T (k + 1) e h).2.1 (by omega)) he

/-- The cluster weights have no term `μ^n w^m` unless `n ≥ 1` and `27 n² ≤ m³`. -/
theorem isoFldM_coeff_w_eq_zero_of_not (T : Finset Site) {e : Fin 2 →₀ ℕ}
    (he : ¬(1 ≤ e 0 ∧ 27 * e 0 ^ 2 ≤ e 1 ^ 3)) : MvPowerSeries.coeff e (isoFldM_w T) = 0 := by
  rw [isoFldM_w, map_sum]
  refine Finset.sum_eq_zero fun T' _ ↦ ?_
  rw [map_smul, isoFldM_coeff_log_eq_zero T' he, smul_zero]

/-! ### The top coefficient -/

/-- On the extremal curve only the linear term of the logarithm contributes:
`[μ^n w^m] log Ξ(T) = [μ^n w^m] (Ξ(T) - 1)` when `n ≥ 1` and `27 n² = m³`. -/
theorem isoFldM_coeff_log_top (T : Finset Site) {e : Fin 2 →₀ ℕ} (h1 : 1 ≤ e 0)
    (htop : 27 * e 0 ^ 2 = e 1 ^ 3) :
    MvPowerSeries.coeff e (isoFldM_log T) = MvPowerSeries.coeff e (isoFldM_ser T - 1) := by
  rw [isoFldM_coeff_log, Finset.sum_eq_single 1]
  · simp
  · intro k _ hk
    rcases k with _ | _ | k
    · simp
    · exact absurd rfl hk
    · by_cases h : MvPowerSeries.coeff e ((isoFldM_ser T - 1) ^ (k + 2)) = 0
      · rw [h, smul_zero]
      · have := (isoFldM_adm_of_coeff_pow_ne_zero T (k + 2) e h).2.2 (by omega)
        omega
  · intro hk
    exfalso
    apply hk
    rw [Finset.mem_range, lowTM_degree_eq]
    omega

/-- **Top coefficient of a cluster weight.** When `n ≥ 1` and `27 n² = m³`, `[μ^n w^m] w(T)` is
`1` if `T` is nonempty with `(|T|, |∂T|/2) = (n, m)` and `0` otherwise. -/
theorem isoFldM_coeff_w_top (T : Finset Site) {e : Fin 2 →₀ ℕ} (h1 : 1 ≤ e 0)
    (htop : 27 * e 0 ^ 2 = e 1 ^ 3) :
    MvPowerSeries.coeff e (isoFldM_w T) =
      if T.Nonempty ∧ isoFldM_expo T = e then 1 else 0 := by
  rw [isoFldM_w, map_sum]
  simp only [map_smul, isoFldM_coeff_log_top _ h1 htop, isoFldM_coeff_ser_sub_one, smul_eq_mul]
  exact lowTM_moebius_dual (fun S ↦ if S.Nonempty ∧ isoFldM_expo S = e then 1 else 0) T

/-! ### Extent -/

/-- If the cluster weight of `T` has a nonzero `μ^n w^m` term, any two sites of `T` differ by
less than `n` in each coordinate. -/
theorem isoFldM_w_extent (T : Finset Site) (e : Fin 2 →₀ ℕ)
    (h : MvPowerSeries.coeff e (isoFldM_w T) ≠ 0) (d : Fin 3) (x y : Site)
    (hx : x ∈ T) (hy : y ∈ T) : |x d - y d| < (e 0 : ℤ) := by
  have hT : isoFldM_w T ≠ 0 := fun h0 ↦ h (by rw [h0, map_zero])
  have hcard : T.card ≤ e 0 := by
    by_contra hlt
    exact h (isoFldM_coeff_w_eq_zero_of_card T e (not_le.mp hlt))
  have key : ∀ u ∈ T, ∀ w ∈ T, w d - u d < e 0 := by
    intro u hu w hw
    have hsub : Finset.Icc (u d) (w d) ⊆ T.image fun z ↦ z d := by
      intro c hc
      rw [Finset.mem_Icc] at hc
      rcases hc.2.lt_or_eq with hlt | heq
      · obtain ⟨z, hz, hzc⟩ := isoFldM_exists_mem_level hT d hu hw hc.1 hlt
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
