import Ising.Shared.Strips.Slices.SlicePole
import Ising.Shared.Anisotropic.DifferentialEquations.Layers
import Ising.Shared.Anisotropic.Poles.CatWitness

/-!
# Poles of the layers of the plane germ `F^ρ(q, u) = f(q, u, ρ u)`

The coefficient of `u^n` in `F^ρ` is `T^ρ_n = Σ_{j+k=n} ρ^k R_{j,k}` (`uLayer_transverseRatio`),
the expansion of the rational function `ratioRat ρ n N` (`coe_ratioRat`, `N ≥ 2n`). Let `ζ` be a
primitive `r`-th root of unity.

* `ratioRat_mem_regAt`: `T^ρ_n` is regular at `ζ` for `n < 2r - 1`.
* `ratioRat_residue`: for `n = 2r - 1` the pole at `ζ` is at most simple, with residue
  `Σ_{j+k=n} ρ^k Σ_S treePairAmp ζ S (2k)` (sum over the anchored `2r`-sets `S`).
* Sign coherence without a parity lemma on trees: a pair `(J, J')` of trees of `S` occurs in the
  slice `(j, k)` iff `n₂(J) + n₂(J') = 2k`, so with `s = √ρ` (a positive real number)
  `2 Σ_k ρ^k treePairAmp ζ S (2k) = (Σ_J s^{n₂(J)} a_J)² + (Σ_J (-s)^{n₂(J)} a_J)²`
  (`two_mul_sum_treePairAmp`), a sum of two squares of real numbers (`conj_treeAmpW`).
* `ratioRat_residue_ne_zero`: for `ρ > 0` and `r ≥ 2` the residue is positive, because the
  caterpillar set has a single all-odd spanning tree and its amplitude does not vanish.
-/

open scoped Polynomial PowerSeries LaurentSeries

namespace Ising3D

/-! ### The layers of `F^ρ` -/

/-- The substitution `(q, u, v) ↦ (q, u, ρ u)` is admissible. -/
theorem hasSubst_transverseRatio (ρ : ℚ) :
    MvPowerSeries.HasSubst (![MvPowerSeries.X 0, MvPowerSeries.X 1,
      MvPowerSeries.C ρ * MvPowerSeries.X 1] : Fin 3 → MvPowerSeries (Fin 2) ℚ) := by
  apply MvPowerSeries.hasSubst_of_constantCoeff_zero
  intro i
  fin_cases i <;> simp

/-- The coefficients of `F^ρ(q, u) = f(q, u, ρ u)`: the coefficient of `q^a u^n` is
`Σ_{j+k=n} ρ^k [q^a u^j v^k] f`. -/
theorem coeff_transverseRatio (ρ : ℚ) (a n : ℕ) :
    MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm ![a, n]) (transverseRatio ρ) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        ρ ^ p.2 * MvPowerSeries.coeff (expo a p.1 p.2) htFreeEnergy := by
  classical
  have hterm : ∀ d : Fin 3 →₀ ℕ, MvPowerSeries.coeff d htFreeEnergy •
      MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm ![a, n]) (d.prod fun s m ↦
        (![MvPowerSeries.X 0, MvPowerSeries.X 1, MvPowerSeries.C ρ * MvPowerSeries.X 1] :
          Fin 3 → MvPowerSeries (Fin 2) ℚ) s ^ m) =
      if d 0 = a ∧ d 1 + d 2 = n then ρ ^ d 2 * MvPowerSeries.coeff d htFreeEnergy else 0 := by
    intro d
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three]
    have hiff : (Finsupp.equivFunOnFinite.symm ![a, n] : Fin 2 →₀ ℕ) =
        Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) + Finsupp.single 1 (d 2) ↔
        d 0 = a ∧ d 1 + d 2 = n := by
      rw [DFunLike.ext_iff, Fin.forall_fin_two]
      simp
      omega
    have hmon : (MvPowerSeries.X 0 ^ d 0 * MvPowerSeries.X 1 ^ d 1 *
        (MvPowerSeries.C ρ * MvPowerSeries.X 1) ^ d 2 : MvPowerSeries (Fin 2) ℚ) =
        MvPowerSeries.C (ρ ^ d 2) * MvPowerSeries.monomial
          (Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) + Finsupp.single 1 (d 2)) 1 := by
      rw [mul_pow, map_pow, MvPowerSeries.X_pow_eq, MvPowerSeries.X_pow_eq,
        MvPowerSeries.X_pow_eq, mul_left_comm, MvPowerSeries.monomial_mul_monomial,
        MvPowerSeries.monomial_mul_monomial, mul_one, mul_one]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    rw [hmon, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_monomial, smul_eq_mul]
    simp only [hiff]
    split_ifs with h
    · ring
    · ring
  rw [transverseRatio, MvPowerSeries.coeff_subst (hasSubst_transverseRatio ρ),
    finsum_congr hterm]
  rw [finsum_eq_sum_of_support_subset (s := (Finset.HasAntidiagonal.antidiagonal n).image
    (fun p : ℕ × ℕ ↦ expo a p.1 p.2))]
  · rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      have h0 : expo a p.1 p.2 0 = a := rfl
      have h1 : expo a p.1 p.2 1 = p.1 := rfl
      have h2 : expo a p.1 p.2 2 = p.2 := rfl
      rw [h0, h1, h2]
      simp only [hp, and_self, ↓reduceIte]
    · intro p _ p' _ h
      have h1 : p.1 = p'.1 := DFunLike.congr_fun h 1
      have h2 : p.2 = p'.2 := DFunLike.congr_fun h 2
      exact Prod.ext h1 h2
  · intro d hd
    rw [Function.mem_support] at hd
    have h : d 0 = a ∧ d 1 + d 2 = n := by
      by_contra h
      exact hd (by simp [h])
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe,
      Finset.HasAntidiagonal.mem_antidiagonal]
    refine ⟨(d 1, d 2), h.2, ?_⟩
    rw [← h.1]
    exact expo_coords d

/-- The layers of `F^ρ`: `T^ρ_n = Σ_{j+k=n} ρ^k R_{j,k}`. -/
theorem uLayer_transverseRatio (ρ : ℚ) (n : ℕ) :
    uLayer n (transverseRatio ρ) = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
      PowerSeries.C (ρ ^ p.2) * slice htFreeEnergy p.1 p.2 := by
  ext a
  rw [coeff_uLayer, coeff_transverseRatio, map_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [PowerSeries.coeff_C_mul, coeff_slice]

/-- The Laurent expansion of a constant rational function. -/
theorem coe_ratFunc_C (c : ℚ) :
    ((RatFunc.C c : RatFunc ℚ) : ℚ⸨X⸩) = ((PowerSeries.C c : ℚ⟦X⟧) : ℚ⸨X⸩) := by
  have h : ((algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.C c) : RatFunc ℚ) : ℚ⸨X⸩) =
      (((Polynomial.C c : ℚ[X]) : ℚ⟦X⟧) : ℚ⸨X⸩) := (RatFunc.coe_coe (Polynomial.C c)).symm
  rw [RatFunc.algebraMap_C, Polynomial.coe_C] at h
  exact h

/-- The rational function `T^ρ_n = Σ_{j+k=n} ρ^k R_{j,k}` (for `N ≥ 2n`). -/
noncomputable def ratioRat (ρ : ℚ) (n N : ℕ) : RatFunc ℚ :=
  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, RatFunc.C (ρ ^ p.2) * sliceRat p.1 p.2 N

/-- For `N ≥ 2n` the expansion at `q = 0` of `ratioRat ρ n N` is the `n`-th layer of `F^ρ`. -/
theorem coe_ratioRat (ρ : ℚ) (n N : ℕ) (hN : 2 * n ≤ N) :
    ((ratioRat ρ n N : RatFunc ℚ) : ℚ⸨X⸩) =
      ((uLayer n (transverseRatio ρ) : ℚ⟦X⟧) : ℚ⸨X⸩) := by
  rw [uLayer_transverseRatio, ratioRat]
  simp only [map_sum, map_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [coe_ratFunc_C, coe_sliceRat p.1 p.2 N (by omega) (by omega)]

/-! ### Regularity and the residue -/

/-- `T^ρ_n` is regular at a primitive `r`-th root of unity for `n < 2r - 1`. -/
theorem ratioRat_mem_regAt {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r) (ρ : ℚ) {n : ℕ}
    (hn : n + 1 < 2 * r) (N : ℕ) : ratioRat ρ n N ∈ regAt ζ := by
  refine Subring.sum_mem _ fun p hp ↦ Subring.mul_mem _ (C_mem_regAt ζ _)
    (sliceRat_mem_regAt hζ ?_ N)
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  omega

/-- The polar part of `T^ρ_{2r-1}` at a primitive `r`-th root of unity `ζ`: at most a simple
pole, with residue `Σ_{j+k=2r-1} ρ^k Σ_S treePairAmp ζ S (2k)`. -/
theorem ratioRat_residue {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r) (ρ : ℚ) {n : ℕ}
    (hn : n + 1 = 2 * r) (N : ℕ) :
    (1 - (RatFunc.X : RatFunc ℚ) ^ r) * ratioRat ρ n N ∈ regAt ζ ∧
      ratEval ζ ((1 - (RatFunc.X : RatFunc ℚ) ^ r) * ratioRat ρ n N) =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
          (ρ : ℂ) ^ p.2 * ∑ S ∈ anchoredSets N (2 * r), treePairAmp ζ S (2 * p.2) := by
  have hs : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal n,
      (1 - (RatFunc.X : RatFunc ℚ) ^ r) * sliceRat p.1 p.2 N ∈ regAt ζ ∧
        ratEval ζ ((1 - (RatFunc.X : RatFunc ℚ) ^ r) * sliceRat p.1 p.2 N) =
          ∑ S ∈ anchoredSets N (2 * r), treePairAmp ζ S (2 * p.2) := by
    intro p hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    exact sliceRat_residue hζ (by omega) N
  have key : (1 - (RatFunc.X : RatFunc ℚ) ^ r) * ratioRat ρ n N =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        RatFunc.C (ρ ^ p.2) * ((1 - (RatFunc.X : RatFunc ℚ) ^ r) * sliceRat p.1 p.2 N) := by
    rw [ratioRat, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  have hmem : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal n,
      RatFunc.C (ρ ^ p.2) * ((1 - (RatFunc.X : RatFunc ℚ) ^ r) * sliceRat p.1 p.2 N) ∈
        regAt ζ := fun p hp ↦ Subring.mul_mem _ (C_mem_regAt ζ _) (hs p hp).1
  rw [key]
  refine ⟨Subring.sum_mem _ hmem, ?_⟩
  rw [ratEval_sum _ _ hmem]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [ratEval_mul (C_mem_regAt ζ _) (hs p hp).1, ratEval_C, (hs p hp).2, Rat.cast_pow]

/-! ### Sign coherence -/

open Classical in
/-- The weighted tree amplitude `Σ_J t^{n₂(J)} a_J(ζ)` of a set of sites: the sum over its
all-odd spanning trees, a tree with `n₂` bonds of direction `2` weighted by `t^{n₂}`. -/
noncomputable def treeAmpW (ζ : ℂ) (S : Finset Site) (t : ℂ) : ℂ :=
  ∑ J ∈ (bonds S).powerset.filter (fun J ↦ IsOddSpanTree J S),
    t ^ dirCount J 2 * ratEval ζ (bondAmp J)

/-- If `J` is the only all-odd spanning tree of `S`, the weighted tree amplitude is
`t^{n₂(J)} a_J(ζ)`. -/
theorem treeAmpW_eq_of_unique (ζ t : ℂ) {J : Finset Bond} {S : Finset Site}
    (hJ : IsOddSpanTree J S) (huniq : ∀ J' ⊆ bonds S, IsOddSpanTree J' S → J' = J) :
    treeAmpW ζ S t = t ^ dirCount J 2 * ratEval ζ (bondAmp J) := by
  classical
  rw [treeAmpW, Finset.sum_eq_single J]
  · intro J' hJ' hne
    rw [Finset.mem_filter, Finset.mem_powerset] at hJ'
    exact absurd (huniq J' hJ'.1 hJ'.2) hne
  · intro h
    refine absurd ?_ h
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨subset_bonds_of_isOddSpanTree hJ, hJ⟩

/-- For a real weight `t`, the weighted tree amplitude of a set of `2r` sites at a primitive
`r`-th root of unity is real. -/
theorem conj_treeAmpW {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r) {S : Finset Site}
    (hS : S.card = 2 * r) {t : ℂ} (ht : (starRingEnd ℂ) t = t) :
    (starRingEnd ℂ) (treeAmpW ζ S t) = treeAmpW ζ S t := by
  classical
  rw [treeAmpW, map_sum]
  refine Finset.sum_congr rfl fun J hJ ↦ ?_
  rw [map_mul, map_pow, ht, conj_ratEval_bondAmp hζ (Finset.mem_filter.mp hJ).2 hS]

/-- The parity filter without square roots of the weight: for `m ≤ 2n`,
`2 Σ_{j+k=n} (t²)^k [m = 2k] = t^m + (-t)^m`. -/
theorem two_mul_sum_pow_mul_ite {R : Type*} [CommRing R] (t : R) {m n : ℕ} (hm : m ≤ 2 * n) :
    2 * ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        (t ^ 2) ^ p.2 * (if m = 2 * p.2 then (1 : R) else 0) = t ^ m + (-t) ^ m := by
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · rw [Finset.sum_eq_single (n - k, k)]
    · simp only [↓reduceIte, mul_one]
      rw [← pow_mul, Even.neg_pow (even_two_mul k), two_mul]
    · intro p hp hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      have hk : ¬ (2 * k = 2 * p.2) := by
        intro h
        apply hne
        exact Prod.ext (show p.1 = n - k by omega) (show p.2 = k by omega)
      simp only [hk, ↓reduceIte, mul_zero]
    · intro h
      refine absurd ?_ h
      rw [Finset.HasAntidiagonal.mem_antidiagonal]
      omega
  · have h0 : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        (t ^ 2) ^ p.2 * (if 2 * k + 1 = 2 * p.2 then (1 : R) else 0) = 0 := by
      intro p _
      have hk : ¬ (2 * k + 1 = 2 * p.2) := by omega
      simp only [hk, ↓reduceIte, mul_zero]
    rw [Finset.sum_eq_zero h0, mul_zero, Odd.neg_pow (odd_two_mul_add_one k), add_neg_cancel]

/-- **Sign coherence.** For a set `S` of `n + 1` sites and any weight `t`,
`2 Σ_{j+k=n} (t²)^k treePairAmp ζ S (2k) = (Σ_J t^{n₂(J)} a_J)² + (Σ_J (-t)^{n₂(J)} a_J)²`:
the pairs of trees with an odd total number of bonds of direction `2` occur in no slice. -/
theorem two_mul_sum_treePairAmp (ζ : ℂ) (S : Finset Site) (t : ℂ) {n : ℕ}
    (hS : S.card = n + 1) :
    2 * ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        (t ^ 2) ^ p.2 * treePairAmp ζ S (2 * p.2) =
      treeAmpW ζ S t ^ 2 + treeAmpW ζ S (-t) ^ 2 := by
  classical
  have hle : ∀ J ∈ (bonds S).powerset.filter (fun J ↦ IsOddSpanTree J S),
      dirCount J 2 ≤ n := by
    intro J hJ
    have h1 := (Finset.mem_filter.mp hJ).2.2.1
    have h2 : dirCount J 2 ≤ J.card := Finset.card_filter_le _ _
    omega
  have hexp : ∀ p : ℕ × ℕ, (t ^ 2) ^ p.2 * treePairAmp ζ S (2 * p.2) =
      ∑ J ∈ (bonds S).powerset.filter (fun J ↦ IsOddSpanTree J S),
        ∑ J' ∈ (bonds S).powerset.filter (fun J ↦ IsOddSpanTree J S),
          ratEval ζ (bondAmp J) * ratEval ζ (bondAmp J') * ((t ^ 2) ^ p.2 *
            (if dirCount J 2 + dirCount J' 2 = 2 * p.2 then (1 : ℂ) else 0)) := by
    intro p
    rw [treePairAmp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun J' _ ↦ ?_
    split_ifs <;> ring
  have hswap : 2 * ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
      ∑ J ∈ (bonds S).powerset.filter (fun J ↦ IsOddSpanTree J S),
        ∑ J' ∈ (bonds S).powerset.filter (fun J ↦ IsOddSpanTree J S),
          ratEval ζ (bondAmp J) * ratEval ζ (bondAmp J') * ((t ^ 2) ^ p.2 *
            (if dirCount J 2 + dirCount J' 2 = 2 * p.2 then (1 : ℂ) else 0)) =
      ∑ J ∈ (bonds S).powerset.filter (fun J ↦ IsOddSpanTree J S),
        ∑ J' ∈ (bonds S).powerset.filter (fun J ↦ IsOddSpanTree J S),
          ratEval ζ (bondAmp J) * ratEval ζ (bondAmp J') *
            (2 * ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, (t ^ 2) ^ p.2 *
              (if dirCount J 2 + dirCount J' 2 = 2 * p.2 then (1 : ℂ) else 0)) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun J' _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  simp only [hexp]
  rw [hswap, sq (treeAmpW ζ S t), sq (treeAmpW ζ S (-t)), treeAmpW, treeAmpW,
    Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun J hJ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun J' hJ' ↦ ?_
  rw [two_mul_sum_pow_mul_ite t (show dirCount J 2 + dirCount J' 2 ≤ 2 * n by
    have h1 := hle J hJ
    have h2 := hle J' hJ'
    omega), pow_add, pow_add]
  ring

/-! ### The pole of `T^ρ_{2r-1}` -/

/-- **The residue of `T^ρ_{2r-1}` does not vanish.** For `ρ > 0`, `r ≥ 2` and a primitive
`r`-th root of unity `ζ`, the value at `ζ` of `(1 - q^r) T^ρ_{2r-1}` is half a sum of squares of
real numbers, one of which, the weighted amplitude of the caterpillar, is not zero. -/
theorem ratioRat_residue_ne_zero {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r) (hr : 2 ≤ r)
    {ρ : ℚ} (hρ : 0 < ρ) {n N : ℕ} (hn : n + 1 = 2 * r) (hN : r ≤ N) :
    ratEval ζ ((1 - (RatFunc.X : RatFunc ℚ) ^ r) * ratioRat ρ n N) ≠ 0 := by
  classical
  have hρ' : (0 : ℝ) < (ρ : ℝ) := by exact_mod_cast hρ
  have hs2 : ((Real.sqrt (ρ : ℝ) : ℝ) : ℂ) ^ 2 = (ρ : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hρ'.le]
    norm_cast
  have hs0 : ((Real.sqrt (ρ : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hρ').ne'
  have hsc : (starRingEnd ℂ) ((Real.sqrt (ρ : ℝ) : ℝ) : ℂ) = ((Real.sqrt (ρ : ℝ) : ℝ) : ℂ) :=
    Complex.conj_ofReal _
  have hnsc : (starRingEnd ℂ) (-((Real.sqrt (ρ : ℝ) : ℝ) : ℂ)) =
      -((Real.sqrt (ρ : ℝ) : ℝ) : ℂ) := by rw [map_neg, hsc]
  have h2 : 2 * ratEval ζ ((1 - (RatFunc.X : RatFunc ℚ) ^ r) * ratioRat ρ n N) =
      ∑ S ∈ anchoredSets N (2 * r),
        (treeAmpW ζ S ((Real.sqrt (ρ : ℝ) : ℝ) : ℂ) ^ 2 +
          treeAmpW ζ S (-((Real.sqrt (ρ : ℝ) : ℝ) : ℂ)) ^ 2) := by
    rw [(ratioRat_residue hζ ρ hn N).2]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [← two_mul_sum_treePairAmp ζ S _ (n := n)
      (by rw [(mem_anchoredSets.mp hS).2.1]; omega), hs2, Finset.mul_sum]
  have hreal : ∀ S ∈ anchoredSets N (2 * r),
      treeAmpW ζ S ((Real.sqrt (ρ : ℝ) : ℝ) : ℂ) ^ 2 +
          treeAmpW ζ S (-((Real.sqrt (ρ : ℝ) : ℝ) : ℂ)) ^ 2 =
        (((treeAmpW ζ S ((Real.sqrt (ρ : ℝ) : ℝ) : ℂ)).re ^ 2 +
          (treeAmpW ζ S (-((Real.sqrt (ρ : ℝ) : ℝ) : ℂ))).re ^ 2 : ℝ) : ℂ) := by
    intro S hS
    have hc := (mem_anchoredSets.mp hS).2.1
    have h1 := Complex.conj_eq_iff_re.mp (conj_treeAmpW hζ hc hsc)
    have h3 := Complex.conj_eq_iff_re.mp (conj_treeAmpW hζ hc hnsc)
    rw [Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_pow, h1, h3]
  obtain ⟨S₀, J₀, hsub, hx1, hx2, hcard, hJ₀, huniq, hne⟩ :=
    exists_caterpillar_witness_crossSection hr hN hζ
  have hS₀ : S₀ ∈ anchoredSets N (2 * r) := mem_anchoredSets.mpr ⟨hsub, hcard, hx1, hx2⟩
  have hre : (treeAmpW ζ S₀ ((Real.sqrt (ρ : ℝ) : ℝ) : ℂ)).re ≠ 0 := by
    intro h0
    have h1 := Complex.conj_eq_iff_re.mp (conj_treeAmpW hζ hcard hsc)
    rw [h0, Complex.ofReal_zero, treeAmpW_eq_of_unique ζ _ hJ₀ huniq] at h1
    exact mul_ne_zero (pow_ne_zero _ hs0) hne h1.symm
  have hpos : 0 < ∑ S ∈ anchoredSets N (2 * r),
      ((treeAmpW ζ S ((Real.sqrt (ρ : ℝ) : ℝ) : ℂ)).re ^ 2 +
        (treeAmpW ζ S (-((Real.sqrt (ρ : ℝ) : ℝ) : ℂ))).re ^ 2) :=
    Finset.sum_pos' (fun S _ ↦ by positivity) ⟨S₀, hS₀, by positivity⟩
  intro h0
  rw [h0, mul_zero, Finset.sum_congr rfl hreal, ← Complex.ofReal_sum] at h2
  exact hpos.ne' (Complex.ofReal_eq_zero.mp h2.symm)

end Ising3D
