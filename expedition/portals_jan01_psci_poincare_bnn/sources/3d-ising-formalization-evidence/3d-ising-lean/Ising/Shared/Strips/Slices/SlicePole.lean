import Ising.Shared.Strips.Slices.SliceGraded
import Ising.Shared.Anisotropic.Poles.TransversePole

/-!
# Poles of the individual slices `R_{j,k}` at roots of unity

Let `ζ` be a primitive `r`-th root of unity and `R_{j,k} = slice htFreeEnergy j k` the
coefficient of `u^j v^k` in the free energy, the expansion of a rational function of `q`.

* `sliceRat j k N` is that rational function: the mixed difference over the four cross-sections
  `(N + 1 - ε₀) × (N + 1 - ε₁)` of the sums `bondDirSum` of the coefficients of `log λ` of the
  per-bond strips at the exponents with `2j` bonds of direction `1` and `2k` bonds of direction
  `2` (`coe_sliceRat`, valid for `N ≥ 2j, 2k`).
* `slice_htFreeEnergy_regAt`: `R_{j,k}` is regular at `ζ` for `j + k < 2r - 1`.
* `slice_htFreeEnergy_residue`: for `j + k = 2r - 1` the pole of `R_{j,k}` at `ζ` is at most
  simple, and `((1 - q^r) R_{j,k})(ζ) = Σ_S treePairAmp ζ S (2k)`, the sum over the anchored
  `2r`-subsets `S` of the `(N + 1) × (N + 1)` cross-section of
  `Σ_{J, J'} a_J(ζ) a_{J'}(ζ)` over the pairs of all-odd spanning trees of `S` with
  `n₂(J) + n₂(J') = 2k` bonds of direction `2`.
-/

open scoped Polynomial PowerSeries LaurentSeries

namespace Ising3D

/-! ### The slices as rational functions -/

/-- The rational function `R_{j,k}`: the mixed difference over the cross-sections
`(N + 1 - ε₀) × (N + 1 - ε₁)` of `bondDirSum _ (2j + 2k) (2k)`. (It is `R_{j,k}` as soon as
`N ≥ 2j` and `N ≥ 2k`.) -/
noncomputable def sliceRat (j k N : ℕ) : RatFunc ℚ :=
  ∑ ε₀ ∈ Finset.range 2, ∑ ε₁ ∈ Finset.range 2, (-1 : RatFunc ℚ) ^ (ε₀ + ε₁) *
    bondDirSum (crossSection (N + 1 - ε₀) (N + 1 - ε₁)) (2 * j + 2 * k) (2 * k)

/-- The slice `R_{j,k}` from strips with a common cross-section: for `N ≥ 2j, 2k`,
`R_{j,k}(q) = Σ_{ε₀, ε₁} (-1)^{ε₀+ε₁} Λ_ε(q)`, where `Λ_ε(x²)` is the slice `(2j, 2k)` of `log` of
the limiting ratio of the strip with cross-section `(N + 1 - ε₀) × (N + 1 - ε₁)`. -/
theorem slice_htFreeEnergy_eq_strip (j k N : ℕ) (hj : 2 * j ≤ N) (hk : 2 * k ≤ N) :
    slice htFreeEnergy j k =
      ∑ ε₀ ∈ Finset.range 2, ∑ ε₁ ∈ Finset.range 2, (-1 : ℚ⟦X⟧) ^ (ε₀ + ε₁) *
        evenContract (slice ((PowerSeries.log ℚ).subst
          (stripRatio (N + 1 - ε₀) (N + 1 - ε₁) - 1)) (2 * j) (2 * k)) := by
  have hc : ∀ (a m : ℕ) (g : ℚ⟦X⟧), PowerSeries.coeff a ((-1 : ℚ⟦X⟧) ^ m * g) =
      (-1 : ℚ) ^ m * PowerSeries.coeff a g := by
    intro a m g
    rw [show ((-1 : ℚ⟦X⟧) ^ m) = PowerSeries.C ((-1 : ℚ) ^ m) by simp, PowerSeries.coeff_C_mul]
  ext a
  rw [coeff_slice, coeff_htFreeEnergy_eq_log_stripRatio a j k N N hj hk]
  simp only [map_sum, hc, coeff_evenContract, coeff_slice]

/-- For `N ≥ 2j, 2k` the expansion at `q = 0` of `sliceRat j k N` is `R_{j,k}`. -/
theorem coe_sliceRat (j k N : ℕ) (hj : 2 * j ≤ N) (hk : 2 * k ≤ N) :
    ((sliceRat j k N : RatFunc ℚ) : ℚ⸨X⸩) = ((slice htFreeEnergy j k : ℚ⟦X⟧) : ℚ⸨X⸩) := by
  rw [slice_htFreeEnergy_eq_strip j k N hj hk, sliceRat]
  simp only [map_sum, map_mul, map_pow, map_neg, map_one]
  refine Finset.sum_congr rfl fun ε₀ _ ↦ Finset.sum_congr rfl fun ε₁ _ ↦ ?_
  rw [coe_bondDirSum _ _ _ (Nat.le_add_left (2 * k) (2 * j)), Nat.add_sub_cancel]

/-- Every rational function with expansion `R_{j,k}` is `sliceRat j k N` (`N ≥ 2j, 2k`). -/
theorem eq_sliceRat_of_coe_eq {j k N : ℕ} (hj : 2 * j ≤ N) (hk : 2 * k ≤ N) {R : RatFunc ℚ}
    (hR : (R : ℚ⸨X⸩) = ((slice htFreeEnergy j k : ℚ⟦X⟧) : ℚ⸨X⸩)) : R = sliceRat j k N :=
  coe_ratFunc_injective (hR.trans (coe_sliceRat j k N hj hk).symm)

/-! ### Regularity below `j + k = 2r - 1` -/

/-- The graded sums of coefficients of `log λ` of total degree `N < 4r - 2` are regular at a
primitive `r`-th root of unity. -/
theorem bondDirSum_mem_regAt {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r) (Ω : Finset Site)
    {N : ℕ} (hN : N + 2 < 4 * r) (K : ℕ) : bondDirSum Ω N K ∈ regAt ζ := by
  refine Subring.sum_mem _ fun μ hμ ↦ bondLogLam_seriesRegBelow hζ _ _ μ ?_
  rw [degree_eq_of_mem_finsuppAntidiag (Finset.mem_filter.mp hμ).1]
  omega

/-- `sliceRat j k N` is regular at a primitive `r`-th root of unity for `j + k < 2r - 1`. -/
theorem sliceRat_mem_regAt {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r) {j k : ℕ}
    (h : j + k + 1 < 2 * r) (N : ℕ) : sliceRat j k N ∈ regAt ζ :=
  Subring.sum_mem _ fun _ _ ↦ Subring.sum_mem _ fun _ _ ↦ Subring.mul_mem _
    (Subring.pow_mem _ (Subring.neg_mem _ (Subring.one_mem _)) _)
    (bondDirSum_mem_regAt hζ _ (by omega) _)

/-- **Regularity of the slices.** For `j + k < 2r - 1` the slice `R_{j,k}` is regular at every
primitive `r`-th root of unity `ζ`: every rational function `R` whose expansion at `q = 0` is
`R_{j,k}` lies in `regAt ζ`. -/
theorem slice_htFreeEnergy_regAt {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r) {j k : ℕ}
    (h : j + k + 1 < 2 * r) (R : RatFunc ℚ)
    (hR : (R : ℚ⸨X⸩) = ((slice htFreeEnergy j k : ℚ⟦X⟧) : ℚ⸨X⸩)) : R ∈ regAt ζ := by
  rw [eq_sliceRat_of_coe_eq (N := 2 * j + 2 * k) (by omega) (by omega) hR]
  exact sliceRat_mem_regAt hζ h _

/-! ### The residue at `j + k = 2r - 1` -/

open Classical in
/-- The pair amplitude of a set of sites: `Σ a_J(ζ) a_{J'}(ζ)` over the pairs `(J, J')` of
all-odd spanning trees of `S` with `K` bonds of direction `2` in total. -/
noncomputable def treePairAmp (ζ : ℂ) (S : Finset Site) (K : ℕ) : ℂ :=
  ∑ J ∈ (bonds S).powerset.filter (fun J ↦ IsOddSpanTree J S),
    ∑ J' ∈ (bonds S).powerset.filter (fun J ↦ IsOddSpanTree J S),
      if dirCount J 2 + dirCount J' 2 = K then
        ratEval ζ (bondAmp J) * ratEval ζ (bondAmp J') else 0

open Classical in
/-- The all-odd spanning trees of `S ⊆ Ω` inside `bonds Ω` are those inside `bonds S`. -/
theorem filter_isOddSpanTree_bonds_eq {Ω S : Finset Site} (hS : S ⊆ Ω) :
    (bonds Ω).powerset.filter (fun J ↦ IsOddSpanTree J S) =
      (bonds S).powerset.filter (fun J ↦ IsOddSpanTree J S) := by
  ext J
  simp only [Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨-, hJ⟩
    exact ⟨subset_bonds_of_isOddSpanTree hJ, hJ⟩
  · rintro ⟨-, hJ⟩
    exact ⟨subset_bonds_iff.mpr fun _ hx ↦ hS ((sitesOf_eq_of_isOddSpanTree hJ) ▸ hx), hJ⟩

open Classical in
/-- The sum of the coefficients of `stripResidue Ω 𝔅 r z` at the exponents with `K` bonds of
direction `2`: `Σ_{S ⊆ Ω, |S| = 2r} Σ_{J, J'} a_J(z) a_{J'}(z)` over the pairs of all-odd spanning
trees of `S` inside `𝔅` with `n₂(J) + n₂(J') = K`. -/
theorem sum_filter_coeff_stripResidue (Ω : Finset Site) (𝔅 : Finset Bond) (r : ℕ) (z : ℂ)
    {d : ℕ} (hd : d + 2 = 4 * r) (K : ℕ) :
    ∑ μ ∈ (𝔅.finsuppAntidiag d).filter (fun μ ↦ dirDeg μ = K),
        (stripResidue Ω 𝔅 r z).coeff μ =
      ∑ S ∈ Ω.powersetCard (2 * r),
        ∑ J ∈ 𝔅.powerset.filter (fun J ↦ IsOddSpanTree J S),
          ∑ J' ∈ 𝔅.powerset.filter (fun J ↦ IsOddSpanTree J S),
            if dirCount J 2 + dirCount J' 2 = K then
              ratEval z (bondAmp J) * ratEval z (bondAmp J') else 0 := by
  rw [stripResidue]
  simp only [MvPolynomial.coeff_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [Finset.mem_powersetCard] at hS
  rw [treeResidue, sq, Finset.sum_mul_sum]
  simp only [MvPolynomial.monomial_mul_monomial, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_monomial]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun J hJ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun J' hJ' ↦ ?_
  rw [Finset.sum_ite_eq]
  rw [Finset.mem_filter, Finset.mem_powerset] at hJ hJ'
  have hsupp : (bondExp J + bondExp J').support ⊆ 𝔅 :=
    Finsupp.support_add.trans (Finset.union_subset ((support_bondExp J).trans_subset hJ.1)
      ((support_bondExp J').trans_subset hJ'.1))
  have hmem : bondExp J + bondExp J' ∈ 𝔅.finsuppAntidiag d := by
    refine Finset.mem_finsuppAntidiag.2 ⟨?_, hsupp⟩
    rw [← Finset.sum_subset hsupp fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi,
      ← Finsupp.degree_apply, map_add, degree_bondExp, degree_bondExp]
    have h1 := hJ.2.2.1
    have h2 := hJ'.2.2.1
    omega
  have hdir : dirDeg (bondExp J + bondExp J') = dirCount J 2 + dirCount J' 2 := by
    rw [dirDeg_add, dirDeg_bondExp, dirDeg_bondExp]
  simp only [Finset.mem_filter, hmem, true_and, hdir]

/-- The polar part of `bondDirSum Ω (4r - 2) K` at a primitive `r`-th root of unity `ζ`: at
most a simple pole, with residue `Σ_{S ⊆ Ω, |S| = 2r} treePairAmp ζ S K`. -/
theorem bondDirSum_residue {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r) (Ω : Finset Site)
    {N : ℕ} (hN : N + 2 = 4 * r) (K : ℕ) :
    (1 - (RatFunc.X : RatFunc ℚ) ^ r) * bondDirSum Ω N K ∈ regAt ζ ∧
      ratEval ζ ((1 - (RatFunc.X : RatFunc ℚ) ^ r) * bondDirSum Ω N K) =
        ∑ S ∈ Ω.powersetCard (2 * r), treePairAmp ζ S K := by
  have h : ∀ μ ∈ ((bonds Ω).finsuppAntidiag N).filter (fun μ ↦ dirDeg μ = K),
      (1 - (RatFunc.X : RatFunc ℚ) ^ r) * MvPowerSeries.coeff μ (bondLogLam Ω (bonds Ω)) ∈
          regAt ζ ∧
        ratEval ζ ((1 - (RatFunc.X : RatFunc ℚ) ^ r) *
          MvPowerSeries.coeff μ (bondLogLam Ω (bonds Ω))) =
          (stripResidue Ω (bonds Ω) r ζ).coeff μ := by
    intro μ hμ
    have hd : μ.degree + 2 = 4 * r := by
      rw [degree_eq_of_mem_finsuppAntidiag (Finset.mem_filter.mp hμ).1, hN]
    exact bondLogLam_residue hζ _ _ hd
  rw [bondDirSum, Finset.mul_sum]
  refine ⟨Subring.sum_mem _ fun μ hμ ↦ (h μ hμ).1, ?_⟩
  rw [ratEval_sum _ _ fun μ hμ ↦ (h μ hμ).1]
  refine (Finset.sum_congr rfl fun μ hμ ↦ (h μ hμ).2).trans ?_
  rw [sum_filter_coeff_stripResidue Ω (bonds Ω) r ζ hN K]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [treePairAmp, filter_isOddSpanTree_bonds_eq (Finset.mem_powersetCard.mp hS).1]

/-- The polar part of `sliceRat j k N`, `j + k = 2r - 1`, at a primitive `r`-th root of unity
`ζ`: at most a simple pole, and the residue is the sum of `treePairAmp ζ S (2k)` over the
anchored `2r`-subsets of the `(N + 1) × (N + 1)` cross-section. -/
theorem sliceRat_residue {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r) {j k : ℕ}
    (h : j + k + 1 = 2 * r) (N : ℕ) :
    (1 - (RatFunc.X : RatFunc ℚ) ^ r) * sliceRat j k N ∈ regAt ζ ∧
      ratEval ζ ((1 - (RatFunc.X : RatFunc ℚ) ^ r) * sliceRat j k N) =
        ∑ S ∈ anchoredSets N (2 * r), treePairAmp ζ S (2 * k) := by
  have hN2 : 2 * j + 2 * k + 2 = 4 * r := by omega
  have key : (1 - (RatFunc.X : RatFunc ℚ) ^ r) * sliceRat j k N =
      ∑ ε₀ ∈ Finset.range 2, ∑ ε₁ ∈ Finset.range 2, (-1 : RatFunc ℚ) ^ (ε₀ + ε₁) *
        ((1 - (RatFunc.X : RatFunc ℚ) ^ r) *
          bondDirSum (crossSection (N + 1 - ε₀) (N + 1 - ε₁)) (2 * j + 2 * k) (2 * k)) := by
    rw [sliceRat, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ε₀ _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ε₁ _ ↦ by ring
  have hm : ∀ m : ℕ, (-1 : RatFunc ℚ) ^ m ∈ regAt ζ := fun m ↦
    Subring.pow_mem _ (Subring.neg_mem _ (Subring.one_mem _)) m
  have hv : ∀ m : ℕ, ratEval ζ ((-1 : RatFunc ℚ) ^ m) = (-1 : ℂ) ^ m := fun m ↦ by
    rw [ratEval_pow (Subring.neg_mem _ (Subring.one_mem _)), ratEval_neg (Subring.one_mem _),
      ratEval_one]
  have hb := fun ε₀ ε₁ : ℕ ↦
    bondDirSum_residue hζ (crossSection (N + 1 - ε₀) (N + 1 - ε₁)) hN2 (2 * k)
  have hmem : ∀ ε₀ ε₁ : ℕ, (-1 : RatFunc ℚ) ^ (ε₀ + ε₁) *
      ((1 - (RatFunc.X : RatFunc ℚ) ^ r) *
        bondDirSum (crossSection (N + 1 - ε₀) (N + 1 - ε₁)) (2 * j + 2 * k) (2 * k)) ∈
        regAt ζ := fun ε₀ ε₁ ↦ Subring.mul_mem _ (hm _) (hb ε₀ ε₁).1
  rw [key]
  refine ⟨Subring.sum_mem _ fun ε₀ _ ↦ Subring.sum_mem _ fun ε₁ _ ↦ hmem ε₀ ε₁, ?_⟩
  rw [ratEval_sum _ _ fun ε₀ _ ↦ Subring.sum_mem _ fun ε₁ _ ↦ hmem ε₀ ε₁,
    ← sum_mixedDifference_powersetCard N (2 * r) fun S ↦ treePairAmp ζ S (2 * k)]
  refine Finset.sum_congr rfl fun ε₀ _ ↦ ?_
  rw [ratEval_sum _ _ fun ε₁ _ ↦ hmem ε₀ ε₁]
  refine Finset.sum_congr rfl fun ε₁ _ ↦ ?_
  rw [ratEval_mul (hm _) (hb ε₀ ε₁).1, hv, (hb ε₀ ε₁).2]

/-- **The residue of the slices.** For `j + k = 2r - 1` the slice `R_{j,k}` has at most a
simple pole at every primitive `r`-th root of unity `ζ`: for every rational function `R` whose
expansion at `q = 0` is `R_{j,k}` and every `N ≥ 2j, 2k`, `(1 - q^r) R` is regular at `ζ` with
value `Σ_S Σ_{J, J'} a_J(ζ) a_{J'}(ζ)`, the sum over the `2r`-subsets `S` of the
`(N + 1) × (N + 1)` cross-section that meet both far faces and over the pairs of all-odd
spanning trees of `S` with `2k` bonds of direction `2` in total. -/
theorem slice_htFreeEnergy_residue {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r) {j k N : ℕ}
    (h : j + k + 1 = 2 * r) (hj : 2 * j ≤ N) (hk : 2 * k ≤ N) (R : RatFunc ℚ)
    (hR : (R : ℚ⸨X⸩) = ((slice htFreeEnergy j k : ℚ⟦X⟧) : ℚ⸨X⸩)) :
    (1 - (RatFunc.X : RatFunc ℚ) ^ r) * R ∈ regAt ζ ∧
      ratEval ζ ((1 - (RatFunc.X : RatFunc ℚ) ^ r) * R) =
        ∑ S ∈ anchoredSets N (2 * r), treePairAmp ζ S (2 * k) := by
  rw [eq_sliceRat_of_coe_eq hj hk hR]
  exact sliceRat_residue hζ h N

end Ising3D
