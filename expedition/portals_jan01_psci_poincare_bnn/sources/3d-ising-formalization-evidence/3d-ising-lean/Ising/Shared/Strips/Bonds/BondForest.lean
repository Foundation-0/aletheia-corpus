import Ising.Shared.Strips.Bonds.BondAmp

/-!
# The multilinear coefficients of the eigenpair along a forest (L5, chain recursion)

For a forest `J ⊆ 𝔅`, the multilinear part of the eigen-equation along the sub-bond-sets of `J`
is the chain recursion:

* `[w^J] λ = 0` for `J ≠ ∅` (a forest has no non-empty even sub-bond-set);
* `[w^J] ξ_S = 0` unless `S = ∂J`;
* if the sites of `J` lie in the cross-section `Ω` (so that the odd sets of all sub-bond-sets
  of `J` are states), `(1 - q^{|∂J|/2}) [w^J] ξ_{∂J} = a_J`, the creation amplitude
  `bondAmp J`.
-/

open Finset

namespace Ising3D

/-! ### Multilinear exponents below `w^F` -/

/-- For `B ⊆ F`, the multilinear exponent of `F` is the sum of those of `B` and `F \ B`. -/
theorem bondExp_add_bondExp_sdiff {B F : Finset Bond} (h : B ⊆ F) :
    bondExp B + bondExp (F \ B) = bondExp F := by
  rw [← bondExp_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_of_subset h]

/-- For `B ⊆ F`, the odd sites of `F` are the symmetric difference of the odd sites of `B` and
of `F \ B`. -/
theorem oddSites_eq_symmDiff_sdiff {B F : Finset Bond} (h : B ⊆ F) :
    oddSites F = symmDiff (oddSites B) (oddSites (F \ B)) := by
  rw [← oddSites_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_of_subset h]

/-- A pair `(α, β)` of the antidiagonal of `w^F` with `β ≠ w^F` is `(w^B, w^{F \ B})` for a
non-empty `B ⊆ F`. -/
theorem exists_of_mem_filter_antidiagonal_bondExp {F : Finset Bond}
    {p : (Bond →₀ ℕ) × (Bond →₀ ℕ)}
    (hp : p ∈ (antidiagonal (bondExp F)).filter (fun p ↦ p.2 ≠ bondExp F)) :
    ∃ B ⊆ F, B ≠ ∅ ∧ F \ B ⊂ F ∧ p.1 = bondExp B ∧ p.2 = bondExp (F \ B) := by
  obtain ⟨hp, hne⟩ := Finset.mem_filter.mp hp
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have hle : ∀ b, p.1 b ≤ bondExp F b := fun b ↦ by
    rw [← hp, Finsupp.add_apply]
    exact Nat.le_add_right _ _
  have hsub : p.1.support ⊆ F := fun b hb ↦ by
    by_contra hbF
    have h1 := hle b
    rw [bondExp_apply] at h1
    simp only [hbF, ↓reduceIte, nonpos_iff_eq_zero] at h1
    exact Finsupp.mem_support_iff.mp hb h1
  have h1 : p.1 = bondExp p.1.support := by
    ext b
    have h2 := hle b
    rw [bondExp_apply] at h2 ⊢
    by_cases hb : b ∈ p.1.support
    · have h3 := Finsupp.mem_support_iff.mp hb
      simp only [hb, hsub hb, ↓reduceIte] at h2 ⊢
      omega
    · simp only [hb, ↓reduceIte]
      exact Finsupp.notMem_support_iff.mp hb
  have h2 : p.2 = bondExp (F \ p.1.support) := by
    have h3 := bondExp_add_bondExp_sdiff hsub
    rw [← h1, ← hp] at h3
    exact (add_left_cancel h3).symm
  have hss : F \ p.1.support ⊂ F :=
    Finset.sdiff_subset.ssubset_of_ne fun he ↦ hne (by rw [h2, he])
  refine ⟨p.1.support, hsub, fun h0 ↦ hne ?_, hss, h1, h2⟩
  rw [h2, h0, Finset.sdiff_empty]

/-- A non-zero coefficient of `τ_𝔅(D)` sits at the exponent of a sub-bond-set of `𝔅` with odd
sites `D`. -/
theorem exists_of_coeff_bondSource_ne_zero {𝔅 : Finset Bond} {D : Finset Site}
    {μ : Bond →₀ ℕ} (h : MvPowerSeries.coeff μ (bondSource 𝔅 D) ≠ 0) :
    ∃ B ⊆ 𝔅, oddSites B = D ∧ bondExp B = μ := by
  rw [coeff_bondSource] at h
  split_ifs at h with hc
  · obtain ⟨B, hB, h1, h2⟩ := hc
    exact ⟨B, Finset.mem_powerset.mp hB, h1, h2⟩
  · exact absurd rfl h

/-- The coefficient of `τ_𝔅(∂B)` at the multilinear monomial of `B ⊆ 𝔅` is `1`. -/
theorem coeff_bondSource_bondExp_self {𝔅 B : Finset Bond} (hB : B ⊆ 𝔅) :
    MvPowerSeries.coeff (bondExp B) (bondSource 𝔅 (oddSites B)) = 1 := by
  rw [coeff_bondSource]
  split_ifs with hc
  · rfl
  · exact absurd ⟨B, Finset.mem_powerset.mpr hB, rfl, rfl⟩ hc

/-- `1 - q^{|S|/2} ≠ 0` for a non-empty set `S` with an even number of sites (its value at
`q = 0` is `1`). -/
theorem one_sub_X_pow_half_card_ne_zero_of_even {S : Finset Site} (he : Even S.card)
    (hne : S ≠ ∅) : (1 - (RatFunc.X : RatFunc ℚ) ^ (S.card / 2)) ≠ 0 := fun h0 ↦ by
  have hpos : 0 < S.card := Finset.card_pos.2 (Finset.ne_empty_iff_nonempty.1 hne)
  have hm : S.card / 2 ≠ 0 := by
    obtain ⟨k, hk⟩ := he
    omega
  have h1 := ratEval_one_sub_X_pow 0 (S.card / 2)
  rw [h0, ratEval_zero, zero_pow hm, sub_zero] at h1
  exact zero_ne_one h1

/-- The `λ`-part of the row of a state `S ≠ ∅` at `w^F` vanishes when `λ` has no multilinear
term along the non-empty proper sub-bond-sets of `F`. -/
theorem sum_coeff_bondLam_mul_coeff_bondXi_eq_zero (Ω : Finset Site) (𝔅 : Finset Bond)
    {F : Finset Bond} {S : Finset Site} (hS : S ≠ ∅)
    (hlam : ∀ B ⊂ F, B ≠ ∅ → MvPowerSeries.coeff (bondExp B) (bondLam Ω 𝔅) = 0) :
    ∑ p ∈ (antidiagonal (bondExp F)).filter (fun p ↦ p.2 ≠ bondExp F),
      MvPowerSeries.coeff p.1 (bondLam Ω 𝔅) * MvPowerSeries.coeff p.2 (bondXi Ω 𝔅 S) = 0 := by
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  obtain ⟨B, hBF, hB0, -, h1, h2⟩ := exists_of_mem_filter_antidiagonal_bondExp hp
  by_cases hBF' : B = F
  · rw [h2, hBF', Finset.sdiff_self, bondExp_empty,
      MvPowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_bondXi Ω 𝔅 hS, mul_zero]
  · rw [h1, hlam B (hBF.ssubset_of_ne hBF') hB0, zero_mul]

/-! ### The two vanishing statements -/

/-- The two vanishing statements along a forest `F ⊆ 𝔅`, proved jointly by strong induction on
`F`: `[w^F] λ = 0` for `F ≠ ∅`, and `[w^F] ξ_S = 0` for `S ≠ ∂F`. -/
theorem coeff_bondLam_bondXi_forest_eq_zero (Ω : Finset Site) (𝔅 F : Finset Bond)
    (hF : F ⊆ 𝔅) (hacyc : bondAcyclic F) :
    (F ≠ ∅ → MvPowerSeries.coeff (bondExp F) (bondLam Ω 𝔅) = 0) ∧
      ∀ S : Finset Site, oddSites F ≠ S →
        MvPowerSeries.coeff (bondExp F) (bondXi Ω 𝔅 S) = 0 := by
  induction F using Finset.strongInduction with
  | H F ih =>
  have h := isBondEigenpair_bond Ω 𝔅
  have ihXi : ∀ B ⊆ F, F \ B ⊂ F → ∀ S : Finset Site, oddSites (F \ B) ≠ S →
      MvPowerSeries.coeff (bondExp (F \ B)) (bondXi Ω 𝔅 S) = 0 := fun B _ hss ↦
    (ih (F \ B) hss (hss.subset.trans hF) (bondAcyclic_mono hss.subset hacyc)).2
  have hμ : F ≠ ∅ → bondExp F ≠ 0 := fun hne h0 ↦
    hne (bondExp_injective (h0.trans bondExp_empty.symm))
  constructor
  · intro hne
    rw [isBondEigenpair_coeff_lam h]
    simp only [hμ hne, ↓reduceIte, zero_add]
    refine Finset.sum_eq_zero fun S _ ↦ mul_eq_zero_of_right _ ?_
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    obtain ⟨B, hBF, -, hss, h1, h2⟩ := exists_of_mem_filter_antidiagonal_bondExp hp
    by_cases hτ : MvPowerSeries.coeff p.1 (bondSource 𝔅 S) = 0
    · rw [hτ, zero_mul]
    obtain ⟨B', -, hB'S, hB'⟩ := exists_of_coeff_bondSource_ne_zero hτ
    obtain rfl : B' = B := bondExp_injective (hB'.trans h1)
    rw [h2, ihXi B' hBF hss S fun hS ↦ hne ?_, mul_zero]
    refine hacyc F Finset.Subset.rfl ?_
    rw [oddSites_eq_symmDiff_sdiff hBF, hB'S, hS, symmDiff_self]
    rfl
  · intro S hS
    by_cases hSΩ : S ∈ evenStates Ω
    swap
    · rw [bondXi_of_notMem 𝔅 hSΩ, map_zero]
    by_cases hS0 : S = ∅
    · subst hS0
      have hne : F ≠ ∅ := by
        rintro rfl
        exact hS oddSites_empty
      classical
      rw [bondXi_empty, MvPowerSeries.coeff_one]
      simp only [hμ hne, ↓reduceIte]
    have hker : ∑ S' ∈ evenStates Ω, (RatFunc.X : RatFunc ℚ) ^ (S'.card / 2) *
        ∑ p ∈ (antidiagonal (bondExp F)).filter (fun p ↦ p.2 ≠ bondExp F),
          MvPowerSeries.coeff p.1 (bondSource 𝔅 (symmDiff S' S)) *
            MvPowerSeries.coeff p.2 (bondXi Ω 𝔅 S') = 0 := by
      refine Finset.sum_eq_zero fun S' _ ↦ mul_eq_zero_of_right _ ?_
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      obtain ⟨B, hBF, -, hss, h1, h2⟩ := exists_of_mem_filter_antidiagonal_bondExp hp
      by_cases hτ : MvPowerSeries.coeff p.1 (bondSource 𝔅 (symmDiff S' S)) = 0
      · rw [hτ, zero_mul]
      obtain ⟨B', -, hB'S, hB'⟩ := exists_of_coeff_bondSource_ne_zero hτ
      obtain rfl : B' = B := bondExp_injective (hB'.trans h1)
      rw [h2, ihXi B' hBF hss S' fun hS' ↦ hS ?_, mul_zero]
      rw [oddSites_eq_symmDiff_sdiff hBF, hB'S, hS', symmDiff_symmDiff_self']
    have hlam := sum_coeff_bondLam_mul_coeff_bondXi_eq_zero Ω 𝔅 (F := F) hS0 fun B hB hB0 ↦
      (ih B hB (hB.subset.trans hF) (bondAcyclic_mono hB.subset hacyc)).1 hB0
    have hrow := isBondEigenpair_coeff_rec h hSΩ (bondExp F)
    rw [hker, hlam, sub_zero] at hrow
    exact (mul_eq_zero.mp hrow).resolve_left
      (one_sub_X_pow_half_card_ne_zero_of_even (mem_evenStates.mp hSΩ).2 hS0)

/-- The eigenvalue has no multilinear term along a non-empty forest: `[w^J] λ = 0`. -/
theorem coeff_bondLam_forest (Ω : Finset Site) {𝔅 J : Finset Bond} (hJ : J ⊆ 𝔅)
    (hacyc : bondAcyclic J) (hne : J ≠ ∅) :
    MvPowerSeries.coeff (bondExp J) (bondLam Ω 𝔅) = 0 :=
  (coeff_bondLam_bondXi_forest_eq_zero Ω 𝔅 J hJ hacyc).1 hne

/-- Along a forest `J`, the component `ξ_S` has a multilinear term `w^J` only for `S = ∂J`. -/
theorem coeff_bondXi_forest_eq_zero (Ω : Finset Site) {𝔅 J : Finset Bond} (hJ : J ⊆ 𝔅)
    (hacyc : bondAcyclic J) {S : Finset Site} (hS : oddSites J ≠ S) :
    MvPowerSeries.coeff (bondExp J) (bondXi Ω 𝔅 S) = 0 :=
  (coeff_bondLam_bondXi_forest_eq_zero Ω 𝔅 J hJ hacyc).2 S hS

/-! ### The chain recursion -/

/-- The kernel part of the row of `∂F` at `w^F`, for a forest `F ⊆ 𝔅` with sites in `Ω`, is the
sum over the proper sub-bond-sets `F' ⊂ F` of `q^{|∂F'|/2} [w^{F'}] ξ_{∂F'}`. -/
theorem sum_kernel_row_forest (Ω : Finset Site) {𝔅 F : Finset Bond} (hF : F ⊆ 𝔅)
    (hacyc : bondAcyclic F) (hΩ : sitesOf F ⊆ Ω) :
    ∑ S ∈ evenStates Ω, (RatFunc.X : RatFunc ℚ) ^ (S.card / 2) *
        ∑ p ∈ (antidiagonal (bondExp F)).filter (fun p ↦ p.2 ≠ bondExp F),
          MvPowerSeries.coeff p.1 (bondSource 𝔅 (symmDiff S (oddSites F))) *
            MvPowerSeries.coeff p.2 (bondXi Ω 𝔅 S) =
      ∑ F' ∈ F.ssubsets, (RatFunc.X : RatFunc ℚ) ^ ((oddSites F').card / 2) *
        MvPowerSeries.coeff (bondExp F') (bondXi Ω 𝔅 (oddSites F')) := by
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij_ne_zero (fun F' _ _ ↦ (oddSites F', bondExp (F \ F'), bondExp F'))
    ?_ ?_ ?_ ?_
  · intro F' hF' _
    have hss := Finset.mem_ssubsets.mp hF'
    refine Finset.mem_product.mpr ⟨?_, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact mem_evenStates.mpr ⟨(oddSites_subset_sitesOf F').trans
        ((sitesOf_mono hss.subset).trans hΩ), card_oddSites_even F'⟩
    · rw [Finset.HasAntidiagonal.mem_antidiagonal, add_comm]
      exact bondExp_add_bondExp_sdiff hss.subset
    · exact fun he ↦ hss.ne (bondExp_injective he)
  · intro F₁ _ _ F₂ _ _ he
    exact bondExp_injective (congrArg (fun x ↦ x.2.2) he)
  · rintro ⟨S, p⟩ hb hne
    obtain ⟨-, hp⟩ := Finset.mem_product.mp hb
    have hτ : MvPowerSeries.coeff p.1 (bondSource 𝔅 (symmDiff S (oddSites F))) ≠ 0 :=
      fun h0 ↦ hne (by simp only [h0, zero_mul, mul_zero])
    have hξ : MvPowerSeries.coeff p.2 (bondXi Ω 𝔅 S) ≠ 0 :=
      fun h0 ↦ hne (by simp only [h0, mul_zero])
    obtain ⟨B, hBF, -, hss, h1, h2⟩ := exists_of_mem_filter_antidiagonal_bondExp hp
    obtain ⟨B', -, -, hB'⟩ := exists_of_coeff_bondSource_ne_zero hτ
    obtain rfl : B' = B := bondExp_injective (hB'.trans h1)
    have hFS : oddSites (F \ B') = S := by
      by_contra hc
      exact hξ (h2 ▸ coeff_bondXi_forest_eq_zero Ω (hss.subset.trans hF)
        (bondAcyclic_mono hss.subset hacyc) hc)
    refine ⟨F \ B', Finset.mem_ssubsets.mpr hss, ?_, ?_⟩
    · rw [hFS, ← h2]
      exact mul_ne_zero (left_ne_zero_of_mul hne) hξ
    · rw [hFS, Finset.sdiff_sdiff_eq_self hBF, ← h1, ← h2]
  · intro F' hF' _
    have hss := Finset.mem_ssubsets.mp hF'
    have hD : symmDiff (oddSites F') (oddSites F) = oddSites (F \ F') := by
      rw [oddSites_eq_symmDiff_sdiff hss.subset, symmDiff_symmDiff_cancel_left]
    dsimp only
    rw [hD, coeff_bondSource_bondExp_self (Finset.sdiff_subset.trans hF), one_mul]

/-- The chain recursion along a forest `F ⊆ 𝔅` with sites in `Ω`, by strong induction on `F`:
`(1 - q^{|∂F|/2}) [w^F] ξ_{∂F} = a_F` for `F ≠ ∅`. -/
theorem one_sub_mul_coeff_bondXi_oddSites_forest (Ω : Finset Site) (𝔅 F : Finset Bond)
    (hF : F ⊆ 𝔅) (hacyc : bondAcyclic F) (hΩ : sitesOf F ⊆ Ω)
    (hS : oddSites F ∈ evenStates Ω) (hne : F ≠ ∅) :
    (1 - (RatFunc.X : RatFunc ℚ) ^ ((oddSites F).card / 2)) *
        MvPowerSeries.coeff (bondExp F) (bondXi Ω 𝔅 (oddSites F)) = bondAmp F := by
  induction F using Finset.strongInduction with
  | H F ih =>
  have hS0 : oddSites F ≠ ∅ := oddSites_ne_empty_of_bondAcyclic hacyc hne
  have hlam := sum_coeff_bondLam_mul_coeff_bondXi_eq_zero Ω 𝔅 (F := F) hS0 fun B hB hB0 ↦
    coeff_bondLam_forest Ω (hB.subset.trans hF) (bondAcyclic_mono hB.subset hacyc) hB0
  rw [isBondEigenpair_coeff_rec (isBondEigenpair_bond Ω 𝔅) hS, hlam, sub_zero,
    sum_kernel_row_forest Ω hF hacyc hΩ, bondAmp, chainSum_of_ne_empty _ hne]
  refine Finset.sum_congr rfl fun F' hF' ↦ ?_
  have hss := Finset.mem_ssubsets.mp hF'
  by_cases h0 : F' = ∅
  · subst h0
    simp [oddSites_empty, bondExp_empty, bondXi_empty, chainSum_empty,
      MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  · have hΩ' := (sitesOf_mono hss.subset).trans hΩ
    have hm := one_sub_X_pow_half_card_ne_zero_of_even (card_oddSites_even F')
      (oddSites_ne_empty_of_bondAcyclic (bondAcyclic_mono hss.subset hacyc) h0)
    rw [show chainSum bondGain F' = bondAmp F' from rfl, ← ih F' hss (hss.subset.trans hF)
      (bondAcyclic_mono hss.subset hacyc) hΩ' (mem_evenStates.mpr
        ⟨(oddSites_subset_sitesOf F').trans hΩ', card_oddSites_even F'⟩) h0]
    simp only [h0, ↓reduceIte, bondGain]
    field_simp

/-- L5, the chain recursion: for a forest `J ⊆ 𝔅` with sites in `Ω` and a non-empty even state
`S`, `(1 - q^{|S|/2}) [w^J] ξ_S` is the creation amplitude `a_J` if `∂J = S` and `0`
otherwise. -/
theorem one_sub_mul_coeff_bondXi_forest {Ω : Finset Site} {𝔅 J : Finset Bond} (hJ : J ⊆ 𝔅)
    (hacyc : bondAcyclic J) (hΩ : sitesOf J ⊆ Ω) {S : Finset Site} (hS : S ∈ evenStates Ω)
    (hS0 : S ≠ ∅) :
    (1 - (RatFunc.X : RatFunc ℚ) ^ (S.card / 2)) *
        MvPowerSeries.coeff (bondExp J) (bondXi Ω 𝔅 S) =
      if oddSites J = S then bondAmp J else 0 := by
  by_cases hJS : oddSites J = S
  · subst hJS
    have hne : J ≠ ∅ := by
      rintro rfl
      exact hS0 oddSites_empty
    simp only [↓reduceIte]
    exact one_sub_mul_coeff_bondXi_oddSites_forest Ω 𝔅 J hJ hacyc hΩ hS hne
  · rw [coeff_bondXi_forest_eq_zero Ω hJ hacyc hJS, mul_zero]
    simp only [hJS, ↓reduceIte]

end Ising3D
