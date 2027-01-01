import Ising.Shared.Strips.Bonds.BondEigen

/-!
# Restriction to a sub-bond-set and factorisation of the formal eigenpair (L1)

* `bondRestrict 𝔅'` sets to `0` the variables of the bonds outside `𝔅'`. It maps the eigenpair
  of `(Ω, 𝔅)` to that of `(Ω, 𝔅 ∩ 𝔅')`, so the coefficient of `w^μ` in `λ` or `ξ_S` can be
  computed with only the bonds of the support of `μ` switched on, and vanishes unless the
  support of `μ` lies in `𝔅`.
* If no bond of `𝔅` joins a set of sites `A` to its complement, the kernel is a tensor product
  and the eigenpair factorises: `λ = λ₁ λ₂`, `ξ_S = ξ¹_{S ∩ A} ξ²_{S \ A}` (with the convention
  `ξ = 0` outside the even states, which takes care of the odd-odd sector).
* `coeff_bondXi_split` is the form used downstream: if no bond of `𝔅` *in the support of `μ`*
  joins `A` to its complement, then `[w^μ] ξ_S = [w^μ] (ξ_{S ∩ A} ξ_{S \ A})` in the same system.
-/

open Finset

namespace Ising3D

/-! ### Restriction -/

/-- The series `f` with the variables `w_b` of the bonds `b ∉ 𝔅'` set to `0`. -/
noncomputable def bondRestrictFun (𝔅' : Finset Bond) (f : BondSeries) : BondSeries :=
  fun μ ↦ if μ.support ⊆ 𝔅' then MvPowerSeries.coeff μ f else 0

/-- The coefficients of `bondRestrictFun 𝔅' f`. -/
theorem coeff_bondRestrictFun (𝔅' : Finset Bond) (f : BondSeries) (μ : Bond →₀ ℕ) :
    MvPowerSeries.coeff μ (bondRestrictFun 𝔅' f) =
      if μ.support ⊆ 𝔅' then MvPowerSeries.coeff μ f else 0 := rfl

/-- Setting to `0` the variables `w_b` of the bonds `b ∉ 𝔅'`, as a ring homomorphism: the
coefficient of `w^μ` is kept if the support of `μ` lies in `𝔅'` and replaced by `0`
otherwise. -/
noncomputable def bondRestrict (𝔅' : Finset Bond) : BondSeries →+* BondSeries where
  toFun := bondRestrictFun 𝔅'
  map_one' := by
    classical
    ext μ
    rw [coeff_bondRestrictFun, MvPowerSeries.coeff_one]
    by_cases h : μ = 0
    · simp [h]
    · simp [h]
  map_mul' f g := by
    classical
    ext μ
    rw [coeff_bondRestrictFun, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
    split_ifs with h
    · refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      have h1 : p.1.support ⊆ 𝔅' :=
        (Finsupp.support_mono (hp ▸ le_self_add)).trans h
      have h2 : p.2.support ⊆ 𝔅' :=
        (Finsupp.support_mono (hp ▸ le_add_self)).trans h
      rw [coeff_bondRestrictFun, coeff_bondRestrictFun]
      simp only [h1, h2, ↓reduceIte]
    · symm
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      rw [coeff_bondRestrictFun, coeff_bondRestrictFun]
      by_cases h1 : p.1.support ⊆ 𝔅'
      · by_cases h2 : p.2.support ⊆ 𝔅'
        · exact absurd ((hp ▸ Finsupp.support_add).trans (Finset.union_subset h1 h2)) h
        · simp only [h2, ↓reduceIte, mul_zero]
      · simp only [h1, ↓reduceIte, zero_mul]
  map_zero' := by
    ext μ
    rw [coeff_bondRestrictFun]
    simp
  map_add' f g := by
    ext μ
    rw [map_add, coeff_bondRestrictFun, coeff_bondRestrictFun, coeff_bondRestrictFun, map_add]
    split_ifs <;> simp

/-- The coefficients of a restricted series. -/
theorem coeff_bondRestrict (𝔅' : Finset Bond) (f : BondSeries) (μ : Bond →₀ ℕ) :
    MvPowerSeries.coeff μ (bondRestrict 𝔅' f) =
      if μ.support ⊆ 𝔅' then MvPowerSeries.coeff μ f else 0 := rfl

/-- Restriction fixes the constant series. -/
theorem bondRestrict_C (𝔅' : Finset Bond) (c : RatFunc ℚ) :
    bondRestrict 𝔅' (MvPowerSeries.C c) = MvPowerSeries.C c := by
  classical
  ext μ
  rw [coeff_bondRestrict]
  by_cases h : μ = 0
  · simp [h]
  · simp [MvPowerSeries.coeff_C_of_ne_zero h]

/-- Restriction does not change the constant coefficient. -/
theorem constantCoeff_bondRestrict (𝔅' : Finset Bond) (f : BondSeries) :
    MvPowerSeries.constantCoeff (bondRestrict 𝔅' f) = MvPowerSeries.constantCoeff f := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_bondRestrict]
  simp

/-- Restriction of a variable: `w_b` is kept for `b ∈ 𝔅'` and set to `0` otherwise. -/
theorem bondRestrict_X_bond (𝔅' : Finset Bond) (b : Bond) :
    bondRestrict 𝔅' (MvPowerSeries.X b) = if b ∈ 𝔅' then MvPowerSeries.X b else 0 := by
  classical
  ext μ
  rw [coeff_bondRestrict, MvPowerSeries.coeff_X]
  by_cases hb : b ∈ 𝔅'
  · by_cases hμ : μ.support ⊆ 𝔅'
    · simp only [hb, hμ, ↓reduceIte, MvPowerSeries.coeff_X]
    · have hne : μ ≠ Finsupp.single b 1 := by
        rintro rfl
        exact hμ (by simpa using hb)
      simp only [hb, hμ, hne, ↓reduceIte, MvPowerSeries.coeff_X]
  · have hne : μ.support ⊆ 𝔅' → μ ≠ Finsupp.single b 1 := by
      rintro hμ rfl
      exact hb (hμ (by simp))
    by_cases hμ : μ.support ⊆ 𝔅'
    · simp [hb, hμ, hne hμ]
    · simp [hb, hμ]

/-- Restricting the kernel: only the sub-bond-sets of `𝔅 ∩ 𝔅'` survive. -/
theorem bondRestrict_bondSource (𝔅 𝔅' : Finset Bond) (D : Finset Site) :
    bondRestrict 𝔅' (bondSource 𝔅 D) = bondSource (𝔅 ∩ 𝔅') D := by
  classical
  have hmono : ∀ B : Finset Bond,
      bondRestrict 𝔅' (bondMonomial B) = if B ⊆ 𝔅' then bondMonomial B else 0 := by
    intro B
    rw [bondMonomial, map_prod]
    simp only [bondRestrict_X_bond]
    rw [Finset.prod_ite_zero]
    rfl
  rw [bondSource, bondSource, map_sum]
  simp only [hmono]
  rw [← Finset.sum_filter, Finset.filter_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext B
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_inter_iff]
  tauto

/-- Restriction maps an eigenpair of `(Ω, 𝔅)` to an eigenpair of `(Ω, 𝔅 ∩ 𝔅')`. -/
theorem isBondEigenpair_bondRestrict {Ω : Finset Site} {𝔅 : Finset Bond} {lam : BondSeries}
    {xi : Finset Site → BondSeries} (h : IsBondEigenpair Ω 𝔅 lam xi) (𝔅' : Finset Bond) :
    IsBondEigenpair Ω (𝔅 ∩ 𝔅') (bondRestrict 𝔅' lam) fun S ↦ bondRestrict 𝔅' (xi S) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [constantCoeff_bondRestrict, h.constantCoeff_lam]
  · rw [h.xi_empty, map_one]
  · intro S hS hne
    rw [constantCoeff_bondRestrict]
    exact h.constantCoeff_xi S hS hne
  · intro S' hS'
    have he := congrArg (bondRestrict 𝔅') (h.eigen S' hS')
    rw [map_mul, map_sum] at he
    rw [he]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [map_mul, bondKernel, bondKernel, map_mul, bondRestrict_bondSource, bondRestrict_C]

/-- L1, restriction of the eigenvalue: setting the variables outside `𝔅'` to `0` in `λ_{Ω,𝔅}`
gives `λ_{Ω, 𝔅 ∩ 𝔅'}`. -/
theorem bondRestrict_bondLam (Ω : Finset Site) (𝔅 𝔅' : Finset Bond) :
    bondRestrict 𝔅' (bondLam Ω 𝔅) = bondLam Ω (𝔅 ∩ 𝔅') := by
  exact eq_bondLam_of_isBondEigenpair
    (isBondEigenpair_bondRestrict (isBondEigenpair_bond Ω 𝔅) 𝔅')

/-- L1, restriction of the eigenvector: setting the variables outside `𝔅'` to `0` in
`ξ_{Ω,𝔅}` gives `ξ_{Ω, 𝔅 ∩ 𝔅'}`. -/
theorem bondRestrict_bondXi (Ω : Finset Site) (𝔅 𝔅' : Finset Bond) (S : Finset Site) :
    bondRestrict 𝔅' (bondXi Ω 𝔅 S) = bondXi Ω (𝔅 ∩ 𝔅') S := by
  by_cases hS : S ∈ evenStates Ω
  · exact eq_bondXi_of_isBondEigenpair
      (isBondEigenpair_bondRestrict (isBondEigenpair_bond Ω 𝔅) 𝔅') hS
  · rw [bondXi_of_notMem 𝔅 hS, bondXi_of_notMem (𝔅 ∩ 𝔅') hS, map_zero]

/-- The eigenvalue only involves the variables of the bonds of `𝔅`. -/
theorem coeff_bondLam_eq_zero_of_not_subset (Ω : Finset Site) {𝔅 : Finset Bond}
    {μ : Bond →₀ ℕ} (hμ : ¬ μ.support ⊆ 𝔅) : MvPowerSeries.coeff μ (bondLam Ω 𝔅) = 0 := by
  have h := bondRestrict_bondLam Ω 𝔅 𝔅
  rw [Finset.inter_self] at h
  rw [← h, coeff_bondRestrict]
  simp only [hμ, ↓reduceIte]

/-- The eigenvector only involves the variables of the bonds of `𝔅`. -/
theorem coeff_bondXi_eq_zero_of_not_subset (Ω : Finset Site) {𝔅 : Finset Bond}
    (S : Finset Site) {μ : Bond →₀ ℕ} (hμ : ¬ μ.support ⊆ 𝔅) :
    MvPowerSeries.coeff μ (bondXi Ω 𝔅 S) = 0 := by
  have h := bondRestrict_bondXi Ω 𝔅 𝔅 S
  rw [Finset.inter_self] at h
  rw [← h, coeff_bondRestrict]
  simp only [hμ, ↓reduceIte]

/-- L1 in coefficient form, eigenvalue: `[w^μ] λ` can be computed with only the bonds of the
support of `μ` (or of any larger set `𝔅'`) switched on. -/
theorem coeff_bondLam_inter (Ω : Finset Site) (𝔅 : Finset Bond) {𝔅' : Finset Bond}
    {μ : Bond →₀ ℕ} (hμ : μ.support ⊆ 𝔅') :
    MvPowerSeries.coeff μ (bondLam Ω (𝔅 ∩ 𝔅')) = MvPowerSeries.coeff μ (bondLam Ω 𝔅) := by
  rw [← bondRestrict_bondLam, coeff_bondRestrict]
  simp only [hμ, ↓reduceIte]

/-- L1 in coefficient form, eigenvector: `[w^μ] ξ_S` can be computed with only the bonds of
the support of `μ` (or of any larger set `𝔅'`) switched on. -/
theorem coeff_bondXi_inter (Ω : Finset Site) (𝔅 : Finset Bond) {𝔅' : Finset Bond}
    (S : Finset Site) {μ : Bond →₀ ℕ} (hμ : μ.support ⊆ 𝔅') :
    MvPowerSeries.coeff μ (bondXi Ω (𝔅 ∩ 𝔅') S) = MvPowerSeries.coeff μ (bondXi Ω 𝔅 S) := by
  rw [← bondRestrict_bondXi, coeff_bondRestrict]
  simp only [hμ, ↓reduceIte]

/-! ### Factorisation -/

/-- The kernel of a bond set none of whose bonds joins `A` to its complement is a tensor
product: a sub-bond-set splits into its bonds inside `A` and its bonds outside `A`, and so
does its set of odd sites. -/
theorem bondSource_mul_of_separated {𝔅 : Finset Bond} {A : Finset Site}
    (hA : ∀ b ∈ 𝔅, (b.1 ∈ A ↔ b.1 + unitVec b.2 ∈ A)) (D : Finset Site) :
    bondSource 𝔅 D =
      bondSource (𝔅.filter fun b ↦ b.1 ∈ A) (D ∩ A) *
        bondSource (𝔅.filter fun b ↦ b.1 ∉ A) (D \ A) := by
  classical
  have hd : Disjoint (𝔅.filter fun b ↦ b.1 ∈ A) (𝔅.filter fun b ↦ b.1 ∉ A) :=
    Finset.disjoint_filter_filter_not 𝔅 𝔅 _
  have hu : ((𝔅.filter fun b ↦ b.1 ∈ A) ∪ 𝔅.filter fun b ↦ b.1 ∉ A) = 𝔅 :=
    Finset.filter_union_filter_not_eq _ 𝔅
  have h₁ : ∀ B ⊆ 𝔅.filter (fun b ↦ b.1 ∈ A), ∀ x ∈ oddSites B, x ∈ A := by
    intro B hB x hx
    have hx' := oddSites_subset_sitesOf B hx
    simp only [sitesOf, Finset.mem_union, Finset.mem_image] at hx'
    rcases hx' with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
    · exact (Finset.mem_filter.mp (hB hb)).2
    · obtain ⟨hb𝔅, hbA⟩ := Finset.mem_filter.mp (hB hb)
      exact (hA b hb𝔅).mp hbA
  have h₂ : ∀ B ⊆ 𝔅.filter (fun b ↦ b.1 ∉ A), ∀ x ∈ oddSites B, x ∉ A := by
    intro B hB x hx
    have hx' := oddSites_subset_sitesOf B hx
    simp only [sitesOf, Finset.mem_union, Finset.mem_image] at hx'
    rcases hx' with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
    · exact (Finset.mem_filter.mp (hB hb)).2
    · obtain ⟨hb𝔅, hbA⟩ := Finset.mem_filter.mp (hB hb)
      exact fun h ↦ hbA ((hA b hb𝔅).mpr h)
  conv_lhs => rw [← hu]
  simp only [bondSource, Finset.sum_filter]
  rw [Finset.sum_mul_sum, sum_powerset_union_eq_sum_product _ _ hd, Finset.sum_product]
  refine Finset.sum_congr rfl fun B₁ hB₁ ↦ Finset.sum_congr rfl fun B₂ hB₂ ↦ ?_
  rw [Finset.mem_powerset] at hB₁ hB₂
  have hd' : Disjoint B₁ B₂ := hd.mono hB₁ hB₂
  rw [ite_zero_mul_ite_zero, bondMonomial, bondMonomial, bondMonomial,
    Finset.prod_union hd']
  refine if_congr ?_ rfl rfl
  rw [oddSites_union_of_disjoint hd']
  have ha := h₁ B₁ hB₁
  have hb := h₂ B₂ hB₂
  constructor
  · rintro rfl
    constructor
    · ext x
      have := ha x
      have := hb x
      simp only [Finset.mem_inter, Finset.mem_symmDiff]
      tauto
    · ext x
      have := ha x
      have := hb x
      simp only [Finset.mem_sdiff, Finset.mem_symmDiff]
      tauto
  · rintro ⟨e₁, e₂⟩
    rw [e₁, e₂]
    ext x
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_symmDiff]
    tauto

/-- `|s Δ t| + 2 |s ∩ t| = |s| + |t|`. -/
theorem card_symmDiff_add_two_mul_card_inter {α : Type*} [DecidableEq α] (s t : Finset α) :
    (symmDiff s t).card + 2 * (s ∩ t).card = s.card + t.card := by
  rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
  have h1 := Finset.card_sdiff_add_card_inter s t
  have h2 := Finset.card_sdiff_add_card_inter t s
  rw [Finset.inter_comm t s] at h2
  omega

/-- The eigen-equation of `(bondLam, bondXi)` holds in the row of every `S' ⊆ Ω`: for odd `S'`
both sides vanish (the kernel vanishes between an even and an odd set). -/
theorem sum_bondKernel_mul_bondXi_of_subset (Ω : Finset Site) (𝔅 : Finset Bond)
    {S' : Finset Site} (hS' : S' ⊆ Ω) :
    ∑ S ∈ evenStates Ω, bondKernel 𝔅 S' S * bondXi Ω 𝔅 S = bondLam Ω 𝔅 * bondXi Ω 𝔅 S' := by
  by_cases he : Even S'.card
  · exact ((isBondEigenpair_bond Ω 𝔅).eigen S' (mem_evenStates.mpr ⟨hS', he⟩)).symm
  · rw [bondXi_of_odd Ω 𝔅 (Nat.not_even_iff_odd.mp he), mul_zero]
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    have hSe := (mem_evenStates.mp hS).2
    have hc := card_symmDiff_add_two_mul_card_inter S S'
    rw [bondKernel, bondSource_eq_zero_of_odd 𝔅 ?_, zero_mul, zero_mul]
    rw [Nat.odd_iff]
    rw [Nat.even_iff] at hSe
    rw [Nat.even_iff] at he
    omega

/-- A sum over the even states of `Ω` of a function that factorises through
`S ↦ (S ∩ A, S \ A)` into two functions vanishing outside the even states of `Ω ∩ A` and of
`Ω \ A` is the product of the two sums. -/
theorem sum_evenStates_eq_mul_of_split {R : Type*} [CommSemiring R] (Ω A : Finset Site)
    {F g₁ g₂ : Finset Site → R} (hF : ∀ S, F S = g₁ (S ∩ A) * g₂ (S \ A))
    (hg₁ : ∀ T ∉ evenStates (Ω ∩ A), g₁ T = 0) (hg₂ : ∀ T ∉ evenStates (Ω \ A), g₂ T = 0) :
    ∑ S ∈ evenStates Ω, F S =
      (∑ T ∈ evenStates (Ω ∩ A), g₁ T) * ∑ T ∈ evenStates (Ω \ A), g₂ T := by
  classical
  have hsub : ∀ U : Finset Site, evenStates U ⊆ U.powerset := fun U ↦ Finset.filter_subset _ _
  rw [Finset.sum_subset (hsub (Ω ∩ A)) fun T _ hT ↦ hg₁ T hT,
    Finset.sum_subset (hsub (Ω \ A)) fun T _ hT ↦ hg₂ T hT, Finset.sum_mul_sum]
  rw [Finset.sum_subset (hsub Ω) ?_]
  · have hΩ : Ω.powerset = ((Ω ∩ A) ∪ (Ω \ A)).powerset := by
      rw [Finset.union_comm, Finset.sdiff_union_inter]
    rw [hΩ, sum_powerset_union_eq_sum_product _ _ (Finset.disjoint_sdiff_inter Ω A).symm,
      Finset.sum_product]
    refine Finset.sum_congr rfl fun T₁ hT₁ ↦ Finset.sum_congr rfl fun T₂ hT₂ ↦ ?_
    rw [Finset.mem_powerset] at hT₁ hT₂
    have e₁ : (T₁ ∪ T₂) ∩ A = T₁ := by
      ext x
      have h1 := @hT₁ x
      have h2 := @hT₂ x
      simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union] at h1 h2 ⊢
      tauto
    have e₂ : (T₁ ∪ T₂) \ A = T₂ := by
      ext x
      have h1 := @hT₁ x
      have h2 := @hT₂ x
      simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union] at h1 h2 ⊢
      tauto
    rw [hF, e₁, e₂]
  · intro S hS hSn
    rw [hF]
    by_cases h1 : S ∩ A ∈ evenStates (Ω ∩ A)
    · by_cases h2 : S \ A ∈ evenStates (Ω \ A)
      · exfalso
        apply hSn
        rw [mem_evenStates] at h1 h2 ⊢
        refine ⟨Finset.mem_powerset.mp hS, ?_⟩
        rw [← Finset.card_inter_add_card_sdiff S A]
        exact h1.2.add h2.2
      · rw [hg₂ _ h2, mul_zero]
    · rw [hg₁ _ h1, zero_mul]

/-- The tensor product of the eigenpairs of the two sub-systems is an eigenpair of the whole
system: if no bond of `𝔅` joins `A` to its complement, then `(λ₁ λ₂, S ↦ ξ¹_{S ∩ A} ξ²_{S \ A})`
is the formal eigenpair of `(Ω, 𝔅)`. (The eigenvectors of the sub-systems vanish at odd sets;
the kernel of a sub-system vanishes between an even and an odd set.) -/
theorem isBondEigenpair_mul_of_separated (Ω : Finset Site) {𝔅 : Finset Bond} {A : Finset Site}
    (hA : ∀ b ∈ 𝔅, (b.1 ∈ A ↔ b.1 + unitVec b.2 ∈ A)) :
    IsBondEigenpair Ω 𝔅
      (bondLam (Ω ∩ A) (𝔅.filter fun b ↦ b.1 ∈ A) *
        bondLam (Ω \ A) (𝔅.filter fun b ↦ b.1 ∉ A))
      fun S ↦ bondXi (Ω ∩ A) (𝔅.filter fun b ↦ b.1 ∈ A) (S ∩ A) *
        bondXi (Ω \ A) (𝔅.filter fun b ↦ b.1 ∉ A) (S \ A) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [map_mul, constantCoeff_bondLam, constantCoeff_bondLam, mul_one]
  · simp only [Finset.empty_inter, Finset.empty_sdiff, bondXi_empty, mul_one]
  · intro S _ hS
    rw [map_mul]
    by_cases h1 : S ∩ A = ∅
    · have h2 : S \ A ≠ ∅ := by
        intro h2
        have hc := Finset.card_inter_add_card_sdiff S A
        rw [h1, h2, Finset.card_empty] at hc
        exact hS (Finset.card_eq_zero.mp hc.symm)
      rw [constantCoeff_bondXi _ _ h2, mul_zero]
    · rw [constantCoeff_bondXi _ _ h1, zero_mul]
  · intro S' hS'
    have hS'Ω := (mem_evenStates.mp hS').1
    have hsplit : ∀ S : Finset Site,
        bondKernel 𝔅 S' S * (bondXi (Ω ∩ A) (𝔅.filter fun b ↦ b.1 ∈ A) (S ∩ A) *
          bondXi (Ω \ A) (𝔅.filter fun b ↦ b.1 ∉ A) (S \ A)) =
        bondKernel (𝔅.filter fun b ↦ b.1 ∈ A) (S' ∩ A) (S ∩ A) *
            bondXi (Ω ∩ A) (𝔅.filter fun b ↦ b.1 ∈ A) (S ∩ A) *
          (bondKernel (𝔅.filter fun b ↦ b.1 ∉ A) (S' \ A) (S \ A) *
            bondXi (Ω \ A) (𝔅.filter fun b ↦ b.1 ∉ A) (S \ A)) := by
      intro S
      by_cases h1 : Even (S ∩ A).card
      · by_cases h2 : Even (S \ A).card
        · have e₁ : symmDiff S S' ∩ A = symmDiff (S ∩ A) (S' ∩ A) := by
            ext x
            simp only [Finset.mem_inter, Finset.mem_symmDiff]
            tauto
          have e₂ : symmDiff S S' \ A = symmDiff (S \ A) (S' \ A) := by
            ext x
            simp only [Finset.mem_sdiff, Finset.mem_symmDiff]
            tauto
          have hc : S.card / 2 = (S ∩ A).card / 2 + (S \ A).card / 2 := by
            have := Finset.card_inter_add_card_sdiff S A
            obtain ⟨r, hr⟩ := h1
            obtain ⟨s, hs⟩ := h2
            omega
          simp only [bondKernel]
          rw [bondSource_mul_of_separated hA, e₁, e₂, hc, pow_add, map_mul]
          ring
        · rw [bondXi_of_odd _ _ (Nat.not_even_iff_odd.mp h2)]
          ring
      · rw [bondXi_of_odd _ _ (Nat.not_even_iff_odd.mp h1)]
        ring
    have hsub₁ : S' ∩ A ⊆ Ω ∩ A := fun x hx ↦ by
      rw [Finset.mem_inter] at hx ⊢
      exact ⟨hS'Ω hx.1, hx.2⟩
    have hsub₂ : S' \ A ⊆ Ω \ A := fun x hx ↦ by
      rw [Finset.mem_sdiff] at hx ⊢
      exact ⟨hS'Ω hx.1, hx.2⟩
    rw [sum_evenStates_eq_mul_of_split Ω A
        (g₁ := fun T ↦ bondKernel (𝔅.filter fun b ↦ b.1 ∈ A) (S' ∩ A) T *
          bondXi (Ω ∩ A) (𝔅.filter fun b ↦ b.1 ∈ A) T)
        (g₂ := fun T ↦ bondKernel (𝔅.filter fun b ↦ b.1 ∉ A) (S' \ A) T *
          bondXi (Ω \ A) (𝔅.filter fun b ↦ b.1 ∉ A) T) hsplit
        (fun T hT ↦ by rw [bondXi_of_notMem _ hT, mul_zero])
        (fun T hT ↦ by rw [bondXi_of_notMem _ hT, mul_zero]),
      sum_bondKernel_mul_bondXi_of_subset _ _ hsub₁,
      sum_bondKernel_mul_bondXi_of_subset _ _ hsub₂]
    ring

/-- L1, tensor factorisation of the eigenvalue: if no bond of `𝔅` joins `A` to its complement,
then `λ_{Ω,𝔅} = λ_{Ω ∩ A, 𝔅_A} λ_{Ω \ A, 𝔅_{Aᶜ}}`. -/
theorem bondLam_mul_of_separated (Ω : Finset Site) {𝔅 : Finset Bond} {A : Finset Site}
    (hA : ∀ b ∈ 𝔅, (b.1 ∈ A ↔ b.1 + unitVec b.2 ∈ A)) :
    bondLam Ω 𝔅 =
      bondLam (Ω ∩ A) (𝔅.filter fun b ↦ b.1 ∈ A) *
        bondLam (Ω \ A) (𝔅.filter fun b ↦ b.1 ∉ A) :=
  (eq_bondLam_of_isBondEigenpair (isBondEigenpair_mul_of_separated Ω hA)).symm

/-- L1, tensor factorisation of the eigenvector: if no bond of `𝔅` joins `A` to its
complement, then `ξ_S = ξ¹_{S ∩ A} ξ²_{S \ A}` for every set of sites `S`. (For an even state
`S` with `|S ∩ A|` odd both sides vanish; outside the even states both sides vanish by the
convention `bondXi = 0` there.) -/
theorem bondXi_mul_of_separated (Ω : Finset Site) {𝔅 : Finset Bond} {A : Finset Site}
    (hA : ∀ b ∈ 𝔅, (b.1 ∈ A ↔ b.1 + unitVec b.2 ∈ A)) (S : Finset Site) :
    bondXi Ω 𝔅 S =
      bondXi (Ω ∩ A) (𝔅.filter fun b ↦ b.1 ∈ A) (S ∩ A) *
        bondXi (Ω \ A) (𝔅.filter fun b ↦ b.1 ∉ A) (S \ A) := by
  by_cases hS : S ∈ evenStates Ω
  · exact (eq_bondXi_of_isBondEigenpair (isBondEigenpair_mul_of_separated Ω hA) hS).symm
  · rw [bondXi_of_notMem 𝔅 hS]
    by_cases h1 : S ∩ A ∈ evenStates (Ω ∩ A)
    · by_cases h2 : S \ A ∈ evenStates (Ω \ A)
      · exfalso
        apply hS
        rw [mem_evenStates] at h1 h2 ⊢
        constructor
        · intro x hx
          by_cases hxA : x ∈ A
          · exact (Finset.mem_inter.mp (h1.1 (Finset.mem_inter.mpr ⟨hx, hxA⟩))).1
          · exact (Finset.mem_sdiff.mp (h2.1 (Finset.mem_sdiff.mpr ⟨hx, hxA⟩))).1
        · rw [← Finset.card_inter_add_card_sdiff S A]
          exact h1.2.add h2.2
      · rw [bondXi_of_notMem _ h2, mul_zero]
    · rw [bondXi_of_notMem _ h1, zero_mul]

/-- The eigenvector of the sub-system inside `A` is the restriction of the eigenvector of the
whole system to the states inside `A`. -/
theorem bondXi_inter_of_separated (Ω : Finset Site) {𝔅 : Finset Bond} {A : Finset Site}
    (hA : ∀ b ∈ 𝔅, (b.1 ∈ A ↔ b.1 + unitVec b.2 ∈ A)) {S : Finset Site} (hS : S ⊆ A) :
    bondXi (Ω ∩ A) (𝔅.filter fun b ↦ b.1 ∈ A) S = bondXi Ω 𝔅 S := by
  have h := bondXi_mul_of_separated Ω hA S
  rw [Finset.inter_eq_left.mpr hS, Finset.sdiff_eq_empty_iff_subset.mpr hS, bondXi_empty,
    mul_one] at h
  exact h.symm

/-- Factorisation inside one system: if no bond of `𝔅` joins `A` to its complement, then
`ξ_S = ξ_{S ∩ A} ξ_{S \ A}`. -/
theorem bondXi_eq_inter_mul_sdiff (Ω : Finset Site) {𝔅 : Finset Bond} {A : Finset Site}
    (hA : ∀ b ∈ 𝔅, (b.1 ∈ A ↔ b.1 + unitVec b.2 ∈ A)) (S : Finset Site) :
    bondXi Ω 𝔅 S = bondXi Ω 𝔅 (S ∩ A) * bondXi Ω 𝔅 (S \ A) := by
  have h := bondXi_mul_of_separated Ω hA S
  have h1 := bondXi_inter_of_separated Ω hA (Finset.inter_subset_right : S ∩ A ⊆ A)
  have h2 := bondXi_mul_of_separated Ω hA (S \ A)
  rw [Finset.sdiff_inter_self, Finset.sdiff_idem, bondXi_empty, one_mul] at h2
  rw [h, h1, h2]

/-- The splitting lemma (the form of L1/L2 used for L4–L6): if no bond of `𝔅` occurring in
the monomial `w^μ` joins `A` to its complement, then
`[w^μ] ξ_S = [w^μ] (ξ_{S ∩ A} ξ_{S \ A})`. -/
theorem coeff_bondXi_split (Ω : Finset Site) (𝔅 : Finset Bond) {A : Finset Site}
    {μ : Bond →₀ ℕ} (hA : ∀ b ∈ 𝔅, μ b ≠ 0 → (b.1 ∈ A ↔ b.1 + unitVec b.2 ∈ A))
    (S : Finset Site) :
    MvPowerSeries.coeff μ (bondXi Ω 𝔅 S) =
      MvPowerSeries.coeff μ (bondXi Ω 𝔅 (S ∩ A) * bondXi Ω 𝔅 (S \ A)) := by
  classical
  have hA' : ∀ b ∈ 𝔅 ∩ μ.support, (b.1 ∈ A ↔ b.1 + unitVec b.2 ∈ A) := fun b hb ↦
    hA b (Finset.mem_inter.mp hb).1 (Finsupp.mem_support_iff.mp (Finset.mem_inter.mp hb).2)
  rw [← coeff_bondXi_inter Ω 𝔅 S (Finset.Subset.refl μ.support),
    bondXi_eq_inter_mul_sdiff Ω hA' S, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [coeff_bondXi_inter Ω 𝔅 _ (Finsupp.support_mono (hp ▸ le_self_add)),
    coeff_bondXi_inter Ω 𝔅 _ (Finsupp.support_mono (hp ▸ le_add_self))]

end Ising3D
