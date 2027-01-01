import Ising.Shared.Strips.Bonds.BondStripDefs

/-!
# The formal eigenpair of a strip with one variable per bond

Existence and uniqueness of the formal eigenpair `(λ, ξ)` of `IsBondEigenpair`, the definitions
`bondLam`, `bondXi` (the eigenvector is extended by `0` outside the even states) and
`bondLogLam`, and the two rows of the eigen-equation in coefficient form: the row of the empty
state expresses `λ` through `ξ`, and the row of a state `S'` gives
`(1 - q^{|S'|/2}) [w^μ] ξ_{S'}` in terms of coefficients of `ξ` at exponents `≠ μ` below `μ`.
-/

open Finset

namespace Ising3D

/-! ### Multilinear exponents and the coefficients of the kernel -/

/-- The exponent vector of the multilinear monomial `∏_{b ∈ B} w_b`. -/
noncomputable def bondExp (B : Finset Bond) : Bond →₀ ℕ := ∑ b ∈ B, Finsupp.single b 1

/-- The exponent of `w_b` in `∏_{b ∈ B} w_b`. -/
theorem bondExp_apply (B : Finset Bond) (b : Bond) : bondExp B b = if b ∈ B then 1 else 0 := by
  classical
  rw [bondExp, Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply]

/-- The support of the exponent of `∏_{b ∈ B} w_b` is `B`. -/
theorem support_bondExp (B : Finset Bond) : (bondExp B).support = B := by
  ext b
  simp [bondExp_apply]

/-- The degree of `∏_{b ∈ B} w_b` is `|B|`. -/
theorem degree_bondExp (B : Finset Bond) : (bondExp B).degree = B.card := by
  rw [Finsupp.degree_apply, support_bondExp]
  simp +contextual [bondExp_apply]

/-- A bond set is determined by its multilinear monomial. -/
theorem bondExp_injective : Function.Injective bondExp := fun B B' h ↦ by
  rw [← support_bondExp B, h, support_bondExp]

/-- The exponent of the empty bond set is `0`. -/
theorem bondExp_empty : bondExp ∅ = 0 := by simp [bondExp]

/-- The exponent of a disjoint union is the sum of the exponents. -/
theorem bondExp_union_of_disjoint {B₁ B₂ : Finset Bond} (h : Disjoint B₁ B₂) :
    bondExp (B₁ ∪ B₂) = bondExp B₁ + bondExp B₂ := by
  rw [bondExp, Finset.sum_union h]
  rfl

/-- An exponent vector of degree `|supp μ|` is multilinear: it is the exponent of its
support. -/
theorem eq_bondExp_support_of_degree_eq {μ : Bond →₀ ℕ} (h : μ.degree = μ.support.card) :
    μ = bondExp μ.support := by
  have hle : ∀ b ∈ μ.support, 1 ≤ μ b := fun b hb ↦
    Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hb)
  have hsum : ∑ b ∈ μ.support, 1 = ∑ b ∈ μ.support, μ b := by
    rw [Finset.sum_const, smul_eq_mul, mul_one, ← h, Finsupp.degree_apply]
  have heq := (Finset.sum_eq_sum_iff_of_le hle).mp hsum
  ext b
  rw [bondExp_apply]
  split_ifs with hb
  · exact (heq b hb).symm
  · exact Finsupp.notMem_support_iff.mp hb

/-- `bondMonomial B` is the monomial with exponent `bondExp B`. -/
theorem bondMonomial_eq_monomial (B : Finset Bond) :
    bondMonomial B = MvPowerSeries.monomial (bondExp B) (1 : RatFunc ℚ) := by
  classical
  induction B using Finset.induction_on with
  | empty =>
    rw [bondMonomial, Finset.prod_empty, bondExp_empty, MvPowerSeries.monomial_zero_one]
  | insert b B hb ih =>
    rw [bondMonomial, Finset.prod_insert hb, ← bondMonomial, ih,
      show bondExp (insert b B) = Finsupp.single b 1 + bondExp B from Finset.sum_insert hb,
      MvPowerSeries.X_def, MvPowerSeries.monomial_mul_monomial, one_mul]

/-- The empty bond set has no odd site. -/
theorem oddSites_empty : oddSites (∅ : Finset Bond) = ∅ := by simp [oddSites, sitesOf]

/-- The handshake lemma: a bond set has an even number of odd sites. -/
theorem even_card_oddSites (E : Finset Bond) : Even (oddSites E).card := by
  classical
  induction E using Finset.induction_on with
  | empty => rw [oddSites_empty, Finset.card_empty]; exact ⟨0, rfl⟩
  | insert b E hb ih =>
    rw [oddSites_insert E b hb]
    set A := oddSites E
    set P : Finset Site := {b.1, b.1 + unitVec b.2}
    have hP : P.card = 2 := Finset.card_pair (bond_fst_ne_snd b)
    have hu := Finset.card_union_add_card_inter A P
    have hs : (symmDiff A P).card = (A ∪ P).card - (A ∩ P).card := by
      rw [symmDiff_eq_sup_sdiff_inf]
      exact Finset.card_sdiff_of_subset (Finset.inter_subset_left.trans Finset.subset_union_left)
    have h1 := Finset.card_le_card (Finset.inter_subset_left (s₁ := A) (s₂ := P))
    have h2 := Finset.card_le_card (Finset.inter_subset_right (s₁ := A) (s₂ := P))
    obtain ⟨r, hr⟩ := ih
    exact ⟨r + 1 - (A ∩ P).card, by omega⟩

/-- The odd sites of a bond set are among its sites. -/
theorem oddSites_subset_sitesOf (E : Finset Bond) : oddSites E ⊆ sitesOf E :=
  Finset.filter_subset _ _

/-- The coefficients of `τ_𝔅(D)`: the coefficient of `w^μ` is `1` if `μ` is the multilinear
monomial of a sub-bond-set of `𝔅` with odd sites `D`, and `0` otherwise. -/
theorem coeff_bondSource (𝔅 : Finset Bond) (D : Finset Site) (μ : Bond →₀ ℕ) :
    MvPowerSeries.coeff μ (bondSource 𝔅 D) =
      if ∃ B ∈ 𝔅.powerset, oddSites B = D ∧ bondExp B = μ then 1 else 0 := by
  classical
  simp only [bondSource, map_sum, bondMonomial_eq_monomial, MvPowerSeries.coeff_monomial]
  split_ifs with h
  · obtain ⟨B, hB, hD, hμ⟩ := h
    rw [Finset.sum_eq_single B]
    · simp [hμ]
    · intro B' _ hB'
      rw [ite_eq_right_iff]
      intro h'
      exact absurd (bondExp_injective (h'.symm.trans hμ.symm)) hB'
    · intro hB'
      exact absurd (Finset.mem_filter.mpr ⟨hB, hD⟩) hB'
  · refine Finset.sum_eq_zero fun B hB ↦ ?_
    obtain ⟨hB, hD⟩ := Finset.mem_filter.mp hB
    rw [ite_eq_right_iff]
    intro hμ
    exact absurd ⟨B, hB, hD, hμ.symm⟩ h

/-- The constant coefficient of `τ_𝔅(D)` is `1` for `D = ∅` and `0` otherwise. -/
theorem constantCoeff_bondSource (𝔅 : Finset Bond) (D : Finset Site) :
    MvPowerSeries.constantCoeff (bondSource 𝔅 D) = if D = ∅ then 1 else 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_bondSource]
  have key : (∃ B ∈ 𝔅.powerset, oddSites B = D ∧ bondExp B = 0) ↔ D = ∅ := by
    constructor
    · rintro ⟨B, -, hD, h0⟩
      rw [← bondExp_empty] at h0
      rw [← hD, bondExp_injective h0, oddSites_empty]
    · rintro rfl
      exact ⟨∅, Finset.empty_mem_powerset 𝔅, oddSites_empty, bondExp_empty⟩
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (key.mp h1) h2
  · exact absurd (key.mpr h2) h1
  · rfl

/-- `τ_𝔅(D)` vanishes when `|D|` is odd. -/
theorem bondSource_eq_zero_of_odd (𝔅 : Finset Bond) {D : Finset Site} (hD : Odd D.card) :
    bondSource 𝔅 D = 0 := by
  refine Finset.sum_eq_zero fun B hB ↦ ?_
  obtain ⟨-, hBD⟩ := Finset.mem_filter.mp hB
  exact absurd (hBD ▸ even_card_oddSites B) (Nat.not_even_iff_odd.mpr hD)

/-- A monomial of `τ_𝔅(D)` has at least `|D| / 2` bonds. -/
theorem coeff_bondSource_eq_zero_of_degree_lt (𝔅 : Finset Bond) {D : Finset Site}
    {μ : Bond →₀ ℕ} (h : 2 * μ.degree < D.card) :
    MvPowerSeries.coeff μ (bondSource 𝔅 D) = 0 := by
  rw [coeff_bondSource]
  split_ifs with hB
  · obtain ⟨B, -, hD, hμ⟩ := hB
    exfalso
    have h1 : D.card ≤ (sitesOf B).card := hD ▸ Finset.card_le_card (oddSites_subset_sitesOf B)
    have h2 : (sitesOf B).card ≤ B.card + B.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
    have h3 : μ.degree = B.card := hμ ▸ degree_bondExp B
    omega
  · rfl

/-- Convolution with the kernel as a sum over sub-bond-sets: the exponents `α ≤ μ` at which
`τ_𝔅(D)` has a non-zero coefficient are the multilinear monomials of the sub-bond-sets `B ⊆ 𝔅`
with odd sites `D` and `bondExp B ≤ μ`. -/
theorem sum_antidiagonal_coeff_bondSource_mul (𝔅 : Finset Bond) (D : Finset Site)
    (μ : Bond →₀ ℕ) (f : (Bond →₀ ℕ) → RatFunc ℚ) :
    ∑ p ∈ antidiagonal μ, MvPowerSeries.coeff p.1 (bondSource 𝔅 D) * f p.2 =
      ∑ B ∈ 𝔅.powerset.filter (fun B ↦ oddSites B = D ∧ bondExp B ≤ μ),
        f (μ - bondExp B) := by
  classical
  obtain ⟨F, hF⟩ : ∃ F : BondSeries, ∀ ν, MvPowerSeries.coeff ν F = f ν := ⟨f, fun _ ↦ rfl⟩
  simp only [← hF]
  rw [← MvPowerSeries.coeff_mul, bondSource, Finset.sum_mul, map_sum, Finset.sum_filter,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  by_cases hB1 : oddSites B = D <;> by_cases hB2 : bondExp B ≤ μ <;>
    simp [hB1, hB2, bondMonomial_eq_monomial, MvPowerSeries.coeff_monomial_mul]

/-- The empty set is a state of every cross-section. -/
theorem empty_mem_evenStates (Ω : Finset Site) : ∅ ∈ evenStates Ω := by
  simp [evenStates]

/-- Membership in `evenStates`. -/
theorem mem_evenStates {Ω S : Finset Site} : S ∈ evenStates Ω ↔ S ⊆ Ω ∧ Even S.card := by
  simp [evenStates]

/-- Symmetry of the kernel: `q^{|S'|/2} T(S', S) = q^{|S|/2} T(S, S')`. -/
theorem bondKernel_symm (𝔅 : Finset Bond) (S' S : Finset Site) :
    MvPowerSeries.C ((RatFunc.X : RatFunc ℚ) ^ (S'.card / 2)) * bondKernel 𝔅 S' S =
      MvPowerSeries.C ((RatFunc.X : RatFunc ℚ) ^ (S.card / 2)) * bondKernel 𝔅 S S' := by
  rw [bondKernel, bondKernel, symmDiff_comm S' S]
  ring

/-! ### Uniqueness and existence -/

/-- Splitting off the term `β = μ` of the coefficient of `w^μ` in a product. -/
theorem coeff_mul_eq_constantCoeff_mul_add_sum (f g : BondSeries) (μ : Bond →₀ ℕ) :
    MvPowerSeries.coeff μ (f * g) =
      MvPowerSeries.constantCoeff f * MvPowerSeries.coeff μ g +
        ∑ p ∈ (antidiagonal μ).filter (fun p ↦ p.2 ≠ μ),
          MvPowerSeries.coeff p.1 f * MvPowerSeries.coeff p.2 g := by
  classical
  have hf : (antidiagonal μ).filter (fun p ↦ p.2 = μ) = {(0, μ)} := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_singleton,
      Prod.mk.injEq]
    constructor
    · rintro ⟨h1, rfl⟩
      exact ⟨add_eq_right.mp h1, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨zero_add _, rfl⟩
  rw [MvPowerSeries.coeff_mul,
    ← Finset.sum_filter_add_sum_filter_not (antidiagonal μ) (fun p ↦ p.2 = μ), hf,
    Finset.sum_singleton, MvPowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- `1 - q^m ≠ 0` in `ℚ(q)` for `m ≠ 0`. -/
theorem one_sub_ratFuncX_pow_ne_zero {m : ℕ} (hm : m ≠ 0) :
    (1 - (RatFunc.X : RatFunc ℚ) ^ m) ≠ 0 := by
  intro h
  have h' : algebraMap (Polynomial ℚ) (RatFunc ℚ) (1 - Polynomial.X ^ m) =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) 0 := by
    rw [map_sub, map_one, map_pow, RatFunc.algebraMap_X, h, map_zero]
  have h0 := congrArg (Polynomial.eval 0) (RatFunc.algebraMap_injective ℚ h')
  simp [hm] at h0

/-- For a nonempty even state `S`, `1 - q^{|S|/2} ≠ 0`. -/
theorem one_sub_X_pow_half_card_ne_zero {Ω S : Finset Site} (hS : S ∈ evenStates Ω)
    (hne : S ≠ ∅) : (1 - (RatFunc.X : RatFunc ℚ) ^ (S.card / 2)) ≠ 0 := by
  refine one_sub_ratFuncX_pow_ne_zero ?_
  obtain ⟨r, hr⟩ := (mem_evenStates.mp hS).2
  have : S.card ≠ 0 := fun h ↦ hne (Finset.card_eq_zero.mp h)
  omega

/-- The coefficient of `w^μ` in `T ξ`, with the diagonal term `β = μ` split off. -/
theorem coeff_sum_bondKernel_mul {Ω : Finset Site} (𝔅 : Finset Bond) {S' : Finset Site}
    (hS' : S' ∈ evenStates Ω) (xi : Finset Site → BondSeries) (μ : Bond →₀ ℕ) :
    MvPowerSeries.coeff μ (∑ S ∈ evenStates Ω, bondKernel 𝔅 S' S * xi S) =
      (RatFunc.X : RatFunc ℚ) ^ (S'.card / 2) * MvPowerSeries.coeff μ (xi S') +
        ∑ S ∈ evenStates Ω, (RatFunc.X : RatFunc ℚ) ^ (S.card / 2) *
          ∑ p ∈ (antidiagonal μ).filter (fun p ↦ p.2 ≠ μ),
            MvPowerSeries.coeff p.1 (bondSource 𝔅 (symmDiff S S')) *
              MvPowerSeries.coeff p.2 (xi S) := by
  have hk : ∀ S, bondKernel 𝔅 S' S * xi S =
      MvPowerSeries.C ((RatFunc.X : RatFunc ℚ) ^ (S.card / 2)) *
        (bondSource 𝔅 (symmDiff S S') * xi S) := fun S ↦ by
    rw [bondKernel]
    ring
  simp only [hk, map_sum, MvPowerSeries.coeff_C_mul, coeff_mul_eq_constantCoeff_mul_add_sum,
    constantCoeff_bondSource, mul_add, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single S']
  · simp
  · intro S _ hS
    simp [hS]
  · intro h
    exact absurd hS' h

/-- The row of the empty state: `λ = Σ_S τ(S) q^{|S|/2} ξ_S`. -/
theorem isBondEigenpair_lam_eq {Ω : Finset Site} {𝔅 : Finset Bond} {lam : BondSeries}
    {xi : Finset Site → BondSeries} (h : IsBondEigenpair Ω 𝔅 lam xi) :
    lam = ∑ S ∈ evenStates Ω,
      bondSource 𝔅 S * MvPowerSeries.C ((RatFunc.X : RatFunc ℚ) ^ (S.card / 2)) * xi S := by
  have h0 := h.eigen ∅ (empty_mem_evenStates Ω)
  rw [h.xi_empty, mul_one] at h0
  rw [h0]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [bondKernel, show symmDiff S ∅ = S from symmDiff_bot S]

/-- The row of the state `S'` in coefficient form: `(1 - q^{|S'|/2}) [w^μ] ξ_{S'}` is a
combination of the coefficients of `ξ` at the exponents `β ≤ μ`, `β ≠ μ` (and of the
coefficients of `λ`). -/
theorem isBondEigenpair_coeff_rec {Ω : Finset Site} {𝔅 : Finset Bond} {lam : BondSeries}
    {xi : Finset Site → BondSeries} (h : IsBondEigenpair Ω 𝔅 lam xi) {S' : Finset Site}
    (hS' : S' ∈ evenStates Ω) (μ : Bond →₀ ℕ) :
    (1 - (RatFunc.X : RatFunc ℚ) ^ (S'.card / 2)) * MvPowerSeries.coeff μ (xi S') =
      ∑ S ∈ evenStates Ω, (RatFunc.X : RatFunc ℚ) ^ (S.card / 2) *
          ∑ p ∈ (antidiagonal μ).filter (fun p ↦ p.2 ≠ μ),
            MvPowerSeries.coeff p.1 (bondSource 𝔅 (symmDiff S S')) *
              MvPowerSeries.coeff p.2 (xi S) -
        ∑ p ∈ (antidiagonal μ).filter (fun p ↦ p.2 ≠ μ),
          MvPowerSeries.coeff p.1 lam * MvPowerSeries.coeff p.2 (xi S') := by
  have h1 := congrArg (MvPowerSeries.coeff μ) (h.eigen S' hS')
  rw [coeff_mul_eq_constantCoeff_mul_add_sum, h.constantCoeff_lam,
    coeff_sum_bondKernel_mul 𝔅 hS'] at h1
  linear_combination h1

/-- The row of the empty state in coefficient form: `[w^μ] λ` is `[w^μ] ξ_∅ = [μ = 0]` plus a
combination of the coefficients of `ξ` at the exponents `β ≤ μ`, `β ≠ μ`. -/
theorem isBondEigenpair_coeff_lam {Ω : Finset Site} {𝔅 : Finset Bond} {lam : BondSeries}
    {xi : Finset Site → BondSeries} (h : IsBondEigenpair Ω 𝔅 lam xi) (μ : Bond →₀ ℕ) :
    MvPowerSeries.coeff μ lam = (if μ = 0 then 1 else 0) +
      ∑ S ∈ evenStates Ω, (RatFunc.X : RatFunc ℚ) ^ (S.card / 2) *
        ∑ p ∈ (antidiagonal μ).filter (fun p ↦ p.2 ≠ μ),
          MvPowerSeries.coeff p.1 (bondSource 𝔅 S) * MvPowerSeries.coeff p.2 (xi S) := by
  classical
  have h1 := congrArg (MvPowerSeries.coeff μ) (h.eigen ∅ (empty_mem_evenStates Ω))
  rw [h.xi_empty, mul_one, coeff_sum_bondKernel_mul 𝔅 (empty_mem_evenStates Ω), h.xi_empty,
    MvPowerSeries.coeff_one] at h1
  rw [h1]
  simp only [Finset.card_empty, Nat.zero_div, pow_zero, one_mul,
    show ∀ S : Finset Site, symmDiff S ∅ = S from fun S ↦ symmDiff_bot S]

/-- A pair `(α, β)` of the antidiagonal of `μ` with `β ≠ μ` has `β < μ`. -/
theorem snd_lt_of_mem_filter_antidiagonal {μ : Bond →₀ ℕ} {p : (Bond →₀ ℕ) × (Bond →₀ ℕ)}
    (hp : p ∈ (antidiagonal μ).filter (fun p ↦ p.2 ≠ μ)) : p.2 < μ := by
  obtain ⟨hp, hne⟩ := Finset.mem_filter.mp hp
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  exact lt_of_le_of_ne (hp ▸ le_add_self) hne

/-- A pair `(α, β)` of the antidiagonal of `μ` has `α ≤ μ`. -/
theorem fst_le_of_mem_filter_antidiagonal {μ : Bond →₀ ℕ} {p : (Bond →₀ ℕ) × (Bond →₀ ℕ)}
    (hp : p ∈ (antidiagonal μ).filter (fun p ↦ p.2 ≠ μ)) : p.1 ≤ μ := by
  obtain ⟨hp, -⟩ := Finset.mem_filter.mp hp
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  exact hp ▸ le_self_add

/-- Uniqueness of the formal eigenpair: the eigenvalue, and the eigenvector on the even
states. -/
theorem isBondEigenpair_unique {Ω : Finset Site} {𝔅 : Finset Bond} {lam lam' : BondSeries}
    {xi xi' : Finset Site → BondSeries} (h : IsBondEigenpair Ω 𝔅 lam xi)
    (h' : IsBondEigenpair Ω 𝔅 lam' xi') :
    lam = lam' ∧ ∀ S ∈ evenStates Ω, xi S = xi' S := by
  have key : ∀ μ : Bond →₀ ℕ, MvPowerSeries.coeff μ lam = MvPowerSeries.coeff μ lam' ∧
      ∀ S ∈ evenStates Ω, MvPowerSeries.coeff μ (xi S) = MvPowerSeries.coeff μ (xi' S) := by
    intro μ
    induction μ using WellFoundedLT.induction with
    | _ μ ih =>
      have hl : MvPowerSeries.coeff μ lam = MvPowerSeries.coeff μ lam' := by
        rw [isBondEigenpair_coeff_lam h, isBondEigenpair_coeff_lam h']
        congr 1
        refine Finset.sum_congr rfl fun S hS ↦ ?_
        congr 1
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        rw [(ih p.2 (snd_lt_of_mem_filter_antidiagonal hp)).2 S hS]
      refine ⟨hl, fun S' hS' ↦ ?_⟩
      by_cases h0 : S' = ∅
      · rw [h0, h.xi_empty, h'.xi_empty]
      · refine mul_left_cancel₀ (one_sub_X_pow_half_card_ne_zero hS' h0) ?_
        rw [isBondEigenpair_coeff_rec h hS', isBondEigenpair_coeff_rec h' hS']
        congr 1
        · refine Finset.sum_congr rfl fun S hS ↦ ?_
          congr 1
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          rw [(ih p.2 (snd_lt_of_mem_filter_antidiagonal hp)).2 S hS]
        · refine Finset.sum_congr rfl fun p hp ↦ ?_
          rw [(ih p.2 (snd_lt_of_mem_filter_antidiagonal hp)).2 S' hS']
          rcases eq_or_lt_of_le (fst_le_of_mem_filter_antidiagonal hp) with h1 | h1
          · rw [h1, hl]
          · rw [(ih p.1 h1).1]
  exact ⟨MvPowerSeries.ext fun μ ↦ (key μ).1,
    fun S hS ↦ MvPowerSeries.ext fun μ ↦ (key μ).2 S hS⟩

/-- The coefficient `[w^μ] λ` given by the row of the empty state, in terms of candidate
coefficients `c ν S = [w^ν] ξ_S` of the eigenvector. -/
noncomputable def bondLamCoeff (Ω : Finset Site) (𝔅 : Finset Bond)
    (c : (Bond →₀ ℕ) → Finset Site → RatFunc ℚ) (μ : Bond →₀ ℕ) : RatFunc ℚ :=
  (if μ = 0 then 1 else 0) +
    ∑ S ∈ evenStates Ω, (RatFunc.X : RatFunc ℚ) ^ (S.card / 2) *
      ∑ p ∈ (antidiagonal μ).filter (fun p ↦ p.2 ≠ μ),
        MvPowerSeries.coeff p.1 (bondSource 𝔅 S) * c p.2 S

/-- One step of the recursion for the coefficients of the eigenvector: the value of
`[w^μ] ξ_{S'}` forced by the row of `S'`, in terms of the candidate coefficients `c ν S`,
`ν < μ`. -/
noncomputable def bondXiStep (Ω : Finset Site) (𝔅 : Finset Bond)
    (c : (Bond →₀ ℕ) → Finset Site → RatFunc ℚ) (μ : Bond →₀ ℕ) (S' : Finset Site) :
    RatFunc ℚ :=
  if S' = ∅ then (if μ = 0 then 1 else 0) else
    (1 - (RatFunc.X : RatFunc ℚ) ^ (S'.card / 2))⁻¹ *
      (∑ S ∈ evenStates Ω, (RatFunc.X : RatFunc ℚ) ^ (S.card / 2) *
          ∑ p ∈ (antidiagonal μ).filter (fun p ↦ p.2 ≠ μ),
            MvPowerSeries.coeff p.1 (bondSource 𝔅 (symmDiff S S')) * c p.2 S -
        ∑ p ∈ (antidiagonal μ).filter (fun p ↦ p.2 ≠ μ), bondLamCoeff Ω 𝔅 c p.1 * c p.2 S')

/-- `bondLamCoeff Ω 𝔅 c μ` only depends on the values `c ν`, `ν < μ`. -/
theorem bondLamCoeff_congr (Ω : Finset Site) (𝔅 : Finset Bond)
    {c c' : (Bond →₀ ℕ) → Finset Site → RatFunc ℚ} {μ : Bond →₀ ℕ}
    (h : ∀ ν < μ, c ν = c' ν) : bondLamCoeff Ω 𝔅 c μ = bondLamCoeff Ω 𝔅 c' μ := by
  unfold bondLamCoeff
  congr 1
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [h p.2 (snd_lt_of_mem_filter_antidiagonal hp)]

/-- `bondXiStep Ω 𝔅 c μ` only depends on the values `c ν`, `ν < μ`. -/
theorem bondXiStep_congr (Ω : Finset Site) (𝔅 : Finset Bond)
    {c c' : (Bond →₀ ℕ) → Finset Site → RatFunc ℚ} {μ : Bond →₀ ℕ}
    (h : ∀ ν < μ, c ν = c' ν) : bondXiStep Ω 𝔅 c μ = bondXiStep Ω 𝔅 c' μ := by
  funext S'
  unfold bondXiStep
  congr 3
  · refine Finset.sum_congr rfl fun S _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [h p.2 (snd_lt_of_mem_filter_antidiagonal hp)]
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [h p.2 (snd_lt_of_mem_filter_antidiagonal hp), bondLamCoeff_congr Ω 𝔅 fun ν hν ↦
      h ν (lt_of_lt_of_le hν (fst_le_of_mem_filter_antidiagonal hp))]

/-- The coefficients `[w^μ] ξ_S` of the formal eigenvector, by well-founded recursion on the
exponent `μ`. -/
noncomputable def bondXiCoeff (Ω : Finset Site) (𝔅 : Finset Bond) :
    (Bond →₀ ℕ) → Finset Site → RatFunc ℚ :=
  WellFounded.fix (wellFounded_lt (α := Bond →₀ ℕ)) fun μ IH ↦
    bondXiStep Ω 𝔅 (fun ν S ↦ if h : ν < μ then IH ν h S else 0) μ

/-- The recursion equation of `bondXiCoeff`. -/
theorem bondXiCoeff_eq (Ω : Finset Site) (𝔅 : Finset Bond) (μ : Bond →₀ ℕ) :
    bondXiCoeff Ω 𝔅 μ = bondXiStep Ω 𝔅 (bondXiCoeff Ω 𝔅) μ := by
  rw [bondXiCoeff, WellFounded.fix_eq]
  refine bondXiStep_congr Ω 𝔅 fun ν hν ↦ ?_
  funext S
  simp only [hν, ↓reduceDIte]

/-- Existence of the formal eigenpair. -/
theorem exists_isBondEigenpair (Ω : Finset Site) (𝔅 : Finset Bond) :
    ∃ (lam : BondSeries) (xi : Finset Site → BondSeries), IsBondEigenpair Ω 𝔅 lam xi := by
  classical
  obtain ⟨lam, hlam⟩ : ∃ lam : BondSeries,
      ∀ μ, MvPowerSeries.coeff μ lam = bondLamCoeff Ω 𝔅 (bondXiCoeff Ω 𝔅) μ :=
    ⟨fun μ ↦ bondLamCoeff Ω 𝔅 (bondXiCoeff Ω 𝔅) μ, fun _ ↦ rfl⟩
  obtain ⟨xi, hxi⟩ : ∃ xi : Finset Site → BondSeries,
      ∀ S μ, MvPowerSeries.coeff μ (xi S) = bondXiCoeff Ω 𝔅 μ S :=
    ⟨fun S μ ↦ bondXiCoeff Ω 𝔅 μ S, fun _ _ ↦ rfl⟩
  have hl0 : MvPowerSeries.constantCoeff lam = 1 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hlam, bondLamCoeff]
    simp [Finset.filter_singleton]
  have hx0 : xi ∅ = 1 := by
    ext μ
    rw [hxi, bondXiCoeff_eq, bondXiStep, MvPowerSeries.coeff_one]
    simp
  refine ⟨lam, xi, hl0, hx0, fun S hS hne ↦ ?_, fun S' hS' ↦ ?_⟩
  · rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hxi, bondXiCoeff_eq, bondXiStep]
    simp [hne, Finset.filter_singleton]
  · ext μ
    by_cases h0 : S' = ∅
    · subst h0
      rw [hx0, mul_one, coeff_sum_bondKernel_mul 𝔅 hS', hx0, hlam, bondLamCoeff,
        MvPowerSeries.coeff_one]
      simp only [hxi, Finset.card_empty, Nat.zero_div, pow_zero, one_mul,
        show ∀ S : Finset Site, symmDiff S ∅ = S from fun S ↦ symmDiff_bot S]
    · have key : ∀ a b x : RatFunc ℚ, 1 - x ≠ 0 →
          1 * ((1 - x)⁻¹ * (a - b)) + b = x * ((1 - x)⁻¹ * (a - b)) + a := by
        intro a b x hx
        rw [← sub_eq_zero]
        have h1 : 1 * ((1 - x)⁻¹ * (a - b)) + b - (x * ((1 - x)⁻¹ * (a - b)) + a) =
            ((1 - x) * (1 - x)⁻¹ - 1) * (a - b) := by ring
        rw [h1, mul_inv_cancel₀ hx, sub_self, zero_mul]
      have hstep := congrFun (bondXiCoeff_eq Ω 𝔅 μ) S'
      simp only [bondXiStep, h0, ↓reduceIte] at hstep
      rw [coeff_mul_eq_constantCoeff_mul_add_sum, hl0, coeff_sum_bondKernel_mul 𝔅 hS']
      simp only [hlam, hxi]
      rw [hstep]
      exact key _ _ _ (one_sub_X_pow_half_card_ne_zero hS' h0)

/-! ### The eigenvalue and the eigenvector -/

/-- The formal eigenvalue `λ_{Ω,𝔅} ∈ ℚ(q)⟦w⟧` of the strip `(Ω, 𝔅)`. -/
noncomputable def bondLam (Ω : Finset Site) (𝔅 : Finset Bond) : BondSeries :=
  (exists_isBondEigenpair Ω 𝔅).choose

/-- The formal eigenvector `ξ_{Ω,𝔅}` of the strip `(Ω, 𝔅)`, extended by `0` to the sets of
sites that are not even subsets of `Ω`. -/
noncomputable def bondXi (Ω : Finset Site) (𝔅 : Finset Bond) (S : Finset Site) : BondSeries :=
  if S ∈ evenStates Ω then (exists_isBondEigenpair Ω 𝔅).choose_spec.choose S else 0

/-- The formal logarithm `log λ_{Ω,𝔅}`. -/
noncomputable def bondLogLam (Ω : Finset Site) (𝔅 : Finset Bond) : BondSeries :=
  (PowerSeries.log ℚ).subst (bondLam Ω 𝔅 - 1)

/-- `(bondLam, bondXi)` is the formal eigenpair. -/
theorem isBondEigenpair_bond (Ω : Finset Site) (𝔅 : Finset Bond) :
    IsBondEigenpair Ω 𝔅 (bondLam Ω 𝔅) (bondXi Ω 𝔅) := by
  have h := (exists_isBondEigenpair Ω 𝔅).choose_spec.choose_spec
  have hx : ∀ S ∈ evenStates Ω,
      bondXi Ω 𝔅 S = (exists_isBondEigenpair Ω 𝔅).choose_spec.choose S := fun S hS ↦ by
    simp only [bondXi, hS, ↓reduceIte]
  refine ⟨h.constantCoeff_lam, ?_, ?_, ?_⟩
  · rw [hx ∅ (empty_mem_evenStates Ω)]
    exact h.xi_empty
  · intro S hS hne
    rw [hx S hS]
    exact h.constantCoeff_xi S hS hne
  · intro S' hS'
    rw [hx S' hS']
    refine (h.eigen S' hS').trans (Finset.sum_congr rfl fun S hS ↦ ?_)
    rw [hx S hS]

/-- Outside the even states the eigenvector is `0` by convention. -/
theorem bondXi_of_notMem {Ω : Finset Site} (𝔅 : Finset Bond) {S : Finset Site}
    (hS : S ∉ evenStates Ω) : bondXi Ω 𝔅 S = 0 := by
  simp only [bondXi, hS, ↓reduceIte]

/-- The eigenvector is `0` at sets with an odd number of sites. -/
theorem bondXi_of_odd (Ω : Finset Site) (𝔅 : Finset Bond) {S : Finset Site}
    (hS : Odd S.card) : bondXi Ω 𝔅 S = 0 :=
  bondXi_of_notMem 𝔅 fun h ↦ (Nat.not_even_iff_odd.mpr hS) (mem_evenStates.mp h).2

/-- Normalisation: `ξ_∅ = 1`. -/
theorem bondXi_empty (Ω : Finset Site) (𝔅 : Finset Bond) : bondXi Ω 𝔅 ∅ = 1 :=
  (isBondEigenpair_bond Ω 𝔅).xi_empty

/-- `λ = 1 + O(w)`. -/
theorem constantCoeff_bondLam (Ω : Finset Site) (𝔅 : Finset Bond) :
    MvPowerSeries.constantCoeff (bondLam Ω 𝔅) = 1 :=
  (isBondEigenpair_bond Ω 𝔅).constantCoeff_lam

/-- `ξ_S = O(w)` for `S ≠ ∅` (also outside the even states, where `ξ_S = 0`). -/
theorem constantCoeff_bondXi (Ω : Finset Site) (𝔅 : Finset Bond) {S : Finset Site}
    (hS : S ≠ ∅) : MvPowerSeries.constantCoeff (bondXi Ω 𝔅 S) = 0 := by
  by_cases h : S ∈ evenStates Ω
  · exact (isBondEigenpair_bond Ω 𝔅).constantCoeff_xi S h hS
  · rw [bondXi_of_notMem 𝔅 h, map_zero]

/-- Every formal eigenpair has eigenvalue `bondLam`. -/
theorem eq_bondLam_of_isBondEigenpair {Ω : Finset Site} {𝔅 : Finset Bond} {lam : BondSeries}
    {xi : Finset Site → BondSeries} (h : IsBondEigenpair Ω 𝔅 lam xi) : lam = bondLam Ω 𝔅 :=
  (isBondEigenpair_unique h (isBondEigenpair_bond Ω 𝔅)).1

/-- Every formal eigenpair has eigenvector `bondXi` on the even states. -/
theorem eq_bondXi_of_isBondEigenpair {Ω : Finset Site} {𝔅 : Finset Bond} {lam : BondSeries}
    {xi : Finset Site → BondSeries} (h : IsBondEigenpair Ω 𝔅 lam xi) {S : Finset Site}
    (hS : S ∈ evenStates Ω) : xi S = bondXi Ω 𝔅 S :=
  (isBondEigenpair_unique h (isBondEigenpair_bond Ω 𝔅)).2 S hS

/-- Creating the state `S` costs at least `|S| / 2` bonds: `[w^μ] ξ_S = 0` for
`2 |μ| < |S|`. -/
theorem coeff_bondXi_eq_zero_of_degree_lt (Ω : Finset Site) (𝔅 : Finset Bond)
    {S : Finset Site} {μ : Bond →₀ ℕ} (h : 2 * μ.degree < S.card) :
    MvPowerSeries.coeff μ (bondXi Ω 𝔅 S) = 0 := by
  induction μ using WellFoundedLT.induction generalizing S with
  | _ μ ih =>
    by_cases hS : S ∈ evenStates Ω
    · have hne : S ≠ ∅ := by
        rintro rfl
        simp at h
      have hdeg : ∀ p ∈ (antidiagonal μ).filter (fun p ↦ p.2 ≠ μ),
          p.1.degree + p.2.degree = μ.degree := fun p hp ↦ by
        rw [← map_add, Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hp).1]
      have hA : ∑ T ∈ evenStates Ω, (RatFunc.X : RatFunc ℚ) ^ (T.card / 2) *
          ∑ p ∈ (antidiagonal μ).filter (fun p ↦ p.2 ≠ μ),
            MvPowerSeries.coeff p.1 (bondSource 𝔅 (symmDiff T S)) *
              MvPowerSeries.coeff p.2 (bondXi Ω 𝔅 T) = 0 := by
        refine Finset.sum_eq_zero fun T _ ↦ ?_
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun p hp ↦ ?_)
        have hsub : S ⊆ T ∪ symmDiff T S := fun x hx ↦ by
          by_cases hxT : x ∈ T
          · exact Finset.mem_union_left _ hxT
          · exact Finset.mem_union_right _ (Finset.mem_symmDiff.mpr (Or.inr ⟨hx, hxT⟩))
        have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have hp' := hdeg p hp
        by_cases h1 : 2 * p.1.degree < (symmDiff T S).card
        · rw [coeff_bondSource_eq_zero_of_degree_lt 𝔅 h1, zero_mul]
        · rw [ih p.2 (snd_lt_of_mem_filter_antidiagonal hp) (by omega), mul_zero]
      have hB : ∑ p ∈ (antidiagonal μ).filter (fun p ↦ p.2 ≠ μ),
          MvPowerSeries.coeff p.1 (bondLam Ω 𝔅) * MvPowerSeries.coeff p.2 (bondXi Ω 𝔅 S) =
            0 := by
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        have hp' := hdeg p hp
        rw [ih p.2 (snd_lt_of_mem_filter_antidiagonal hp) (by omega), mul_zero]
      have hrow := isBondEigenpair_coeff_rec (isBondEigenpair_bond Ω 𝔅) hS μ
      rw [hA, hB, sub_zero] at hrow
      exact (mul_eq_zero.mp hrow).resolve_left (one_sub_X_pow_half_card_ne_zero hS hne)
    · rw [bondXi_of_notMem 𝔅 hS, map_zero]

end Ising3D
