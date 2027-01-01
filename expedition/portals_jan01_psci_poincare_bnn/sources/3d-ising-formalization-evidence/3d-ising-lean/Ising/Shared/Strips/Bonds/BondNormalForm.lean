import Ising.Shared.Strips.Bonds.BondVariational
import Ising.Shared.Strips.Bonds.BondForest
import Ising.Shared.Strips.Bonds.BondRegular

/-!
# The strip normal form at a primitive root of unity (L5, L6)

Fix a primitive `r`-th root of unity `ζ` and a strip `(Ω, 𝔅)` with one variable per bond.

* L5 (`coeff_bondXi_residue`): for a state `T` with `2r` sites and `|μ| = 2r - 1`, the
  coefficient `[w^μ] ξ_T` has at most a simple pole at `ζ`, and
  `((1 - q^r) [w^μ] ξ_T)(ζ) = [w^μ] Σ_J a_J(ζ) w^J`, the sum over the all-odd spanning trees
  `J ⊆ 𝔅` of `T`.
* L6 (a) (`bondLam_seriesRegBelow`, `bondLogLam_seriesRegBelow`): the coefficients of `λ` and
  of `log λ` of degree `< 4r - 2` are regular at `ζ`.
* L6 (b) (`bondLam_residue`, `bondLogLam_residue`): for `|μ| = 4r - 2` the coefficients of `λ`
  and of `log λ` have at most a simple pole at `ζ`, with
  `((1 - q^r) [w^μ] log λ)(ζ) = [w^μ] Σ_{S ⊆ Ω, |S| = 2r} (Σ_J a_J(ζ) w^J)²`.
-/

open Finset

namespace Ising3D

/-- At a primitive `r`-th root of unity `ζ`, `1 - q^r` times a function regular at `ζ` is
regular at `ζ` with value `0`. -/
theorem one_sub_X_pow_mul_mem_regAt_and_ratEval_eq_zero {ζ : ℂ} {r : ℕ}
    (hζ : IsPrimitiveRoot ζ r) {f : RatFunc ℚ} (hf : f ∈ regAt ζ) :
    (1 - (RatFunc.X : RatFunc ℚ) ^ r) * f ∈ regAt ζ ∧
      ratEval ζ ((1 - (RatFunc.X : RatFunc ℚ) ^ r) * f) = 0 := by
  have hX := one_sub_X_pow_mem_regAt ζ r
  refine ⟨Subring.mul_mem _ hX hf, ?_⟩
  rw [ratEval_mul hX hf, ratEval_one_sub_X_pow_self hζ, zero_mul]

/-- L5: for a state `T` with `2r` sites and an exponent `μ` of degree `2r - 1`, the coefficient
`[w^μ] ξ_T` has at most a simple pole at the primitive `r`-th root of unity `ζ`, and the value of
`(1 - q^r) [w^μ] ξ_T` at `ζ` is the coefficient of `w^μ` in `Σ_J a_J(ζ) w^J`, the sum over the
all-odd spanning trees `J ⊆ 𝔅` of `T`. -/
theorem coeff_bondXi_residue {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r) {Ω : Finset Site}
    (𝔅 : Finset Bond) {T : Finset Site} (hT : T ∈ evenStates Ω) (hcard : T.card = 2 * r)
    {μ : Bond →₀ ℕ} (hμ : μ.degree + 1 = 2 * r) :
    (1 - (RatFunc.X : RatFunc ℚ) ^ r) * MvPowerSeries.coeff μ (bondXi Ω 𝔅 T) ∈ regAt ζ ∧
      ratEval ζ ((1 - (RatFunc.X : RatFunc ℚ) ^ r) * MvPowerSeries.coeff μ (bondXi Ω 𝔅 T)) =
        (treeResidue 𝔅 ζ T).coeff μ := by
  have hT0 : T ≠ ∅ := by
    rintro rfl
    rw [Finset.card_empty] at hcard
    omega
  have hzero : MvPowerSeries.coeff μ (bondXi Ω 𝔅 T) ∈ regAt ζ →
      (∀ J ⊆ 𝔅, IsOddSpanTree J T → bondExp J ≠ μ) →
      (1 - (RatFunc.X : RatFunc ℚ) ^ r) * MvPowerSeries.coeff μ (bondXi Ω 𝔅 T) ∈ regAt ζ ∧
        ratEval ζ ((1 - (RatFunc.X : RatFunc ℚ) ^ r) * MvPowerSeries.coeff μ (bondXi Ω 𝔅 T)) =
          (treeResidue 𝔅 ζ T).coeff μ := fun h1 h2 ↦ by
    rw [coeff_treeResidue_eq_zero 𝔅 ζ T h2]
    exact one_sub_X_pow_mul_mem_regAt_and_ratEval_eq_zero hζ h1
  by_cases hc : bondConnects μ.support T
  swap
  · refine hzero (coeff_bondXi_mem_regAt_of_not_bondConnects hc fun S ↦
      seriesRegBelow_mono (by omega) (bondXi_seriesRegBelow hζ Ω 𝔅 S)) fun J _ hJ he ↦ ?_
    rw [← he, support_bondExp] at hc
    exact hc hJ.1
  have h1 := card_le_of_bondConnects hc
  have h2 : μ.support.card ≤ μ.degree := by
    rw [Finsupp.degree_apply, Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun i hi ↦ Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
  have hμe := eq_bondExp_support_of_degree_eq (show μ.degree = μ.support.card by omega)
  have hJcard : μ.support.card + 1 = T.card := by omega
  generalize μ.support = J at hc hJcard hμe
  subst hμe
  have hsites := sitesOf_subset_of_bondConnects hc hJcard
  have hacyc := bondAcyclic_of_bondConnects hc hJcard
  by_cases hJ𝔅 : J ⊆ 𝔅
  swap
  · refine hzero ?_ fun J' hJ' _ he ↦ hJ𝔅 (bondExp_injective he ▸ hJ')
    rw [coeff_bondXi_eq_zero_of_not_subset Ω T (by rwa [support_bondExp])]
    exact Subring.zero_mem _
  have hf := one_sub_mul_coeff_bondXi_forest hJ𝔅 hacyc (hsites.trans (mem_evenStates.mp hT).1)
    hT hT0
  rw [show T.card / 2 = r by omega] at hf
  rw [hf]
  by_cases hodd : oddSites J = T
  · have htree : IsOddSpanTree J T := ⟨hc, hJcard, hodd⟩
    simp only [hodd, ↓reduceIte]
    exact ⟨bondAmp_mem_regAt hζ htree hcard, (coeff_treeResidue_bondExp 𝔅 ζ T hJ𝔅 htree).symm⟩
  · simp only [hodd, ↓reduceIte]
    refine ⟨Subring.zero_mem _, ?_⟩
    rw [ratEval_zero, coeff_treeResidue_eq_zero 𝔅 ζ T fun J' _ hJ' he ↦ hodd ?_]
    rw [bondExp_injective he] at hJ'
    exact hJ'.2.2

/-- L6 (a) for `λ`: at a primitive `r`-th root of unity `ζ`, the coefficients of the eigenvalue
of degree `< 4r - 2` are regular. -/
theorem bondLam_seriesRegBelow {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r) (Ω : Finset Site)
    (𝔅 : Finset Bond) : seriesRegBelow ζ (4 * r - 2) (bondLam Ω 𝔅) := by
  have h := bondLam_seriesRegBelow_two_mul (ν := 2 * r - 1)
    (fun T ↦ bondXi_seriesRegBelow hζ Ω 𝔅 T)
  have e : 2 * (2 * r - 1) = 4 * r - 2 := by omega
  rwa [e] at h

/-- L6 (a): at a primitive `r`-th root of unity `ζ`, the coefficients of `log λ` of degree
`< 4r - 2` are regular. -/
theorem bondLogLam_seriesRegBelow {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r) (Ω : Finset Site)
    (𝔅 : Finset Bond) : seriesRegBelow ζ (4 * r - 2) (bondLogLam Ω 𝔅) := by
  intro μ hμ
  have h1 := coeff_log_sub_coeff_mem_regAt (constantCoeff_bondLam Ω 𝔅)
    (bondLam_seriesRegBelow hζ Ω 𝔅) μ hμ.le
  have h2 := bondLam_seriesRegBelow hζ Ω 𝔅 μ hμ
  have h3 := Subring.add_mem _ h1 h2
  rwa [sub_add_cancel] at h3

/-- If `f - g` is regular at the primitive `r`-th root of unity `ζ` and `(1 - q^r) g` is regular
at `ζ` with value `c`, then `(1 - q^r) f` is regular at `ζ` with value `c`. -/
theorem one_sub_X_pow_mul_residue_of_sub_mem {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r)
    {f g : RatFunc ℚ} {c : ℂ} (h : f - g ∈ regAt ζ)
    (hg : (1 - (RatFunc.X : RatFunc ℚ) ^ r) * g ∈ regAt ζ)
    (hc : ratEval ζ ((1 - (RatFunc.X : RatFunc ℚ) ^ r) * g) = c) :
    (1 - (RatFunc.X : RatFunc ℚ) ^ r) * f ∈ regAt ζ ∧
      ratEval ζ ((1 - (RatFunc.X : RatFunc ℚ) ^ r) * f) = c := by
  obtain ⟨h1, h2⟩ := one_sub_X_pow_mul_mem_regAt_and_ratEval_eq_zero hζ h
  have he : (1 - (RatFunc.X : RatFunc ℚ) ^ r) * f =
      (1 - (RatFunc.X : RatFunc ℚ) ^ r) * (f - g) + (1 - (RatFunc.X : RatFunc ℚ) ^ r) * g := by
    ring
  rw [he]
  exact ⟨Subring.add_mem _ h1 hg, by rw [ratEval_add h1 hg, h2, zero_add, hc]⟩

/-- The term of an even state `T` in the polar part of `[w^μ] λ` at degree `|μ| = 4r - 2`
(`coeff_bondLam_sub_polar_mem_regAt` with `ν = 2r - 1`), multiplied by `1 - q^r`, is regular at
the primitive `r`-th root of unity `ζ`; its value is the coefficient of `w^μ` in
`(Σ_J a_J(ζ) w^J)²` if `|T| = 2r`, and `0` otherwise (non-resonant states give regular terms,
`T = ∅` has weight `0`, and `ξ_T` vanishes below degree `|T| / 2` for `|T| ≥ 4r`). -/
theorem one_sub_mul_bondPolarTerm_residue {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r)
    {Ω : Finset Site} (𝔅 : Finset Bond) {T : Finset Site} (hT : T ∈ evenStates Ω)
    {μ : Bond →₀ ℕ} (hμ : μ.degree + 2 = 4 * r) :
    (1 - (RatFunc.X : RatFunc ℚ) ^ r) * ((RatFunc.X : RatFunc ℚ) ^ (T.card / 2) *
        (1 - (RatFunc.X : RatFunc ℚ) ^ (T.card / 2)) *
          ∑ p ∈ (antidiagonal μ).filter (fun p ↦ p.1.degree = 2 * r - 1),
            MvPowerSeries.coeff p.1 (bondXi Ω 𝔅 T) * MvPowerSeries.coeff p.2 (bondXi Ω 𝔅 T)) ∈
        regAt ζ ∧
      ratEval ζ ((1 - (RatFunc.X : RatFunc ℚ) ^ r) * ((RatFunc.X : RatFunc ℚ) ^ (T.card / 2) *
        (1 - (RatFunc.X : RatFunc ℚ) ^ (T.card / 2)) *
          ∑ p ∈ (antidiagonal μ).filter (fun p ↦ p.1.degree = 2 * r - 1),
            MvPowerSeries.coeff p.1 (bondXi Ω 𝔅 T) * MvPowerSeries.coeff p.2 (bondXi Ω 𝔅 T))) =
        if T.card = 2 * r then (treeResidue 𝔅 ζ T ^ 2).coeff μ else 0 := by
  have hdeg : ∀ p ∈ (antidiagonal μ).filter (fun p ↦ p.1.degree = 2 * r - 1),
      p.1.degree + 1 = 2 * r ∧ p.2.degree + 1 = 2 * r := fun p hp ↦ by
    rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have h := congrArg Finsupp.degree hp.1
    rw [map_add] at h
    omega
  by_cases hcard : T.card = 2 * r
  · rw [show T.card / 2 = r by omega]
    simp only [hcard, ↓reduceIte]
    have hres := fun p (hp : p ∈ (antidiagonal μ).filter (fun p ↦ p.1.degree = 2 * r - 1)) ↦
      And.intro (coeff_bondXi_residue hζ 𝔅 hT hcard (hdeg p hp).1)
        (coeff_bondXi_residue hζ 𝔅 hT hcard (hdeg p hp).2)
    have hmem : ∀ p ∈ (antidiagonal μ).filter (fun p ↦ p.1.degree = 2 * r - 1),
        (1 - (RatFunc.X : RatFunc ℚ) ^ r) * MvPowerSeries.coeff p.1 (bondXi Ω 𝔅 T) *
          ((1 - (RatFunc.X : RatFunc ℚ) ^ r) * MvPowerSeries.coeff p.2 (bondXi Ω 𝔅 T)) ∈
            regAt ζ := fun p hp ↦ Subring.mul_mem _ (hres p hp).1.1 (hres p hp).2.1
    have he : (1 - (RatFunc.X : RatFunc ℚ) ^ r) * ((RatFunc.X : RatFunc ℚ) ^ r *
        (1 - (RatFunc.X : RatFunc ℚ) ^ r) *
          ∑ p ∈ (antidiagonal μ).filter (fun p ↦ p.1.degree = 2 * r - 1),
            MvPowerSeries.coeff p.1 (bondXi Ω 𝔅 T) * MvPowerSeries.coeff p.2 (bondXi Ω 𝔅 T)) =
        (RatFunc.X : RatFunc ℚ) ^ r *
          ∑ p ∈ (antidiagonal μ).filter (fun p ↦ p.1.degree = 2 * r - 1),
            (1 - (RatFunc.X : RatFunc ℚ) ^ r) * MvPowerSeries.coeff p.1 (bondXi Ω 𝔅 T) *
              ((1 - (RatFunc.X : RatFunc ℚ) ^ r) * MvPowerSeries.coeff p.2 (bondXi Ω 𝔅 T)) := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by ring
    have hXr := Subring.pow_mem _ (X_mem_regAt ζ) r
    have hsum := Subring.sum_mem _ hmem
    rw [he]
    refine ⟨Subring.mul_mem _ hXr hsum, ?_⟩
    rw [ratEval_mul hXr hsum, ratEval_pow (X_mem_regAt ζ), ratEval_X, hζ.pow_eq_one, one_mul,
      ratEval_sum _ _ hmem, pow_two, MvPolynomial.coeff_mul]
    refine (Finset.sum_congr rfl fun p hp ↦ ?_).trans (Finset.sum_filter_of_ne fun p _ hne ↦ ?_)
    · rw [ratEval_mul (hres p hp).1.1 (hres p hp).2.1, (hres p hp).1.2, (hres p hp).2.2]
    · by_contra hd
      exact hne (by rw [coeff_treeResidue_eq_zero_of_degree_ne 𝔅 ζ T (by omega), zero_mul])
  simp only [hcard, ↓reduceIte]
  refine one_sub_X_pow_mul_mem_regAt_and_ratEval_eq_zero hζ ?_
  obtain ⟨k, hk⟩ := (mem_evenStates.mp hT).2
  have hm : T.card / 2 = k := by omega
  by_cases hdvd : r ∣ k
  · have hk2 : k = 0 ∨ 2 * r ≤ k := by
      obtain ⟨j, rfl⟩ := hdvd
      rcases j with _ | _ | j
      · exact Or.inl (mul_zero r)
      · exact absurd (by rw [hk]; ring) hcard
      · exact Or.inr (by nlinarith)
    rw [hm]
    rcases hk2 with h0 | hge
    · rw [h0, pow_zero, sub_self, mul_zero, zero_mul]
      exact Subring.zero_mem _
    · rw [Finset.sum_eq_zero, mul_zero]
      · exact Subring.zero_mem _
      · intro p hp
        rw [coeff_bondXi_eq_zero_of_degree_lt Ω 𝔅 (by have := hdeg p hp; omega), zero_mul]
  · refine Subring.mul_mem _ (Subring.mul_mem _ (Subring.pow_mem _ (X_mem_regAt ζ) _)
      (one_sub_X_pow_mem_regAt ζ _)) (Subring.sum_mem _ fun p hp ↦ Subring.mul_mem _ ?_ ?_)
    · exact coeff_bondXi_mem_regAt_of_not_dvd hζ (hm ▸ hdvd) p.1 fun S ↦
        seriesRegBelow_mono (by have := hdeg p hp; omega) (bondXi_seriesRegBelow hζ Ω 𝔅 S)
    · exact coeff_bondXi_mem_regAt_of_not_dvd hζ (hm ▸ hdvd) p.2 fun S ↦
        seriesRegBelow_mono (by have := hdeg p hp; omega) (bondXi_seriesRegBelow hζ Ω 𝔅 S)

/-- L6 (b) for `λ`: for `|μ| = 4r - 2` the coefficient `[w^μ] λ` has at most a simple pole at
the primitive `r`-th root of unity `ζ`, and the value of `(1 - q^r) [w^μ] λ` at `ζ` is the
coefficient of `w^μ` in `Σ_{S ⊆ Ω, |S| = 2r} (Σ_J a_J(ζ) w^J)²`. -/
theorem bondLam_residue {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r) (Ω : Finset Site)
    (𝔅 : Finset Bond) {μ : Bond →₀ ℕ} (hμ : μ.degree + 2 = 4 * r) :
    (1 - (RatFunc.X : RatFunc ℚ) ^ r) * MvPowerSeries.coeff μ (bondLam Ω 𝔅) ∈ regAt ζ ∧
      ratEval ζ ((1 - (RatFunc.X : RatFunc ℚ) ^ r) * MvPowerSeries.coeff μ (bondLam Ω 𝔅)) =
        (stripResidue Ω 𝔅 r ζ).coeff μ := by
  have hpol := coeff_bondLam_sub_polar_mem_regAt (fun T ↦ bondXi_seriesRegBelow hζ Ω 𝔅 T)
    (show μ.degree = 2 * (2 * r - 1) by omega)
  have hterm := fun (T : Finset Site) (hT : T ∈ evenStates Ω) ↦
    one_sub_mul_bondPolarTerm_residue hζ 𝔅 hT hμ
  refine one_sub_X_pow_mul_residue_of_sub_mem hζ hpol ?_ ?_
  · rw [Finset.mul_sum]
    exact Subring.sum_mem _ fun T hT ↦ (hterm T hT).1
  · rw [Finset.mul_sum, ratEval_sum _ _ fun T hT ↦ (hterm T hT).1,
      Finset.sum_congr rfl fun T hT ↦ (hterm T hT).2, ← Finset.sum_filter, stripResidue,
      MvPolynomial.coeff_sum]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext S
    simp only [Finset.mem_filter, mem_evenStates, Finset.mem_powersetCard]
    exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2 ▸ even_two_mul r⟩, h.2⟩⟩

/-- **L6 (b), the strip normal form.** For `|μ| = 4r - 2` the coefficient `[w^μ] log λ` has at
most a simple pole at the primitive `r`-th root of unity `ζ`, and the value of
`(1 - q^r) [w^μ] log λ` at `ζ` is the coefficient of `w^μ` in
`Σ_{S ⊆ Ω, |S| = 2r} (Σ_J a_J(ζ) w^J)²`, where `J` runs over the all-odd spanning trees of `S`
inside `𝔅` and `a_J` is the creation amplitude. -/
theorem bondLogLam_residue {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r) (Ω : Finset Site)
    (𝔅 : Finset Bond) {μ : Bond →₀ ℕ} (hμ : μ.degree + 2 = 4 * r) :
    (1 - (RatFunc.X : RatFunc ℚ) ^ r) * MvPowerSeries.coeff μ (bondLogLam Ω 𝔅) ∈ regAt ζ ∧
      ratEval ζ ((1 - (RatFunc.X : RatFunc ℚ) ^ r) * MvPowerSeries.coeff μ (bondLogLam Ω 𝔅)) =
        (stripResidue Ω 𝔅 r ζ).coeff μ := by
  obtain ⟨h1, h2⟩ := bondLam_residue hζ Ω 𝔅 hμ
  have hd : MvPowerSeries.coeff μ (bondLogLam Ω 𝔅) - MvPowerSeries.coeff μ (bondLam Ω 𝔅) ∈
      regAt ζ :=
    coeff_log_sub_coeff_mem_regAt (constantCoeff_bondLam Ω 𝔅) (bondLam_seriesRegBelow hζ Ω 𝔅) μ
      (by omega)
  have hX := one_sub_X_pow_mem_regAt ζ r
  have hsplit : (1 - (RatFunc.X : RatFunc ℚ) ^ r) * MvPowerSeries.coeff μ (bondLogLam Ω 𝔅) =
      (1 - (RatFunc.X : RatFunc ℚ) ^ r) *
          (MvPowerSeries.coeff μ (bondLogLam Ω 𝔅) - MvPowerSeries.coeff μ (bondLam Ω 𝔅)) +
        (1 - (RatFunc.X : RatFunc ℚ) ^ r) * MvPowerSeries.coeff μ (bondLam Ω 𝔅) := by
    ring
  rw [hsplit]
  refine ⟨Subring.add_mem _ (Subring.mul_mem _ hX hd) h1, ?_⟩
  rw [ratEval_add (Subring.mul_mem _ hX hd) h1, ratEval_mul hX hd,
    ratEval_one_sub_X_pow_self hζ, zero_mul, zero_add, h2]

/-- Consequence of the strip normal form: if the polar coefficient is non-zero, then
`[w^μ] log λ` has a pole at `ζ`. -/
theorem coeff_bondLogLam_notMem_regAt {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r)
    (Ω : Finset Site) (𝔅 : Finset Bond) {μ : Bond →₀ ℕ} (hμ : μ.degree + 2 = 4 * r)
    (hres : (stripResidue Ω 𝔅 r ζ).coeff μ ≠ 0) :
    MvPowerSeries.coeff μ (bondLogLam Ω 𝔅) ∉ regAt ζ := by
  refine notMem_regAt_of_residue_ne_zero hζ ?_
  rw [(bondLogLam_residue hζ Ω 𝔅 hμ).2]
  exact hres

end Ising3D
