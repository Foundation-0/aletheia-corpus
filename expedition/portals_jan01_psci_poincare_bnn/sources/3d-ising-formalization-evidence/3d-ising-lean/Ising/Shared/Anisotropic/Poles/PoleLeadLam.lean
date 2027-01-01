import Ising.Shared.Anisotropic.Poles.PoleLeadEigen

/-!
# The leading coefficient of the eigenvalue at the maximal pole order

Let `ζ` be a primitive `r`-th root of unity, `r ≥ 2`, and `λ` the eigenvalue of the strip
`(Ω, 𝔅)` with one variable per bond. For a monomial `w^μ` of degree `4r - 2 + 2l` the
coefficients `[w^μ] λ` and `[w^μ] log λ` have a pole of order at most `2l + 1` at `ζ`
(`bondLam_poleCap_of_degree`, `bondLogLam_poleCap_of_degree`), and the leading coefficient is

`((1 - q^r)^(2l + 1) [w^μ] log λ)(ζ) = [w^μ] Σ_{T ⊆ Ω, |T| = 2r} A_T (H^{2l} A)_T`

(`bondLam_lead`, `bondLogLam_lead`): two tree amplitudes `A_T = Σ_J a_J(ζ) w^J` joined by `2l`
single-bond hops between sets of `2r` sites (`bondHop`). For `l = 0` this is the strip normal
form `bondLogLam_residue`.

Proof: in the variational identity `λ N = M + E` with the eigenvector truncated below degree
`ν = 2r - 1 + l`, the coefficients of `M` and of the products `λ[α] N[β]`, `β ≠ 0`, at degree
`2ν` have pole order at most `2l`; the coefficient of `E` is
`Σ_T q^{|T|/2} (1 - q^{|T|/2}) ((ξ_T)_ν)²`, where only the states with `2r` sites reach the
order `2l + 1`, with leading coefficient `((H^l A)_T)²` (`polarLead_coeff_bondXi`). The hop
operator is symmetric, and `log λ - λ` has lower order.
-/

open Finset

namespace Ising3D

/-- The leading polynomial `Σ_{T ⊆ Ω, |T| = 2r} A_T (H^n A)_T`: pairs of all-odd spanning trees
of sets of `2r` sites of `Ω`, joined by `n` single-bond hops. -/
noncomputable def bondLeadPair (Ω : Finset Site) (𝔅 : Finset Bond) (r : ℕ) (z : ℂ) (n : ℕ) :
    MvPolynomial Bond ℂ :=
  ∑ T ∈ Ω.powersetCard (2 * r), treeResidue 𝔅 z T * bondLeadVec Ω 𝔅 r z n T

/-- Without hops the leading polynomial is the polar polynomial of the strip normal form. -/
theorem bondLeadPair_zero (Ω : Finset Site) (𝔅 : Finset Bond) (r : ℕ) (z : ℂ) :
    bondLeadPair Ω 𝔅 r z 0 = stripResidue Ω 𝔅 r z := by
  rw [bondLeadPair, stripResidue]
  exact Finset.sum_congr rfl fun T _ ↦ by rw [bondLeadVec_zero, pow_two]

/-- Symmetry of the hop operator: `⟨H^a A, H^b A⟩ = ⟨A, H^{a+b} A⟩`. -/
theorem sum_bondLeadVec_mul_bondLeadVec (Ω : Finset Site) (𝔅 : Finset Bond) (r : ℕ) (z : ℂ)
    (a b : ℕ) :
    ∑ T ∈ Ω.powersetCard (2 * r), bondLeadVec Ω 𝔅 r z a T * bondLeadVec Ω 𝔅 r z b T =
      bondLeadPair Ω 𝔅 r z (a + b) := by
  induction a generalizing b with
  | zero => rw [zero_add, bondLeadPair, bondLeadVec_zero]
  | succ a ih =>
    rw [bondLeadVec_succ, sum_bondHop_mul_eq, ← bondLeadVec_succ, ih (b + 1),
      show a + (b + 1) = a + 1 + b by omega]

/-- The term of an even state `T` in the coefficient of `E` at degree `2ν`, `ν = 2r - 1 + l`:
it has pole order at most `2l + 1` at `ζ`, and its leading coefficient is the coefficient of
`w^μ` in `((H^l A)_T)²` if `|T| = 2r`, and `0` otherwise (by the refined cap A1). -/
theorem polarLead_bondPolarTerm {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r) (hr : 2 ≤ r)
    {Ω : Finset Site} (𝔅 : Finset Bond) {T : Finset Site} (hT : T ∈ evenStates Ω) {l ν : ℕ}
    (hν : ν + 1 = 2 * r + l) {μ : Bond →₀ ℕ} (hμ : μ.degree = 2 * ν) :
    (RatFunc.X : RatFunc ℚ) ^ (T.card / 2) * (1 - (RatFunc.X : RatFunc ℚ) ^ (T.card / 2)) *
        ∑ p ∈ (antidiagonal μ).filter (fun p ↦ p.1.degree = ν),
          MvPowerSeries.coeff p.1 (bondXi Ω 𝔅 T) * MvPowerSeries.coeff p.2 (bondXi Ω 𝔅 T) ∈
        polarAt ζ r (2 * l + 1) ∧
      polarLead ζ r (2 * l + 1) ((RatFunc.X : RatFunc ℚ) ^ (T.card / 2) *
        (1 - (RatFunc.X : RatFunc ℚ) ^ (T.card / 2)) *
          ∑ p ∈ (antidiagonal μ).filter (fun p ↦ p.1.degree = ν),
            MvPowerSeries.coeff p.1 (bondXi Ω 𝔅 T) * MvPowerSeries.coeff p.2 (bondXi Ω 𝔅 T)) =
        if T.card = 2 * r then (bondLeadVec Ω 𝔅 r ζ l T ^ 2).coeff μ else 0 := by
  have hr0 : 0 < r := by omega
  have hdeg : ∀ p ∈ (antidiagonal μ).filter (fun p ↦ p.1.degree = ν),
      p.1.degree = ν ∧ p.2.degree = ν := fun p hp ↦ by
    rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have h := congrArg Finsupp.degree hp.1
    rw [map_add] at h
    omega
  have hX : (RatFunc.X : RatFunc ℚ) ^ (T.card / 2) ∈ regAt ζ :=
    Subring.pow_mem _ (X_mem_regAt ζ) _
  by_cases hcard : T.card = 2 * r
  · have hTP : T ∈ Ω.powersetCard (2 * r) :=
      Finset.mem_powersetCard.mpr ⟨(mem_evenStates.mp hT).1, hcard⟩
    simp only [hcard, ↓reduceIte]
    rw [show 2 * r / 2 = r by omega, mul_assoc]
    have hprod : ∀ p ∈ (antidiagonal μ).filter (fun p ↦ p.1.degree = ν),
        MvPowerSeries.coeff p.1 (bondXi Ω 𝔅 T) * MvPowerSeries.coeff p.2 (bondXi Ω 𝔅 T) ∈
          polarAt ζ r (2 * l + 1 + 1) := fun p hp ↦
      mul_mem_polarAt_of_le (coeff_bondXi_mem_polarAt hζ hr0 Ω 𝔅 T p.1)
        (coeff_bondXi_mem_polarAt hζ hr0 Ω 𝔅 T p.2) (by have := hdeg p hp; omega)
    have h1 := one_sub_X_pow_mul_mem_polarAt (dvd_refl r) (sum_mem hprod)
    refine ⟨regAt_mul_mem_polarAt (Subring.pow_mem _ (X_mem_regAt ζ) _) h1, ?_⟩
    rw [polarLead_regAt_mul (Subring.pow_mem _ (X_mem_regAt ζ) _) h1,
      ratEval_pow (X_mem_regAt ζ), ratEval_X, hζ.pow_eq_one, one_mul, ← polarLead_succ,
      polarLead_sum _ _ hprod, pow_two, MvPolynomial.coeff_mul]
    refine (Finset.sum_congr rfl fun p hp ↦ ?_).trans
      (Finset.sum_filter_of_ne fun p _ hne ↦ ?_)
    · obtain ⟨hp1, hp2⟩ := hdeg p hp
      have e1 : MvPowerSeries.coeff p.1 (bondXi Ω 𝔅 T) ∈ polarAt ζ r (l + 1) :=
        polarAt_mono (by omega) (coeff_bondXi_mem_polarAt hζ hr0 Ω 𝔅 T p.1)
      have e2 : MvPowerSeries.coeff p.2 (bondXi Ω 𝔅 T) ∈ polarAt ζ r (l + 1) :=
        polarAt_mono (by omega) (coeff_bondXi_mem_polarAt hζ hr0 Ω 𝔅 T p.2)
      rw [show 2 * l + 1 + 1 = (l + 1) + (l + 1) by omega, polarLead_mul e1 e2,
        polarLead_coeff_bondXi hζ hr Ω 𝔅 l hTP p.1 (by omega),
        polarLead_coeff_bondXi hζ hr Ω 𝔅 l hTP p.2 (by omega)]
    · by_contra hd
      exact hne (by rw [coeff_bondLeadVec_eq_zero_of_degree_ne Ω 𝔅 r ζ l hcard (by omega),
        zero_mul])
  · simp only [hcard, ↓reduceIte]
    have hmem : (RatFunc.X : RatFunc ℚ) ^ (T.card / 2) *
        (1 - (RatFunc.X : RatFunc ℚ) ^ (T.card / 2)) *
          ∑ p ∈ (antidiagonal μ).filter (fun p ↦ p.1.degree = ν),
            MvPowerSeries.coeff p.1 (bondXi Ω 𝔅 T) * MvPowerSeries.coeff p.2 (bondXi Ω 𝔅 T) ∈
          polarAt ζ r (2 * l) :=
      regAt_mul_mem_polarAt (Subring.mul_mem _ hX (one_sub_X_pow_mem_regAt ζ _))
        (sum_mem fun p hp ↦ mul_mem_polarAt_of_le
          (coeff_bondXi_mem_polarAt_of_card_ne hζ hr Ω 𝔅 hcard p.1)
          (coeff_bondXi_mem_polarAt_of_card_ne hζ hr Ω 𝔅 hcard p.2)
          (by have := hdeg p hp; omega))
    exact ⟨polarAt_mono (Nat.le_succ _) hmem,
      polarLead_eq_zero_of_mem_of_lt hζ hmem (Nat.lt_succ_self _)⟩

/-- **A3 (eigenvalue lead).** At a primitive `r`-th root of unity `ζ`, `r ≥ 2`, for a monomial
`w^μ` of degree `4r - 2 + 2l`: the leading coefficient of order `2l + 1` of `[w^μ] λ` is the
coefficient of `w^μ` in `Σ_{T ⊆ Ω, |T| = 2r} A_T (H^{2l} A)_T`. -/
theorem polarLead_coeff_bondLam {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r) (hr : 2 ≤ r)
    (Ω : Finset Site) (𝔅 : Finset Bond) {μ : Bond →₀ ℕ} {l : ℕ}
    (hμ : μ.degree + 2 = 4 * r + 2 * l) :
    polarLead ζ r (2 * l + 1) (MvPowerSeries.coeff μ (bondLam Ω 𝔅)) =
      (bondLeadPair Ω 𝔅 r ζ (2 * l)).coeff μ := by
  have hr0 : 0 < r := by omega
  obtain ⟨ν, hν⟩ : ∃ ν, ν + 1 = 2 * r + l := ⟨2 * r + l - 1, by omega⟩
  have hμν : μ.degree = 2 * ν := by omega
  have hν0 : 0 < ν := by omega
  obtain ⟨E, hNME, -, hE⟩ := exists_bondLam_mul_bondXiTrunc_eq_add Ω 𝔅 ν
  -- `λ[μ] - E[μ]` has lower order
  have h1 := coeff_sub_coeff_mem_polarAt_of_mul_eq hNME
    (constantCoeff_bondPair_bondXiTrunc Ω 𝔅 hν0) μ (k := 2 * l)
    (bondLam_poleCapBd hζ hr0 Ω 𝔅) (bondPair_bondXiTrunc_poleCapBd hζ hr0 Ω 𝔅 ν)
    (by
      intro x y hxy hx
      simp only [poleCapPairBd]
      omega)
  have hM : MvPowerSeries.coeff μ (bondPair Ω (bondXiTrunc Ω 𝔅 ν)
      (bondApply Ω 𝔅 (bondXiTrunc Ω 𝔅 ν))) ∈ polarAt ζ r (2 * l) :=
    polarAt_mono (by simp only [poleCapPairBd]; omega)
      (bondPair_bondApply_bondXiTrunc_poleCapBd hζ hr0 Ω 𝔅 ν μ)
  have hdiff : MvPowerSeries.coeff μ (bondLam Ω 𝔅) - MvPowerSeries.coeff μ E ∈
      polarAt ζ r (2 * l) := by
    rw [map_add] at h1
    have h2 := add_mem h1 hM
    rwa [show ∀ a b c : RatFunc ℚ, a - (b + c) + b = a - c from fun a b c ↦ by ring] at h2
  have hterm := fun (T : Finset Site) (hT : T ∈ evenStates Ω) ↦
    polarLead_bondPolarTerm hζ hr 𝔅 hT hν hμν
  have hEmem : MvPowerSeries.coeff μ E ∈ polarAt ζ r (2 * l + 1) := by
    rw [hE μ hμν]
    exact sum_mem fun T hT ↦ (hterm T hT).1
  rw [polarLead_eq_of_sub_mem hζ hdiff (Nat.lt_succ_self _) hEmem, hE μ hμν,
    polarLead_sum _ _ fun T hT ↦ (hterm T hT).1, Finset.sum_congr rfl fun T hT ↦ (hterm T hT).2,
    ← Finset.sum_filter, show 2 * l = l + l by omega,
    ← sum_bondLeadVec_mul_bondLeadVec Ω 𝔅 r ζ l l, MvPolynomial.coeff_sum]
  refine Finset.sum_congr ?_ fun T _ ↦ by rw [pow_two]
  ext S
  simp only [Finset.mem_filter, mem_evenStates, Finset.mem_powersetCard]
  exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2 ▸ even_two_mul r⟩, h.2⟩⟩

/-- **A4 (logarithm).** The same leading coefficient for `log λ`: `log λ - λ` has lower
order. -/
theorem polarLead_coeff_bondLogLam {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r) (hr : 2 ≤ r)
    (Ω : Finset Site) (𝔅 : Finset Bond) {μ : Bond →₀ ℕ} {l : ℕ}
    (hμ : μ.degree + 2 = 4 * r + 2 * l) :
    polarLead ζ r (2 * l + 1) (MvPowerSeries.coeff μ (bondLogLam Ω 𝔅)) =
      (bondLeadPair Ω 𝔅 r ζ (2 * l)).coeff μ := by
  have hr0 : 0 < r := by omega
  have hd := coeff_log_sub_coeff_mem_polarAt (t := 4 * r - 3) (by omega)
    (constantCoeff_bondLam Ω 𝔅) (bondLam_poleCapBd hζ hr0 Ω 𝔅) μ
  have hlam : MvPowerSeries.coeff μ (bondLam Ω 𝔅) ∈ polarAt ζ r (2 * l + 1) :=
    mem_polarAt_iff.mpr (bondLam_poleCap_of_degree hζ Ω 𝔅 hμ)
  rw [← polarLead_coeff_bondLam hζ hr Ω 𝔅 hμ]
  exact polarLead_eq_of_sub_mem hζ (polarAt_mono (by omega) hd) (Nat.lt_succ_self _) hlam

/-- **The leading coefficient of the eigenvalue at the maximal pole order.** For a primitive
`r`-th root of unity `ζ`, `r ≥ 2`, and a monomial `w^μ` of degree `4r - 2 + 2l`, the value at
`ζ` of `(1 - q^r)^(2l + 1) [w^μ] λ` (regular at `ζ` by `bondLam_poleCap_of_degree`) is the
coefficient of `w^μ` in `Σ_{T ⊆ Ω, |T| = 2r} A_T (H^{2l} A)_T`. -/
theorem bondLam_lead {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r) (hr : 2 ≤ r) (Ω : Finset Site)
    (𝔅 : Finset Bond) {μ : Bond →₀ ℕ} {l : ℕ} (hμ : μ.degree + 2 = 4 * r + 2 * l) :
    ratEval ζ ((1 - (RatFunc.X : RatFunc ℚ) ^ r) ^ (2 * l + 1) *
      MvPowerSeries.coeff μ (bondLam Ω 𝔅)) = (bondLeadPair Ω 𝔅 r ζ (2 * l)).coeff μ :=
  polarLead_coeff_bondLam hζ hr Ω 𝔅 hμ

/-- **The leading coefficient of `log λ` at the maximal pole order (hop model, per-bond
form).** For a primitive `r`-th root of unity `ζ`, `r ≥ 2`, and a monomial `w^μ` of degree
`4r - 2 + 2l`, the value at `ζ` of `(1 - q^r)^(2l + 1) [w^μ] log λ` (regular at `ζ` by
`bondLogLam_poleCap_of_degree`) is the coefficient of `w^μ` in
`Σ_{T ⊆ Ω, |T| = 2r} A_T (H^{2l} A)_T`, where `A_S = Σ_J a_J(ζ) w^J` over the all-odd spanning
trees `J ⊆ 𝔅` of `S` and `H` is the single-bond hop operator between sets of `2r` sites of
`Ω`. -/
theorem bondLogLam_lead {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r) (hr : 2 ≤ r)
    (Ω : Finset Site) (𝔅 : Finset Bond) {μ : Bond →₀ ℕ} {l : ℕ}
    (hμ : μ.degree + 2 = 4 * r + 2 * l) :
    ratEval ζ ((1 - (RatFunc.X : RatFunc ℚ) ^ r) ^ (2 * l + 1) *
      MvPowerSeries.coeff μ (bondLogLam Ω 𝔅)) = (bondLeadPair Ω 𝔅 r ζ (2 * l)).coeff μ :=
  polarLead_coeff_bondLogLam hζ hr Ω 𝔅 hμ

end Ising3D
