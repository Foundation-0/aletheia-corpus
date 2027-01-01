import Ising.Shared.Strips.Bonds.BondNormalForm
import Ising.Shared.Anisotropic.Poles.PoleCapLam
import Ising.Shared.Anisotropic.Poles.PoleLeadPolar

/-!
# The leading coefficient of the eigenvector at the maximal pole order: the hop model

Let `ζ` be a primitive `r`-th root of unity, `r ≥ 2`, and `(λ, ξ)` the formal eigenpair of the
strip `(Ω, 𝔅)` with one variable per bond (bonds may leave `Ω`).

* `bondHopWt 𝔅 D = Σ_{b ∈ 𝔅, ∂b = D} w_b` and the hop operator
  `(H f)_T = Σ_{S ⊆ Ω, |S| = 2r} bondHopWt 𝔅 (S Δ T) f_S` on vectors of polynomials indexed by
  sets of sites: for `|T| = 2r` the sets `S` that contribute are obtained from `T` by moving one
  site of `T` along a bond of `𝔅` to an unoccupied end.
* `bondLeadVec Ω 𝔅 r ζ n = H^n A`, where `A_S = treeResidue 𝔅 ζ S = Σ_J a_J(ζ) w^J` over the
  all-odd spanning trees `J ⊆ 𝔅` of `S`.
* A1 (`coeff_bondXi_mem_polarAt_of_card_ne`): for `|T| ≠ 2r` the coefficients of degree `d` of
  `ξ_T` have pole order at most `d - (2r - 1)`: only the states with exactly `2r` sites reach
  the cap `d - (2r - 2)` of `bondXi_poleCap`.
* A2 (`polarLead_coeff_bondXi`): for `T ⊆ Ω`, `|T| = 2r` and `|μ| = 2r - 1 + n`,
  `((1 - q^r)^(n + 1) [w^μ] ξ_T)(ζ) = [w^μ] (H^n A)_T`.

In the row of `T` only the single-bond terms between `2r`-states keep the maximal order: a
term with two or more bonds, a term from a state with `≠ 2r` sites (A1) and the terms with a
coefficient of `λ` (which has no term of degree `1`) all have lower order.
-/

open Finset

namespace Ising3D

/-! ### Single bonds and the hop weight -/

/-- The odd sites of a single bond are its two ends. -/
theorem oddSites_singleton_eq (b : Bond) : oddSites {b} = {b.1, b.1 + unitVec b.2} := by
  have h := oddSites_insert ∅ b (Finset.notMem_empty b)
  have h2 : symmDiff (∅ : Finset Site) {b.1, b.1 + unitVec b.2} = {b.1, b.1 + unitVec b.2} :=
    bot_symmDiff _
  rw [oddSites_empty, h2] at h
  simpa using h

/-- A single bond has odd sites. -/
theorem oddSites_singleton_ne_empty (b : Bond) : oddSites {b} ≠ ∅ := by
  rw [oddSites_singleton_eq]
  exact (Finset.insert_nonempty _ _).ne_empty

/-- `|T| ≤ |S| + |S Δ T|`. -/
theorem card_le_card_add_card_symmDiff {α : Type*} [DecidableEq α] (S T : Finset α) :
    T.card ≤ S.card + (symmDiff S T).card := by
  have hsub : T ⊆ S ∪ symmDiff S T := fun x hx ↦ by
    by_cases hxS : x ∈ S
    · exact Finset.mem_union_left _ hxS
    · exact Finset.mem_union_right _ (Finset.mem_symmDiff.mpr (Or.inr ⟨hx, hxS⟩))
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- The sub-bond-sets whose monomial has degree `1` are the single bonds. -/
theorem exists_bondExp_eq_iff_of_degree_eq_one (𝔅 : Finset Bond) (D : Finset Site)
    {α : Bond →₀ ℕ} (hα : α.degree = 1) :
    (∃ B ∈ 𝔅.powerset, oddSites B = D ∧ bondExp B = α) ↔
      ∃ b ∈ 𝔅, oddSites {b} = D ∧ Finsupp.single b 1 = α := by
  constructor
  · rintro ⟨B, hB, hD, rfl⟩
    rw [degree_bondExp] at hα
    obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hα
    exact ⟨b, Finset.mem_powerset.mp hB (Finset.mem_singleton_self b), hD, by simp [bondExp]⟩
  · rintro ⟨b, hb, hD, rfl⟩
    exact ⟨{b}, Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hb), hD,
      by simp [bondExp]⟩

/-- The coefficients of degree `1` of `τ_𝔅(D)`: `1` at `w_b` for the bonds `b ∈ 𝔅` with ends
`D`. -/
theorem coeff_bondSource_of_degree_eq_one (𝔅 : Finset Bond) (D : Finset Site)
    {α : Bond →₀ ℕ} (hα : α.degree = 1) :
    MvPowerSeries.coeff α (bondSource 𝔅 D) =
      if ∃ b ∈ 𝔅, oddSites {b} = D ∧ Finsupp.single b 1 = α then 1 else 0 := by
  rw [coeff_bondSource]
  have key := exists_bondExp_eq_iff_of_degree_eq_one 𝔅 D hα
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (key.mp h1) h2
  · exact absurd (key.mpr h2) h1
  · rfl

/-- The hop weight `Σ_{b ∈ 𝔅, ∂b = D} w_b`: the bonds of `𝔅` whose two ends form the set `D`
(the part of degree `1` of `τ_𝔅(D)`). -/
noncomputable def bondHopWt (𝔅 : Finset Bond) (D : Finset Site) : MvPolynomial Bond ℂ :=
  ∑ b ∈ 𝔅.filter (fun b ↦ oddSites {b} = D), MvPolynomial.X b

/-- The coefficients of the hop weight. -/
theorem coeff_bondHopWt (𝔅 : Finset Bond) (D : Finset Site) (α : Bond →₀ ℕ) :
    (bondHopWt 𝔅 D).coeff α =
      if ∃ b ∈ 𝔅, oddSites {b} = D ∧ Finsupp.single b 1 = α then 1 else 0 := by
  classical
  rw [bondHopWt, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_X]
  split_ifs with h
  · obtain ⟨b, hb, hD, hα⟩ := h
    rw [Finset.sum_eq_single b]
    · simp [hα]
    · intro b' _ hb'
      rw [ite_eq_right_iff]
      intro h'
      exact absurd (Finsupp.single_left_injective one_ne_zero (h'.trans hα.symm)) hb'
    · intro hb'
      exact absurd (Finset.mem_filter.mpr ⟨hb, hD⟩) hb'
  · refine Finset.sum_eq_zero fun b hb ↦ ?_
    obtain ⟨hb, hD⟩ := Finset.mem_filter.mp hb
    rw [ite_eq_right_iff]
    intro hα
    exact absurd ⟨b, hb, hD, hα⟩ h

/-- The hop weight is homogeneous of degree `1`. -/
theorem coeff_bondHopWt_eq_zero_of_degree_ne (𝔅 : Finset Bond) (D : Finset Site)
    {α : Bond →₀ ℕ} (hα : α.degree ≠ 1) : (bondHopWt 𝔅 D).coeff α = 0 := by
  rw [coeff_bondHopWt]
  split_ifs with h
  · obtain ⟨b, -, -, rfl⟩ := h
    exact absurd (by simp) hα
  · rfl

/-- At degree `1` the hop weight is the kernel `τ_𝔅(D)`. -/
theorem ratEval_coeff_bondSource_of_degree_eq_one (z : ℂ) (𝔅 : Finset Bond) (D : Finset Site)
    {α : Bond →₀ ℕ} (hα : α.degree = 1) :
    ratEval z (MvPowerSeries.coeff α (bondSource 𝔅 D)) = (bondHopWt 𝔅 D).coeff α := by
  rw [coeff_bondSource_of_degree_eq_one 𝔅 D hα, coeff_bondHopWt]
  split_ifs
  · exact ratEval_one z
  · exact ratEval_zero z

/-! ### The hop operator -/

/-- The hop operator on vectors of polynomials indexed by sets of sites:
`(H f)_T = Σ_{S ⊆ Ω, |S| = 2r} (Σ_{b ∈ 𝔅, ∂b = S Δ T} w_b) f_S`. For `|T| = 2r` the sets `S`
with a non-zero weight are obtained from `T` by moving one site along a bond of `𝔅` to an
unoccupied end. -/
noncomputable def bondHop (Ω : Finset Site) (𝔅 : Finset Bond) (r : ℕ)
    (f : Finset Site → MvPolynomial Bond ℂ) (T : Finset Site) : MvPolynomial Bond ℂ :=
  ∑ S ∈ Ω.powersetCard (2 * r), bondHopWt 𝔅 (symmDiff S T) * f S

/-- The coefficients of `H f`. -/
theorem coeff_bondHop (Ω : Finset Site) (𝔅 : Finset Bond) (r : ℕ)
    (f : Finset Site → MvPolynomial Bond ℂ) (T : Finset Site) (μ : Bond →₀ ℕ) :
    (bondHop Ω 𝔅 r f T).coeff μ = ∑ S ∈ Ω.powersetCard (2 * r), ∑ p ∈ antidiagonal μ,
      (bondHopWt 𝔅 (symmDiff S T)).coeff p.1 * (f S).coeff p.2 := by
  classical
  rw [bondHop, MvPolynomial.coeff_sum]
  exact Finset.sum_congr rfl fun S _ ↦ MvPolynomial.coeff_mul _ _ _

/-- The hop operator is symmetric for the bilinear form `Σ_{T ⊆ Ω, |T| = 2r} f_T g_T`. -/
theorem sum_bondHop_mul_eq (Ω : Finset Site) (𝔅 : Finset Bond) (r : ℕ)
    (f g : Finset Site → MvPolynomial Bond ℂ) :
    ∑ T ∈ Ω.powersetCard (2 * r), bondHop Ω 𝔅 r f T * g T =
      ∑ T ∈ Ω.powersetCard (2 * r), f T * bondHop Ω 𝔅 r g T := by
  simp only [bondHop, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr rfl fun T _ ↦ ?_
  rw [symmDiff_comm]
  ring

/-- The leading vector `H^n A`: `n` hops applied to the tree amplitudes
`A_S = Σ_J a_J(z) w^J` (`J` the all-odd spanning trees of `S` inside `𝔅`). -/
noncomputable def bondLeadVec (Ω : Finset Site) (𝔅 : Finset Bond) (r : ℕ) (z : ℂ) (n : ℕ) :
    Finset Site → MvPolynomial Bond ℂ :=
  (bondHop Ω 𝔅 r)^[n] (treeResidue 𝔅 z)

/-- No hop: the tree amplitudes. -/
theorem bondLeadVec_zero (Ω : Finset Site) (𝔅 : Finset Bond) (r : ℕ) (z : ℂ) :
    bondLeadVec Ω 𝔅 r z 0 = treeResidue 𝔅 z :=
  rfl

/-- One more hop. -/
theorem bondLeadVec_succ (Ω : Finset Site) (𝔅 : Finset Bond) (r : ℕ) (z : ℂ) (n : ℕ) :
    bondLeadVec Ω 𝔅 r z (n + 1) = bondHop Ω 𝔅 r (bondLeadVec Ω 𝔅 r z n) :=
  Function.iterate_succ_apply' _ _ _

/-- `(H^n A)_T` is homogeneous of degree `2r - 1 + n` for `|T| = 2r`. -/
theorem coeff_bondLeadVec_eq_zero_of_degree_ne (Ω : Finset Site) (𝔅 : Finset Bond) (r : ℕ)
    (z : ℂ) (n : ℕ) : ∀ {T : Finset Site}, T.card = 2 * r → ∀ {α : Bond →₀ ℕ},
      α.degree + 1 ≠ 2 * r + n → (bondLeadVec Ω 𝔅 r z n T).coeff α = 0 := by
  induction n with
  | zero =>
    intro T hT α hα
    exact coeff_treeResidue_eq_zero_of_degree_ne 𝔅 z T (by omega)
  | succ n ih =>
    intro T hT α hα
    rw [bondLeadVec_succ, coeff_bondHop]
    refine Finset.sum_eq_zero fun S hS ↦ Finset.sum_eq_zero fun p hp ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have hdeg : p.1.degree + p.2.degree = α.degree := by rw [← hp, map_add]
    by_cases h1 : p.1.degree = 1
    · rw [ih (Finset.mem_powersetCard.mp hS).2 (by omega), mul_zero]
    · rw [coeff_bondHopWt_eq_zero_of_degree_ne 𝔅 _ h1, zero_mul]

/-! ### The eigenvalue has no term of degree `1` -/

/-- The eigenvalue has no term of degree `1`: a single bond has odd sites. -/
theorem coeff_bondLam_eq_zero_of_degree_eq_one (Ω : Finset Site) (𝔅 : Finset Bond)
    {α : Bond →₀ ℕ} (hα : α.degree = 1) : MvPowerSeries.coeff α (bondLam Ω 𝔅) = 0 := by
  rw [isBondEigenpair_coeff_lam (isBondEigenpair_bond Ω 𝔅) α]
  have hα0 : α ≠ 0 := by
    rintro rfl
    simp at hα
  simp only [hα0, ↓reduceIte, zero_add]
  refine Finset.sum_eq_zero fun S _ ↦ mul_eq_zero_of_right _ (Finset.sum_eq_zero fun p hp ↦ ?_)
  have hlt := degree_snd_lt_of_mem_filter_antidiagonal hp
  have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hp).1
  have h2 : p.2 = 0 := (Finsupp.degree_eq_zero_iff _).mp (by omega)
  have h1 : p.1 = α := by rw [← hp', h2, add_zero]
  rw [h2, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, h1]
  by_cases hS : S = ∅
  · subst hS
    have hno : ¬ ∃ b ∈ 𝔅, oddSites {b} = ∅ ∧ Finsupp.single b 1 = α := by
      rintro ⟨b, -, hb, -⟩
      exact oddSites_singleton_ne_empty b hb
    rw [coeff_bondSource_of_degree_eq_one 𝔅 ∅ hα]
    simp only [hno, ↓reduceIte, zero_mul]
  · rw [constantCoeff_bondXi Ω 𝔅 hS, mul_zero]

/-! ### A1: the refined cap -/

/-- **A1 (refined cap).** At a primitive `r`-th root of unity `ζ`, `r ≥ 2`, the coefficients of
degree `d` of `ξ_T` have pole order at most `d - (2r - 1)` for every `T` with `|T| ≠ 2r`: the
states with `4r, 6r, …` sites never reach the cap `d - (2r - 2)`. -/
theorem coeff_bondXi_mem_polarAt_of_card_ne {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r)
    (hr : 2 ≤ r) (Ω : Finset Site) (𝔅 : Finset Bond) {T : Finset Site} (hT : T.card ≠ 2 * r)
    (μ : Bond →₀ ℕ) :
    MvPowerSeries.coeff μ (bondXi Ω 𝔅 T) ∈ polarAt ζ r (μ.degree - (2 * r - 1)) := by
  have hr0 : 0 < r := by omega
  suffices H : ∀ n, ∀ T : Finset Site, T.card ≠ 2 * r → ∀ μ : Bond →₀ ℕ, μ.degree = n →
      MvPowerSeries.coeff μ (bondXi Ω 𝔅 T) ∈ polarAt ζ r (n - (2 * r - 1)) from H _ T hT μ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro T hT μ hμ
    by_cases hdvd : r ∣ T.card / 2
    swap
    · exact hμ ▸ coeff_bondXi_mem_polarAt_of_not_dvd hζ hr0 Ω 𝔅 hdvd μ
    by_cases hTe : T ∈ evenStates Ω
    swap
    · rw [bondXi_of_notMem 𝔅 hTe, map_zero]
      exact zero_mem _
    by_cases hc : T.card ≤ 1
    · exact mem_polarAt_of_mem_regAt (coeff_bondXi_mem_regAt_of_card_le_one ζ Ω 𝔅 hc μ) _
    obtain ⟨j, hj⟩ := hdvd
    obtain ⟨c, hc2⟩ := (mem_evenStates.mp hTe).2
    have hj0 : j ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hj
      omega
    have hj1 : j ≠ 1 := by
      rintro rfl
      rw [mul_one] at hj
      omega
    have hj2 : r * 2 ≤ r * j := Nat.mul_le_mul_left r (by omega)
    by_cases hlow : n < 2 * r
    · rw [coeff_bondXi_eq_zero_of_degree_lt Ω 𝔅 (by omega)]
      exact zero_mem _
    have hrow : (1 - (RatFunc.X : RatFunc ℚ) ^ (T.card / 2)) *
        MvPowerSeries.coeff μ (bondXi Ω 𝔅 T) ∈ polarAt ζ r (n - 2 * r) := by
      rw [isBondEigenpair_coeff_rec (isBondEigenpair_bond Ω 𝔅) hTe μ]
      refine sub_mem (sum_mem fun S _ ↦ regAt_mul_mem_polarAt
        (Subring.pow_mem _ (X_mem_regAt ζ) _) (sum_mem fun p hp ↦ ?_)) (sum_mem fun p hp ↦ ?_)
      · have hlt := degree_snd_lt_of_mem_filter_antidiagonal hp
        have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hp).1
        have hdeg : p.1.degree + p.2.degree = μ.degree := by rw [← map_add, hp']
        by_cases h2 : 2 ≤ p.1.degree
        · exact regAt_mul_mem_polarAt (coeff_bondSource_mem_regAt ζ 𝔅 _ p.1)
            (polarAt_mono (by omega) (coeff_bondXi_mem_polarAt hζ hr0 Ω 𝔅 S p.2))
        · by_cases hS : S.card = 2 * r
          · have hcard := card_le_card_add_card_symmDiff S T
            rw [coeff_bondSource_eq_zero_of_degree_lt 𝔅 (by omega), zero_mul]
            exact zero_mem _
          · exact regAt_mul_mem_polarAt (coeff_bondSource_mem_regAt ζ 𝔅 _ p.1)
              (polarAt_mono (by omega) (ih p.2.degree (by omega) S hS p.2 rfl))
      · have hlt := degree_snd_lt_of_mem_filter_antidiagonal hp
        have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hp).1
        have hdeg : p.1.degree + p.2.degree = μ.degree := by rw [← map_add, hp']
        have hl : MvPowerSeries.coeff p.1 (bondLam Ω 𝔅) ∈
            polarAt ζ r (p.1.degree - (4 * r - 3)) := bondLam_poleCapBd hζ hr0 Ω 𝔅 p.1
        exact mul_mem_polarAt_of_le hl (ih p.2.degree (by omega) T hT p.2 rfl) (by omega)
    rw [hj] at hrow
    exact polarAt_mono (by omega)
      (mem_polarAt_succ_of_one_sub_X_pow_mul hζ (Nat.pos_of_ne_zero hj0) hrow)

/-! ### A2: the leading coefficient of the eigenvector -/

/-- **A2 (eigenvector lead).** At a primitive `r`-th root of unity `ζ`, `r ≥ 2`: for a set
`T ⊆ Ω` of `2r` sites and a monomial `w^μ` of degree `2r - 1 + n`, the coefficient `[w^μ] ξ_T`
has a pole of order at most `n + 1` (`bondXi_poleCap`) with leading coefficient
`((1 - q^r)^(n + 1) [w^μ] ξ_T)(ζ) = [w^μ] (H^n A)_T`: the tree amplitudes followed by `n`
single-bond hops. -/
theorem polarLead_coeff_bondXi {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r) (hr : 2 ≤ r)
    (Ω : Finset Site) (𝔅 : Finset Bond) (n : ℕ) :
    ∀ {T : Finset Site}, T ∈ Ω.powersetCard (2 * r) → ∀ μ : Bond →₀ ℕ,
      μ.degree + 1 = 2 * r + n →
        polarLead ζ r (n + 1) (MvPowerSeries.coeff μ (bondXi Ω 𝔅 T)) =
          (bondLeadVec Ω 𝔅 r ζ n T).coeff μ := by
  have hr0 : 0 < r := by omega
  induction n with
  | zero =>
    intro T hT μ hμ
    obtain ⟨hTΩ, hcard⟩ := Finset.mem_powersetCard.mp hT
    have hTe : T ∈ evenStates Ω := mem_evenStates.mpr ⟨hTΩ, hcard ▸ even_two_mul r⟩
    rw [polarLead, zero_add, pow_one, (coeff_bondXi_residue hζ 𝔅 hTe hcard (by omega)).2]
    rfl
  | succ n ih =>
    intro T hT μ hμ
    obtain ⟨hTΩ, hcard⟩ := Finset.mem_powersetCard.mp hT
    have hTe : T ∈ evenStates Ω := mem_evenStates.mpr ⟨hTΩ, hcard ▸ even_two_mul r⟩
    have hrow := isBondEigenpair_coeff_rec (isBondEigenpair_bond Ω 𝔅) hTe μ
    rw [show T.card / 2 = r by omega] at hrow
    have hdeg : ∀ p ∈ (antidiagonal μ).filter (fun p ↦ p.2 ≠ μ),
        p.1.degree + p.2.degree = μ.degree ∧ 1 ≤ p.1.degree := fun p hp ↦ by
      have hlt := degree_snd_lt_of_mem_filter_antidiagonal hp
      have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hp).1
      have h : p.1.degree + p.2.degree = μ.degree := by rw [← map_add, hp']
      omega
    -- the terms with a coefficient of `λ` have lower order
    have hlam : ∑ p ∈ (antidiagonal μ).filter (fun p ↦ p.2 ≠ μ),
        MvPowerSeries.coeff p.1 (bondLam Ω 𝔅) * MvPowerSeries.coeff p.2 (bondXi Ω 𝔅 T) ∈
          polarAt ζ r n := by
      refine sum_mem fun p hp ↦ ?_
      obtain ⟨h1, h2⟩ := hdeg p hp
      by_cases h3 : p.1.degree = 1
      · rw [coeff_bondLam_eq_zero_of_degree_eq_one Ω 𝔅 h3, zero_mul]
        exact zero_mem _
      · have hl : MvPowerSeries.coeff p.1 (bondLam Ω 𝔅) ∈
            polarAt ζ r (p.1.degree - (4 * r - 3)) := bondLam_poleCapBd hζ hr0 Ω 𝔅 p.1
        exact mul_mem_polarAt_of_le hl (coeff_bondXi_mem_polarAt hζ hr0 Ω 𝔅 T p.2) (by omega)
    -- the coefficients of `ξ` in the row have order at most `n + 1`
    have hξ : ∀ (S : Finset Site), ∀ p ∈ (antidiagonal μ).filter (fun p ↦ p.2 ≠ μ),
        MvPowerSeries.coeff p.2 (bondXi Ω 𝔅 S) ∈ polarAt ζ r (n + 1) := fun S p hp ↦
      polarAt_mono (by have := hdeg p hp; omega) (coeff_bondXi_mem_polarAt hζ hr0 Ω 𝔅 S p.2)
    have hτξ : ∀ (S : Finset Site), ∀ p ∈ (antidiagonal μ).filter (fun p ↦ p.2 ≠ μ),
        MvPowerSeries.coeff p.1 (bondSource 𝔅 (symmDiff S T)) *
          MvPowerSeries.coeff p.2 (bondXi Ω 𝔅 S) ∈ polarAt ζ r (n + 1) := fun S p hp ↦
      regAt_mul_mem_polarAt (coeff_bondSource_mem_regAt ζ 𝔅 _ p.1) (hξ S p hp)
    have hXS : ∀ S : Finset Site, (RatFunc.X : RatFunc ℚ) ^ (S.card / 2) ∈ regAt ζ :=
      fun S ↦ Subring.pow_mem _ (X_mem_regAt ζ) _
    -- the leading coefficient of the term of the state `S`
    have hlead : ∀ S ∈ evenStates Ω,
        polarLead ζ r (n + 1) ((RatFunc.X : RatFunc ℚ) ^ (S.card / 2) *
          ∑ p ∈ (antidiagonal μ).filter (fun p ↦ p.2 ≠ μ),
            MvPowerSeries.coeff p.1 (bondSource 𝔅 (symmDiff S T)) *
              MvPowerSeries.coeff p.2 (bondXi Ω 𝔅 S)) =
          if S.card = 2 * r then ∑ p ∈ antidiagonal μ,
            (bondHopWt 𝔅 (symmDiff S T)).coeff p.1 * (bondLeadVec Ω 𝔅 r ζ n S).coeff p.2
          else 0 := by
      intro S hS
      split_ifs with hSc
      · have hSP : S ∈ Ω.powersetCard (2 * r) :=
          Finset.mem_powersetCard.mpr ⟨(mem_evenStates.mp hS).1, hSc⟩
        rw [polarLead_regAt_mul (hXS S) (sum_mem (hτξ S)), ratEval_pow (X_mem_regAt ζ),
          ratEval_X, show S.card / 2 = r by omega, hζ.pow_eq_one, one_mul,
          polarLead_sum _ _ (hτξ S)]
        refine (Finset.sum_congr rfl fun p hp ↦ ?_).trans
          (Finset.sum_filter_of_ne fun p hp hne hpμ ↦ hne ?_)
        · obtain ⟨h1, h2⟩ := hdeg p hp
          rw [polarLead_regAt_mul (coeff_bondSource_mem_regAt ζ 𝔅 _ p.1) (hξ S p hp)]
          by_cases h3 : p.1.degree = 1
          · rw [ratEval_coeff_bondSource_of_degree_eq_one ζ 𝔅 _ h3, ih hSP p.2 (by omega)]
          · rw [coeff_bondHopWt_eq_zero_of_degree_ne 𝔅 _ h3, zero_mul,
              polarLead_eq_zero_of_mem_of_lt hζ (polarAt_mono (by omega)
                (coeff_bondXi_mem_polarAt hζ hr0 Ω 𝔅 S p.2)) (Nat.lt_succ_self n), mul_zero]
        · have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
          rw [hpμ] at hp'
          rw [coeff_bondHopWt_eq_zero_of_degree_ne 𝔅 _
            (by rw [add_eq_right.mp hp']; simp), zero_mul]
      · refine polarLead_eq_zero_of_mem_of_lt hζ (k := n) (regAt_mul_mem_polarAt (hXS S)
          (sum_mem fun p hp ↦ regAt_mul_mem_polarAt (coeff_bondSource_mem_regAt ζ 𝔅 _ p.1) ?_))
          (Nat.lt_succ_self n)
        obtain ⟨h1, h2⟩ := hdeg p hp
        by_cases h3 : p.1.degree = 1
        · exact polarAt_mono (by omega) (coeff_bondXi_mem_polarAt_of_card_ne hζ hr Ω 𝔅 hSc p.2)
        · exact polarAt_mono (by omega) (coeff_bondXi_mem_polarAt hζ hr0 Ω 𝔅 S p.2)
    have hmem : ∀ S ∈ evenStates Ω, (RatFunc.X : RatFunc ℚ) ^ (S.card / 2) *
        ∑ p ∈ (antidiagonal μ).filter (fun p ↦ p.2 ≠ μ),
          MvPowerSeries.coeff p.1 (bondSource 𝔅 (symmDiff S T)) *
            MvPowerSeries.coeff p.2 (bondXi Ω 𝔅 S) ∈ polarAt ζ r (n + 1) := fun S _ ↦
      regAt_mul_mem_polarAt (hXS S) (sum_mem (hτξ S))
    rw [polarLead_succ, hrow, polarLead_sub_eq hζ hlam (Nat.lt_succ_self n) (sum_mem hmem),
      polarLead_sum _ _ hmem, Finset.sum_congr rfl hlead, ← Finset.sum_filter, bondLeadVec_succ,
      coeff_bondHop]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext S
    simp only [Finset.mem_filter, mem_evenStates, Finset.mem_powersetCard]
    exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2 ▸ even_two_mul r⟩, h.2⟩⟩

end Ising3D
