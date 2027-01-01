import Ising.Shared.Strips.Bonds.BondFactor
import Ising.Shared.Strips.Bonds.BondTrees
import Ising.Shared.Analysis.PowerSeries.RegAt

/-!
# Regularity of the eigenvector below degree `2r - 1` (L2 in splitting form, L4)

* If the support of `μ` does not connect `S`, then `[w^μ] ξ_S` is a sum of products of
  coefficients of `ξ` of smaller degree (splitting lemma); in particular it is regular at `z` as
  soon as the coefficients of `ξ` of degree `< |μ|` are. This replaces the cumulant cluster
  property (L2) of the notes.
* The row of the empty state gives the regularity of `λ` one degree beyond that of `ξ`, and the
  row of a state `T` gives the regularity of `(1 - q^{|T|/2}) [w^μ] ξ_T` from the regularity of
  `ξ` below degree `|μ|`.
* L4: at a primitive `r`-th root of unity `ζ`, all coefficients of `ξ` of degree `< 2r - 1` are
  regular. For a non-resonant state (`r ∤ |T|/2`) the factor `1 - q^{|T|/2}` is a unit; a
  resonant state has at least `2r` sites, which cannot be connected by fewer than `2r - 1`
  bonds.
* Away from the roots of unity (e.g. at `z = 0`) all coefficients of `ξ` and `λ` are regular.
-/

open Finset

namespace Ising3D

/-- The splitting lemma in connectivity form: if the bonds of the support of `μ` do not connect
`S`, there is a splitting of `S` into two non-empty parts `S ∩ A`, `S \ A` with
`[w^μ] ξ_S = [w^μ] (ξ_{S ∩ A} ξ_{S \ A})`. -/
theorem exists_coeff_bondXi_split (Ω : Finset Site) (𝔅 : Finset Bond) {S : Finset Site}
    {μ : Bond →₀ ℕ} (hμ : ¬ bondConnects μ.support S) :
    ∃ A : Finset Site, (S ∩ A).Nonempty ∧ (S \ A).Nonempty ∧
      MvPowerSeries.coeff μ (bondXi Ω 𝔅 S) =
        MvPowerSeries.coeff μ (bondXi Ω 𝔅 (S ∩ A) * bondXi Ω 𝔅 (S \ A)) := by
  obtain ⟨A, hA, h1, h2⟩ := exists_cut_of_not_bondConnects hμ
  refine ⟨A, h1, h2, coeff_bondXi_split Ω 𝔅 (fun b _ hb ↦ hA b ?_) S⟩
  exact Finsupp.mem_support_iff.mpr hb

/-- L2 in the form used for L4–L6: if the bonds of the support of `μ` do not connect `S` and
the coefficients of `ξ` of degree `< |μ|` are regular at `z`, then `[w^μ] ξ_S` is regular at
`z`. -/
theorem coeff_bondXi_mem_regAt_of_not_bondConnects {z : ℂ} {Ω : Finset Site} {𝔅 : Finset Bond}
    {S : Finset Site} {μ : Bond →₀ ℕ} (hμ : ¬ bondConnects μ.support S)
    (h : ∀ T, seriesRegBelow z μ.degree (bondXi Ω 𝔅 T)) :
    MvPowerSeries.coeff μ (bondXi Ω 𝔅 S) ∈ regAt z := by
  obtain ⟨A, h1, h2, heq⟩ := exists_coeff_bondXi_split Ω 𝔅 hμ
  rw [heq]
  exact coeff_mul_mem_regAt_of_constantCoeff_eq_zero
    (constantCoeff_bondXi Ω 𝔅 h1.ne_empty) (constantCoeff_bondXi Ω 𝔅 h2.ne_empty) μ
    (h _) (h _)

/-- Fewer than `|S| - 1` bonds do not connect `S`: the coefficient `[w^μ] ξ_S` with
`|μ| + 1 < |S|` is regular at `z` as soon as the coefficients of `ξ` of degree `< |μ|` are. -/
theorem coeff_bondXi_mem_regAt_of_degree_lt {z : ℂ} {Ω : Finset Site} {𝔅 : Finset Bond}
    {S : Finset Site} {μ : Bond →₀ ℕ} (hμ : μ.degree + 1 < S.card)
    (h : ∀ T, seriesRegBelow z μ.degree (bondXi Ω 𝔅 T)) :
    MvPowerSeries.coeff μ (bondXi Ω 𝔅 S) ∈ regAt z := by
  refine coeff_bondXi_mem_regAt_of_not_bondConnects (fun hc ↦ ?_) h
  have h1 := card_le_of_bondConnects hc
  have h2 : μ.support.card ≤ μ.degree := by
    rw [Finsupp.degree_apply, Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun i hi ↦ Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
  omega

/-- A pair `(α, β)` of the antidiagonal of `μ` with `β ≠ μ` has `|β| < |μ|`. -/
theorem degree_snd_lt_of_mem_filter_antidiagonal {μ : Bond →₀ ℕ}
    {p : (Bond →₀ ℕ) × (Bond →₀ ℕ)} (hp : p ∈ (antidiagonal μ).filter (fun p ↦ p.2 ≠ μ)) :
    p.2.degree < μ.degree := by
  obtain ⟨hp, hne⟩ := Finset.mem_filter.mp hp
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have h1 : p.1 ≠ 0 := by
    intro h0
    rw [h0, zero_add] at hp
    exact hne hp
  have h2 : p.1.degree ≠ 0 := fun h ↦ h1 ((Finsupp.degree_eq_zero_iff _).mp h)
  have h3 : p.1.degree + p.2.degree = μ.degree := by rw [← map_add, hp]
  omega

/-- The coefficients of `τ_𝔅(D)` are `0` or `1`, hence regular everywhere. -/
theorem coeff_bondSource_mem_regAt (z : ℂ) (𝔅 : Finset Bond) (D : Finset Site)
    (α : Bond →₀ ℕ) : MvPowerSeries.coeff α (bondSource 𝔅 D) ∈ regAt z := by
  rw [coeff_bondSource]
  split_ifs
  · exact Subring.one_mem _
  · exact Subring.zero_mem _

/-- The row of the empty state: if the coefficients of `ξ` below degree `k` are regular at
`z`, the coefficients of `λ` below degree `k + 1` are regular at `z`. -/
theorem bondLam_seriesRegBelow_succ {z : ℂ} {k : ℕ} {Ω : Finset Site} {𝔅 : Finset Bond}
    (h : ∀ T, seriesRegBelow z k (bondXi Ω 𝔅 T)) : seriesRegBelow z (k + 1) (bondLam Ω 𝔅) := by
  intro μ hμ
  rw [isBondEigenpair_coeff_lam (isBondEigenpair_bond Ω 𝔅) μ]
  refine Subring.add_mem _ ?_ (Subring.sum_mem _ fun S _ ↦ Subring.mul_mem _
    (Subring.pow_mem _ (X_mem_regAt z) _) (Subring.sum_mem _ fun p hp ↦ Subring.mul_mem _
      (coeff_bondSource_mem_regAt z 𝔅 S p.1)
      (h S p.2 (by have := degree_snd_lt_of_mem_filter_antidiagonal hp; omega))))
  split_ifs
  · exact Subring.one_mem _
  · exact Subring.zero_mem _

/-- The row of the state `T`: if the coefficients of `ξ` of degree `< |μ|` are regular at `z`,
then `(1 - q^{|T|/2}) [w^μ] ξ_T` is regular at `z`. -/
theorem one_sub_mul_coeff_bondXi_mem_regAt {z : ℂ} {Ω : Finset Site} {𝔅 : Finset Bond}
    (T : Finset Site) (μ : Bond →₀ ℕ) (h : ∀ S, seriesRegBelow z μ.degree (bondXi Ω 𝔅 S)) :
    (1 - (RatFunc.X : RatFunc ℚ) ^ (T.card / 2)) * MvPowerSeries.coeff μ (bondXi Ω 𝔅 T) ∈
      regAt z := by
  by_cases hT : T ∈ evenStates Ω
  · rw [isBondEigenpair_coeff_rec (isBondEigenpair_bond Ω 𝔅) hT μ]
    have hlam := bondLam_seriesRegBelow_succ h
    refine Subring.sub_mem _ (Subring.sum_mem _ fun S _ ↦ Subring.mul_mem _
      (Subring.pow_mem _ (X_mem_regAt z) _) (Subring.sum_mem _ fun p hp ↦ Subring.mul_mem _
        (coeff_bondSource_mem_regAt z 𝔅 _ p.1)
        (h S p.2 (degree_snd_lt_of_mem_filter_antidiagonal hp))))
      (Subring.sum_mem _ fun p hp ↦ Subring.mul_mem _ (hlam p.1 ?_)
        (h T p.2 (degree_snd_lt_of_mem_filter_antidiagonal hp)))
    have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hp).1
    have hdeg : p.1.degree + p.2.degree = μ.degree := by rw [← map_add, hp']
    omega
  · rw [bondXi_of_notMem 𝔅 hT, map_zero, mul_zero]
    exact Subring.zero_mem _

/-- A set with at most one site: `ξ_∅ = 1` and `ξ_{x} = 0`, so every coefficient is regular. -/
theorem coeff_bondXi_mem_regAt_of_card_le_one (z : ℂ) (Ω : Finset Site) (𝔅 : Finset Bond)
    {T : Finset Site} (hT : T.card ≤ 1) (μ : Bond →₀ ℕ) :
    MvPowerSeries.coeff μ (bondXi Ω 𝔅 T) ∈ regAt z := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hT with h0 | h1
  · rw [Finset.card_eq_zero.mp h0, bondXi_empty]
    exact seriesRegBelow_one z (μ.degree + 1) μ (Nat.lt_succ_self _)
  · rw [bondXi_of_odd Ω 𝔅 (h1 ▸ odd_one), map_zero]
    exact Subring.zero_mem _

/-- Induction on the degree for the coefficients of the eigenvector: if every `[w^μ] ξ_T` with
`|μ| < k` is regular at `z` as soon as the coefficients of `ξ` of degree `< |μ|` are, then all
components of `ξ` are regular below `k`. -/
theorem bondXi_seriesRegBelow_of_step {z : ℂ} {Ω : Finset Site} {𝔅 : Finset Bond} {k : ℕ}
    (hstep : ∀ μ : Bond →₀ ℕ, μ.degree < k →
      (∀ S, seriesRegBelow z μ.degree (bondXi Ω 𝔅 S)) →
        ∀ T, MvPowerSeries.coeff μ (bondXi Ω 𝔅 T) ∈ regAt z) :
    ∀ T, seriesRegBelow z k (bondXi Ω 𝔅 T) := by
  induction k with
  | zero => exact fun _ μ hμ ↦ absurd hμ (Nat.not_lt_zero _)
  | succ k ih =>
    have ih' := ih fun μ hμ ↦ hstep μ (Nat.lt_succ_of_lt hμ)
    intro T μ hμ
    rcases Nat.lt_succ_iff_lt_or_eq.mp hμ with hlt | heq
    · exact ih' T μ hlt
    · exact hstep μ hμ (fun S ↦ by rw [heq]; exact ih' S) T

/-- A non-resonant state at a primitive `r`-th root of unity `ζ` (`r ∤ |T|/2`): if the
coefficients of `ξ` of degree `< |μ|` are regular at `ζ`, then so is `[w^μ] ξ_T`. -/
theorem coeff_bondXi_mem_regAt_of_not_dvd {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r)
    {Ω : Finset Site} {𝔅 : Finset Bond} {T : Finset Site} (hT : ¬ r ∣ T.card / 2)
    (μ : Bond →₀ ℕ) (h : ∀ S, seriesRegBelow ζ μ.degree (bondXi Ω 𝔅 S)) :
    MvPowerSeries.coeff μ (bondXi Ω 𝔅 T) ∈ regAt ζ :=
  mem_regAt_of_one_sub_X_pow_mul_mem hζ hT (one_sub_mul_coeff_bondXi_mem_regAt T μ h)

/-- L4: at a primitive `r`-th root of unity `ζ`, every coefficient of degree `< 2r - 1` of
every component of the eigenvector is regular. -/
theorem bondXi_seriesRegBelow {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r) (Ω : Finset Site)
    (𝔅 : Finset Bond) (T : Finset Site) : seriesRegBelow ζ (2 * r - 1) (bondXi Ω 𝔅 T) := by
  refine bondXi_seriesRegBelow_of_step (fun μ hμ h T ↦ ?_) T
  by_cases hc : T.card ≤ 1
  · exact coeff_bondXi_mem_regAt_of_card_le_one ζ Ω 𝔅 hc μ
  by_cases hT : r ∣ T.card / 2
  · have h1 : 0 < T.card / 2 := by omega
    have h2 := Nat.le_of_dvd h1 hT
    exact coeff_bondXi_mem_regAt_of_degree_lt (by omega) h
  · exact coeff_bondXi_mem_regAt_of_not_dvd hζ hT μ h

/-- Away from the roots of unity there is no resonance: if `z^m ≠ 1` for all `m > 0` (for
instance `z = 0`), every coefficient of every component of the eigenvector is regular at `z`.
(Not needed for the strip normal form; this is the input for expanding the coefficients in
powers of `q` in the later bridge to the three-variable strip series.) -/
theorem bondXi_seriesRegAt {z : ℂ} (hz : ∀ m : ℕ, 0 < m → z ^ m ≠ 1) (Ω : Finset Site)
    (𝔅 : Finset Bond) (T : Finset Site) : seriesRegAt z (bondXi Ω 𝔅 T) := by
  refine seriesRegAt_iff_forall_seriesRegBelow.mpr fun k ↦
    bondXi_seriesRegBelow_of_step (k := k) (fun μ _ h T ↦ ?_) T
  by_cases hc : T.card ≤ 1
  · exact coeff_bondXi_mem_regAt_of_card_le_one z Ω 𝔅 hc μ
  refine mem_regAt_of_mul_mem ?_ (one_sub_mul_coeff_bondXi_mem_regAt T μ h)
  rw [ratEval_one_sub_X_pow]
  exact sub_ne_zero.mpr (hz _ (by omega)).symm

/-- Away from the roots of unity every coefficient of the eigenvalue is regular. -/
theorem bondLam_seriesRegAt {z : ℂ} (hz : ∀ m : ℕ, 0 < m → z ^ m ≠ 1) (Ω : Finset Site)
    (𝔅 : Finset Bond) : seriesRegAt z (bondLam Ω 𝔅) :=
  fun μ ↦ bondLam_seriesRegBelow_succ (k := μ.degree)
    (fun T ν _ ↦ bondXi_seriesRegAt hz Ω 𝔅 T ν) μ (Nat.lt_succ_self _)

end Ising3D
