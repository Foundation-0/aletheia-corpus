import Ising.Shared.Strips.Bonds.BondRegular
import Ising.Shared.Anisotropic.Poles.PoleCapPolar

/-!
# Pole orders of the eigenvector of a per-bond strip at a root of unity

Let `ζ` be a primitive `r`-th root of unity, `r ≥ 1`, and `(λ, ξ)` the formal eigenpair of the
strip `(Ω, 𝔅)`. The rows of the eigen-equation bound the order of the pole at `ζ` of the
coefficients in terms of the degree `d` of the monomial:

* `bondXi_poleCap`: `[w^μ] ξ_T` has pole order at most `d - (2r - 2)` for every `T`;
* `bondXi_poleCap_of_not_dvd`: at most `d - (2r - 1)` if `T` is not resonant (`r ∤ |T|/2`);
* `bondLam_poleCap_row`: `[w^μ] λ` has pole order at most `d - (2r - 1)` (the bound given by the
  row of the empty state; the sharp bound `d - (4r - 3)` is `bondLam_poleCapBd`).

The induction on `d`: the right-hand side of the row of `T` only involves coefficients of `ξ` of
degree `< d` and coefficients of `λ` of degree `≤ d`, and has pole order at most `d - (2r - 1)`;
dividing by `1 - q^{|T|/2}` costs one more order exactly when `T` is resonant. Below degree
`2r - 1` everything is regular (`bondXi_seriesRegBelow`).
-/

open Finset

namespace Ising3D

/-- The row of the empty state with pole orders: if the coefficients of `ξ` of degree
`d' < |μ|` have pole order at most `d' - (2r - 2)`, then `[w^μ] λ` has pole order at most
`|μ| - (2r - 1)`. -/
theorem coeff_bondLam_mem_polarAt_of_lt {z : ℂ} {r : ℕ} (hr : 0 < r) {Ω : Finset Site}
    {𝔅 : Finset Bond} (μ : Bond →₀ ℕ)
    (h : ∀ (S : Finset Site) (β : Bond →₀ ℕ), β.degree < μ.degree →
      MvPowerSeries.coeff β (bondXi Ω 𝔅 S) ∈ polarAt z r (β.degree - (2 * r - 2))) :
    MvPowerSeries.coeff μ (bondLam Ω 𝔅) ∈ polarAt z r (μ.degree - (2 * r - 1)) := by
  rw [isBondEigenpair_coeff_lam (isBondEigenpair_bond Ω 𝔅) μ]
  refine add_mem ?_ (sum_mem fun S _ ↦ regAt_mul_mem_polarAt
    (Subring.pow_mem _ (X_mem_regAt z) _) (sum_mem fun p hp ↦ regAt_mul_mem_polarAt
      (coeff_bondSource_mem_regAt z 𝔅 S p.1) (polarAt_mono ?_
        (h S p.2 (degree_snd_lt_of_mem_filter_antidiagonal hp)))))
  · split_ifs
    · exact mem_polarAt_of_mem_regAt (Subring.one_mem _) _
    · exact zero_mem _
  · have := degree_snd_lt_of_mem_filter_antidiagonal hp
    omega

/-- The row of the state `T` with pole orders: if the coefficients of `ξ` of degree
`d' < |μ|` have pole order at most `d' - (2r - 2)`, then `(1 - q^{|T|/2}) [w^μ] ξ_T` has pole
order at most `|μ| - (2r - 1)`. -/
theorem one_sub_mul_coeff_bondXi_mem_polarAt {z : ℂ} {r : ℕ} (hr : 0 < r) {Ω : Finset Site}
    {𝔅 : Finset Bond} (T : Finset Site) (μ : Bond →₀ ℕ)
    (h : ∀ (S : Finset Site) (β : Bond →₀ ℕ), β.degree < μ.degree →
      MvPowerSeries.coeff β (bondXi Ω 𝔅 S) ∈ polarAt z r (β.degree - (2 * r - 2))) :
    (1 - (RatFunc.X : RatFunc ℚ) ^ (T.card / 2)) * MvPowerSeries.coeff μ (bondXi Ω 𝔅 T) ∈
      polarAt z r (μ.degree - (2 * r - 1)) := by
  by_cases hT : T ∈ evenStates Ω
  · rw [isBondEigenpair_coeff_rec (isBondEigenpair_bond Ω 𝔅) hT μ]
    refine sub_mem (sum_mem fun S _ ↦ regAt_mul_mem_polarAt
      (Subring.pow_mem _ (X_mem_regAt z) _) (sum_mem fun p hp ↦ regAt_mul_mem_polarAt
        (coeff_bondSource_mem_regAt z 𝔅 _ p.1) (polarAt_mono ?_
          (h S p.2 (degree_snd_lt_of_mem_filter_antidiagonal hp)))))
      (sum_mem fun p hp ↦ ?_)
    · have := degree_snd_lt_of_mem_filter_antidiagonal hp
      omega
    · have hlt := degree_snd_lt_of_mem_filter_antidiagonal hp
      have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hp).1
      have hdeg : p.1.degree + p.2.degree = μ.degree := by rw [← map_add, hp']
      exact mul_mem_polarAt_of_le
        (coeff_bondLam_mem_polarAt_of_lt hr p.1 fun S β hβ ↦ h S β (by omega))
        (h T p.2 hlt) (by omega)
  · rw [bondXi_of_notMem 𝔅 hT, map_zero, mul_zero]
    exact zero_mem _

/-- The induction for the pole orders of the eigenvector: for every monomial of degree `n`, the
general bound `n - (2r - 2)` and the bound `n - (2r - 1)` for non-resonant states. -/
theorem coeff_bondXi_mem_polarAt_aux {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r) (hr : 0 < r)
    (Ω : Finset Site) (𝔅 : Finset Bond) (n : ℕ) :
    ∀ (T : Finset Site) (μ : Bond →₀ ℕ), μ.degree = n →
      MvPowerSeries.coeff μ (bondXi Ω 𝔅 T) ∈ polarAt ζ r (n - (2 * r - 2)) ∧
        (¬ r ∣ T.card / 2 →
          MvPowerSeries.coeff μ (bondXi Ω 𝔅 T) ∈ polarAt ζ r (n - (2 * r - 1))) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro T μ hμ
    by_cases hc : T.card ≤ 1
    · have hreg := coeff_bondXi_mem_regAt_of_card_le_one ζ Ω 𝔅 hc μ
      exact ⟨mem_polarAt_of_mem_regAt hreg _, fun _ ↦ mem_polarAt_of_mem_regAt hreg _⟩
    have h : ∀ (S : Finset Site) (β : Bond →₀ ℕ), β.degree < μ.degree →
        MvPowerSeries.coeff β (bondXi Ω 𝔅 S) ∈ polarAt ζ r (β.degree - (2 * r - 2)) :=
      fun S β hβ ↦ (ih β.degree (hμ ▸ hβ) S β rfl).1
    have hrow := one_sub_mul_coeff_bondXi_mem_polarAt hr T μ h
    rw [hμ] at hrow
    by_cases hdvd : r ∣ T.card / 2
    · refine ⟨?_, fun h' ↦ absurd hdvd h'⟩
      by_cases hlow : n < 2 * r - 1
      · exact mem_polarAt_of_mem_regAt (bondXi_seriesRegBelow hζ Ω 𝔅 T μ (hμ ▸ hlow)) _
      · obtain ⟨j, hj⟩ := hdvd
        have hj0 : 0 < j := by
          rcases Nat.eq_zero_or_pos j with rfl | hj0
          · rw [mul_zero] at hj
            omega
          · exact hj0
        rw [hj] at hrow
        exact polarAt_mono (by omega) (mem_polarAt_succ_of_one_sub_X_pow_mul hζ hj0 hrow)
    · have hmem := mem_polarAt_of_one_sub_X_pow_mul hζ hdvd hrow
      exact ⟨polarAt_mono (by omega) hmem, fun _ ↦ hmem⟩

/-- **(P)** At a primitive `r`-th root of unity `ζ` (`r ≥ 1`), the coefficient of a monomial of
degree `d` of every component of the eigenvector has a pole of order at most `d - (2r - 2)`
(natural subtraction: it is regular for `d ≤ 2r - 2`). -/
theorem bondXi_poleCap {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r) (hr : 0 < r) (Ω : Finset Site)
    (𝔅 : Finset Bond) (T : Finset Site) :
    poleCapBd ζ r (fun n ↦ n - (2 * r - 2)) (bondXi Ω 𝔅 T) :=
  fun μ ↦ (coeff_bondXi_mem_polarAt_aux hζ hr Ω 𝔅 μ.degree T μ rfl).1

/-- **(P), non-resonant states.** If `r ∤ |T|/2`, the coefficient of a monomial of degree `d`
of `ξ_T` has a pole of order at most `d - (2r - 1)` at `ζ`. -/
theorem bondXi_poleCap_of_not_dvd {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r) (hr : 0 < r)
    (Ω : Finset Site) (𝔅 : Finset Bond) {T : Finset Site} (hT : ¬ r ∣ T.card / 2) :
    poleCapBd ζ r (fun n ↦ n - (2 * r - 1)) (bondXi Ω 𝔅 T) :=
  fun μ ↦ (coeff_bondXi_mem_polarAt_aux hζ hr Ω 𝔅 μ.degree T μ rfl).2 hT

/-- `bondXi_poleCap` for a single coefficient. -/
theorem coeff_bondXi_mem_polarAt {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r) (hr : 0 < r)
    (Ω : Finset Site) (𝔅 : Finset Bond) (T : Finset Site) (μ : Bond →₀ ℕ) :
    MvPowerSeries.coeff μ (bondXi Ω 𝔅 T) ∈ polarAt ζ r (μ.degree - (2 * r - 2)) :=
  bondXi_poleCap hζ hr Ω 𝔅 T μ

/-- `bondXi_poleCap_of_not_dvd` for a single coefficient. -/
theorem coeff_bondXi_mem_polarAt_of_not_dvd {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r)
    (hr : 0 < r) (Ω : Finset Site) (𝔅 : Finset Bond) {T : Finset Site}
    (hT : ¬ r ∣ T.card / 2) (μ : Bond →₀ ℕ) :
    MvPowerSeries.coeff μ (bondXi Ω 𝔅 T) ∈ polarAt ζ r (μ.degree - (2 * r - 1)) :=
  bondXi_poleCap_of_not_dvd hζ hr Ω 𝔅 hT μ

/-- The bound for the eigenvalue given by the row of the empty state: the coefficient of a
monomial of degree `d` of `λ` has a pole of order at most `d - (2r - 1)` at `ζ`. (The sharp
bound is `d - (4r - 3)`, see `bondLam_poleCapBd`.) -/
theorem bondLam_poleCap_row {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r) (hr : 0 < r)
    (Ω : Finset Site) (𝔅 : Finset Bond) :
    poleCapBd ζ r (fun n ↦ n - (2 * r - 1)) (bondLam Ω 𝔅) :=
  fun μ ↦ coeff_bondLam_mem_polarAt_of_lt hr μ fun S β _ ↦
    coeff_bondXi_mem_polarAt hζ hr Ω 𝔅 S β

end Ising3D
