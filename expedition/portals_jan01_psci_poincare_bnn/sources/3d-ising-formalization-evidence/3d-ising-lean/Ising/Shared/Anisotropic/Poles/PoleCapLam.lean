import Ising.Shared.Strips.Bonds.BondVariational
import Ising.Shared.Anisotropic.Poles.PoleCapEigen

/-!
# The pole-order cap for the eigenvalue of a per-bond strip

Let `ζ` be a primitive `r`-th root of unity and `(λ, ξ)` the formal eigenpair of the strip
`(Ω, 𝔅)` with one variable per bond. The coefficient of a monomial of degree `d` of `λ` and of
`log λ` has a pole of order at most `d - (4r - 3)` at `ζ`:
regular for `d < 4r - 2`, at most simple at `d = 4r - 2`, of order at most `2l + 1` at
`d = 4r - 2 + 2l` (`bondLam_poleCap`, `bondLogLam_poleCap`, `bondLogLam_poleCap_of_degree`).

Proof, by induction on `D = |μ|`: truncate the eigenvector below degree `ν = ⌈D/2⌉`,
`ξ = a + b`. The variational identity gives `λ N = M + E` with `N = ⟨a, a⟩ = 1 + O(w)`,
`M = ⟨a, T a⟩` and `E = λ ⟨b, b⟩ - ⟨b, T b⟩ = O(w^{2ν})`. The coefficients of `a` have degree
`< ν` and the pole orders of `bondXi_poleCap`, which bounds the coefficients of `N` and `M`; the
coefficient of `E` at degree `2ν` is `Σ_T q^{|T|/2} (1 - q^{|T|/2}) ((ξ_T)_ν)²`, where the factor
`1 - q^{|T|/2}` removes one order for the resonant states and the non-resonant states have the
better bound `bondXi_poleCap_of_not_dvd`. The bounds `d ↦ d - t` are stable under `log`.
-/

open Finset

namespace Ising3D

/-! ### The truncated eigenvector and the variational identity -/

/-- The eigenvector truncated below degree `ν`: the part of `ξ_T` of degree `< ν`. -/
noncomputable def bondXiTrunc (Ω : Finset Site) (𝔅 : Finset Bond) (ν : ℕ) (T : Finset Site) :
    BondSeries :=
  fun μ ↦ if μ.degree < ν then MvPowerSeries.coeff μ (bondXi Ω 𝔅 T) else 0

/-- The coefficients of the truncated eigenvector. -/
theorem coeff_bondXiTrunc (Ω : Finset Site) (𝔅 : Finset Bond) (ν : ℕ) (T : Finset Site)
    (μ : Bond →₀ ℕ) :
    MvPowerSeries.coeff μ (bondXiTrunc Ω 𝔅 ν T) =
      if μ.degree < ν then MvPowerSeries.coeff μ (bondXi Ω 𝔅 T) else 0 :=
  rfl

/-- `⟨a, a⟩ = 1 + O(w)` for the truncation `a` of the eigenvector below a degree `ν > 0`. -/
theorem constantCoeff_bondPair_bondXiTrunc (Ω : Finset Site) (𝔅 : Finset Bond) {ν : ℕ}
    (hν : 0 < ν) :
    MvPowerSeries.constantCoeff
      (bondPair Ω (bondXiTrunc Ω 𝔅 ν) (bondXiTrunc Ω 𝔅 ν)) = 1 := by
  have ha0 : ∀ T, MvPowerSeries.constantCoeff (bondXiTrunc Ω 𝔅 ν T) =
      MvPowerSeries.constantCoeff (bondXi Ω 𝔅 T) := by
    intro T
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_bondXiTrunc]
    simp [hν]
  rw [bondPair, map_sum, Finset.sum_eq_single ∅]
  · simp [ha0, bondXi_empty]
  · intro T _ hT
    rw [map_mul, ha0, constantCoeff_bondXi Ω 𝔅 hT, mul_zero]
  · exact fun h' ↦ absurd (empty_mem_evenStates Ω) h'

/-- The variational identity for the truncation `a` of the eigenvector below degree `ν`
(`b = ξ - a`): `λ ⟨a, a⟩ = ⟨a, T a⟩ + E`, where `E = λ ⟨b, b⟩ - ⟨b, T b⟩` vanishes below degree
`2ν` and has the coefficients `Σ_T q^{|T|/2} (1 - q^{|T|/2}) Σ_{|α| = |β| = ν} ξ_T[α] ξ_T[β]` at
degree `2ν`. (No regularity hypothesis; compare `exists_bondLam_mul_eq_add`.) -/
theorem exists_bondLam_mul_bondXiTrunc_eq_add (Ω : Finset Site) (𝔅 : Finset Bond) (ν : ℕ) :
    ∃ E : BondSeries,
      bondLam Ω 𝔅 * bondPair Ω (bondXiTrunc Ω 𝔅 ν) (bondXiTrunc Ω 𝔅 ν) =
        bondPair Ω (bondXiTrunc Ω 𝔅 ν) (bondApply Ω 𝔅 (bondXiTrunc Ω 𝔅 ν)) + E ∧
      (∀ μ : Bond →₀ ℕ, μ.degree < 2 * ν → MvPowerSeries.coeff μ E = 0) ∧
      ∀ μ : Bond →₀ ℕ, μ.degree = 2 * ν → MvPowerSeries.coeff μ E =
        ∑ T ∈ evenStates Ω, (RatFunc.X : RatFunc ℚ) ^ (T.card / 2) *
          (1 - (RatFunc.X : RatFunc ℚ) ^ (T.card / 2)) *
            ∑ p ∈ (antidiagonal μ).filter (fun p ↦ p.1.degree = ν),
              MvPowerSeries.coeff p.1 (bondXi Ω 𝔅 T) *
                MvPowerSeries.coeff p.2 (bondXi Ω 𝔅 T) := by
  classical
  set a : Finset Site → BondSeries := bondXiTrunc Ω 𝔅 ν with ha_def
  have ha : ∀ T μ, MvPowerSeries.coeff μ (a T) =
      if μ.degree < ν then MvPowerSeries.coeff μ (bondXi Ω 𝔅 T) else 0 := fun _ _ ↦ rfl
  let b : Finset Site → BondSeries := fun T ↦ bondXi Ω 𝔅 T - a T
  have hab : ∀ S ∈ evenStates Ω, bondXi Ω 𝔅 S = a S + b S := fun S _ ↦ by simp [b]
  have hb0 : ∀ T, ∀ μ : Bond →₀ ℕ, μ.degree < ν → MvPowerSeries.coeff μ (b T) = 0 := by
    intro T μ hμ
    simp only [b, map_sub, ha, hμ, ↓reduceIte, sub_self]
  have hbξ : ∀ T, ∀ μ : Bond →₀ ℕ, ν ≤ μ.degree →
      MvPowerSeries.coeff μ (b T) = MvPowerSeries.coeff μ (bondXi Ω 𝔅 T) := by
    intro T μ hμ
    simp only [b, map_sub, ha, not_lt.mpr hμ, ↓reduceIte, sub_zero]
  have hTb0 : ∀ T, ∀ μ : Bond →₀ ℕ, μ.degree < ν →
      MvPowerSeries.coeff μ (bondApply Ω 𝔅 b T) = 0 := by
    intro T μ hμ
    rw [bondApply, map_sum]
    exact Finset.sum_eq_zero fun S _ ↦ coeff_mul_eq_zero_of_degree_lt_add (m := 0)
      (fun _ h0 ↦ absurd h0 (Nat.not_lt_zero _)) (hb0 S) (by omega)
  have hTb : ∀ T ∈ evenStates Ω, ∀ μ : Bond →₀ ℕ, μ.degree = ν →
      MvPowerSeries.coeff μ (bondApply Ω 𝔅 b T) =
        (RatFunc.X : RatFunc ℚ) ^ (T.card / 2) * MvPowerSeries.coeff μ (bondXi Ω 𝔅 T) := by
    intro T hT μ hμ
    rw [bondApply, map_sum, Finset.sum_eq_single T]
    · rw [coeff_mul_eq_constantCoeff_mul_of_degree_eq (hb0 T) hμ, bondKernel, map_mul,
        constantCoeff_bondSource, MvPowerSeries.constantCoeff_C, symmDiff_self, hbξ T μ hμ.ge]
      simp
    · intro S _ hST
      rw [coeff_mul_eq_constantCoeff_mul_of_degree_eq (hb0 S) hμ, bondKernel, map_mul,
        constantCoeff_bondSource]
      have hne : symmDiff S T ≠ ∅ := fun h' ↦ hST (symmDiff_eq_bot.mp h')
      simp only [hne, ↓reduceIte, zero_mul]
    · exact fun hT' ↦ absurd hT hT'
  have hbb : ∀ μ : Bond →₀ ℕ, μ.degree < 2 * ν →
      MvPowerSeries.coeff μ (bondPair Ω b b) = 0 := by
    intro μ hμ
    rw [bondPair, map_sum]
    refine Finset.sum_eq_zero fun T _ ↦
      coeff_mul_eq_zero_of_degree_lt_add (m := ν) (n := ν) ?_ (hb0 T) (by omega)
    intro α hα
    rw [MvPowerSeries.coeff_C_mul, hb0 T α hα, mul_zero]
  have hbTb : ∀ μ : Bond →₀ ℕ, μ.degree < 2 * ν →
      MvPowerSeries.coeff μ (bondPair Ω b (bondApply Ω 𝔅 b)) = 0 := by
    intro μ hμ
    rw [bondPair, map_sum]
    refine Finset.sum_eq_zero fun T _ ↦
      coeff_mul_eq_zero_of_degree_lt_add (m := ν) (n := ν) ?_ (hTb0 T) (by omega)
    intro α hα
    rw [MvPowerSeries.coeff_C_mul, hb0 T α hα, mul_zero]
  refine ⟨bondLam Ω 𝔅 * bondPair Ω b b - bondPair Ω b (bondApply Ω 𝔅 b),
    bondPair_variational (isBondEigenpair_bond Ω 𝔅) a b hab, ?_, ?_⟩
  · intro μ hμ
    rw [map_sub, coeff_mul_eq_zero_of_degree_lt_add (m := 0) (n := 2 * ν)
      (fun _ h0 ↦ absurd h0 (Nat.not_lt_zero _)) hbb (by omega), hbTb μ hμ, sub_zero]
  · intro μ hμ
    rw [map_sub, coeff_mul_eq_constantCoeff_mul_of_degree_eq hbb hμ, constantCoeff_bondLam,
      one_mul, bondPair, bondPair, map_sum, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    rw [mul_assoc, MvPowerSeries.coeff_C_mul, mul_assoc, MvPowerSeries.coeff_C_mul,
      coeff_mul_eq_sum_filter_degree_eq (hb0 T) (hb0 T) hμ,
      coeff_mul_eq_sum_filter_degree_eq (hb0 T) (hTb0 T) hμ, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp1 : p.1.degree = ν := (Finset.mem_filter.mp hp).2
    have hp2 : p.2.degree = ν := by
      have hpa := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hp).1
      have hdeg : p.1.degree + p.2.degree = μ.degree := by rw [← hpa, map_add]
      omega
    rw [hbξ T p.1 hp1.ge, hbξ T p.2 hp2.ge, hTb T hT p.2 hp2]
    ring

/-! ### Pole orders of the three terms of the variational identity -/

section Cap

variable {ζ : ℂ} {r : ℕ}

/-- The transfer kernel satisfies every pole-order bound: its coefficients are regular. -/
theorem bondKernel_poleCapBd (ζ : ℂ) (r : ℕ) (𝔅 : Finset Bond) (S' S : Finset Site)
    (φ : ℕ → ℕ) : poleCapBd ζ r φ (bondKernel 𝔅 S' S) :=
  poleCapBd_of_seriesRegAt
    (fun μ ↦ seriesRegBelow_bondKernel ζ (μ.degree + 1) 𝔅 S' S μ (Nat.lt_succ_self _)) φ

/-- The truncation below degree `ν` of the eigenvector: the coefficients of degree `n` have pole
order at most `min n (ν - 1) - (2r - 2)`. -/
theorem bondXiTrunc_poleCapBd (hζ : IsPrimitiveRoot ζ r) (hr : 0 < r) (Ω : Finset Site)
    (𝔅 : Finset Bond) (ν : ℕ) (T : Finset Site) :
    poleCapBd ζ r (fun n ↦ min n (ν - 1) - (2 * r - 2)) (bondXiTrunc Ω 𝔅 ν T) := by
  intro μ
  change _ ∈ polarAt ζ r (min μ.degree (ν - 1) - (2 * r - 2))
  rw [coeff_bondXiTrunc]
  split_ifs with h
  · exact polarAt_mono (by omega) (coeff_bondXi_mem_polarAt hζ hr Ω 𝔅 T μ)
  · exact zero_mem _

/-- The image under the transfer operator of the truncated eigenvector satisfies the same bound
as the truncated eigenvector. -/
theorem bondApply_bondXiTrunc_poleCapBd (hζ : IsPrimitiveRoot ζ r) (hr : 0 < r)
    (Ω : Finset Site) (𝔅 : Finset Bond) (ν : ℕ) (T : Finset Site) :
    poleCapBd ζ r (fun n ↦ min n (ν - 1) - (2 * r - 2))
      (bondApply Ω 𝔅 (bondXiTrunc Ω 𝔅 ν) T) :=
  poleCapBd_sum _ _ fun S _ ↦ poleCapBd_mul (bondKernel_poleCapBd ζ r 𝔅 T S fun _ ↦ 0)
    (bondXiTrunc_poleCapBd hζ hr Ω 𝔅 ν S) fun x y ↦ by omega

/-- The bound function for `⟨a, a⟩` and `⟨a, T a⟩`, `a` the truncation of the eigenvector below
degree `ν`: a product of two coefficients of `a` of total degree `n`. -/
def poleCapPairBd (r ν n : ℕ) : ℕ :=
  max (min n (2 * ν - 2) - 2 * (2 * r - 2)) (min n (ν - 1) - (2 * r - 2))

/-- Pole orders of the coefficients of `⟨a, u⟩` for `a` the truncation of the eigenvector below
degree `ν` and `u` with the same bound as `a`. -/
theorem bondPair_bondXiTrunc_poleCapBd_of (hζ : IsPrimitiveRoot ζ r) (hr : 0 < r)
    (Ω : Finset Site) (𝔅 : Finset Bond) (ν : ℕ) {u : Finset Site → BondSeries}
    (hu : ∀ T, poleCapBd ζ r (fun n ↦ min n (ν - 1) - (2 * r - 2)) (u T)) :
    poleCapBd ζ r (poleCapPairBd r ν) (bondPair Ω (bondXiTrunc Ω 𝔅 ν) u) :=
  poleCapBd_sum _ _ fun T _ ↦ poleCapBd_mul
    (poleCapBd_mul (χ := fun n ↦ min n (ν - 1) - (2 * r - 2))
      (poleCapBd_C (Subring.pow_mem _ (X_mem_regAt ζ) _) fun _ ↦ 0)
      (bondXiTrunc_poleCapBd hζ hr Ω 𝔅 ν T) fun x y ↦ by omega)
    (hu T) fun x y ↦ by
      simp only [poleCapPairBd]
      omega

/-- Pole orders of the coefficients of `N = ⟨a, a⟩`. -/
theorem bondPair_bondXiTrunc_poleCapBd (hζ : IsPrimitiveRoot ζ r) (hr : 0 < r)
    (Ω : Finset Site) (𝔅 : Finset Bond) (ν : ℕ) :
    poleCapBd ζ r (poleCapPairBd r ν)
      (bondPair Ω (bondXiTrunc Ω 𝔅 ν) (bondXiTrunc Ω 𝔅 ν)) :=
  bondPair_bondXiTrunc_poleCapBd_of hζ hr Ω 𝔅 ν (bondXiTrunc_poleCapBd hζ hr Ω 𝔅 ν)

/-- Pole orders of the coefficients of `M = ⟨a, T a⟩`. -/
theorem bondPair_bondApply_bondXiTrunc_poleCapBd (hζ : IsPrimitiveRoot ζ r) (hr : 0 < r)
    (Ω : Finset Site) (𝔅 : Finset Bond) (ν : ℕ) :
    poleCapBd ζ r (poleCapPairBd r ν)
      (bondPair Ω (bondXiTrunc Ω 𝔅 ν) (bondApply Ω 𝔅 (bondXiTrunc Ω 𝔅 ν))) :=
  bondPair_bondXiTrunc_poleCapBd_of hζ hr Ω 𝔅 ν (bondApply_bondXiTrunc_poleCapBd hζ hr Ω 𝔅 ν)

/-- The leading coefficient of `E` at degree `2ν` has pole order at most `2ν - (4r - 3)`: for a
resonant state (or `T = ∅`) the factor `1 - q^{|T|/2}` removes one order from the product of two
coefficients of `ξ_T` of degree `ν`; for a non-resonant state both coefficients have the better
bound `ν - (2r - 1)`. -/
theorem bondPolarSum_mem_polarAt (hζ : IsPrimitiveRoot ζ r) (hr : 0 < r) (Ω : Finset Site)
    (𝔅 : Finset Bond) {ν : ℕ} {μ : Bond →₀ ℕ} (hμ : μ.degree = 2 * ν) :
    ∑ T ∈ evenStates Ω, (RatFunc.X : RatFunc ℚ) ^ (T.card / 2) *
        (1 - (RatFunc.X : RatFunc ℚ) ^ (T.card / 2)) *
          ∑ p ∈ (antidiagonal μ).filter (fun p ↦ p.1.degree = ν),
            MvPowerSeries.coeff p.1 (bondXi Ω 𝔅 T) * MvPowerSeries.coeff p.2 (bondXi Ω 𝔅 T) ∈
      polarAt ζ r (2 * ν - (4 * r - 3)) := by
  have hdeg : ∀ p ∈ (antidiagonal μ).filter (fun p ↦ p.1.degree = ν),
      p.1.degree = ν ∧ p.2.degree = ν := fun p hp ↦ by
    rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have h := congrArg Finsupp.degree hp.1
    rw [map_add] at h
    omega
  refine sum_mem fun T _ ↦ ?_
  rw [mul_assoc]
  refine regAt_mul_mem_polarAt (Subring.pow_mem _ (X_mem_regAt ζ) _) ?_
  by_cases hdvd : r ∣ T.card / 2
  · refine one_sub_X_pow_mul_mem_polarAt hdvd (sum_mem fun p hp ↦ ?_)
    obtain ⟨h1, h2⟩ := hdeg p hp
    exact mul_mem_polarAt_of_le (coeff_bondXi_mem_polarAt hζ hr Ω 𝔅 T p.1)
      (coeff_bondXi_mem_polarAt hζ hr Ω 𝔅 T p.2) (by omega)
  · refine regAt_mul_mem_polarAt (one_sub_X_pow_mem_regAt ζ _) (sum_mem fun p hp ↦ ?_)
    obtain ⟨h1, h2⟩ := hdeg p hp
    exact mul_mem_polarAt_of_le (coeff_bondXi_mem_polarAt_of_not_dvd hζ hr Ω 𝔅 hdvd p.1)
      (coeff_bondXi_mem_polarAt_of_not_dvd hζ hr Ω 𝔅 hdvd p.2) (by omega)

/-! ### The cap -/

/-- **(L)** At a primitive `r`-th root of unity `ζ` (`r ≥ 1`), the coefficient of a monomial of
degree `d` of the eigenvalue has a pole of order at most `d - (4r - 3)`. -/
theorem bondLam_poleCapBd (hζ : IsPrimitiveRoot ζ r) (hr : 0 < r) (Ω : Finset Site)
    (𝔅 : Finset Bond) : poleCapBd ζ r (fun n ↦ n - (4 * r - 3)) (bondLam Ω 𝔅) := by
  suffices H : ∀ n, ∀ μ : Bond →₀ ℕ, μ.degree = n →
      MvPowerSeries.coeff μ (bondLam Ω 𝔅) ∈ polarAt ζ r (n - (4 * r - 3)) from
    fun μ ↦ H _ μ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro μ hμ
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [(Finsupp.degree_eq_zero_iff _).mp hμ, MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
        constantCoeff_bondLam]
      exact mem_polarAt_of_mem_regAt (Subring.one_mem _) _
    obtain ⟨ν, hν1, hν2⟩ : ∃ ν, 2 * ν ≤ n + 1 ∧ n ≤ 2 * ν := ⟨(n + 1) / 2, by omega, by omega⟩
    have hν0 : 0 < ν := by omega
    obtain ⟨E, hNME, hE0, hE⟩ := exists_bondLam_mul_bondXiTrunc_eq_add Ω 𝔅 ν
    refine coeff_mem_polarAt_of_mul_eq hNME (constantCoeff_bondPair_bondXiTrunc Ω 𝔅 hν0) μ
      (φ := fun m ↦ m - (4 * r - 3)) (ψ := poleCapPairBd r ν)
      (fun α hα ↦ ih _ (hμ ▸ hα) α rfl) (bondPair_bondXiTrunc_poleCapBd hζ hr Ω 𝔅 ν) ?_ ?_
    · rw [map_add]
      refine add_mem (polarAt_mono ?_
        (bondPair_bondApply_bondXiTrunc_poleCapBd hζ hr Ω 𝔅 ν μ)) ?_
      · rw [hμ]
        simp only [poleCapPairBd]
        omega
      · rcases Nat.lt_or_ge n (2 * ν) with hlt | hge
        · rw [hE0 μ (hμ ▸ hlt)]
          exact zero_mem _
        · have hn2 : n = 2 * ν := le_antisymm hν2 hge
          rw [hE μ (hμ.trans hn2), hn2]
          exact bondPolarSum_mem_polarAt hζ hr Ω 𝔅 (hμ.trans hn2)
    · intro x y hxy hx
      simp only [poleCapPairBd]
      omega

/-- At a primitive `r`-th root of unity `ζ` (`r ≥ 1`), the coefficient of a monomial of degree
`d` of `log λ` has a pole of order at most `d - (4r - 3)`. -/
theorem bondLogLam_poleCapBd (hζ : IsPrimitiveRoot ζ r) (hr : 0 < r) (Ω : Finset Site)
    (𝔅 : Finset Bond) : poleCapBd ζ r (fun n ↦ n - (4 * r - 3)) (bondLogLam Ω 𝔅) :=
  poleCapBd_log (constantCoeff_bondLam Ω 𝔅) (bondLam_poleCapBd hζ hr Ω 𝔅)

/-- For `r = 0` the function `1 - q^r` is `0`, so the cap statements are trivial. -/
theorem one_sub_X_pow_zero_pow_mul_mem_regAt (z : ℂ) (k : ℕ) (f : RatFunc ℚ) :
    (1 - (RatFunc.X : RatFunc ℚ) ^ 0) ^ (k + 3 - 4 * 0) * f ∈ regAt z := by
  rw [pow_zero, sub_self, zero_pow (by omega), zero_mul]
  exact Subring.zero_mem _

/-- **The pole-order cap for the eigenvalue of a per-bond strip.** For a primitive `r`-th root
of unity `ζ` and a monomial `w^μ` of degree `d`, the function `(1 - q^r)^(d + 3 - 4r) [w^μ] λ`
is regular at `ζ` (natural subtraction: the exponent is `0` for `d < 4r - 2`, `1` for
`d = 4r - 2` and `2l + 1` for `d = 4r - 2 + 2l`). -/
theorem bondLam_poleCap (hζ : IsPrimitiveRoot ζ r) (Ω : Finset Site) (𝔅 : Finset Bond)
    (μ : Bond →₀ ℕ) :
    (1 - (RatFunc.X : RatFunc ℚ) ^ r) ^ (μ.degree + 3 - 4 * r) *
      MvPowerSeries.coeff μ (bondLam Ω 𝔅) ∈ regAt ζ := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact one_sub_X_pow_zero_pow_mul_mem_regAt ζ _ _
  · have h : MvPowerSeries.coeff μ (bondLam Ω 𝔅) ∈ polarAt ζ r (μ.degree - (4 * r - 3)) :=
      bondLam_poleCapBd hζ hr Ω 𝔅 μ
    rwa [mem_polarAt_iff, show μ.degree - (4 * r - 3) = μ.degree + 3 - 4 * r by omega] at h

/-- **The pole-order cap for `log λ` of a per-bond strip** (the per-bond half of the top-pole
cap). For a primitive `r`-th root of unity `ζ` and a monomial `w^μ` of degree `d`, the function
`(1 - q^r)^(d + 3 - 4r) [w^μ] log λ` is regular at `ζ` (natural subtraction: the exponent is
`0` for `d < 4r - 2`, `1` for `d = 4r - 2` and `2l + 1` for `d = 4r - 2 + 2l`). -/
theorem bondLogLam_poleCap (hζ : IsPrimitiveRoot ζ r) (Ω : Finset Site) (𝔅 : Finset Bond)
    (μ : Bond →₀ ℕ) :
    (1 - (RatFunc.X : RatFunc ℚ) ^ r) ^ (μ.degree + 3 - 4 * r) *
      MvPowerSeries.coeff μ (bondLogLam Ω 𝔅) ∈ regAt ζ := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact one_sub_X_pow_zero_pow_mul_mem_regAt ζ _ _
  · have h : MvPowerSeries.coeff μ (bondLogLam Ω 𝔅) ∈ polarAt ζ r (μ.degree - (4 * r - 3)) :=
      bondLogLam_poleCapBd hζ hr Ω 𝔅 μ
    rwa [mem_polarAt_iff, show μ.degree - (4 * r - 3) = μ.degree + 3 - 4 * r by omega] at h

/-- The cap at degree `4r - 2 + 2l`: `(1 - q^r)^(2l + 1) [w^μ] log λ` is regular at `ζ`. -/
theorem bondLogLam_poleCap_of_degree (hζ : IsPrimitiveRoot ζ r) (Ω : Finset Site)
    (𝔅 : Finset Bond) {μ : Bond →₀ ℕ} {l : ℕ} (hμ : μ.degree + 2 = 4 * r + 2 * l) :
    (1 - (RatFunc.X : RatFunc ℚ) ^ r) ^ (2 * l + 1) *
      MvPowerSeries.coeff μ (bondLogLam Ω 𝔅) ∈ regAt ζ := by
  have h := bondLogLam_poleCap hζ Ω 𝔅 μ
  rwa [show μ.degree + 3 - 4 * r = 2 * l + 1 by omega] at h

/-- The cap for the eigenvalue at degree `4r - 2 + 2l`. -/
theorem bondLam_poleCap_of_degree (hζ : IsPrimitiveRoot ζ r) (Ω : Finset Site)
    (𝔅 : Finset Bond) {μ : Bond →₀ ℕ} {l : ℕ} (hμ : μ.degree + 2 = 4 * r + 2 * l) :
    (1 - (RatFunc.X : RatFunc ℚ) ^ r) ^ (2 * l + 1) *
      MvPowerSeries.coeff μ (bondLam Ω 𝔅) ∈ regAt ζ := by
  have h := bondLam_poleCap hζ Ω 𝔅 μ
  rwa [show μ.degree + 3 - 4 * r = 2 * l + 1 by omega] at h

/-! ### Glue: integer combinations and the multiplicity of the pole -/

/-- **The top-pole cap for integer combinations of per-bond coefficients.** Let `ζ` be a
primitive `r`-th root of unity, `r ≥ 1`. If the rational function `R` is a finite integer
combination of coefficients of `log λ` of per-bond strips at monomials of degree
`4r - 2 + 2l`, then `ζ` is a root of multiplicity at most `2l + 1` of the reduced denominator
of `R`. -/
theorem rootMultiplicity_int_sum_coeff_bondLogLam_le (hζ : IsPrimitiveRoot ζ r) (hr : 0 < r)
    (l : ℕ) {ι : Type*} (s : Finset ι) (c : ι → ℤ) (Ω : ι → Finset Site)
    (𝔅 : ι → Finset Bond) (μ : ι → Bond →₀ ℕ)
    (hμ : ∀ i ∈ s, (μ i).degree + 2 = 4 * r + 2 * l) {R : RatFunc ℚ}
    (hR : R = ∑ i ∈ s, (c i : RatFunc ℚ) *
      MvPowerSeries.coeff (μ i) (bondLogLam (Ω i) (𝔅 i))) :
    (R.denom.map (algebraMap ℚ ℂ)).rootMultiplicity ζ ≤ 2 * l + 1 := by
  refine polarAt_rootMultiplicity_le hζ hr ?_
  rw [hR]
  exact one_sub_X_pow_pow_mul_int_sum_mem_regAt s c _ fun i hi ↦
    bondLogLam_poleCap_of_degree hζ (Ω i) (𝔅 i) (hμ i hi)

end Cap

end Ising3D
