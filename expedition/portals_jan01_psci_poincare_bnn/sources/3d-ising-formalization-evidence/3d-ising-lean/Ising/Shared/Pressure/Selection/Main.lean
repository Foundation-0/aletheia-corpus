import Ising.Shared.Pressure.Selection.Width

/-!
# The finite structural selector, stage F8: selection

* `fss_select_abs_le`: a value between the envelopes of level `R` at `T ≥ 0` is within
  `30T/√(2R - 1)` of the pressure (the pressure lies between the envelopes, and the width bound).
* `fss_select` (claim (D)): a function lies between all envelopes on `[0, ∞)` iff it is the
  pressure there (the width bounds tend to `0`).
* `fss_select_deriv` (claim (D)): a function `g = log 2 + ∫₀ g'` whose density `g'` lies between
  `L_R` and `U_R` almost everywhere on `[0, ∞)` for every `R` lies between all envelopes
  (integration), hence is the pressure.
* `fss_detect` (claim (D)): a value at distance `η > 0` from the pressure is excluded by the
  envelopes of every level `R` with `2R - 1 > (30T/η)²`.
-/

open Filter Topology MeasureTheory

namespace Ising3D

/-- A value between the envelopes of level `R ≥ 1` at `T ≥ 0` is within `30T/√(2R - 1)` of the
pressure: `|g(T) - ψ(T)| ≤ B_R(T) - A_R(T) ≤ 30T/√(2R - 1)`. -/
theorem fss_select_abs_le {g : ℝ → ℝ} {R : ℕ} (hR : 1 ≤ R) {T : ℝ} (hT : 0 ≤ T)
    (hg : fss_A R T ≤ g T ∧ g T ≤ fss_B R T) :
    |g T - isoPressure T| ≤ 30 * T / Real.sqrt (2 * R - 1) := by
  obtain ⟨h1, h2⟩ := fss_width_mem hR hT
  have hw := (fss_width hR hT).2
  rw [abs_le]
  constructor <;> linarith [hg.1, hg.2]

/-- **(D) Selection, value form.** A function lies between all envelopes on `[0, ∞)` iff it is
the pressure there. -/
theorem fss_select (g : ℝ → ℝ) :
    (∀ R : ℕ, 1 ≤ R → ∀ K : ℝ, 0 ≤ K → fss_A R K ≤ g K ∧ g K ≤ fss_B R K) ↔
      ∀ K : ℝ, 0 ≤ K → g K = isoPressure K := by
  constructor
  · intro h K hK
    have hle : ∀ n : ℕ,
        |g K - isoPressure K| ≤ 30 * K / Real.sqrt (2 * ((n + 1 : ℕ) : ℝ) - 1) :=
      fun n ↦ fss_select_abs_le (by omega) hK (h (n + 1) (by omega) K hK)
    have h0 : |g K - isoPressure K| ≤ 0 := ge_of_tendsto' (fss_width_tendsto K) hle
    exact sub_eq_zero.1 (abs_nonpos_iff.1 h0)
  · intro h R hR K hK
    rw [h K hK]
    exact fss_width_mem hR hK

/-- **(D) Selection, derivative form.** If `g(K) = log 2 + ∫₀ᴷ g'` with `g'` integrable on
bounded intervals and `L_R ≤ g' ≤ U_R` almost everywhere on `[0, ∞)` for every `R ≥ 1`, then
`g = ψ` on `[0, ∞)`. -/
theorem fss_select_deriv (g g' : ℝ → ℝ)
    (hint : ∀ K : ℝ, 0 ≤ K → IntervalIntegrable g' volume 0 K)
    (hg : ∀ K : ℝ, 0 ≤ K → g K = Real.log 2 + ∫ s in (0 : ℝ)..K, g' s)
    (hbd : ∀ R : ℕ, 1 ≤ R → ∀ᵐ K ∂volume, 0 ≤ K → fss_L R K ≤ g' K ∧ g' K ≤ fss_U R K) :
    ∀ K : ℝ, 0 ≤ K → g K = isoPressure K := by
  refine (fss_select g).1 fun R hR K hK ↦ ?_
  have hae : ∀ᵐ x ∂volume.restrict (Set.Icc 0 K), fss_L R x ≤ g' x ∧ g' x ≤ fss_U R x := by
    filter_upwards [ae_restrict_of_ae (hbd R hR), ae_restrict_mem measurableSet_Icc]
      with x hx hxs
    exact hx hxs.1
  have hL := intervalIntegral.integral_mono_ae_restrict hK
    (fss_env_intervalIntegrable_L hR le_rfl hK) (hint K hK) (hae.mono fun x hx ↦ hx.1)
  have hU := intervalIntegral.integral_mono_ae_restrict hK (hint K hK)
    (fss_env_intervalIntegrable_U hR le_rfl hK) (hae.mono fun x hx ↦ hx.2)
  rw [hg K hK]
  unfold fss_A fss_B
  constructor <;> linarith

/-- **(D) Finite detection.** If `|g(T) - ψ(T)| = η > 0` and `2R - 1 > (30T/η)²`, then `g(T)`
lies outside `[A_R(T), B_R(T)]`. -/
theorem fss_detect (g : ℝ → ℝ) {T η : ℝ} (hT : 0 ≤ T) (hη : 0 < η)
    (hgη : |g T - isoPressure T| = η) {R : ℕ} (hR : 1 ≤ R)
    (hlarge : (30 * T / η) ^ 2 < 2 * R - 1) :
    g T ∉ Set.Icc (fss_A R T) (fss_B R T) := by
  rintro ⟨h1, h2⟩
  have hl : (0 : ℝ) < 2 * R - 1 := by
    have : (1 : ℝ) ≤ R := by exact_mod_cast hR
    linarith
  have habs := fss_select_abs_le hR hT ⟨h1, h2⟩
  rw [hgη] at habs
  have hs : 30 * T / η < Real.sqrt (2 * R - 1) := Real.lt_sqrt_of_sq_lt hlarge
  have hs0 : 0 < Real.sqrt (2 * R - 1) := Real.sqrt_pos.2 hl
  have hlt : 30 * T / Real.sqrt (2 * R - 1) < η := by
    rw [div_lt_iff₀ hs0]
    rw [div_lt_iff₀ hη] at hs
    linarith
  linarith

end Ising3D
