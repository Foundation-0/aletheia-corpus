import Ising.Shared.Analyticity.Pressure.LimitPressure
import Ising.Shared.Foundations.BondsDensity
import Ising.Shared.Lattice.Currents.CurrentExpansion

/-!
# Stage H from a uniform zero-free disc

The weakest convenient input for stage H: if the complex-coupling partition functions
`Z_N(β₀ + z)` of a sequence of boxes exhausting the lattice do not vanish on one fixed disc
`|z| < ε`, for all large `N`, then stage-H data exist at `β₀` (`ottLimitData_of_zeroFree`), hence
the pressure is analytic at `β₀` (`ottLimit_analyticAt_isoPressure_of_zeroFree`).

No bound on a logarithm has to be supplied: the trivial bound
`|Z_N(β₀ + z) / Z_N(β₀)| ≤ exp (|z| · #bonds)` (`ottLimitPartitionFn_norm_le`), a holomorphic
logarithm on the disc (`ottLimit_exists_holomorphic_log`, from Mathlib's primitives on discs) and
the Borel–Carathéodory theorem give `|log (Z_N(β₀ + z) / Z_N(β₀))| ≤ 6 ε |Λ_N|` on the disc of
radius `ε / 2`.
-/

open Filter Topology

namespace Ising3D

/-! ### The trivial bound on the complex partition function -/

/-- The bond sum `Σ_{⟨x,y⟩ ⊆ Λ} σ_x σ_y` of the configuration with set of minus spins `S`. -/
noncomputable def ottLimitBondSum (Λ S : Finset Site) : ℝ :=
  ∑ b ∈ bonds Λ, spin S b.1 * spin S (b.1 + unitVec b.2)

/-- The bond sum is bounded by the number of bonds. -/
theorem ottLimit_abs_bondSum_le (Λ S : Finset Site) :
    |ottLimitBondSum Λ S| ≤ (bonds Λ).card := by
  unfold ottLimitBondSum
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp [abs_mul, abs_spin]

/-- On the isotropic zero-field line the complex partition function is
`Σ_S exp (w · bondSum S)`. -/
theorem ottLimitPartitionFn_iso (Λ : Finset Site) (w : ℂ) :
    ottLimitPartitionFn Λ (fun _ ↦ w) 0 =
      ∑ S ∈ Λ.powerset, Complex.exp (w * (ottLimitBondSum Λ S : ℂ)) := by
  unfold ottLimitPartitionFn ottLimitBondSum
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  congr 1
  push_cast
  rw [zero_mul, add_zero, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ ↦ by ring

/-- On the isotropic zero-field line the partition function is `Σ_S exp (β · bondSum S)`. -/
theorem ottLimit_partitionFn_iso (Λ : Finset Site) (β : ℝ) :
    partitionFn Λ (fun _ ↦ β) 0 = ∑ S ∈ Λ.powerset, Real.exp (β * ottLimitBondSum Λ S) := by
  unfold partitionFn boltzmann ottLimitBondSum
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  congr 1
  rw [zero_mul, add_zero, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ ↦ by ring

/-- The trivial bound `|Z_Λ(β₀ + z)| ≤ exp (|z| · #bonds) · Z_Λ(β₀)`. -/
theorem ottLimitPartitionFn_norm_le (Λ : Finset Site) (β₀ : ℝ) (z : ℂ) :
    ‖ottLimitPartitionFn Λ (fun _ ↦ (β₀ : ℂ) + z) 0‖ ≤
      Real.exp (‖z‖ * (bonds Λ).card) * partitionFn Λ (fun _ ↦ β₀) 0 := by
  rw [ottLimitPartitionFn_iso, ottLimit_partitionFn_iso, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun S _ ↦ ?_)
  have hre : (((β₀ : ℂ) + z) * (ottLimitBondSum Λ S : ℂ)).re =
      (β₀ + z.re) * ottLimitBondSum Λ S := by
    rw [Complex.re_mul_ofReal, Complex.add_re, Complex.ofReal_re]
  have h1 : z.re * ottLimitBondSum Λ S ≤ ‖z‖ * (bonds Λ).card :=
    calc z.re * ottLimitBondSum Λ S ≤ |z.re * ottLimitBondSum Λ S| := le_abs_self _
      _ = |z.re| * |ottLimitBondSum Λ S| := abs_mul _ _
      _ ≤ ‖z‖ * (bonds Λ).card :=
        mul_le_mul (Complex.abs_re_le_norm z) (ottLimit_abs_bondSum_le Λ S) (abs_nonneg _)
          (norm_nonneg _)
  rw [Complex.norm_exp, ← Real.exp_add, Real.exp_le_exp, hre]
  linarith

/-! ### Holomorphic logarithms on a disc -/

/-- A zero-free holomorphic function on the disc `|z| < ε` with value `1` at the centre has a
holomorphic logarithm vanishing at the centre. -/
theorem ottLimit_exists_holomorphic_log {f : ℂ → ℂ} {ε : ℝ} (hε : 0 < ε)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 ε))
    (hf0 : ∀ z ∈ Metric.ball (0 : ℂ) ε, f z ≠ 0) (h1 : f 0 = 1) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (Metric.ball 0 ε) ∧ F 0 = 0 ∧
      ∀ z ∈ Metric.ball (0 : ℂ) ε, Complex.exp (F z) = f z := by
  have hopen : IsOpen (Metric.ball (0 : ℂ) ε) := Metric.isOpen_ball
  have hld : DifferentiableOn ℂ (fun z ↦ deriv f z / f z) (Metric.ball 0 ε) :=
    (hf.deriv hopen).div hf hf0
  obtain ⟨F, hF0, hF⟩ := hld.isExactOn_ball.with_val_at 0 0
  have hFd : DifferentiableOn ℂ F (Metric.ball 0 ε) := fun z hz ↦
    (hF z hz).differentiableAt.differentiableWithinAt
  refine ⟨F, hFd, hF0, ?_⟩
  -- `f · exp (-F)` has vanishing derivative on the disc, hence is constant
  set u : ℂ → ℂ := fun z ↦ f z * Complex.exp (-F z) with hu
  have hderiv : ∀ z ∈ Metric.ball (0 : ℂ) ε, HasDerivAt u 0 z := by
    intro z hz
    have hfz : HasDerivAt f (deriv f z) z :=
      (hf.differentiableAt (hopen.mem_nhds hz)).hasDerivAt
    have hexp : HasDerivAt (fun z ↦ Complex.exp (-F z))
        (Complex.exp (-F z) * -(deriv f z / f z)) z := (hF z hz).neg.cexp
    have h := hfz.mul hexp
    convert h using 1
    have := hf0 z hz
    field_simp
    ring
  have hconst : ∀ z ∈ Metric.ball (0 : ℂ) ε, u z = u 0 := fun z hz ↦
    hopen.is_const_of_deriv_eq_zero (convex_ball 0 ε).isPreconnected
      (fun w hw ↦ (hderiv w hw).differentiableAt.differentiableWithinAt)
      (fun w hw ↦ (hderiv w hw).deriv) hz (Metric.mem_ball_self hε)
  intro z hz
  have h := hconst z hz
  simp only [hu, h1, hF0, neg_zero, Complex.exp_zero, mul_one] at h
  calc Complex.exp (F z) = Complex.exp (F z) * (f z * Complex.exp (-F z)) := by rw [h, mul_one]
    _ = f z * (Complex.exp (F z) * Complex.exp (-F z)) := by ring
    _ = f z := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]

/-- Borel–Carathéodory on the half disc: a holomorphic function on `|z| < ε` vanishing at `0`
with real part at most `A > 0` is bounded by `2 A` on `|z| < ε / 2`. -/
theorem ottLimit_norm_le_of_re_le {G : ℂ → ℂ} {ε A : ℝ} (hε : 0 < ε) (hA : 0 < A)
    (hG : DifferentiableOn ℂ G (Metric.ball 0 ε)) (hG0 : G 0 = 0)
    (hre : ∀ z ∈ Metric.ball (0 : ℂ) ε, (G z).re ≤ A) :
    ∀ z ∈ Metric.ball (0 : ℂ) (ε / 2), ‖G z‖ ≤ 2 * A := by
  intro z hz
  have hz' : ‖z‖ < ε / 2 := by simpa using hz
  have hzε : z ∈ Metric.ball (0 : ℂ) ε := by
    rw [mem_ball_zero_iff]
    linarith
  have h := Complex.borelCaratheodory_zero hA hG (fun w hw ↦ hre w hw) hε hzε hG0
  refine h.trans ?_
  rw [div_le_iff₀ (by linarith)]
  have h2 : ‖z‖ ≤ ε - ‖z‖ := by linarith
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

/-! ### Zero-free disc ⇒ stage-H data -/

/-- Finite-volume step: if `Z_Λ(β₀ + z) ≠ 0` on the disc `|z| < ε` and `ε · #bonds ≤ B`, then
`Z_Λ(β₀ + z) / Z_Λ(β₀)` has a holomorphic logarithm on the disc which vanishes at `0` and is
bounded by `2 B` on the disc of radius `ε / 2`. -/
theorem ottLimit_exists_log_of_zeroFree (Λ : Finset Site) {β₀ ε B : ℝ} (hε : 0 < ε) (hB : 0 < B)
    (hΛ : ε * (bonds Λ).card ≤ B)
    (hzero : ∀ z ∈ Metric.ball (0 : ℂ) ε,
      ottLimitPartitionFn Λ (fun _ ↦ (β₀ : ℂ) + z) 0 ≠ 0) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (Metric.ball 0 ε) ∧ G 0 = 0 ∧
      (∀ z ∈ Metric.ball (0 : ℂ) ε, Complex.exp (G z) =
        ottLimitPartitionFn Λ (fun _ ↦ (β₀ : ℂ) + z) 0 /
          ottLimitPartitionFn Λ (fun _ ↦ (β₀ : ℂ)) 0) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) (ε / 2), ‖G z‖ ≤ 2 * B := by
  have hZ0 : 0 < partitionFn Λ (fun _ ↦ β₀) 0 := partitionFn_pos _ _ _
  have h0 : ottLimitPartitionFn Λ (fun _ ↦ (β₀ : ℂ)) 0 = (partitionFn Λ (fun _ ↦ β₀) 0 : ℂ) := by
    have := ottLimitPartitionFn_iso_ofReal Λ β₀ 0
    simpa only [Complex.ofReal_zero, add_zero] using this
  have hne : ottLimitPartitionFn Λ (fun _ ↦ (β₀ : ℂ)) 0 ≠ 0 := by
    rw [h0]
    exact Complex.ofReal_ne_zero.2 hZ0.ne'
  obtain ⟨G, hGd, hG0, hGexp⟩ := ottLimit_exists_holomorphic_log
    (f := fun z ↦ ottLimitPartitionFn Λ (fun _ ↦ (β₀ : ℂ) + z) 0 /
      ottLimitPartitionFn Λ (fun _ ↦ (β₀ : ℂ)) 0) hε
    ((ottLimitPartitionFn_differentiable Λ β₀).div_const _).differentiableOn
    (fun z hz ↦ div_ne_zero (hzero z hz) hne) (by simp only [add_zero]; exact div_self hne)
  refine ⟨G, hGd, hG0, hGexp, ottLimit_norm_le_of_re_le hε hB hGd hG0 fun z hz ↦ ?_⟩
  have hz' : ‖z‖ < ε := by simpa using hz
  have h1 : Real.exp (G z).re ≤ Real.exp (‖z‖ * (bonds Λ).card) := by
    rw [← Complex.norm_exp, hGexp z hz, h0, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hZ0.le, div_le_iff₀ hZ0]
    exact ottLimitPartitionFn_norm_le Λ β₀ z
  have h2 : ‖z‖ * (bonds Λ).card ≤ ε * (bonds Λ).card :=
    mul_le_mul_of_nonneg_right hz'.le (Nat.cast_nonneg _)
  exact (Real.exp_le_exp.1 h1).trans (h2.trans hΛ)

/-- **Stage-H data from a uniform zero-free disc.** If, along boxes `L N` with all sides tending
to infinity, the complex-coupling partition functions `Z_N(β₀ + z)` do not vanish on the disc
`|z| < ε` for all large `N`, then stage-H data exist at `β₀`. -/
theorem ottLimitData_of_zeroFree {β₀ ε : ℝ} (hε : 0 < ε) {L : ℕ → Fin 3 → ℕ}
    (hL : Tendsto L atTop atTop)
    (hzero : ∀ᶠ N in atTop, ∀ z ∈ Metric.ball (0 : ℂ) ε,
      ottLimitPartitionFn (box (L N)) (fun _ ↦ (β₀ : ℂ) + z) 0 ≠ 0) :
    OttLimitData β₀ := by
  have key : ∀ N : ℕ, ∃ G : ℂ → ℂ,
      ((0 : ℝ) < ((L N 0 * L N 1 * L N 2 : ℕ) : ℝ) ∧ ∀ z ∈ Metric.ball (0 : ℂ) ε,
        ottLimitPartitionFn (box (L N)) (fun _ ↦ (β₀ : ℂ) + z) 0 ≠ 0) →
      DifferentiableOn ℂ G (Metric.ball 0 ε) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) ε, Complex.exp (G z) =
        ottLimitPartitionFn (box (L N)) (fun _ ↦ (β₀ : ℂ) + z) 0 /
          ottLimitPartitionFn (box (L N)) (fun _ ↦ (β₀ : ℂ)) 0) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) (ε / 2),
        ‖G z‖ ≤ 6 * ε * ((L N 0 * L N 1 * L N 2 : ℕ) : ℝ) := by
    intro N
    by_cases h : (0 : ℝ) < ((L N 0 * L N 1 * L N 2 : ℕ) : ℝ) ∧ ∀ z ∈ Metric.ball (0 : ℂ) ε,
        ottLimitPartitionFn (box (L N)) (fun _ ↦ (β₀ : ℂ) + z) 0 ≠ 0
    · have hcard : ε * ((bonds (box (L N))).card : ℝ) ≤
          3 * ε * ((L N 0 * L N 1 * L N 2 : ℕ) : ℝ) := by
        have hc : ((bonds (box (L N))).card : ℝ) ≤ ((3 * (L N 0 * L N 1 * L N 2) : ℕ) : ℝ) :=
          Nat.cast_le.2 (card_bonds_box_le_three_mul (L N))
        rw [Nat.cast_mul, Nat.cast_ofNat] at hc
        calc ε * ((bonds (box (L N))).card : ℝ)
            ≤ ε * (3 * ((L N 0 * L N 1 * L N 2 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hc hε.le
          _ = 3 * ε * ((L N 0 * L N 1 * L N 2 : ℕ) : ℝ) := by ring
      obtain ⟨G, hGd, -, hGexp, hGb⟩ := ottLimit_exists_log_of_zeroFree (box (L N)) hε
        (mul_pos (mul_pos three_pos hε) h.1) hcard h.2
      refine ⟨G, fun _ ↦ ⟨hGd, hGexp, fun z hz ↦ (hGb z hz).trans_eq (by ring)⟩⟩
    · exact ⟨0, fun h' ↦ absurd h' h⟩
  choose G hG using key
  have hsub : Metric.ball (0 : ℂ) (ε / 2) ⊆ Metric.ball 0 ε :=
    Metric.ball_subset_ball (by linarith)
  have hgood := (ottLimit_eventually_volume_pos hL).and hzero
  refine ottLimitData_of_partitionFn_log (M₀ := 6 * ε) (half_pos hε) hL G ?_ ?_ ?_
  · filter_upwards [hgood] with N hN using (hG N hN).1.mono hsub
  · filter_upwards [hgood] with N hN using (hG N hN).2.2
  · filter_upwards [hgood] with N hN z hz using (hG N hN).2.1 z (hsub hz)

/-- **Stage H, zero-free form.** If the complex-coupling partition functions of a sequence of
boxes with all sides tending to infinity are eventually zero-free on one disc `|z| < ε` around
`β₀`, then the isotropic pressure is real-analytic at `β₀`. -/
theorem ottLimit_analyticAt_isoPressure_of_zeroFree {β₀ ε : ℝ} (hε : 0 < ε)
    {L : ℕ → Fin 3 → ℕ} (hL : Tendsto L atTop atTop)
    (hzero : ∀ᶠ N in atTop, ∀ z ∈ Metric.ball (0 : ℂ) ε,
      ottLimitPartitionFn (box (L N)) (fun _ ↦ (β₀ : ℂ) + z) 0 ≠ 0) :
    AnalyticAt ℝ isoPressure β₀ :=
  ottLimit_analyticAt_isoPressure (ottLimitData_of_zeroFree hε hL hzero)

end Ising3D
