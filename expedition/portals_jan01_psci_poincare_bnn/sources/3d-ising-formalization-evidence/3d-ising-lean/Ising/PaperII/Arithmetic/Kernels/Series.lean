import Ising.Shared.Foundations.Prelude

set_option autoImplicit false

/-!
# Paper II, stage P2W: formal power series as Taylor series (auxiliary)

A formal power series `G ∈ 𝕜⟦X⟧` over a complete normed field is the Taylor series at `c` of a
function `f` when `Σ_n [X^n] G · z^n = f(c + z)` for all `z` near `0`. The lemmas below translate
this into Mathlib's `HasFPowerSeriesAt` (`p2W_fps_iff`), give the Taylor coefficients
(`p2W_fps_coeff`), and state uniqueness (`p2W_fps_unique`) and the vanishing of the odd
coefficients for an even function (`p2W_fps_even`).
-/

open Filter Topology
open scoped PowerSeries

namespace Ising3D

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- `G` is the Taylor series of `f` at `c` in Mathlib's sense if and only if
`Σ_n [X^n] G · z^n = f(c + z)` for all `z` near `0`. -/
theorem p2W_fps_iff (G : 𝕜⟦X⟧) (f : 𝕜 → 𝕜) (c : 𝕜) :
    HasFPowerSeriesAt f
        (FormalMultilinearSeries.ofScalars 𝕜 fun n ↦ PowerSeries.coeff n G) c ↔
      ∀ᶠ z in 𝓝 (0 : 𝕜), HasSum (fun n ↦ PowerSeries.coeff n G * z ^ n) (f (c + z)) := by
  rw [hasFPowerSeriesAt_iff]
  simp only [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, mul_comm]

/-- Two power series with the same sum near `0` are equal. -/
theorem p2W_fps_unique {G H : 𝕜⟦X⟧} {f : 𝕜 → 𝕜}
    (hG : ∀ᶠ z in 𝓝 (0 : 𝕜), HasSum (fun n ↦ PowerSeries.coeff n G * z ^ n) (f z))
    (hH : ∀ᶠ z in 𝓝 (0 : 𝕜), HasSum (fun n ↦ PowerSeries.coeff n H * z ^ n) (f z)) :
    G = H := by
  have h1 := (p2W_fps_iff G f 0).2 (by simpa only [zero_add] using hG)
  have h2 := (p2W_fps_iff H f 0).2 (by simpa only [zero_add] using hH)
  ext n
  have h3 := congrArg (fun p ↦ p.coeff n) (h1.eq_formalMultilinearSeries h2)
  simpa only [FormalMultilinearSeries.coeff_ofScalars] using h3

/-- The coefficients of a Taylor series are `f^{(n)}(c)/n!`. -/
theorem p2W_fps_coeff [CompleteSpace 𝕜] [CharZero 𝕜] {G : 𝕜⟦X⟧} {f : 𝕜 → 𝕜} {c : 𝕜}
    (h : HasFPowerSeriesAt f
      (FormalMultilinearSeries.ofScalars 𝕜 fun n ↦ PowerSeries.coeff n G) c) (n : ℕ) :
    iteratedDeriv n f c / (n.factorial : 𝕜) = PowerSeries.coeff n G := by
  have h1 := h.eq_formalMultilinearSeries h.analyticAt.hasFPowerSeriesAt
  have h3 := congrArg (fun p ↦ p.coeff n) h1
  simp only [FormalMultilinearSeries.coeff_ofScalars] at h3
  exact h3.symm

/-- A power series that represents an even function near `0` has no odd powers. -/
theorem p2W_fps_even [CharZero 𝕜] {G : 𝕜⟦X⟧} {f : 𝕜 → 𝕜}
    (hG : ∀ᶠ z in 𝓝 (0 : 𝕜), HasSum (fun n ↦ PowerSeries.coeff n G * z ^ n) (f z))
    (hf : ∀ᶠ z in 𝓝 (0 : 𝕜), f (-z) = f z) (k : ℕ) (hk : Odd k) :
    PowerSeries.coeff k G = 0 := by
  have hneg : Tendsto (fun z : 𝕜 ↦ -z) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg (G := 𝕜)).tendsto 0
  have h1 : PowerSeries.rescale (-1 : 𝕜) G = G := by
    refine p2W_fps_unique (f := f) ?_ hG
    filter_upwards [hneg.eventually hG, hf] with z h2 h3
    rw [h3] at h2
    refine h2.congr_fun fun n ↦ ?_
    rw [PowerSeries.coeff_rescale, neg_pow z]
    ring
  have h2 := congrArg (PowerSeries.coeff k) h1
  rw [PowerSeries.coeff_rescale, hk.neg_one_pow, neg_one_mul] at h2
  exact self_eq_neg.1 h2.symm

end Ising3D
