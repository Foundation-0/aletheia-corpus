import Ising.Shared.LowTemperature.Analysis.AnalyticObstruction
import Ising.Shared.LowTemperature.Expansion.NonHolonomicity
import Ising.Shared.LowTemperature.Extensions.Comb

/-! # Analytic limit and thermodynamic functions at low temperature -/

set_option autoImplicit false

noncomputable section

open Filter Topology

namespace Ising3D

/-- **Theorem 3.1, analytic part.**
The holomorphic logarithms vanish at the origin and converge locally uniformly after
division by volume. Their limit sums the formal series, gives the physical pressure
for both couplings above six and satisfies neither transverse differential equation. -/
theorem low_temperature_analytic_limit :
    (∀ L : ℕ, AnalyticOnNhd ℂ (lowTX_ell L) (lowTA_polydisc lowTA_rho) ∧
      lowTX_ell L (0, 0) = 0 ∧
      (∀ x ∈ lowTA_polydisc lowTA_rho, HasSum (fun e : Fin 2 →₀ ℕ ↦
        ((MvPowerSeries.coeff e (lowT_logXi L) : ℚ) : ℂ) * x.1 ^ e 0 * x.2 ^ e 1)
        (lowTX_ell L x)) ∧
      ∀ x ∈ lowTA_polydisc lowTA_rho,
        Complex.exp (lowTX_ell L x) = MvPolynomial.aeval ![x.1, x.2] (lowT_Xi L)) ∧
    TendstoLocallyUniformlyOn (fun (L : ℕ) (x : ℂ × ℂ) ↦ lowTX_ell L x / (L : ℂ) ^ 3)
      lowTA_F atTop (lowTA_polydisc lowTA_rho) ∧
    (∀ x ∈ lowTA_polydisc lowTA_rho, HasSum (fun e : Fin 2 →₀ ℕ ↦
        ((MvPowerSeries.coeff e lowT_freeEnergy : ℚ) : ℂ) * x.1 ^ e 0 * x.2 ^ e 1) (lowTA_F x)) ∧
      AnalyticOnNhd ℂ lowTA_F (lowTA_polydisc lowTA_rho) ∧
      (∀ Kx Kp : ℝ, 6 < Kx → 6 < Kp →
        Tendsto (fun L : ℕ ↦ Real.log (lowT_Z L Kx Kp) / (L : ℝ) ^ 3) atTop
          (𝓝 (Kx + 2 * Kp +
            (lowTA_F ((Real.exp (-4 * Kx) : ℂ), (Real.exp (-4 * Kp) : ℂ))).re)) ∧
        (lowTA_F ((Real.exp (-4 * Kx) : ℂ), (Real.exp (-4 * Kp) : ℂ))).im = 0) ∧
      (∀ r : ℝ, 0 < r → r ≤ lowTA_rho → ¬ lowTA_ADEuOn lowTA_F r) ∧
      (∀ r : ℝ, 0 < r → r ≤ lowTA_rho → ¬ lowTA_ADEuOrdOn lowTA_F r) := by
  exact ⟨fun L ↦ ⟨lowTX_analytic_ell L, lowTX_ell_zero L, lowTX_hasSum_ell L, lowTX_exp_ell L⟩,
    comb_lowT_locallyUniform.2, lowTA_analytic_main⟩

/-- No algebraic or linear transverse ODE with polynomial coefficients holds on `S`.
The two pairs use the Euler derivative and the ordinary derivative, respectively. -/
def NoTransverseODE (G : ℂ × ℂ → ℂ) (S : Set (ℂ × ℂ)) : Prop :=
  (¬ lowTX_ADEuOnSet G S ∧ ¬ combR_DFiniteuOnSet G S) ∧
    (¬ combR_ADEuOrdOnSet G S ∧ ¬ combR_DFiniteuOrdOnSet G S)

private theorem noTransverseODE_of_not_ade {G : ℂ × ℂ → ℂ} {S : Set (ℂ × ℂ)}
    (euler : ¬ lowTX_ADEuOnSet G S) (ordinary : ¬ combR_ADEuOrdOnSet G S) :
    NoTransverseODE G S :=
  ⟨⟨euler, fun h ↦ euler (combR_lowTF_ADEuOnSet_of_DFinite h)⟩,
    ⟨ordinary, fun h ↦ ordinary (combR_lowTF_ADEuOrdOnSet_of_DFinite h)⟩⟩

/-- **Corollary 3.2.**
Differential transcendence and non-D-finiteness in the transverse variable, for ordinary
and Euler derivatives. The full pressure and partition function use the principal branches.
The transverse response differentiates both transverse couplings together. -/
theorem low_temperature_differential_transcendence {r : ℝ} (hr : 0 < r) (hrρ : r ≤ lowTA_rho) :
    NoTransverseODE (fun x ↦ Complex.exp (lowTA_F x)) (lowTA_polydisc r) ∧
    (∀ j : ℕ, NoTransverseODE (lowTA_deltaU^[j] lowTA_F) (lowTA_polydisc r)) ∧
    NoTransverseODE (fun x ↦ 2 - 4 * lowTA_deltaU lowTA_F x) (lowTA_polydisc r) ∧
    NoTransverseODE lowTX_pressure (lowTX_slit r) ∧
    NoTransverseODE lowTX_partitionZ (lowTX_slit r) ∧
    (∀ x ∈ lowTX_slit r, lowTX_partitionZ x =
      x.1 ^ (-(1 / 4) : ℂ) * x.2 ^ (-(1 / 2) : ℂ) * Complex.exp (lowTA_F x)) ∧
    ∀ Kx Kp : ℝ, 6 < Kx → 6 < Kp →
      HasDerivAt (fun K : ℝ ↦
          lowTX_pressure ((Real.exp (-4 * Kx) : ℂ), (Real.exp (-4 * K) : ℂ)))
        (2 - 4 * lowTA_deltaU lowTA_F
          ((Real.exp (-4 * Kx) : ℂ), (Real.exp (-4 * Kp) : ℂ))) Kp ∧
      HasDerivAt (fun K : ℝ ↦ Kx + 2 * K +
          (lowTA_F ((Real.exp (-4 * Kx) : ℂ), (Real.exp (-4 * K) : ℂ))).re)
        (2 - 4 * (lowTA_deltaU lowTA_F
          ((Real.exp (-4 * Kx) : ℂ), (Real.exp (-4 * Kp) : ℂ))).re) Kp := by
  have disc (G : ℂ × ℂ → ℂ) (h : ¬ lowTA_ADEuOn G r ∧ ¬ lowTA_ADEuOrdOn G r) :
      NoTransverseODE G (lowTA_polydisc r) :=
    noTransverseODE_of_not_ade h.1 h.2
  obtain ⟨ep, ez⟩ := lowTX_full_not_ADEuOnSet r hr hrρ
  obtain ⟨op, oz⟩ := combR_lowT_full_not_ADEuOrd hr hrρ
  refine ⟨disc _ (lowTX_partition_not_ADEuOn r hr hrρ),
    fun j ↦ disc _ (lowTX_jet_not_ADEuOn j r hr hrρ),
    disc _ (lowTX_response_not_ADEuOn r hr hrρ),
    noTransverseODE_of_not_ade ep op, noTransverseODE_of_not_ade ez oz, ?_, ?_⟩
  · intro x hx
    exact lowTX_partitionZ_cpow x
      ⟨⟨hx.1.1.trans_le hrρ, hx.1.2.trans_le hrρ⟩, hx.2⟩
  · intro Kx Kp hx hp
    refine ⟨?_, lowTX_hasDerivAt_pressure_re Kx Kp hx hp⟩
    simpa only [lowTX_pressure_phys] using lowTX_hasDerivAt_pressure Kx Kp hx hp

end Ising3D

end
