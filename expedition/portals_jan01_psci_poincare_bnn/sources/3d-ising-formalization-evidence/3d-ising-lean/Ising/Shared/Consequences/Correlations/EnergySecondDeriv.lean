import Ising.Shared.Lattice.GibbsStates.GibbsInfBondDeriv
import Ising.Shared.Pressure.Convergence.PressureBetaDeriv
import Ising.Shared.Consequences.Correlations.TShell

/-!
# Energy divergence forces a divergent specific heat: statement C54 of `Challenge_full.lean`
-/

open Filter Topology

namespace Ising3D

/-- The truncated energy correlation of `0` and `x` is the sum of the nine bond covariances of
the bonds at `0` with the bonds at `x`. -/
theorem energyCov_zero_eq_sum_bondCovInf (β : ℝ) (hβ : 0 ≤ β) (x : Site) :
    energyCov β 0 x = ∑ d : Fin 3, ∑ d' : Fin 3, bondCovInf β ((0 : Site), d) (x, d') := by
  have hb : ∀ b : Bond, bondSpin b = fun S ↦ spin S b.1 * spin S (b.1 + unitVec b.2) :=
    fun _ ↦ rfl
  rw [energyCov_zero_eq_sum β hβ x]
  simp only [bondCovInf, hb, zero_add]

/-- A finite susceptibility makes the truncated energy correlations summable. -/
theorem summable_energyCov_zero_of_summable_twoPoint {β : ℝ} (hβ : 0 ≤ β)
    (hχ : Summable (twoPoint β)) : Summable fun x : Site ↦ energyCov β 0 x := by
  have hmaj : Summable fun x : Site ↦ ∑ d : Fin 3, ∑ d' : Fin 3,
      bondCovMajorant β ((0 : Site), d) (x, d') :=
    summable_sum fun d _ ↦ summable_sum fun d' _ ↦
      (summable_bondCovMajorant hβ hχ ((0 : Site), d)).comp_injective
        (i := fun x : Site ↦ (x, d')) fun x y hxy ↦ (Prod.ext_iff.1 hxy).1
  refine Summable.of_nonneg_of_le (fun x ↦ energyCov_zero_nonneg β hβ x) (fun x ↦ ?_) hmaj
  rw [energyCov_zero_eq_sum_bondCovInf β hβ x]
  exact Finset.sum_le_sum fun d _ ↦ Finset.sum_le_sum fun d' _ ↦
    bondCovInf_le_majorant hβ le_rfl _ _

/-- Energy divergence at the critical coupling forces `β_c > 0`. -/
theorem criticalCoupling_pos_of_energyDivergence (h : EnergyDivergence) :
    0 < criticalCoupling := by
  refine lt_of_le_of_ne criticalCoupling_nonneg fun h0 ↦ h ?_
  rw [← h0]
  exact summable_energyCov_zero_of_summable_twoPoint le_rfl summable_twoPoint_zero

/-- The truncated energy correlations are left-continuous in `β`. -/
theorem tendsto_energyCov_zero_left (x : Site) {β₀ : ℝ} (hβ₀ : 0 < β₀) :
    Tendsto (fun β : ℝ ↦ energyCov β 0 x) (𝓝[<] β₀) (𝓝 (energyCov β₀ 0 x)) := by
  have key : ∀ {A : Finset Site → ℝ}, (∃ T : Finset Site, ∀ S, A S = ∏ y ∈ T, spin S y) →
      Tendsto (fun β : ℝ ↦ gibbsInf β A) (𝓝[<] β₀) (𝓝 (gibbsInf β₀ A)) := by
    rintro A ⟨T, hT⟩
    obtain rfl : A = fun S ↦ ∏ y ∈ T, spin S y := funext hT
    exact tendsto_gibbsInf_prod_spin_left T hβ₀
  rw [energyCov_zero_eq_sum β₀ hβ₀.le x]
  refine Tendsto.congr' ?_ (tendsto_finsetSum _ fun d _ ↦ tendsto_finsetSum _ fun d' _ ↦
    (key (exists_prod_spin_pair_mul_pair _ _ _ _)).sub
      ((key (exists_prod_spin_pair _ _)).mul (key (exists_prod_spin_pair _ _))))
  filter_upwards [Ioo_mem_nhdsLT hβ₀] with β hβ
  exact (energyCov_zero_eq_sum β hβ.1.le x).symm

/-- Below the critical coupling the second derivative of the pressure dominates every finite
partial sum of the truncated energy correlations. -/
theorem sum_energyCov_le_deriv_deriv_isoPressure {β : ℝ} (hβ : 0 < β)
    (h : β < criticalCoupling) (F : Finset Site) :
    ∑ x ∈ F, energyCov β 0 x ≤ deriv (deriv isoPressure) β := by
  have e1 : deriv isoPressure =ᶠ[𝓝 β]
      fun s ↦ ∑ d : Fin 3, gibbsInf s (bondSpin ((0 : Site), d)) := by
    filter_upwards [Ioo_mem_nhds hβ h] with s hs
    rw [(hasDerivAt_isoPressure hs.1 hs.2).deriv, gibbsInf_energyAt_zero_eq_sum hs.1.le]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    congr 1
    funext S
    simp only [bondSpin_eq_prod_ends, bondEnds, zero_add]
  have hd : HasDerivAt (fun s ↦ ∑ d : Fin 3, gibbsInf s (bondSpin ((0 : Site), d)))
      (∑ d : Fin 3, ∑' b : Bond, bondCovInf β ((0 : Site), d) b) β :=
    HasDerivAt.fun_sum fun d _ ↦ hasDerivAt_gibbsInf_bondSpin hβ h ((0 : Site), d)
  rw [e1.deriv_eq, hd.deriv]
  calc ∑ x ∈ F, energyCov β 0 x
      = ∑ d : Fin 3, ∑ b ∈ F ×ˢ Finset.univ, bondCovInf β ((0 : Site), d) b := by
        simp only [Finset.sum_product]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ ↦ energyCov_zero_eq_sum_bondCovInf β hβ.le x
    _ ≤ ∑ d : Fin 3, ∑' b : Bond, bondCovInf β ((0 : Site), d) b :=
        Finset.sum_le_sum fun d _ ↦ (summable_bondCovInf hβ.le h ((0 : Site), d)).sum_le_tsum _
          fun b _ ↦ bondCovInf_nonneg hβ.le _ _

/-- **C54** (Theorem E_en, first conclusion): if `χ_E(β_c) = Σ_x ⟨ε₀ ; ε_x⟩_{β_c} = ∞`, then
`ψ''(β) → ∞` as `β ↑ β_c`. -/
theorem second_derivative_diverges_of_energyDivergence (h : EnergyDivergence) :
    Tendsto (deriv (deriv isoPressure)) (𝓝[<] criticalCoupling) atTop := by
  have hc := criticalCoupling_pos_of_energyDivergence h
  refine tendsto_atTop.2 fun M ↦ ?_
  obtain ⟨F, hF⟩ : ∃ F : Finset Site, M < ∑ x ∈ F, energyCov criticalCoupling 0 x := by
    by_contra hne
    simp only [not_exists, not_lt] at hne
    exact h (summable_of_sum_le (fun x ↦ energyCov_zero_nonneg _ hc.le x) hne)
  have ht : Tendsto (fun β : ℝ ↦ ∑ x ∈ F, energyCov β 0 x) (𝓝[<] criticalCoupling)
      (𝓝 (∑ x ∈ F, energyCov criticalCoupling 0 x)) :=
    tendsto_finsetSum F fun x _ ↦ tendsto_energyCov_zero_left x hc
  filter_upwards [ht.eventually_const_lt hF, Ioo_mem_nhdsLT hc] with β hβ hβ'
  exact hβ.le.trans (sum_energyCov_le_deriv_deriv_isoPressure hβ'.1 hβ'.2 F)

end Ising3D
