import Ising.PaperII.MagneticField.Correlations.Magnetization
import Ising.PaperII.MagneticField.Correlations.Griffiths
import Ising.Shared.Criticality.Susceptibility.Critical

/-!
# Stage ExAP: the zero-field susceptibility and its divergence at the critical coupling

Tex 750 of `manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex` (corrected
text; inventory entry J58): "In the disordered phase the zero-field susceptibility with respect
to the dimensionless field `h` is consequently `χ(K) = 1 + Σ_{n ≥ 1} M_n(K)`; it diverges as `K`
increases to the critical coupling [dc2022]."

Reading. `χ(K)` is `exAP_chiE K = 1 + Σ_{n ≥ 1} M_n(K) ∈ [0, ∞]`; it is the limit of `m(K, h)/h`
as `h ↓ 0` (`exAP_susceptibility_tendsto`). The critical coupling is the library's
`criticalCoupling = sup {K ≥ 0 | Σ_x ⟨σ_0 σ_x⟩_K < ∞}`, the supremum of the couplings at which
the free-boundary two-point function is summable; it is positive (`criticalCoupling_pos`).
"Diverges" is `exAP_chiE K → ∞` as `K ↑ criticalCoupling`.

Route. For every `K ≥ 0` and every finite set `F` of sites,
`Σ_{x ∈ F} ⟨σ_0 σ_x⟩_K ≤ χ(K)` (`exAP_chiE_ge_sum`): the magnetization dominates the
finite-volume free magnetizations, whose slope at zero field is a sum of finite-volume two-point
functions (Griffiths inequalities in a field, `ExAPGriffiths.lean`). Hence
`susceptibility K = Σ_x ⟨σ_0 σ_x⟩_K ≤ χ(K)` below the critical coupling, and the divergence
follows from `susceptibility_tendsto_atTop` of the library. The reverse inequality
`χ(K) ≤ Σ_x ⟨σ_0 σ_x⟩_K` (finiteness of `χ` on the whole disordered phase) is NOT asserted by
the paper's sentence and is not proved here; near `K = 0` finiteness is `exAP_chi_highT`.
-/

open Filter Topology

open scoped ENNReal

set_option autoImplicit false

namespace Ising3D

/-- **The susceptibility dominates the partial sums of the two-point function.** For `K ≥ 0` and
every finite set `F` of sites: `Σ_{x ∈ F} ⟨σ_0 σ_x⟩_K ≤ χ(K) = 1 + Σ_{n ≥ 1} M_n(K)` in
`[0, ∞]`. -/
theorem exAP_chiE_ge_sum (K : ℝ) (hK : 0 ≤ K) (F : Finset Site) :
    ENNReal.ofReal (∑ x ∈ F, twoPoint K x) ≤ exAP_chiE K := by
  have key : ∀ c : ℝ, c < ∑ x ∈ F, twoPoint K x → ENNReal.ofReal c ≤ exAP_chiE K := by
    intro c hc
    refine ge_of_tendsto (exAP_susceptibility_tendsto K hK) ?_
    filter_upwards [exAP_gks_eventually K hK F c hc, self_mem_nhdsWithin] with h hh hpos
    have hpos0 : (0 : ℝ) < h := hpos
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hpos0).2 hh)
  have ht : Tendsto ENNReal.ofReal (𝓝[<] (∑ x ∈ F, twoPoint K x))
      (𝓝 (ENNReal.ofReal (∑ x ∈ F, twoPoint K x))) :=
    (ENNReal.continuous_ofReal.tendsto _).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with c hc using key c hc

/-- **The paper's susceptibility dominates the two-point-sum susceptibility.** For `K ≥ 0` with
summable two-point function: `Σ_x ⟨σ_0 σ_x⟩_K ≤ χ(K) = 1 + Σ_{n ≥ 1} M_n(K)` in `[0, ∞]`. -/
theorem exAP_chiE_ge_susceptibility (K : ℝ) (hK : 0 ≤ K) (hs : Summable (twoPoint K)) :
    ENNReal.ofReal (susceptibility K) ≤ exAP_chiE K := by
  have h1 : Tendsto (fun F : Finset Site ↦ ENNReal.ofReal (∑ x ∈ F, twoPoint K x)) atTop
      (𝓝 (ENNReal.ofReal (susceptibility K))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp hs.hasSum
  exact le_of_tendsto' h1 fun F ↦ exAP_chiE_ge_sum K hK F

/-- If the two-point function is not summable at `K ≥ 0`, then `χ(K) = ∞`. -/
theorem exAP_chiE_eq_top_of_not_summable (K : ℝ) (hK : 0 ≤ K)
    (hs : ¬ Summable (twoPoint K)) : exAP_chiE K = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
  by_contra hlt
  refine hs (summable_of_sum_le (c := (r : ℝ)) (fun x ↦ twoPoint_nonneg K hK x) fun F ↦ ?_)
  by_contra hF
  rw [not_le] at hF
  have h1 := exAP_chiE_ge_sum K hK F
  have h2 : (r : ℝ≥0∞) ≤ ENNReal.ofReal (∑ x ∈ F, twoPoint K x) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hF.le
  exact hlt (h2.trans h1)

/-- At the critical coupling the susceptibility `χ = 1 + Σ_{n ≥ 1} M_n` is infinite. -/
theorem exAP_chiE_criticalCoupling : exAP_chiE criticalCoupling = ⊤ :=
  exAP_chiE_eq_top_of_not_summable _ criticalCoupling_pos.le
    (not_summable_twoPoint_criticalCoupling criticalCoupling_pos)

/-- **Divergence of the susceptibility, tex 750 (inventory entry J58, second clause).**
`χ(K) = 1 + Σ_{n ≥ 1} M_n(K) → ∞` as `K` increases to the critical coupling
(`criticalCoupling`, the supremum of the couplings with summable two-point function). -/
theorem exAP_chiE_tendsto_top : Tendsto exAP_chiE (𝓝[<] criticalCoupling) (𝓝 ⊤) := by
  have h := criticalCoupling_pos
  have h1 : Tendsto (fun K : ℝ ↦ ENNReal.ofReal (susceptibility K)) (𝓝[<] criticalCoupling)
      (𝓝 ⊤) := ENNReal.tendsto_ofReal_atTop.comp (susceptibility_tendsto_atTop h)
  refine tendsto_nhds_top_mono h1 ?_
  filter_upwards [Ioo_mem_nhdsLT h] with K hK
  exact exAP_chiE_ge_susceptibility K hK.1.le
    (summable_twoPoint_of_lt_criticalCoupling hK.1.le hK.2)

/-- **The zero-field susceptibility, tex 750 (inventory entry J58).**

* For every `K ≥ 0`: `m(K, h)/h → χ(K) = 1 + Σ_{n ≥ 1} M_n(K)` in `[0, ∞]` as `h ↓ 0`; in the
  disordered phase `m_+(K) = 0` this is the limit of the difference quotient
  `(m(K, h) - m_+(K))/h` of the magnetization, i.e. the (one-sided) zero-field susceptibility
  with respect to `h`;
* for every `K ≥ 0` and every finite set `F` of sites, `Σ_{x ∈ F} ⟨σ_0 σ_x⟩_K ≤ χ(K)`;
* `χ(K) → ∞` as `K` increases to the critical coupling, and `χ = ∞` at the critical
  coupling.

The critical coupling is `criticalCoupling`, the supremum of the couplings at which the
free-boundary two-point function is summable (positive by `criticalCoupling_pos`). -/
theorem exAP_susceptibility :
    (∀ K : ℝ, 0 ≤ K →
      Tendsto (fun h : ℝ ↦ ENNReal.ofReal (exAG_mag K h / h)) (𝓝[>] 0) (𝓝 (exAP_chiE K))) ∧
    (∀ K : ℝ, 0 ≤ K → spontaneousMagnetization K = 0 →
      Tendsto (fun h : ℝ ↦ ENNReal.ofReal ((exAG_mag K h - spontaneousMagnetization K) / h))
        (𝓝[>] 0) (𝓝 (exAP_chiE K))) ∧
    (∀ K : ℝ, 0 ≤ K → ∀ F : Finset Site,
      ENNReal.ofReal (∑ x ∈ F, twoPoint K x) ≤ exAP_chiE K) ∧
    Tendsto exAP_chiE (𝓝[<] criticalCoupling) (𝓝 ⊤) ∧
    exAP_chiE criticalCoupling = ⊤ :=
  ⟨exAP_susceptibility_tendsto, exAP_susceptibility_disordered, exAP_chiE_ge_sum,
    exAP_chiE_tendsto_top, exAP_chiE_criticalCoupling⟩

end Ising3D
