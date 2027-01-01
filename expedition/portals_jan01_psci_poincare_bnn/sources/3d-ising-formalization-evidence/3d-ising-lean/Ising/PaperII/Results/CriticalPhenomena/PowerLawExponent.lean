import Ising.PaperII.Results.Definitions.CriticalPoint
import Ising.PaperII.Results.CriticalPhenomena.OneSidedDerivatives
import Ising.Shared.Analyticity.Pressure.Main

/-!
# Paper II, revision 6a8987da: section 8, part A

Theorems: spontaneousMag_monotone, magnetization_jump,
critical_exponent_from_differences_power_law, heat_exponent_lt_one_power_law.

The statements are word for word the challenge theorems of `IsingGaloisPressure/Challenge.lean`.
-/

set_option autoImplicit false

open Polynomial Filter Topology Metric MeasureTheory Asymptotics
open scoped PowerSeries

noncomputable section

namespace IsingGalois

/-- Finite volume, Griffiths: for `0 ≤ b ≤ b'` and `h ≥ 0`, the field increment of `log Z_Λ`
grows with the coupling: `log Z_Λ(b, h) - log Z_Λ(b, 0) ≤ log Z_Λ(b', h) - log Z_Λ(b', 0)`. -/
theorem chR6aA_aux_logZ_increment_mono {b b' h : ℝ} (hb : 0 ≤ b) (hbb : b ≤ b') (hh : 0 ≤ h)
    (Λ : Finset Ising3D.Site) :
    Real.log (Ising3D.partitionFn Λ (fun _ ↦ b) h) -
        Real.log (Ising3D.partitionFn Λ (fun _ ↦ b) 0) ≤
      Real.log (Ising3D.partitionFn Λ (fun _ ↦ b') h) -
        Real.log (Ising3D.partitionFn Λ (fun _ ↦ b') 0) := by
  have hd : ∀ s : ℝ, HasDerivAt (fun s ↦ Real.log (Ising3D.partitionFn Λ (fun _ ↦ b') s) -
      Real.log (Ising3D.partitionFn Λ (fun _ ↦ b) s))
      (∑ x ∈ Λ, Ising3D.gibbs Λ (fun _ ↦ b') s (fun S ↦ Ising3D.spin S x) -
        ∑ x ∈ Λ, Ising3D.gibbs Λ (fun _ ↦ b) s (fun S ↦ Ising3D.spin S x)) s := fun s ↦
    (Ising3D.magMF_hasDerivAt_log_partitionFn_field Λ b' s).sub
      (Ising3D.magMF_hasDerivAt_log_partitionFn_field Λ b s)
  have hmono : MonotoneOn (fun s ↦ Real.log (Ising3D.partitionFn Λ (fun _ ↦ b') s) -
      Real.log (Ising3D.partitionFn Λ (fun _ ↦ b) s)) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s _ ↦ (hd s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hd s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
    rw [interior_Ici] at hs
    rw [(hd s).deriv, sub_nonneg]
    exact Finset.sum_le_sum fun x hx ↦
      Ising3D.magMF_gibbs_spin_mono_coupling hb hbb (le_of_lt hs) Λ hx
  have := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hh) hh
  simp only at this
  linarith

/-- Infinite volume: for `0 ≤ b ≤ b'` and `h ≥ 0`,
`p(b, h) - p(b, 0) ≤ p(b', h) - p(b', 0)` (the box limit of `chR6aA_aux_logZ_increment_mono`). -/
theorem chR6aA_aux_pressure_increment_mono {b b' h : ℝ} (hb : 0 ≤ b) (hbb : b ≤ b')
    (hh : 0 ≤ h) :
    Ising3D.pressure (fun _ ↦ b) h - Ising3D.pressure (fun _ ↦ b) 0 ≤
      Ising3D.pressure (fun _ ↦ b') h - Ising3D.pressure (fun _ ↦ b') 0 := by
  refine le_of_tendsto_of_tendsto' ((Ising3D.tendsto_pressure _ h).sub
    (Ising3D.tendsto_pressure _ 0)) ((Ising3D.tendsto_pressure _ h).sub
    (Ising3D.tendsto_pressure _ 0)) fun L ↦ ?_
  rw [← sub_div, ← sub_div]
  exact div_le_div_of_nonneg_right (chR6aA_aux_logZ_increment_mono hb hbb hh _)
    (Nat.cast_nonneg _)

/-- Griffiths: the spontaneous magnetization `M(β)` is nondecreasing on `β ≥ 0`. -/
theorem chR6aA_aux_spontaneousMagnetization_mono {b b' : ℝ} (hb : 0 ≤ b) (hbb : b ≤ b') :
    Ising3D.spontaneousMagnetization b ≤ Ising3D.spontaneousMagnetization b' := by
  have hslope : ∀ β : ℝ, 0 ≤ β → Tendsto
      (slope (fun h ↦ Ising3D.pressure (fun _ ↦ β) h) 0) (𝓝[>] 0)
      (𝓝 (Ising3D.spontaneousMagnetization β)) := fun β hβ ↦ by
    have hd := (Ising3D.hasDerivWithinAt_pressure_field hβ).Ioi_of_Ici
    rwa [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at hd
  refine le_of_tendsto_of_tendsto (hslope b hb) (hslope b' (hb.trans hbb)) ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx0 : (0 : ℝ) < x := hx
  rw [slope_def_field, slope_def_field]
  exact div_le_div_of_nonneg_right (chR6aA_aux_pressure_increment_mono hb hbb hx0.le)
    (by linarith)

/-- For `0 < y ≤ 1` the magnetization `m(y, ·)` is odd. -/
theorem chR6aA_aux_magnetization_neg (y : ℝ) (hy0 : 0 < y) (hy1 : y ≤ 1) (h : ℝ) :
    magnetization y (-h) = -magnetization y h := by
  rw [chP_aux_magnetization_eq y hy0 hy1]
  have e := deriv_comp_neg
    (f := fun h ↦ Ising3D.pressure (fun _ ↦ Ising3D.p2F_K y) h) (x := h)
  have e2 : (fun x ↦ Ising3D.pressure (fun _ ↦ Ising3D.p2F_K y) (-x)) =
      fun x ↦ Ising3D.pressure (fun _ ↦ Ising3D.p2F_K y) x :=
    funext fun x ↦ Ising3D.pressure_neg_field _ x
  rw [e2] at e
  simp only [Ising3D.exAG_mag]
  linarith

/-- Ott: the isotropic zero-field pressure is real-analytic at every `β₀ ∈ (0, β_c)`. -/
theorem chR6aA_aux_isoPressure_analyticAt {β₀ : ℝ} (h0 : 0 < β₀)
    (hc : β₀ < Ising3D.criticalCoupling) : AnalyticAt ℝ Ising3D.isoPressure β₀ := by
  obtain ⟨ε, s, hε, hs, hz⟩ := Ising3D.ottMain_zeroFree h0 hc
  refine Ising3D.ottLimit_analyticAt_isoPressure_of_zeroFree hε
    (Ising3D.ottLimit_tendsto_cube hs) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN z hzb
  exact hz N hN z (mem_ball_zero_iff.1 hzb)

/-- For `τ ∈ (0, 1)`, `p(τ) = ψ₃(K_c (1 - τ))`, the isotropic zero-field pressure. -/
theorem chR6aA_aux_heatP_eq_iso (τ : ℝ) (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    heatP τ = Ising3D.isoPressure (critCoupling * (1 - τ)) := by
  have hc := chR84B_aux_critCoupling_pos
  have hK : 0 ≤ critCoupling * (1 - τ) := mul_nonneg hc.le (by linarith [hτ.2])
  rw [chR84B_aux_heatP_eq, ch_pressure3D_eq _ (Real.exp_pos _)
    (Real.exp_le_one_iff.2 (by linarith)), Ising3D.p2F_psi3D, ← ch_couplingOf_eq,
    chCr_aux_couplingOf_exp, Ising3D.isoPressure]

/-- `p(τ) = ψ_3D(e^{-4 K_c (1 - τ)}, 0)` is `C²` on `(0, 1)`: there the coupling
`K_c (1 - τ)` lies in `(0, K_c)`, where the pressure is real-analytic (Ott). -/
theorem chR6aA_aux_heatP_contDiffOn : ContDiffOn ℝ 2 heatP (Set.Ioo 0 1) := by
  have hc := chR84B_aux_critCoupling_pos
  have hf : ContDiffOn ℝ 2 (fun τ ↦ Ising3D.isoPressure (critCoupling * (1 - τ)))
      (Set.Ioo 0 1) := fun τ hτ ↦ by
    have hK0 : 0 < critCoupling * (1 - τ) := mul_pos hc (by linarith [hτ.2])
    have hKc : critCoupling * (1 - τ) < Ising3D.criticalCoupling := by
      rw [← chCr_aux_critCoupling_eq]
      nlinarith [hτ.1]
    have ha := (chR6aA_aux_isoPressure_analyticAt hK0 hKc).comp
      (f := fun τ : ℝ ↦ critCoupling * (1 - τ)) (by fun_prop)
    exact ha.contDiffAt.contDiffWithinAt
  exact hf.congr fun τ hτ ↦ chR6aA_aux_heatP_eq_iso τ hτ

/-- **C104 (section 8.1, 08:19-21: `m_sp` is nondecreasing in `K`).** "By the Griffiths
inequalities, `m_sp` is nondecreasing in `K`." -/
theorem spontaneousMag_monotone :
    MonotoneOn (fun K : ℝ ↦ spontaneousMag (Real.exp (-4 * K))) (Set.Ici 0) := by
  intro K hK K' hK' hKK'
  have hK0 : (0 : ℝ) ≤ K := hK
  have e : ∀ L : ℝ, 0 ≤ L →
      spontaneousMag (Real.exp (-4 * L)) = Ising3D.spontaneousMagnetization L := fun L hL ↦ by
    rw [chCr_aux_spontaneousMag_eq _ (Real.exp_pos _) (Real.exp_le_one_iff.2 (by linarith)),
      chCr_aux_couplingOf_exp]
  simp only
  rw [e K hK0, e K' (hK0.trans hKK')]
  exact chR6aA_aux_spontaneousMagnetization_mono hK0 hKK'

/-- **C109 (the jump of the magnetization, 09:38-40 of 6a8987da; extends C89).** "Below `T_c` the
magnetization per spin jumps by `2 m_sp(y)` as `h` increases through zero": the one-sided limits of
`m(y, ·)` at `0` are `±m_sp(y)`. In ca0b15f7 the sentence of the conclusions is gone; 06:1112 states
"The limit from negative fields is `-m_sp(y)`". -/
theorem magnetization_jump (y : ℝ) (hy0 : 0 < y) (hy1 : y ≤ 1) :
    Tendsto (magnetization y) (𝓝[>] 0) (𝓝 (spontaneousMag y)) ∧
    Tendsto (magnetization y) (𝓝[<] 0) (𝓝 (-spontaneousMag y)) := by
  have hm : magnetization y = Ising3D.exAG_mag (couplingOf y) := by
    rw [chP_aux_magnetization_eq y hy0 hy1, ch_couplingOf_eq]
  have hr : Tendsto (magnetization y) (𝓝[>] 0) (𝓝 (spontaneousMag y)) := by
    rw [hm, chCr_aux_spontaneousMag_eq y hy0 hy1]
    exact Ising3D.exAG_mag_tendsto _ (chCr_aux_couplingOf_nonneg y hy0 hy1)
  refine ⟨hr, ?_⟩
  have hneg := tendsto_neg_nhdsLT (a := (0 : ℝ))
  rw [neg_zero] at hneg
  refine (hr.comp hneg).neg.congr fun t ↦ ?_
  rw [Function.comp_apply, chR6aA_aux_magnetization_neg y hy0 hy1, neg_neg]

/-- **C110 (eq:critical-exponent under the power law alone; 08:180-187, 08:219-224 of 6a8987da).**
The conclusion of C68 without its smoothness hypothesis, which the revision drops. -/
theorem critical_exponent_from_differences_power_law (A α : ℝ) (hA : 0 < A) (hα : 0 < α)
    (hsing : Asymptotics.IsEquivalent (𝓝[>] 0)
      (fun τ : ℝ ↦ (1 - τ) ^ 2 * deriv (deriv heatP) τ) (fun τ : ℝ ↦ A * τ ^ (-α))) :
    ∃ Lq : ℕ → ℝ,
      (∀ᶠ q : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
        0 < secondDiff (heatPN N) (1 / q) ∧ 0 < secondDiff (heatPN N) (2 / q)) ∧
      (∀ᶠ q : ℕ in atTop, Tendsto (fun N : ℕ ↦
          Real.log (secondDiff (heatPN N) (1 / q) / secondDiff (heatPN N) (2 / q)) / Real.log 2)
        atTop (𝓝 (Lq q))) ∧
      Tendsto Lq atTop (𝓝 α) :=
  critical_exponent_from_differences 1 A α one_pos hA hα chR6aA_aux_heatP_contDiffOn hsing

/-- **C111 (`α < 1` under the power law alone; 08:190-191 of 6a8987da).** "With three bonds per
spin the
pressure is Lipschitz in `K` with constant three. Thus `p'` is bounded and integration gives
`α < 1`." -/
theorem heat_exponent_lt_one_power_law (A α : ℝ) (hA : 0 < A) (hα : 0 < α)
    (hsing : Asymptotics.IsEquivalent (𝓝[>] 0)
      (fun τ : ℝ ↦ (1 - τ) ^ 2 * deriv (deriv heatP) τ) (fun τ : ℝ ↦ A * τ ^ (-α))) :
    α < 1 :=
  heat_exponent_lt_one 1 A α one_pos hA hα chR6aA_aux_heatP_contDiffOn hsing

end IsingGalois
