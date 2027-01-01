import Ising.Shared.LowTemperature.Analysis.Bridge
import Ising.Shared.Anisotropic.DifferentialEquations.Definitions

/-!
# Analytic-to-formal transfer for mixed jets `(u∂_u)^a ∂_q^b`

Extension of `LowTAnSeries.lean` and `LowTAnBridge.lean` from `u`-derivatives to mixed jets.

* An unconditionally convergent double power series over `ℂ` converges absolutely
  (`combR_anisoFun_DSOn_of_hasSum`): `ℂ` is finite dimensional over `ℝ`.
* The derivative in `q` of the sum of a convergent double power series is the sum of the formal
  derivative `∂φ/∂q` (`combR_anisoFun_DSOn_derivQ`): termwise differentiation, with a summable
  majorant obtained from a slightly larger polydisc.
* Hence every mixed jet `(u∂_u)^a ∂_q^b G` is the sum of the formal mixed jet `mixedJet φ a b`
  (`combR_anisoFun_DSOn_mixedJet`), a polynomial in the mixed jets with coefficients in
  `ℂ[q, u]` is the sum of the same polynomial in the formal jets, and if it vanishes on the
  polydisc then the formal polynomial vanishes by uniqueness of the coefficients
  (`combR_anisoFun_satisfiesADE₂`).
-/

open Filter Topology

namespace Ising3D

/-- The partial derivative `∂G/∂q` in the first variable, the second one held fixed. -/
noncomputable def combR_anisoFun_dq (G : ℂ × ℂ → ℂ) (x : ℂ × ℂ) : ℂ :=
  deriv (fun q ↦ G (q, x.2)) x.1

/-- Over `ℂ`, a double power series whose terms have the sum `G x` at every point of the
polydisc converges absolutely there. -/
theorem combR_anisoFun_DSOn_of_hasSum {φ : MvPowerSeries (Fin 2) ℂ} {G : ℂ × ℂ → ℂ} {r : ℝ}
    (h : ∀ x ∈ lowTA_polydisc r, HasSum (fun e : Fin 2 →₀ ℕ ↦
      MvPowerSeries.coeff e φ * x.1 ^ e 0 * x.2 ^ e 1) (G x)) : lowTA_DSOn φ G r :=
  fun x hx ↦ ⟨summable_norm_iff.2 (h x hx).summable, h x hx⟩

/-- The derivative in `q` of a convergent double power series at an interior point, as the sum
of the termwise derivatives, with absolute convergence of the latter. -/
theorem combR_anisoFun_deriv_tsum {φ : MvPowerSeries (Fin 2) ℂ} {G : ℂ × ℂ → ℂ} {r : ℝ}
    (hφ : lowTA_DSOn φ G r) {x : ℂ × ℂ} (hx : x ∈ lowTA_polydisc r) :
    (Summable fun e : Fin 2 →₀ ℕ ↦
      ‖MvPowerSeries.coeff e φ * ((e 0 : ℂ) * x.1 ^ (e 0 - 1)) * x.2 ^ e 1‖) ∧
    combR_anisoFun_dq G x =
      ∑' e : Fin 2 →₀ ℕ, MvPowerSeries.coeff e φ * ((e 0 : ℂ) * x.1 ^ (e 0 - 1)) * x.2 ^ e 1 := by
  obtain ⟨hq, hu⟩ := hx
  obtain ⟨s, hqs, hsr⟩ := exists_between hq
  obtain ⟨s', hss', hs'r⟩ := exists_between hsr
  have hs0 : 0 < s := (norm_nonneg _).trans_lt hqs
  have hmaj := lowTA_DSOn_summable_real hφ (by linarith) (norm_nonneg x.2) hs'r hu
  set K : ℝ := 1 / (1 - s / s') with hK
  set g : (Fin 2 →₀ ℕ) → ℂ → ℂ := fun e q ↦ MvPowerSeries.coeff e φ * q ^ e 0 * x.2 ^ e 1
    with hg
  set g' : (Fin 2 →₀ ℕ) → ℂ → ℂ := fun e q ↦
    MvPowerSeries.coeff e φ * ((e 0 : ℂ) * q ^ (e 0 - 1)) * x.2 ^ e 1 with hg'
  have hderiv : ∀ e, ∀ q ∈ Metric.ball (0 : ℂ) s, HasDerivAt (g e) (g' e q) q :=
    fun e q _ ↦ ((hasDerivAt_pow (e 0) q).const_mul _).mul_const _
  have hbound : ∀ e, ∀ q ∈ Metric.ball (0 : ℂ) s,
      ‖g' e q‖ ≤ K / s * (‖MvPowerSeries.coeff e φ‖ * s' ^ e 0 * ‖x.2‖ ^ e 1) := by
    intro e q hq'
    have hq'' : ‖q‖ ≤ s := (mem_ball_zero_iff.1 hq').le
    simp only [hg', norm_mul, norm_pow, Complex.norm_natCast]
    have h := lowTA_nat_mul_pow_pred_le (norm_nonneg q) hq'' hs0 hss' (e 0)
    calc ‖MvPowerSeries.coeff e φ‖ * ((e 0 : ℝ) * ‖q‖ ^ (e 0 - 1)) * ‖x.2‖ ^ e 1
        ≤ ‖MvPowerSeries.coeff e φ‖ * (K / s * s' ^ e 0) * ‖x.2‖ ^ e 1 := by gcongr
      _ = _ := by ring
  have hsumu : Summable fun e ↦ K / s * (‖MvPowerSeries.coeff e φ‖ * s' ^ e 0 * ‖x.2‖ ^ e 1) :=
    hmaj.mul_left _
  have hg0 : Summable fun e ↦ g e x.1 := (hφ x ⟨hq, hu⟩).1.of_norm
  have hxs : x.1 ∈ Metric.ball (0 : ℂ) s := mem_ball_zero_iff.2 hqs
  have hD := hasDerivAt_tsum_of_isPreconnected hsumu Metric.isOpen_ball
    (convex_ball (0 : ℂ) s).isPreconnected hderiv hbound hxs hg0 hxs
  have heq : (fun q ↦ G (q, x.2)) =ᶠ[𝓝 x.1] fun q ↦ ∑' e, g e q := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hxs] with q hq'
    exact ((hφ (q, x.2) ⟨(mem_ball_zero_iff.1 hq').trans hsr, hu⟩).2.tsum_eq).symm
  refine ⟨hsumu.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun e ↦ hbound e x.1 hxs, ?_⟩
  rw [combR_anisoFun_dq, heq.deriv_eq]
  exact hD.deriv

/-- **Termwise derivative in `q`.** The derivative `∂G/∂q` of a convergent double power series
is the sum of the formal derivative `∂φ/∂q`. -/
theorem combR_anisoFun_DSOn_derivQ {φ : MvPowerSeries (Fin 2) ℂ} {G : ℂ × ℂ → ℂ} {r : ℝ}
    (hφ : lowTA_DSOn φ G r) :
    lowTA_DSOn (MvPowerSeries.pderiv 0 φ) (combR_anisoFun_dq G) r := by
  intro x hx
  obtain ⟨hs1, hD⟩ := combR_anisoFun_deriv_tsum hφ hx
  set g' : (Fin 2 →₀ ℕ) → ℂ := fun e ↦
    MvPowerSeries.coeff e φ * ((e 0 : ℂ) * x.1 ^ (e 0 - 1)) * x.2 ^ e 1 with hg'
  set ι : (Fin 2 →₀ ℕ) → (Fin 2 →₀ ℕ) := fun e ↦ e + Finsupp.single 0 1 with hι
  have hinj : Function.Injective ι := fun a b h ↦ add_right_cancel h
  have hcomp : ∀ e, g' (ι e) =
      MvPowerSeries.coeff e (MvPowerSeries.pderiv 0 φ) * x.1 ^ e 0 * x.2 ^ e 1 := by
    intro e
    simp only [hg', hι, MvPowerSeries.coeff_pderiv, Finsupp.add_apply, Finsupp.single_eq_same,
      Fin.isValue, Finsupp.single_apply, show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte, add_zero,
      Nat.add_sub_cancel]
    push_cast
    ring
  have hzero : ∀ e ∉ Set.range ι, g' e = 0 := by
    intro e he
    have h0 : e 0 = 0 := by
      by_contra hne
      refine he ⟨e - Finsupp.single 0 1, ?_⟩
      simp only [hι]
      exact tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (by omega))
    simp [hg', h0]
  refine ⟨?_, ?_⟩
  · have := hs1.comp_injective hinj
    refine this.congr fun e ↦ ?_
    simp only [Function.comp_apply]
    rw [← hcomp]
  · rw [hD]
    have h := (hinj.hasSum_iff hzero).2 hs1.of_norm.hasSum
    refine h.congr_fun fun e ↦ ?_
    rw [← hcomp]
    rfl

/-- The iterated `q`-derivatives of a convergent double power series are the sums of the
formal iterated derivatives. -/
theorem combR_anisoFun_DSOn_iterDerivQ {φ : MvPowerSeries (Fin 2) ℂ} {G : ℂ × ℂ → ℂ} {r : ℝ}
    (hφ : lowTA_DSOn φ G r) (b : ℕ) :
    lowTA_DSOn ((⇑(MvPowerSeries.pderiv 0))^[b] φ) (combR_anisoFun_dq^[b] G) r := by
  induction b with
  | zero => simpa using hφ
  | succ b ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact combR_anisoFun_DSOn_derivQ ih

/-- **Mixed jets.** The jet `(u∂_u)^a ∂_q^b G` of a convergent double power series is the sum of
the formal mixed jet `mixedJet φ a b`. -/
theorem combR_anisoFun_DSOn_mixedJet {φ : MvPowerSeries (Fin 2) ℂ} {G : ℂ × ℂ → ℂ} {r : ℝ}
    (hφ : lowTA_DSOn φ G r) (a b : ℕ) :
    lowTA_DSOn (mixedJet φ a b) (lowTA_deltaU^[a] (combR_anisoFun_dq^[b] G)) r :=
  lowTA_DSOn_jet (combR_anisoFun_DSOn_iterDerivQ hφ b) a

/-- A polynomial (in jet variables indexed by any type) with coefficients in `ℂ[q, u]`,
evaluated on convergent jets, is the sum of the same polynomial evaluated on the formal
jets. -/
theorem combR_anisoFun_DSOn_aeval {ι : Type*} {J : ι → MvPowerSeries (Fin 2) ℂ}
    {g : ι → ℂ × ℂ → ℂ} {r : ℝ} (hJ : ∀ a, lowTA_DSOn (J a) (g a) r)
    (P : MvPolynomial ι (MvPolynomial (Fin 2) ℂ)) :
    lowTA_DSOn (MvPolynomial.aeval J P)
      (fun x ↦ MvPolynomial.eval₂ (MvPolynomial.eval ![x.1, x.2]) (fun a ↦ g a x) P) r := by
  induction P using MvPolynomial.induction_on with
  | C p =>
    rw [MvPolynomial.aeval_C]
    refine lowTA_DSOn_congr (lowTA_DSOn_coe p r) fun x _ ↦ ?_
    rw [MvPolynomial.eval₂_C]
  | add p q hp hq =>
    rw [map_add]
    refine lowTA_DSOn_congr (lowTA_DSOn_add hp hq) fun x _ ↦ ?_
    rw [MvPolynomial.eval₂_add, Pi.add_apply]
  | mul_X p n hp =>
    rw [map_mul, MvPolynomial.aeval_X]
    refine lowTA_DSOn_congr (lowTA_DSOn_mul hp (hJ n)) fun x _ ↦ ?_
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, Pi.mul_apply]

/-- **Analytic-to-formal transfer for mixed jets.** If `G` is the sum of the double power series
`S` on the polydisc of radius `r > 0` and a nonzero polynomial with coefficients in `ℂ[q, u]`
vanishes on the jets `(u∂_u)^a ∂_q^b G` at every point of the polydisc, then `S` satisfies an
algebraic differential equation in the formal mixed jets. -/
theorem combR_anisoFun_satisfiesADE₂ {G : ℂ × ℂ → ℂ} {S : MvPowerSeries (Fin 2) ℂ} {r : ℝ}
    (hr : 0 < r) (hS : ∀ x ∈ lowTA_polydisc r, HasSum (fun e : Fin 2 →₀ ℕ ↦
      MvPowerSeries.coeff e S * x.1 ^ e 0 * x.2 ^ e 1) (G x))
    (P : MvPolynomial (ℕ × ℕ) (MvPolynomial (Fin 2) ℂ)) (hP : P ≠ 0)
    (hzero : ∀ x ∈ lowTA_polydisc r, MvPolynomial.eval₂ (MvPolynomial.eval ![x.1, x.2])
      (fun ab ↦ (lowTA_deltaU^[ab.1] (combR_anisoFun_dq^[ab.2] G)) x) P = 0) :
    SatisfiesADE₂ S := by
  have hφ := combR_anisoFun_DSOn_of_hasSum hS
  have h1 := combR_anisoFun_DSOn_aeval
    (J := fun ab : ℕ × ℕ ↦ mixedJet S ab.1 ab.2)
    (g := fun ab : ℕ × ℕ ↦ lowTA_deltaU^[ab.1] (combR_anisoFun_dq^[ab.2] G))
    (fun ab ↦ combR_anisoFun_DSOn_mixedJet hφ ab.1 ab.2) P
  have h2 := lowTA_DSOn_zero (r := r) hzero
  exact ⟨P, hP, lowTA_DSOn_unique hr h1 h2⟩

end Ising3D
