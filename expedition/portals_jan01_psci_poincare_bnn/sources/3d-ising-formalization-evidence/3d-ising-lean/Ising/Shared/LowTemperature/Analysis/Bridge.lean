import Ising.Shared.LowTemperature.Analysis.Series

/-!
# The low-temperature obstruction, analytic endpoint: the analytic-to-formal ODE bridge
(`LT-ANALYTIC-ODE-BRIDGE`)

If `G` is the sum of the convergent double power series `φ` on a polydisc of radius `r > 0` and
`G` satisfies an algebraic differential equation in `u` on that polydisc, then `φ` satisfies the
same equation formally: the jets `δ^a G` are the sums of the formal jets `δ^a φ` (termwise
differentiation), so `P(q, u; G, δG, …)` is the sum of the formal series `P(φ, δφ, …)`, which
therefore vanishes by uniqueness of the coefficients. The same holds for `∂/∂u`.
-/

namespace Ising3D

/-- Changing the function off the polydisc does not matter. -/
theorem lowTA_DSOn_congr {φ : MvPowerSeries (Fin 2) ℂ} {G G' : ℂ × ℂ → ℂ} {r : ℝ}
    (h : lowTA_DSOn φ G r) (hG : ∀ x ∈ lowTA_polydisc r, G x = G' x) : lowTA_DSOn φ G' r :=
  fun x hx ↦ ⟨(h x hx).1, hG x hx ▸ (h x hx).2⟩

/-- A function vanishing on the polydisc is the sum of the zero series. -/
theorem lowTA_DSOn_zero {G : ℂ × ℂ → ℂ} {r : ℝ} (hG : ∀ x ∈ lowTA_polydisc r, G x = 0) :
    lowTA_DSOn 0 G r := by
  intro x hx
  simp only [map_zero, zero_mul, norm_zero]
  refine ⟨summable_zero, ?_⟩
  rw [hG x hx]
  exact hasSum_zero

/-- The Euler jets of a convergent double power series are the sums of the formal Euler jets. -/
theorem lowTA_DSOn_jet {φ : MvPowerSeries (Fin 2) ℂ} {G : ℂ × ℂ → ℂ} {r : ℝ}
    (hφ : lowTA_DSOn φ G r) (a : ℕ) : lowTA_DSOn (mixedJet φ a 0) (lowTA_deltaU^[a] G) r := by
  induction a with
  | zero => simpa [mixedJet] using hφ
  | succ a ih =>
    rw [Function.iterate_succ_apply']
    have h : mixedJet φ (a + 1) 0 =
        MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 (mixedJet φ a 0) := by
      simp only [mixedJet, Function.iterate_zero, id, Function.iterate_succ_apply']
    rw [h]
    exact lowTA_DSOn_deltaU ih

/-- The ordinary jets of a convergent double power series are the sums of the formal jets. -/
theorem lowTA_DSOn_jetOrd {φ : MvPowerSeries (Fin 2) ℂ} {G : ℂ × ℂ → ℂ} {r : ℝ}
    (hφ : lowTA_DSOn φ G r) (a : ℕ) :
    lowTA_DSOn ((⇑(MvPowerSeries.pderiv 1))^[a] φ) (lowTA_derivU^[a] G) r := by
  induction a with
  | zero => simpa using hφ
  | succ a ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact lowTA_DSOn_derivU ih

/-- A differential polynomial evaluated on convergent jets is the sum of the formal differential
polynomial. -/
theorem lowTA_DSOn_aeval {J : ℕ → MvPowerSeries (Fin 2) ℂ} {g : ℕ → ℂ × ℂ → ℂ} {r : ℝ}
    (hJ : ∀ a, lowTA_DSOn (J a) (g a) r) (P : MvPolynomial ℕ (MvPolynomial (Fin 2) ℂ)) :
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

/-- **Analytic-to-formal transfer, Euler derivative.** -/
theorem lowTA_ADEu_of_ADEuOn {φ : MvPowerSeries (Fin 2) ℂ} {G : ℂ × ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hφ : lowTA_DSOn φ G r) (h : lowTA_ADEuOn G r) : lowT_SatisfiesADEu φ := by
  obtain ⟨P, hP, hzero⟩ := h
  have h1 := lowTA_DSOn_aeval (lowTA_DSOn_jet hφ) P
  have h2 := lowTA_DSOn_zero (r := r) hzero
  exact ⟨P, hP, lowTA_DSOn_unique hr h1 h2⟩

/-- **Analytic-to-formal transfer, ordinary derivative.** -/
theorem lowTA_ADEuOrd_of_ADEuOrdOn {φ : MvPowerSeries (Fin 2) ℂ} {G : ℂ × ℂ → ℂ} {r : ℝ}
    (hr : 0 < r) (hφ : lowTA_DSOn φ G r) (h : lowTA_ADEuOrdOn G r) :
    lowT_SatisfiesADEuOrd φ := by
  obtain ⟨P, hP, hzero⟩ := h
  have h1 := lowTA_DSOn_aeval (lowTA_DSOn_jetOrd hφ) P
  have h2 := lowTA_DSOn_zero (r := r) hzero
  exact ⟨P, hP, lowTA_DSOn_unique hr h1 h2⟩

end Ising3D
