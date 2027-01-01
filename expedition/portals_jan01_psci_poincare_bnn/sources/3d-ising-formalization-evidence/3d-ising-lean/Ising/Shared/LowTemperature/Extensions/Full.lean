import Ising.Shared.LowTemperature.Extensions.SlitZ

/-!
# The low-temperature obstruction, supplements: the full pressure and partition function

Two-variable statements on the slit polydisc are reduced to slices. If a nonzero polynomial `P`
with coefficients in `ℂ[q, u]` vanishes on the Euler jets of `G` throughout the slit polydisc of
radius `r`, choose a real `t ∈ (0, r)` that is transcendental over `ℚ` and is not a root of the
`q`-polynomial `c(q, u₀)` for a nonzero coefficient `c` of `P` (all but countably many `t`
qualify, `lowTX_exists_good_q₀`); then `P(t, u)` is a nonzero relation with coefficients in
`ℂ[u]` for the Euler jets of the slice `u ↦ G(t, u)` (`lowTX_deltaU_iterate_slice`), which is
excluded by `lowTX_pressureSlice_not_ADE` and `lowTX_sqrtSlice_not_ADE`.

Also: `𝒫(e^{-4K_x}, e^{-4K_⊥}) = K_x + 2K_⊥ + F`, `𝒵 = q^{-1/4} u^{-1/2} e^F`,
`δ𝒫 = -½ + δF` and `δ𝒵 = 𝒵 (-½ + δF)` on the slit polydisc.
-/

open scoped Polynomial PowerSeries
open Filter Topology

namespace Ising3D

/-- The Euler jets in `u` at `(q₀, v)` are those of the slice `u ↦ G(q₀, u)`. -/
theorem lowTX_deltaU_iterate_slice (G : ℂ × ℂ → ℂ) (q₀ : ℂ) (a : ℕ) :
    (fun v ↦ (lowTA_deltaU^[a] G) (q₀, v)) = lowTX_theta^[a] fun u ↦ G (q₀, u) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    funext v
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', lowTA_deltaU, lowTX_theta]
    simp only
    rw [ih]

/-- Evaluation of the coefficients at `q = t`: `ℂ[q, u] → ℂ[u]`. -/
noncomputable def lowTX_evQ (t : ℂ) : MvPolynomial (Fin 2) ℂ →+* ℂ[X] :=
  MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.C t, Polynomial.X]

/-- `(c(t, ·))(v) = c(t, v)`. -/
theorem lowTX_eval_evQ (t v : ℂ) (c : MvPolynomial (Fin 2) ℂ) :
    (lowTX_evQ t c).eval v = MvPolynomial.eval ![t, v] c := by
  rw [lowTX_evQ, MvPolynomial.coe_eval₂Hom, ← Polynomial.coe_evalRingHom,
    MvPolynomial.eval₂_comp_left]
  have h1 : (Polynomial.evalRingHom v).comp Polynomial.C = RingHom.id ℂ := by
    ext c
    simp
  have h2 : (Polynomial.evalRingHom v) ∘ ![Polynomial.C t, Polynomial.X] = ![t, v] := by
    funext i
    fin_cases i <;> simp
  rw [h1, h2]
  rfl

/-- `eval_v ∘ (q ↦ t) = eval_{(t, v)}` as ring homomorphisms. -/
theorem lowTX_evalRingHom_comp_evQ (t v : ℂ) :
    (Polynomial.evalRingHom v).comp (lowTX_evQ t) = MvPolynomial.eval ![t, v] :=
  RingHom.ext fun c ↦ lowTX_eval_evQ t v c

/-- **Choice of a generic real slice.** For a nonzero `P` and `r > 0` there is a real
`t ∈ (0, r)`, transcendental over `ℚ`, with `P(t, u) ≠ 0`. -/
theorem lowTX_exists_good_q₀ (P : MvPolynomial ℕ (MvPolynomial (Fin 2) ℂ)) (hP : P ≠ 0)
    {r : ℝ} (hr : 0 < r) : ∃ t : ℝ, 0 < t ∧ t < r ∧ Transcendental ℚ (t : ℂ) ∧
      MvPolynomial.map (lowTX_evQ t) P ≠ 0 := by
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.1 hP
  set c := P.coeff m with hc
  obtain ⟨x, hx⟩ : ∃ x : Fin 2 → ℂ, MvPolynomial.eval x c ≠ 0 := by
    by_contra h
    push Not at h
    exact hm (MvPolynomial.funext fun x ↦ by simp [h x])
  set h1 : ℂ[X] := MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, Polynomial.C (x 1)] c with hh1
  have hev : ∀ s : ℂ, h1.eval s = MvPolynomial.eval ![s, x 1] c := by
    intro s
    rw [hh1, ← Polynomial.coe_evalRingHom, MvPolynomial.eval₂_comp_left]
    have e1 : (Polynomial.evalRingHom s).comp Polynomial.C = RingHom.id ℂ := by
      ext c
      simp
    have e2 : (Polynomial.evalRingHom s) ∘ ![Polynomial.X, Polynomial.C (x 1)] = ![s, x 1] := by
      funext i
      fin_cases i <;> simp
    rw [e1, e2]
    rfl
  have hx' : ![x 0, x 1] = x := by
    funext i
    fin_cases i <;> rfl
  have h1ne : h1 ≠ 0 := by
    intro h0
    have := hev (x 0)
    rw [h0, Polynomial.eval_zero, hx'] at this
    exact hx this.symm
  set A : Set ℝ := {t : ℝ | IsAlgebraic ℚ (t : ℂ)} ∪ {t : ℝ | h1.eval (t : ℂ) = 0} with hA
  have hAc : A.Countable := by
    refine Set.Countable.union ?_ ?_
    · exact (Algebraic.countable ℚ ℂ).preimage Complex.ofReal_injective
    · exact (Polynomial.finite_setOfPred_isRoot h1ne).countable.preimage
        Complex.ofReal_injective
  obtain ⟨t, ht, htA⟩ : ∃ t ∈ Set.Ioo 0 r, t ∉ A := by
    by_contra hcon
    push Not at hcon
    have : (Set.Ioo 0 r).Countable := hAc.mono hcon
    rw [Cardinal.Real.Ioo_countable_iff] at this
    linarith
  refine ⟨t, ht.1, ht.2, fun halg ↦ htA (Or.inl halg), fun h0 ↦ htA (Or.inr ?_)⟩
  have h2 : lowTX_evQ t c = 0 := by
    rw [hc, ← MvPolynomial.coeff_map, h0]
    rfl
  have h3 := congrArg (Polynomial.eval (x 1)) h2
  rw [lowTX_eval_evQ, Polynomial.eval_zero] at h3
  show h1.eval (t : ℂ) = 0
  rw [hev]
  exact h3

/-- **Reduction to slices.** If for every transcendental `t ∈ (0, r)` the slice `u ↦ G(t, u)`
satisfies no algebraic differential equation in `θ` on the slit disc of radius `r`, then `G`
satisfies none in `u` over `ℂ(q, u)` on the slit polydisc of radius `r`. -/
theorem lowTX_not_ADEuOnSet_of_slices {G : ℂ × ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hslice : ∀ t : ℝ, 0 < t → t < r → Transcendental ℚ (t : ℂ) →
      ¬ lowTX_ADEEulerOnSlit (fun u ↦ G ((t : ℂ), u)) r) :
    ¬ lowTX_ADEuOnSet G (lowTX_slit r) := by
  rintro ⟨P, hP0, hP⟩
  obtain ⟨t, ht0, htr, htt, hPt⟩ := lowTX_exists_good_q₀ P hP0 hr
  refine hslice t ht0 htr htt ⟨MvPolynomial.map (lowTX_evQ t) P, hPt, fun u hu hus ↦ ?_⟩
  have hmem : ((t : ℂ), u) ∈ lowTX_slit r := by
    refine ⟨⟨?_, hu⟩, Complex.ofReal_mem_slitPlane.2 ht0, hus⟩
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
    exact htr
  have h := hP _ hmem
  rw [MvPolynomial.eval₂_map, lowTX_evalRingHom_comp_evQ]
  have hj : (fun a ↦ (lowTX_theta^[a] fun u ↦ G ((t : ℂ), u)) u) =
      fun a ↦ (lowTA_deltaU^[a] G) ((t : ℂ), u) := by
    funext a
    rw [← lowTX_deltaU_iterate_slice]
  rw [hj]
  exact h

/-- The full partition function per site, as `B u^{-1/2} e^F` on slices. -/
theorem lowTX_partitionZ_slice (q₀ v : ℂ) :
    lowTX_partitionZ (q₀, v) = lowTX_sqrtFactor (Complex.exp (-(1 / 4) * Complex.log q₀)) v *
      Complex.exp (lowTA_F (q₀, v)) := by
  rw [lowTX_partitionZ, lowTX_pressure, lowTX_sqrtFactor,
    show -(1 / 4) * Complex.log (q₀, v).1 - 1 / 2 * Complex.log (q₀, v).2 + lowTA_F (q₀, v) =
      -(1 / 4) * Complex.log q₀ + -(1 / 2) * Complex.log v + lowTA_F (q₀, v) by
      simp only
      ring,
    Complex.exp_add, Complex.exp_add]

/-- **Full pressure and full partition function on the slit polydisc.** -/
theorem lowTX_full_not_ADEuOnSet (r : ℝ) (hr : 0 < r) (hrρ : r ≤ lowTA_rho) :
    ¬ lowTX_ADEuOnSet lowTX_pressure (lowTX_slit r) ∧
      ¬ lowTX_ADEuOnSet lowTX_partitionZ (lowTX_slit r) := by
  have hnorm : ∀ t : ℝ, 0 < t → t < r → ‖(t : ℂ)‖ < lowTA_rho := fun t ht0 htr ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
    linarith
  refine ⟨lowTX_not_ADEuOnSet_of_slices hr fun t ht0 htr htt ↦
      lowTX_pressureSlice_not_ADE t htt (hnorm t ht0 htr) r hr hrρ,
    lowTX_not_ADEuOnSet_of_slices hr fun t ht0 htr htt ↦
      lowTX_sqrtSlice_not_ADE t htt (hnorm t ht0 htr) r hr hrρ (Complex.exp_ne_zero _)
        fun v _ ↦ lowTX_partitionZ_slice _ v⟩

/-- `log e^y = y` for real `y`. -/
theorem lowTX_log_ofReal_exp (y : ℝ) : Complex.log ((Real.exp y : ℝ) : ℂ) = y := by
  rw [Complex.ofReal_exp, Complex.log_exp] <;> simp [Real.pi_pos.le, Real.pi_pos]

/-- **Physical normalisation.** `𝒫(e^{-4K_x}, e^{-4K_⊥}) = K_x + 2K_⊥ + F(e^{-4K_x}, e^{-4K_⊥})`. -/
theorem lowTX_pressure_phys (Kx Kp : ℝ) :
    lowTX_pressure ((Real.exp (-4 * Kx) : ℂ), (Real.exp (-4 * Kp) : ℂ)) =
      Kx + 2 * Kp + lowTA_F ((Real.exp (-4 * Kx) : ℂ), (Real.exp (-4 * Kp) : ℂ)) := by
  rw [lowTX_pressure]
  simp only
  rw [lowTX_log_ofReal_exp, lowTX_log_ofReal_exp]
  push_cast
  ring

/-- **`𝒵 = q^{-1/4} u^{-1/2} e^F`** on the slit polydisc. -/
theorem lowTX_partitionZ_cpow (x : ℂ × ℂ) (hx : x ∈ lowTX_slit lowTA_rho) :
    lowTX_partitionZ x =
      x.1 ^ (-(1 / 4) : ℂ) * x.2 ^ (-(1 / 2) : ℂ) * Complex.exp (lowTA_F x) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hx.2.1),
    Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hx.2.2), lowTX_partitionZ,
    lowTX_pressure, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  ring

/-- **`δ𝒫 = -½ + δF`** on the slit polydisc. -/
theorem lowTX_deltaU_pressure (x : ℂ × ℂ) (hx : x ∈ lowTX_slit lowTA_rho) :
    lowTA_deltaU lowTX_pressure x = -(1 / 2) + lowTA_deltaU lowTA_F x := by
  have h := lowTX_pressureSlice_jet hx.1.1 le_rfl 0 x.2 ⟨hx.1.2, hx.2.2⟩
  simp only [zero_add, Function.iterate_one, ↓reduceIte] at h
  exact h

/-- **`δ𝒵 = 𝒵 (-½ + δF)`** on the slit polydisc. -/
theorem lowTX_deltaU_partitionZ (x : ℂ × ℂ) (hx : x ∈ lowTX_slit lowTA_rho) :
    lowTA_deltaU lowTX_partitionZ x =
      lowTX_partitionZ x * (-(1 / 2) + lowTA_deltaU lowTA_F x) := by
  set G : ℂ → ℂ := fun v ↦ Complex.exp (lowTA_F (x.1, v)) with hG
  have hK : ∀ a, lowTX_DS1 (lowTX_kappa (lowTC_evalSlice lowTC_partition x.1) a)
      (lowTX_twistJet G a) lowTA_rho :=
    lowTX_DS1_twist (lowTX_DS1_slicePartition hx.1.1) lowTA_rho_pos
  have hKan : ∀ a, AnalyticOnNhd ℂ (lowTX_twistJet G a) (Metric.ball 0 lowTA_rho) := fun a ↦
    lowTX_DS1_analytic (hK a) lowTA_rho_pos
  have hjet := lowTX_twist_jets hKan (g := fun u ↦ lowTX_partitionZ (x.1, u))
    (fun v _ ↦ lowTX_partitionZ_slice x.1 v) 1 x.2 ⟨hx.1.2, hx.2.2⟩
  simp only [Function.iterate_one] at hjet
  have hF := (lowTX_analytic_sliceJet hx.1.1 0 x.2
    (mem_ball_zero_iff.2 hx.1.2)).differentiableAt.hasDerivAt
  simp only [Function.iterate_zero, id] at hF
  have hGd : deriv G x.2 = G x.2 * deriv (fun u ↦ lowTA_F (x.1, u)) x.2 := hF.cexp.deriv
  have hZ := lowTX_partitionZ_slice x.1 x.2
  simp only [Prod.mk.eta] at hZ
  show lowTX_theta (fun u ↦ lowTX_partitionZ (x.1, u)) x.2 = _
  rw [hjet, hZ]
  simp only [lowTX_twistJet, lowTX_theta, hGd, lowTA_deltaU]
  ring

end Ising3D
