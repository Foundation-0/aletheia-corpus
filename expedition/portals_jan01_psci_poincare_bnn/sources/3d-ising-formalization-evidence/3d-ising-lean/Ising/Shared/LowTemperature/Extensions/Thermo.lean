import Ising.Shared.LowTemperature.Extensions.Exp

/-!
# The low-temperature obstruction, supplements: corollary `lt:cor:thermo` on polydiscs

On every polydisc `|q|, |u| < r ≤ ρ`:

* `exp ∘ F` (the normalized partition function per site) is the sum of `exp f`
  (`lowTX_DSOn_partition`), so an analytic algebraic differential equation in `u` for it would be
  a formal one for `exp f` (`lowTA_ADEu_of_ADEuOn`), excluded by `lowTC_partition_not_ADEu`;
* the jets `δ^j F` are the sums of the formal jets `δ^j f` (`lowTA_DSOn_jet`), excluded by
  `lowTC_jet_not_ADEu`;
* the transverse response `2 - 4 δF` is the sum of `2 - 4 δf`; an equation for an affine image
  `a + b H` (`b ≠ 0`) is one for `H` (substitute `Y₀ ↦ a + b Y₀`, `Y_k ↦ b Y_k`), excluded for
  `H = δf`.

For real `K_x, K_⊥ > 6`, `∂/∂K_⊥ (K_x + 2K_⊥ + F(e^{-4K_x}, e^{-4K_⊥})) = 2 - 4 δF` by the chain
rule (`d e^{-4K}/dK = -4 e^{-4K}`). Also the linear (D-finite) case: `f` satisfies no linear
equation `Σ_i a_i(q, u) δ^i f = 0`.
-/

open Filter Topology

namespace Ising3D

/-! ## Formal affine images -/

/-- Polynomial coefficients mapped into the power series ring. -/
theorem lowTX_algebraMap_coe (p : MvPolynomial (Fin 2) ℂ) :
    algebraMap (MvPolynomial (Fin 2) ℂ) (MvPowerSeries (Fin 2) ℂ) p =
      (p : MvPowerSeries (Fin 2) ℂ) := by
  rw [MvPowerSeries.algebraMap_apply', Algebra.algebraMap_self, MvPowerSeries.map_id,
    RingHom.id_apply]

/-- `δ (c J) = c δJ` for a constant `c`. -/
theorem lowTX_delta_C_mul (b : ℂ) (J : MvPowerSeries (Fin 2) ℂ) :
    MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 (MvPowerSeries.C b * J) =
      MvPowerSeries.C b * (MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 J) := by
  rw [Derivation.leibniz, MvPowerSeries.pderiv_C, smul_zero, add_zero, smul_eq_mul]
  ring

/-- The Euler jets of an affine image: `δ^{k+1} (a + b H) = b δ^{k+1} H`. -/
theorem lowTX_mixedJet_affine (H : MvPowerSeries (Fin 2) ℂ) (a b : ℂ) (k : ℕ) :
    mixedJet (MvPowerSeries.C a + MvPowerSeries.C b * H) (k + 1) 0 =
      MvPowerSeries.C b * mixedJet H (k + 1) 0 := by
  induction k with
  | zero =>
    simp only [mixedJet, Function.iterate_zero, id, zero_add, Function.iterate_one]
    rw [map_add, MvPowerSeries.pderiv_C, zero_add, ← lowTX_delta_C_mul]
  | succ k ih =>
    simp only [mixedJet, Function.iterate_zero, id] at ih ⊢
    rw [Function.iterate_succ_apply', ih, lowTX_delta_C_mul, Function.iterate_succ_apply' _ (k + 1)]

/-- The substitution `Y₀ ↦ a + b Y₀`, `Y_k ↦ b Y_k` (`k ≥ 1`) of the jet variables. -/
noncomputable def lowTX_affSub (a b : ℂ) (k : ℕ) : MvPolynomial ℕ (MvPolynomial (Fin 2) ℂ) :=
  if k = 0 then
    MvPolynomial.C (MvPolynomial.C a) + MvPolynomial.C (MvPolynomial.C b) * MvPolynomial.X 0
  else MvPolynomial.C (MvPolynomial.C b) * MvPolynomial.X k

/-- Composition of two affine substitutions with `a + b c = 0`, `b d = 1` is the identity. -/
theorem lowTX_affSub_comp (a b c d : ℂ) (h1 : a + b * c = 0) (h2 : b * d = 1)
    (P : MvPolynomial ℕ (MvPolynomial (Fin 2) ℂ)) :
    MvPolynomial.aeval (lowTX_affSub c d) (MvPolynomial.aeval (lowTX_affSub a b) P) = P := by
  rw [MvPolynomial.comp_aeval_apply]
  have h : (fun i ↦ MvPolynomial.aeval (lowTX_affSub c d) (lowTX_affSub a b i)) =
      MvPolynomial.X := by
    funext i
    by_cases hi : i = 0
    · subst hi
      simp only [lowTX_affSub, ↓reduceIte, map_add, map_mul, MvPolynomial.aeval_C,
        MvPolynomial.aeval_X, MvPolynomial.algebraMap_eq]
      calc MvPolynomial.C (MvPolynomial.C a) + MvPolynomial.C (MvPolynomial.C b) *
            (MvPolynomial.C (MvPolynomial.C c) + MvPolynomial.C (MvPolynomial.C d) *
              (MvPolynomial.X 0 : MvPolynomial ℕ (MvPolynomial (Fin 2) ℂ)))
          = MvPolynomial.C (MvPolynomial.C (a + b * c)) +
              MvPolynomial.C (MvPolynomial.C (b * d)) * MvPolynomial.X 0 := by
            simp only [map_add, map_mul]
            ring
        _ = MvPolynomial.X 0 := by rw [h1, h2]; simp
    · simp only [lowTX_affSub, hi, ↓reduceIte, map_mul, MvPolynomial.aeval_C,
        MvPolynomial.aeval_X, MvPolynomial.algebraMap_eq]
      calc MvPolynomial.C (MvPolynomial.C b) * (MvPolynomial.C (MvPolynomial.C d) *
            (MvPolynomial.X i : MvPolynomial ℕ (MvPolynomial (Fin 2) ℂ)))
          = MvPolynomial.C (MvPolynomial.C (b * d)) * MvPolynomial.X i := by
            simp only [map_mul]
            ring
        _ = MvPolynomial.X i := by rw [h2]; simp
  rw [h, MvPolynomial.aeval_X_left_apply]

/-- **Affine images.** An algebraic differential equation in `u` for `a + b H`, `b ≠ 0`, gives
one for `H`. -/
theorem lowTX_ADEu_of_affine (H : MvPowerSeries (Fin 2) ℂ) (a b : ℂ) (hb : b ≠ 0)
    (h : lowT_SatisfiesADEu (MvPowerSeries.C a + MvPowerSeries.C b * H)) :
    lowT_SatisfiesADEu H := by
  obtain ⟨P, hP0, hP⟩ := h
  refine ⟨MvPolynomial.aeval (lowTX_affSub a b) P, fun h0 ↦ hP0 ?_, ?_⟩
  · rw [← lowTX_affSub_comp a b (-a / b) b⁻¹ (by field_simp; ring) (by field_simp) P, h0,
      map_zero]
  · rw [MvPolynomial.comp_aeval_apply]
    convert hP using 3
    funext i
    rcases i with _ | k
    · simp only [lowTX_affSub, ↓reduceIte, map_add, map_mul, MvPolynomial.aeval_C,
        MvPolynomial.aeval_X, lowTX_algebraMap_coe, MvPolynomial.coe_C]
      simp [mixedJet]
    · simp only [lowTX_affSub, Nat.add_one_ne_zero, ↓reduceIte, map_mul, MvPolynomial.aeval_C,
        MvPolynomial.aeval_X, lowTX_algebraMap_coe, MvPolynomial.coe_C]
      exact (lowTX_mixedJet_affine H a b k).symm

/-- `δf = mixedJet f 1 0`. -/
theorem lowTX_mixedJet_one (φ : MvPowerSeries (Fin 2) ℂ) :
    mixedJet φ 1 0 = MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 φ := by
  simp [mixedJet]

/-- **Transverse response, formal.** `2 - 4 δf` satisfies no algebraic differential equation
in `u`. -/
theorem lowTX_response_not_ADEu :
    ¬ lowT_SatisfiesADEu (MvPowerSeries.C 2 + MvPowerSeries.C (-4) *
      mixedJet (MvPowerSeries.map (algebraMap ℚ ℂ) lowT_freeEnergy) 1 0) :=
  fun h ↦ lowTC_jet_not_ADEu 1 (lowTX_ADEu_of_affine _ 2 (-4) (by norm_num) h)

/-! ## Analytic forms -/

/-- `F` is the sum of `f` on every polydisc of radius `r ≤ ρ`. -/
theorem lowTX_DSOn_F_le {r : ℝ} (hr : r ≤ lowTA_rho) :
    lowTA_DSOn (MvPowerSeries.map (algebraMap ℚ ℂ) lowT_freeEnergy) lowTA_F r :=
  lowTX_DSOn_mono lowTA_DSOn_F hr

/-- **Normalized partition function per site.** -/
theorem lowTX_partition_not_ADEuOn (r : ℝ) (hr : 0 < r) (hrρ : r ≤ lowTA_rho) :
    ¬ lowTA_ADEuOn (fun x ↦ Complex.exp (lowTA_F x)) r ∧
      ¬ lowTA_ADEuOrdOn (fun x ↦ Complex.exp (lowTA_F x)) r :=
  ⟨fun h ↦ lowTC_partition_not_ADEu
      (lowTA_ADEu_of_ADEuOn hr (lowTX_DSOn_mono lowTX_DSOn_partition hrρ) h),
    fun h ↦ lowTC_partition_not_ADEuOrd
      (lowTA_ADEuOrd_of_ADEuOrdOn hr (lowTX_DSOn_mono lowTX_DSOn_partition hrρ) h)⟩

/-- **Euler derivatives of the reduced pressure.** -/
theorem lowTX_jet_not_ADEuOn (j : ℕ) (r : ℝ) (hr : 0 < r) (hrρ : r ≤ lowTA_rho) :
    ¬ lowTA_ADEuOn (lowTA_deltaU^[j] lowTA_F) r ∧
      ¬ lowTA_ADEuOrdOn (lowTA_deltaU^[j] lowTA_F) r :=
  ⟨fun h ↦ lowTC_jet_not_ADEu j
      (lowTA_ADEu_of_ADEuOn hr (lowTA_DSOn_jet (lowTX_DSOn_F_le hrρ) j) h),
    fun h ↦ lowTC_jet_not_ADEuOrd j
      (lowTA_ADEuOrd_of_ADEuOrdOn hr (lowTA_DSOn_jet (lowTX_DSOn_F_le hrρ) j) h)⟩

/-- The transverse response `2 - 4 δF` is the sum of `2 - 4 δf`. -/
theorem lowTX_DSOn_response {r : ℝ} (hrρ : r ≤ lowTA_rho) :
    lowTA_DSOn (MvPowerSeries.C 2 + MvPowerSeries.C (-4) *
        mixedJet (MvPowerSeries.map (algebraMap ℚ ℂ) lowT_freeEnergy) 1 0)
      (fun x ↦ 2 - 4 * lowTA_deltaU lowTA_F x) r := by
  rw [lowTX_mixedJet_one]
  refine lowTA_DSOn_congr (lowTX_DSOn_affine (lowTA_DSOn_deltaU (lowTX_DSOn_F_le hrρ)) 2 (-4))
    fun x _ ↦ ?_
  ring

/-- **Transverse response.** -/
theorem lowTX_response_not_ADEuOn (r : ℝ) (hr : 0 < r) (hrρ : r ≤ lowTA_rho) :
    ¬ lowTA_ADEuOn (fun x ↦ 2 - 4 * lowTA_deltaU lowTA_F x) r ∧
      ¬ lowTA_ADEuOrdOn (fun x ↦ 2 - 4 * lowTA_deltaU lowTA_F x) r :=
  ⟨fun h ↦ lowTX_response_not_ADEu (lowTA_ADEu_of_ADEuOn hr (lowTX_DSOn_response hrρ) h),
    fun h ↦ lowTX_response_not_ADEu (lowT_ADEu_of_ADEuOrd _
      (lowTA_ADEuOrd_of_ADEuOrdOn hr (lowTX_DSOn_response hrρ) h))⟩

/-- The point `(e^{-4K_x}, e^{-4K_⊥})` lies in the polydisc of radius `ρ` for `K_x, K_⊥ > 6`. -/
theorem lowTX_mem_polydisc_exp {Kx Kp : ℝ} (hx : 6 < Kx) (hp : 6 < Kp) :
    ((Real.exp (-4 * Kx) : ℂ), (Real.exp (-4 * Kp) : ℂ)) ∈ lowTA_polydisc lowTA_rho := by
  refine ⟨?_, ?_⟩
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_lt_exp.2 (by linarith)
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_lt_exp.2 (by linarith)

/-- **The transverse response is `∂/∂K_⊥` of the pressure** (complex form). -/
theorem lowTX_hasDerivAt_pressure (Kx Kp : ℝ) (hx : 6 < Kx) (hp : 6 < Kp) :
    HasDerivAt (fun K : ℝ ↦ (Kx : ℂ) + 2 * K +
        lowTA_F ((Real.exp (-4 * Kx) : ℂ), (Real.exp (-4 * K) : ℂ)))
      (2 - 4 * lowTA_deltaU lowTA_F ((Real.exp (-4 * Kx) : ℂ), (Real.exp (-4 * Kp) : ℂ)))
      Kp := by
  set q : ℂ := (Real.exp (-4 * Kx) : ℂ) with hq
  have hmem := lowTX_mem_polydisc_exp hx hp
  have hF : HasDerivAt (fun u ↦ lowTA_F (q, u))
      (deriv (fun u ↦ lowTA_F (q, u)) (Real.exp (-4 * Kp) : ℂ)) (Real.exp (-4 * Kp) : ℂ) := by
    have ha : AnalyticAt ℂ (fun u ↦ lowTA_F (q, u)) (Real.exp (-4 * Kp) : ℂ) :=
      AnalyticAt.comp (f := fun u : ℂ ↦ (q, u)) (lowTA_analyticOnNhd_F _ hmem)
        (analyticAt_const.prod analyticAt_id)
    exact ha.differentiableAt.hasDerivAt
  have hexp : HasDerivAt (fun K : ℝ ↦ ((Real.exp (-4 * K) : ℝ) : ℂ))
      ((Real.exp (-4 * Kp) * (-4 * 1) : ℝ) : ℂ) Kp :=
    (((hasDerivAt_id Kp).const_mul (-4)).exp).ofReal_comp
  have hcomp := hF.comp Kp hexp
  have hlin : HasDerivAt (fun K : ℝ ↦ (Kx : ℂ) + 2 * (K : ℂ)) (0 + 2 * 1) Kp :=
    (hasDerivAt_const Kp (Kx : ℂ)).add (((hasDerivAt_id Kp).ofReal_comp).const_mul 2)
  convert hlin.add hcomp using 1
  · funext K
    rfl
  · simp only [lowTA_deltaU]
    push_cast
    ring

/-- **The transverse response is `∂/∂K_⊥` of the physical pressure** (real form). -/
theorem lowTX_hasDerivAt_pressure_re (Kx Kp : ℝ) (hx : 6 < Kx) (hp : 6 < Kp) :
    HasDerivAt (fun K : ℝ ↦ Kx + 2 * K +
        (lowTA_F ((Real.exp (-4 * Kx) : ℂ), (Real.exp (-4 * K) : ℂ))).re)
      (2 - 4 * (lowTA_deltaU lowTA_F
        ((Real.exp (-4 * Kx) : ℂ), (Real.exp (-4 * Kp) : ℂ))).re) Kp := by
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt Kp (lowTX_hasDerivAt_pressure Kx Kp hx hp)
  convert h using 1
  · funext K
    simp
  · simp

/-- **No linear equation.** `f` is not D-finite in `u` over `ℂ(q, u)`: no nonzero family of
polynomial coefficients `a_i` has `Σ_i a_i δ^i f = 0`. -/
theorem lowTX_not_DFiniteU :
    ¬ ∃ a : ℕ →₀ MvPolynomial (Fin 2) ℂ, a ≠ 0 ∧
      (a.sum fun i c ↦ (c : MvPowerSeries (Fin 2) ℂ) *
        mixedJet (MvPowerSeries.map (algebraMap ℚ ℂ) lowT_freeEnergy) i 0) = 0 := by
  rintro ⟨a, ha, h⟩
  apply lowT_formal_main.2.2.2.1
  obtain ⟨j, hj⟩ : ∃ j, a j ≠ 0 := by
    by_contra hc
    push Not at hc
    exact ha (Finsupp.ext hc)
  refine ⟨a.sum fun i c ↦ MvPolynomial.C c * MvPolynomial.X i, fun h0 ↦ hj ?_, ?_⟩
  · have hc := congrArg (fun p : MvPolynomial ℕ (MvPolynomial (Fin 2) ℂ) ↦
      p.coeff (Finsupp.single j 1)) h0
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.sum, MvPolynomial.coeff_sum] at hc
    simp only [MvPolynomial.C_mul_X_eq_monomial, MvPolynomial.coeff_monomial,
      Finsupp.single_left_inj one_ne_zero] at hc
    rw [Finset.sum_ite_eq'] at hc
    split_ifs at hc with hmem
    · exact hc
    · exact Finsupp.notMem_support_iff.1 hmem
  · rw [Finsupp.sum, map_sum]
    rw [Finsupp.sum] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, lowTX_algebraMap_coe]

end Ising3D
