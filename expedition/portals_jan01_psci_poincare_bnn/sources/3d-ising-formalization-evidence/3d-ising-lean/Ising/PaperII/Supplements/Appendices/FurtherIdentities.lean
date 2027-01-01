import Ising.PaperII.Arithmetic.Supports.Main
import Ising.PaperII.Moments.Tori.Weak
import Ising.PaperII.Pressure.LeeYang.Definitions

set_option autoImplicit false

/-!
# Paper II, appendices: remaining assertions in the running text

Short clauses of Appendices A, B, C and E that the first audit had classified as remarks.

* App. A l.107-109: supports with fewer than `m` vertices contribute at order `m`
  (`p2T_small_support`).
* App. B l.41-53: the measure of the cited reference, of mass `1/2` on `[0, π]`, its cosine moments
  `G_n/2` and its power moments `4⁻ⁿ C_n(y)` (`p2T_half`, `p2T_half_spec`).
* App. C l.72-73: the ground-state energy per spin is `-3J` (`p2T_ground_state`).
* App. E l.41-54: the two conditional scaling statements (`p2T_scaling_exponent`,
  `p2T_log_derivative`, `p2T_log_derivative_powers`). The existence of the exponents and the
  hyperscaling relation are cited physics and are not asserted here.
* Section 4.1, l.151-157: the fields `h` and `-h` give the same `ξ ∈ (0, ξ₀]`, the two branches meet
  at `h = 0`, and `ξ = 0` at `y = 1` (`p2T_xi_range`).
-/

open Filter Topology MeasureTheory

open scoped ENNReal

namespace Ising3D

/-- (App. A l.107-109) "A vertex fugacity can occur to a power greater than one in a monomial of
`log Q_G`, so supports with fewer than `m` vertices must be included": a single vertex contributes
`U_2({x}) = -y⁶ ≠ 0` at order `m = 2`, on every simple graph. -/
theorem p2T_small_support {W : Type*} [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (x : W) :
    ({x} : Finset W).card < 2 ∧ p2J_U (p2J_wt G) 2 {x} = -Polynomial.X ^ 6 ∧
      p2J_U (p2J_wt G) 2 {x} ≠ 0 := by
  have hw0 : p2J_wt G ∅ = 1 := p2J_gwt_empty 3 G
  have hw1 : p2J_wt G {x} = Polynomial.X ^ 3 := by
    have he : p2B_edgesIn G {x} = 0 := by
      rw [p2B_edgesIn, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e he
      rw [Finset.sym2_singleton, Finset.mem_singleton] at he
      subst he
      simp
    rw [p2J_wt, p2J_gwt, he, Finset.card_singleton]
  have hg0 : exAH_gen (p2J_wt G) ∅ = 1 := by
    rw [exAH_gen, Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, hw0,
      Polynomial.monomial_zero_one]
  have hg1 : exAH_gen (p2J_wt G) {x} = 1 + Polynomial.monomial 1 (Polynomial.X ^ 3) := by
    have hp : ({x} : Finset W).powerset = {∅, {x}} := by
      ext S
      simp [Finset.subset_singleton_iff]
    rw [exAH_gen, hp, Finset.sum_pair (Finset.singleton_nonempty x).ne_empty.symm,
      Finset.card_empty, hw0, Finset.card_singleton, hw1, Polynomial.monomial_zero_one]
  have h1 : p2J_U (p2J_wt G) 2 {x} = -Polynomial.X ^ 6 := by
    have hp : ({x} : Finset W).powerset = {∅, {x}} := by
      ext S
      simp [Finset.subset_singleton_iff]
    rw [p2J_U, hp, Finset.sum_pair (Finset.singleton_nonempty x).ne_empty.symm, hg0, hg1,
      (p2J_cubic_log 1 (by simp)).2.1,
      (p2J_cubic_log (1 + Polynomial.monomial 1 (Polynomial.X ^ 3)) (by
        simp [Polynomial.coeff_monomial])).2.1]
    simp [Polynomial.coeff_one, Polynomial.coeff_monomial]
    ring
  refine ⟨by simp, h1, ?_⟩
  rw [h1]
  exact neg_ne_zero.mpr (pow_ne_zero 6 Polynomial.X_ne_zero)

/-- (App. B l.41-46) The measure of the cited reference: one half of the image of the Lee–Yang
measure on the circle under `z = e^{iθ} ↦ |θ| ∈ [0, π]`. -/
noncomputable def p2T_half (K : ℝ) : Measure ℝ :=
  (2⁻¹ : ℝ≥0∞) • (exAH_mu K).map fun z : Circle ↦ |Complex.arg (z : ℂ)|

/-- `z ↦ |arg z|` is measurable on the circle. -/
theorem p2T_measurable_abs_arg : Measurable fun z : Circle ↦ |Complex.arg (z : ℂ)| :=
  (Complex.measurable_arg.comp measurable_subtypeVal).abs

/-- A point of the circle is `e^{iθ}` for its argument `θ`. -/
theorem p2T_circle_arg (z : Circle) : Complex.exp (Complex.arg (z : ℂ) * Complex.I) = z := by
  have h := Complex.norm_mul_exp_arg_mul_I (z : ℂ)
  rwa [Circle.norm_coe, Complex.ofReal_one, one_mul] at h

/-- `cos(n |arg z|) = Re zⁿ` on the circle. -/
theorem p2T_cos_arg (z : Circle) (n : ℕ) :
    Real.cos (n * |Complex.arg (z : ℂ)|) = ((z : ℂ) ^ n).re := by
  have h1 : Real.cos (n * |Complex.arg (z : ℂ)|) = Real.cos (n * Complex.arg (z : ℂ)) := by
    rcases abs_choice (Complex.arg (z : ℂ)) with h | h
    · rw [h]
    · rw [h, mul_neg, Real.cos_neg]
  rw [h1, ← p2T_circle_arg z, ← Complex.exp_natCast_mul, ← mul_assoc, ← Complex.ofReal_natCast,
    ← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re, p2T_circle_arg z]

/-- (App. B l.41-53) **Comparison of normalizations.** For `K ≥ 0`, `y = e^{-4K}`: the measure
`p2T_half K` is carried by `[0, π]` and has mass `1/2`; its image under `θ ↦ e^{iθ}` plus the image
under the reflection `θ ↦ e^{-iθ}` is the probability measure on the circle; its cosine moments are
`G_n(y)/2`; and its power moments `μ_n = ∫ cos^{2n}(θ/2)` are `½ m_n(y) = 4⁻ⁿ C_n(y)`, so that
`4ⁿ μ_n = (1 - y)ⁿ B_n(y)` with `B_n ∈ ℤ[y]`. -/
theorem p2T_half_spec (K : ℝ) (hK : 0 ≤ K) :
    p2T_half K Set.univ = 2⁻¹ ∧ p2T_half K (Set.Icc 0 Real.pi)ᶜ = 0 ∧
      (p2T_half K).map (fun θ ↦ Circle.exp θ) + (p2T_half K).map (fun θ ↦ Circle.exp (-θ)) =
        exAH_mu K ∧
      ∀ n : ℕ, 1 ≤ n →
        ∫ θ, Real.cos (n * θ) ∂(p2T_half K) =
            Polynomial.aeval (exAE_y K) (exAE_q n) / 2 ∧
          ∫ θ, Real.cos (θ / 2) ^ (2 * n) ∂(p2T_half K) = 1 / 2 * exAE_M n K ∧
          ∫ θ, Real.cos (θ / 2) ^ (2 * n) ∂(p2T_half K) =
            Polynomial.aeval (exAE_y K) (exAE_C n) / 4 ^ n ∧
          4 ^ n * ∫ θ, Real.cos (θ / 2) ^ (2 * n) ∂(p2T_half K) =
            (1 - exAE_y K) ^ n * Polynomial.aeval (exAE_y K) (exAE_B n) := by
  obtain ⟨hprob, hinv, hmom⟩ := exAH_mu_spec K hK
  have hm := p2T_measurable_abs_arg
  have hint : ∀ f : ℝ → ℝ, Continuous f → ∫ θ, f θ ∂(p2T_half K) =
      1 / 2 * ∫ z : Circle, f |Complex.arg (z : ℂ)| ∂(exAH_mu K) := by
    intro f hf
    rw [p2T_half, integral_smul_measure, integral_map hm.aemeasurable
      hf.aestronglyMeasurable]
    simp
  refine ⟨?_, ?_, ?_, fun n hn ↦ ?_⟩
  · rw [p2T_half, smul_apply, Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ,
      measure_univ, smul_eq_mul, mul_one]
  · rw [p2T_half, smul_apply, Measure.map_apply hm measurableSet_Icc.compl]
    have h : (fun z : Circle ↦ |Complex.arg (z : ℂ)|) ⁻¹' (Set.Icc 0 Real.pi)ᶜ = ∅ := by
      ext z
      simp [Complex.abs_arg_le_pi]
    rw [h, measure_empty, smul_zero]
  · have he : Measurable fun θ : ℝ ↦ Circle.exp θ := Circle.exp.continuous.measurable
    have he' : Measurable fun θ : ℝ ↦ Circle.exp (-θ) := he.comp measurable_neg
    have hpt : ∀ z : Circle, (Circle.exp |Complex.arg (z : ℂ)| = z ∧
        Circle.exp (-|Complex.arg (z : ℂ)|) = z⁻¹) ∨
        (Circle.exp |Complex.arg (z : ℂ)| = z⁻¹ ∧ Circle.exp (-|Complex.arg (z : ℂ)|) = z) := by
      intro z
      have h0 : Circle.exp (Complex.arg (z : ℂ)) = z := Circle.exp_arg z
      rcases abs_choice (Complex.arg (z : ℂ)) with h | h
      · exact Or.inl ⟨by rw [h, h0], by rw [h, Circle.exp_neg, h0]⟩
      · exact Or.inr ⟨by rw [h, Circle.exp_neg, h0], by rw [h, neg_neg, h0]⟩
    ext A hA
    have h1 : MeasurableSet ((fun z : Circle ↦ z⁻¹) ⁻¹' A) := measurable_inv hA
    have h2 : exAH_mu K ((fun z : Circle ↦ z⁻¹) ⁻¹' A) = exAH_mu K A := by
      rw [← Measure.map_apply measurable_inv hA, hinv]
    rw [add_apply, Measure.map_apply he hA, Measure.map_apply he' hA, p2T_half,
      smul_apply, smul_apply, Measure.map_apply hm (he hA),
      Measure.map_apply hm (he' hA), ← smul_add]
    have h3 : exAH_mu K ((fun z : Circle ↦ |Complex.arg (z : ℂ)|) ⁻¹'
          ((fun θ : ℝ ↦ Circle.exp θ) ⁻¹' A)) +
        exAH_mu K ((fun z : Circle ↦ |Complex.arg (z : ℂ)|) ⁻¹'
          ((fun θ : ℝ ↦ Circle.exp (-θ)) ⁻¹' A)) =
        exAH_mu K A + exAH_mu K ((fun z : Circle ↦ z⁻¹) ⁻¹' A) := by
      rw [← lintegral_indicator_one (hm (he hA)), ← lintegral_indicator_one (hm (he' hA)),
        ← lintegral_indicator_one hA, ← lintegral_indicator_one h1,
        ← lintegral_add_left (measurable_one.indicator (hm (he hA))),
        ← lintegral_add_left (measurable_one.indicator hA)]
      refine lintegral_congr fun z ↦ ?_
      change A.indicator 1 (Circle.exp |Complex.arg (z : ℂ)|) +
          A.indicator 1 (Circle.exp (-|Complex.arg (z : ℂ)|)) =
        (A.indicator 1 z + A.indicator 1 z⁻¹ : ℝ≥0∞)
      rcases hpt z with ⟨h4, h5⟩ | ⟨h4, h5⟩
      · rw [h4, h5]
      · rw [h4, h5, add_comm]
    rw [h3, h2, ← two_mul, smul_eq_mul, ← mul_assoc,
      ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  · have hcos : ∫ θ, Real.cos (n * θ) ∂(p2T_half K) =
        Polynomial.aeval (exAE_y K) (exAE_q n) / 2 := by
      rw [hint _ (by fun_prop), integral_congr_ae
        (Eventually.of_forall fun z ↦ p2T_cos_arg z n), hmom n hn, exAE_q_eval_y]
      ring
    have hpow : ∫ θ, Real.cos (θ / 2) ^ (2 * n) ∂(p2T_half K) =
        Polynomial.aeval (exAE_y K) (exAE_C n) / 4 ^ n := by
      have h1 : ∫ z : Circle, Real.cos (|Complex.arg (z : ℂ)| / 2) ^ (2 * n) ∂(exAH_mu K) =
          ∫ t, t ^ n ∂(exAH_nu K) := by
        rw [exAH_nu, integral_map exAH_foldCircle_continuous.measurable.aemeasurable
          (by fun_prop)]
        refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
        have h2 := p2T_cos_arg z 1
        rw [Nat.cast_one, one_mul, pow_one] at h2
        simp only
        rw [pow_mul, Real.cos_sq, mul_div_cancel₀ _ two_ne_zero, h2]
        congr 1
        ring
      rw [hint _ (by fun_prop), h1, exAH_nu_moment_C K hK n hn]
      ring
    have hB : Polynomial.aeval (exAE_y K) (exAE_C n) =
        (1 - exAE_y K) ^ n * Polynomial.aeval (exAE_y K) (exAE_B n) := by
      rw [(exAE_height_divisibility n hn).1]
      simp
    refine ⟨hcos, ?_, hpow, ?_⟩
    · rw [hpow, hB, exAE_M, ite_eq_right (by omega), exAE_d, div_pow]
      ring
    · rw [hpow, hB]
      field_simp

/-- (App. C l.72-73) "The ground-state energy per spin is `-3J`": for a ferromagnetic coupling
`J ≥ 0` the smallest value of the zero-field energy `-J Σ_{bonds} σ_i σ_j` per spin on a periodic
cube is `-3J`; it is attained by the configuration with all spins equal. -/
theorem p2T_ground_state (L : ℕ) [NeZero L] (J : ℝ) (hJ : 0 ≤ J) :
    IsLeast (Set.range fun S : Finset (InfraSite L) ↦
      -J * (∑ b : InfraSite L × Fin 3, spin S b.1 * spin S (b.1 + infraUnit L b.2)) /
        (L : ℝ) ^ 3) (-3 * J) := by
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have hL : (0 : ℝ) < (L : ℝ) ^ 3 := by
    have := Nat.pos_of_ne_zero (NeZero.ne L)
    positivity
  have hcard : (Fintype.card (InfraSite L × Fin 3) : ℝ) = 3 * (L : ℝ) ^ 3 := by
    rw [Fintype.card_prod, Fintype.card_fin, show Fintype.card (InfraSite L) = L ^ 3 by
      simp [InfraSite, ZMod.card]]
    push_cast
    ring
  constructor
  · refine ⟨∅, ?_⟩
    have h : ∑ b : InfraSite L × Fin 3, spin (∅ : Finset (InfraSite L)) b.1 *
        spin ∅ (b.1 + infraUnit L b.2) = 3 * (L : ℝ) ^ 3 := by
      rw [← hcard]
      simp [spin]
    simp only
    rw [h]
    field_simp
  · rintro _ ⟨S, rfl⟩
    have h : ∑ b : InfraSite L × Fin 3, spin S b.1 * spin S (b.1 + infraUnit L b.2) ≤
        3 * (L : ℝ) ^ 3 := by
      rw [← hcard, ← nsmul_one, ← Finset.card_univ, ← Finset.sum_const]
      refine Finset.sum_le_sum fun b _ ↦ ?_
      unfold spin
      split_ifs <;> norm_num
    simp only
    rw [le_div_iff₀ hL]
    nlinarith

/-- (App. E l.41-49) **The conditional scaling statement.** Let `g = 2Y/ℓ³` have a finite nonzero
limit and let `ℓ → ∞` with exponent `ν` as `K ↑ K_c`, the exponent of `f` being the limit of
`log f / (-log(K_c - K))`. Then `|Y| → ∞`, with exponent `3ν`. -/
theorem p2T_scaling_exponent (Y l : ℝ → ℝ) (Kc ν g : ℝ) (hg : g ≠ 0)
    (hl : Tendsto l (𝓝[<] Kc) atTop)
    (hν : Tendsto (fun K ↦ Real.log (l K) / -Real.log (Kc - K)) (𝓝[<] Kc) (𝓝 ν))
    (hY : Tendsto (fun K ↦ 2 * Y K / l K ^ 3) (𝓝[<] Kc) (𝓝 g)) :
    Tendsto (fun K ↦ |Y K|) (𝓝[<] Kc) atTop ∧
      Tendsto (fun K ↦ Real.log |Y K| / -Real.log (Kc - K)) (𝓝[<] Kc) (𝓝 (3 * ν)) := by
  have hl0 : ∀ᶠ K in 𝓝[<] Kc, 0 < l K := hl.eventually_gt_atTop 0
  have hY0 : ∀ᶠ K in 𝓝[<] Kc, 2 * Y K / l K ^ 3 ≠ 0 := hY.eventually_ne hg
  have hsub : Tendsto (fun K ↦ Kc - K) (𝓝[<] Kc) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h : Tendsto (fun K ↦ Kc - K) (𝓝 Kc) (𝓝 (Kc - Kc)) := tendsto_const_nhds.sub tendsto_id
      rw [sub_self] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with K hK
      exact sub_pos.mpr (Set.mem_Iio.mp hK)
  have hlog : Tendsto (fun K ↦ -Real.log (Kc - K)) (𝓝[<] Kc) atTop :=
    tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hsub)
  have heq : ∀ᶠ K in 𝓝[<] Kc, |Y K| = |2 * Y K / l K ^ 3| / 2 * l K ^ 3 := by
    filter_upwards [hl0] with K hK
    rw [abs_div, abs_mul, abs_two, abs_of_pos (pow_pos hK 3)]
    field_simp
  constructor
  · refine Tendsto.congr' (heq.mono fun K h ↦ h.symm) ?_
    exact Tendsto.pos_mul_atTop (half_pos (abs_pos.mpr hg)) (hY.abs.div_const 2)
      ((tendsto_pow_atTop three_ne_zero).comp hl)
  · have h1 : Tendsto (fun K ↦ Real.log (|2 * Y K / l K ^ 3| / 2) / -Real.log (Kc - K) +
        3 * (Real.log (l K) / -Real.log (Kc - K))) (𝓝[<] Kc) (𝓝 (0 + 3 * ν)) := by
      refine Tendsto.add ?_ (hν.const_mul 3)
      exact ((hY.abs.div_const 2).log (half_pos (abs_pos.mpr hg)).ne').div_atTop hlog
    rw [zero_add] at h1
    refine h1.congr' ?_
    filter_upwards [heq, hl0, hY0] with K h hK hne
    rw [h, Real.log_mul (half_pos (abs_pos.mpr hne)).ne' (pow_pos hK 3).ne', Real.log_pow]
    push_cast
    ring

/-- (App. E l.51-54) **The logarithmic derivative.** Let
`Y(τ) = A (τ_c - τ)^{-a} (1 + r(τ_c - τ))` below `τ_c`, with `A ≠ 0`, `r(x) → 0` and `x r'(x) → 0`
as `x ↓ 0` ("the corrections to scaling can be differentiated term by term"). Then
`(τ_c - τ) Y'(τ)/Y(τ) → a` as `τ ↑ τ_c`; the paper's case is `a = 3ν`, `τ = tanh K`. -/
theorem p2T_log_derivative (A a τc : ℝ) (hA : A ≠ 0) (r r' : ℝ → ℝ)
    (hr : Tendsto r (𝓝[>] 0) (𝓝 0)) (hr' : Tendsto (fun x ↦ x * r' x) (𝓝[>] 0) (𝓝 0))
    (hd : ∀ᶠ x in 𝓝[>] (0 : ℝ), HasDerivAt r (r' x) x) :
    Tendsto (fun τ ↦ (τc - τ) *
        (deriv (fun τ ↦ A * (τc - τ) ^ (-a) * (1 + r (τc - τ))) τ /
          (A * (τc - τ) ^ (-a) * (1 + r (τc - τ))))) (𝓝[<] τc) (𝓝 a) := by
  have hsub : Tendsto (fun τ ↦ τc - τ) (𝓝[<] τc) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h : Tendsto (fun τ ↦ τc - τ) (𝓝 τc) (𝓝 (τc - τc)) := tendsto_const_nhds.sub tendsto_id
      rw [sub_self] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with τ hτ
      exact sub_pos.mpr (Set.mem_Iio.mp hτ)
  have h1 : Tendsto (fun x ↦ a - x * r' x / (1 + r x)) (𝓝[>] 0) (𝓝 (a - 0 / (1 + 0))) :=
    tendsto_const_nhds.sub (hr'.div (tendsto_const_nhds.add hr) (by norm_num))
  rw [zero_div, sub_zero] at h1
  have h2 : ∀ᶠ x in 𝓝[>] (0 : ℝ), 1 + r x ≠ 0 := by
    have h : Tendsto (fun x ↦ 1 + r x) (𝓝[>] 0) (𝓝 (1 + 0)) := tendsto_const_nhds.add hr
    exact h.eventually_ne (by norm_num)
  refine (h1.comp hsub).congr' ?_
  filter_upwards [hsub.eventually hd, hsub.eventually h2, self_mem_nhdsWithin] with τ hτ hne hlt
  have hx : 0 < τc - τ := sub_pos.mpr (Set.mem_Iio.mp hlt)
  have h3 : HasDerivAt (fun τ ↦ τc - τ) (-1) τ := by
    simpa using (hasDerivAt_id τ).const_sub τc
  have h4 : HasDerivAt (fun τ ↦ (τc - τ) ^ (-a)) (-1 * -a * (τc - τ) ^ (-a - 1)) τ :=
    h3.rpow_const (Or.inl hx.ne')
  have h5 : HasDerivAt (fun τ ↦ 1 + r (τc - τ)) (r' (τc - τ) * -1) τ :=
    (hτ.comp τ h3).const_add 1
  rw [((h4.const_mul A).fun_mul h5).deriv, Function.comp_apply, Real.rpow_sub_one hx.ne']
  have hp : (τc - τ) ^ (-a) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  field_simp
  ring

/-- (App. E l.51-54) The preceding statement for finitely many power-law corrections
`r(x) = Σ_i a_i x^{δ_i}`, `δ_i > 0`, where the term-by-term differentiation holds. -/
theorem p2T_log_derivative_powers {ι : Type*} (s : Finset ι) (A a τc : ℝ) (hA : A ≠ 0)
    (c δ : ι → ℝ) (hδ : ∀ i ∈ s, 0 < δ i) :
    Tendsto (fun τ ↦ (τc - τ) *
        (deriv (fun τ ↦ A * (τc - τ) ^ (-a) * (1 + ∑ i ∈ s, c i * (τc - τ) ^ δ i)) τ /
          (A * (τc - τ) ^ (-a) * (1 + ∑ i ∈ s, c i * (τc - τ) ^ δ i)))) (𝓝[<] τc) (𝓝 a) := by
  have h0 : ∀ i ∈ s, Tendsto (fun x : ℝ ↦ x ^ δ i) (𝓝[>] 0) (𝓝 0) := by
    intro i hi
    have h := (Real.continuousAt_rpow_const 0 (δ i) (Or.inr (hδ i hi).le)).tendsto
    rw [Real.zero_rpow (hδ i hi).ne'] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine p2T_log_derivative A a τc hA (fun x ↦ ∑ i ∈ s, c i * x ^ δ i)
    (fun x ↦ ∑ i ∈ s, c i * (δ i * x ^ (δ i - 1))) ?_ ?_ ?_
  · have h := tendsto_finsetSum s fun i hi ↦ (h0 i hi).const_mul (c i)
    simpa using h
  · have h := tendsto_finsetSum s fun i hi ↦ (h0 i hi).const_mul (c i * δ i)
    simp only [mul_zero, Finset.sum_const_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.rpow_sub_one (ne_of_gt hx)]
    have hx' : x ≠ 0 := ne_of_gt hx
    field_simp
  · filter_upwards [self_mem_nhdsWithin] with x hx
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    exact (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx))).const_mul (c i)

/-- (Section 4.1 l.151-157) For `K > 0` (`0 < y < 1`) "the two fields `h` and `-h` give the same
value of `ξ` in the interval `0 < ξ ≤ ξ₀`. The two branches meet at `h = 0`, where `ξ = ξ₀`";
"at `y = 1` we have `ξ = 0` for every real `h`". Here `ξ = (1 - y) t/(1 + t)²`, `t = e^{-2h}`,
which is `ξ₀/cosh² h` with `ξ₀ = (1 - y)/4 = exAE_d K`. -/
theorem p2T_xi_range (K h : ℝ) :
    (1 - exAE_y K) * Real.exp (-2 * h) / (1 + Real.exp (-2 * h)) ^ 2 =
        exAE_d K / Real.cosh h ^ 2 ∧
      (0 < K → 0 < exAE_d K / Real.cosh h ^ 2 ∧ exAE_d K / Real.cosh h ^ 2 ≤ exAE_d K ∧
        (exAE_d K / Real.cosh h ^ 2 = exAE_d K ↔ h = 0) ∧
        ∀ h' : ℝ, exAE_d K / Real.cosh h' ^ 2 = exAE_d K / Real.cosh h ^ 2 ↔ h' = h ∨ h' = -h) ∧
      exAE_d 0 / Real.cosh h ^ 2 = 0 := by
  have hc : 0 < Real.cosh h := Real.cosh_pos h
  refine ⟨?_, fun hK ↦ ?_, ?_⟩
  · have h1 : Real.exp (-2 * h) = Real.exp (-h) ^ 2 := by
      rw [← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring
    have h2 : Real.exp h * Real.exp (-h) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h3 : 1 + Real.exp (-2 * h) = 2 * Real.cosh h * Real.exp (-h) := by
      rw [h1, Real.cosh_eq]
      linear_combination -h2
    have h4 : Real.exp (-h) ≠ 0 := Real.exp_ne_zero _
    rw [h3, h1, exAE_d]
    field_simp
    ring
  · have hd : 0 < exAE_d K := by
      have h1 : exAE_y K < 1 := by
        rw [exAE_y, Real.exp_lt_one_iff]
        linarith
      rw [exAE_d]
      linarith
    have key : ∀ h' : ℝ, exAE_d K / Real.cosh h' ^ 2 = exAE_d K / Real.cosh h ^ 2 ↔
        h' = h ∨ h' = -h := by
      intro h'
      have hc' : 0 < Real.cosh h' := Real.cosh_pos h'
      rw [div_eq_div_iff (pow_pos hc' 2).ne' (pow_pos hc 2).ne', mul_right_inj' hd.ne',
        pow_left_inj₀ hc.le hc'.le two_ne_zero, ← abs_eq_abs]
      constructor
      · intro h1
        exact le_antisymm (Real.cosh_le_cosh.mp h1.ge) (Real.cosh_le_cosh.mp h1.le)
      · intro h1
        rw [← Real.cosh_abs h', h1, Real.cosh_abs]
    have h1 : 1 ≤ Real.cosh h ^ 2 := one_le_pow₀ (Real.one_le_cosh h)
    refine ⟨by positivity, div_le_self hd.le h1, ?_, key⟩
    have h2 := key 0
    rw [Real.cosh_zero, one_pow, div_one] at h2
    rw [eq_comm, h2, zero_eq_neg, or_iff_right_of_imp fun h3 ↦ h3.symm]
  · simp [exAE_d, exAE_y]

end Ising3D
