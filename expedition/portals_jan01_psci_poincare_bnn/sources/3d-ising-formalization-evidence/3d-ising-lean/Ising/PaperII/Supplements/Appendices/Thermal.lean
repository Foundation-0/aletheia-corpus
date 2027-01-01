import Ising.PaperII.Supplements.Connections.HighTemperature
import Ising.PaperII.Pressure.Analyticity.Row
import Ising.PaperII.Pressure.Truncation.Append
import Ising.PaperII.Arithmetic.SpinReversal.Power
import Ising.PaperII.Supplements.Appendices.FurtherIdentities
import Ising.PaperII.DifferentialAlgebra.Layers.Magnetization
import Ising.PaperII.MagneticField.Activity.GeomDroplet

set_option autoImplicit false

/-!
# Paper II, appendices C, D, E, G, H, I: orders, exponents, norms, cubes

Short assertions of the running text and steps of proofs. Statements and proofs by the independent
auditor of 2026-12-16, who compared every sentence of the appendices with the library. Each
docstring names the passage.
-/

namespace Ising3D

open Filter Topology Polynomial

/-- `tanh x > 0` for `x > 0`. -/
theorem p2X_aux_tanh_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.2 hx) (Real.cosh_pos x)

/-- The derivative of `tanh`. -/
theorem p2X_aux_tanh_deriv (x : ℝ) : HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  have hf : (fun x ↦ Real.sinh x / Real.cosh x) = Real.tanh :=
    funext fun x ↦ (Real.tanh_eq_sinh_div_cosh x).symm
  have h' : HasDerivAt (fun x ↦ Real.sinh x / Real.cosh x) (1 / Real.cosh x ^ 2) x := by
    refine h.congr_deriv ?_
    congr 1
    linear_combination Real.cosh_sq x
  rwa [hf] at h'

/-- `y(τ) = ((1 - τ)/(1 + τ))²` as a power series in `τ`. -/
noncomputable def p2X_aux_y : PowerSeries ℚ :=
  ((1 - PowerSeries.X) * PowerSeries.invOfUnit (1 + PowerSeries.X) 1) ^ 2

/-- The series of `ξ₀ = (1 - y)/4` in `tanh K`. -/
theorem p2X_aux_xi0 : (PowerSeries.C (1 / 4 : ℚ)) * (1 - p2X_aux_y) =
    PowerSeries.X * PowerSeries.invOfUnit (1 + PowerSeries.X) 1 ^ 2 := by
  have h : (1 + PowerSeries.X : PowerSeries ℚ) * PowerSeries.invOfUnit (1 + PowerSeries.X) 1 = 1 :=
    PowerSeries.mul_invOfUnit _ _ (by simp)
  have h4 : PowerSeries.C (1 / 4 : ℚ) * 4 = 1 := by
    rw [show (4 : PowerSeries ℚ) = PowerSeries.C 4 from (map_ofNat PowerSeries.C 4).symm,
      ← map_mul]
    norm_num
  rw [p2X_aux_y]
  linear_combination (PowerSeries.X * PowerSeries.invOfUnit (1 + PowerSeries.X) 1 ^ 2) * h4 -
    PowerSeries.C (1 / 4 : ℚ) *
      (1 + (1 + PowerSeries.X) * PowerSeries.invOfUnit (1 + PowerSeries.X) 1) * h

/-- (Appendix C, l.18-19) "Thus the coefficient of `(tanh K)^r` uses only `n ≤ r`"; (Appendix D,
l.16-17) "by (eq:thermal-row) the first 32 polynomials suffice through order 32": formally,
`[τ^r] ξ₀^n B_n(y) = 0` for `r < n` with `y = ((1 - τ)/(1 + τ))²`, `ξ₀ = (1 - y)/4`; and for the
susceptibility, the partial sum up to `n = N` determines `χ_2` up to `O((tanh K)^{N+1})`. -/
theorem p2X_order_support :
    (∀ n r : ℕ, r < n → PowerSeries.coeff r
      ((PowerSeries.C (1 / 4 : ℚ) * (1 - p2X_aux_y)) ^ n * aeval p2X_aux_y (exAE_B n)) = 0) ∧
    (∀ r N : ℕ, r ≤ N → PowerSeries.coeff r (∑ n ∈ Finset.Icc 1 N,
        (PowerSeries.C (1 / 4 : ℚ) * (1 - p2X_aux_y)) ^ n * aeval p2X_aux_y (exAE_B n)) =
      PowerSeries.coeff r (∑ n ∈ Finset.Icc 1 r,
        (PowerSeries.C (1 / 4 : ℚ) * (1 - p2X_aux_y)) ^ n * aeval p2X_aux_y (exAE_B n))) ∧
    ∀ N : ℕ, (fun K : ℝ ↦ p2M_chi 2 K -
      (1 + 2 * ∑ n ∈ Finset.Icc 1 N, exAE_d K ^ n * aeval (exAE_y K) (exAE_B n)))
        =O[𝓝[≥] 0] fun K ↦ Real.tanh K ^ (N + 1) := by
  have h1 : ∀ n r : ℕ, r < n → PowerSeries.coeff r
      ((PowerSeries.C (1 / 4 : ℚ) * (1 - p2X_aux_y)) ^ n * aeval p2X_aux_y (exAE_B n)) = 0 := by
    intro n r hr
    rw [p2X_aux_xi0, mul_pow, mul_assoc]
    exact PowerSeries.X_pow_dvd_iff.1 (Dvd.intro _ rfl) r hr
  refine ⟨h1, fun r N hN ↦ ?_, fun N ↦ ?_⟩
  · rw [map_sum, map_sum]
    symm
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right hN) fun n hn hn' ↦ h1 n r ?_
    rw [Finset.mem_Icc] at hn hn'
    omega
  · have hd : ∀ K : ℝ, 0 ≤ K → 0 ≤ exAE_d K ∧ exAE_d K ≤ Real.tanh K := by
      intro K hK
      have ht0 : 0 ≤ Real.tanh K := by
        rcases hK.eq_or_lt with h | h
        · rw [← h, Real.tanh_zero]
        · exact (p2X_aux_tanh_pos h).le
      have hy : exAE_y K = (1 - Real.tanh K) ^ 2 / (1 + Real.tanh K) ^ 2 :=
        (p2M_thermal_row K 1 le_rfl).1
      have he : exAE_d K = Real.tanh K / (1 + Real.tanh K) ^ 2 := by
        have h0 : 1 + Real.tanh K ≠ 0 := by positivity
        rw [exAE_d, hy]
        field_simp
        ring
      rw [he]
      exact ⟨by positivity, div_le_self ht0 (by nlinarith)⟩
    refine Asymptotics.IsBigO.of_bound (2 * (227 ^ (N + 1) * 2)) ?_
    have hcont : ∀ᶠ K : ℝ in 𝓝[≥] 0, 454 * Real.tanh K < 1 := by
      have h : Tendsto (fun K : ℝ ↦ 454 * Real.tanh K) (𝓝[≥] 0) (𝓝 (454 * Real.tanh 0)) :=
        ((p2X_aux_tanh_deriv 0).continuousAt.tendsto.const_mul 454).mono_left nhdsWithin_le_nhds
      rw [Real.tanh_zero, mul_zero] at h
      exact h.eventually (gt_mem_nhds one_pos)
    filter_upwards [hcont, self_mem_nhdsWithin] with K hK hK0
    obtain ⟨hd0, hd1⟩ := hd K hK0
    have hq : 227 * exAE_d K < 1 := by linarith
    obtain ⟨⟨-, -, hsum, -⟩, ⟨hchi, -⟩, -⟩ := p2Z_ht_cumulants K hK0 hq
    have hsum' := hsum.of_abs
    set a : ℕ → ℝ := fun n ↦ exAE_d K ^ (n + 1) * aeval (exAE_y K) (exAE_B (n + 1)) with ha
    have hpart : ∑ n ∈ Finset.Icc 1 N, exAE_d K ^ n * aeval (exAE_y K) (exAE_B n) =
        ∑ n ∈ Finset.range N, a n := by
      rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun n ↦ exAE_d K ^ n *
        aeval (exAE_y K) (exAE_B n)) 0 N 1]
      congr 1
    have htail := hsum'.sum_add_tsum_nat_add N
    have hdiff : p2M_chi 2 K - (1 + 2 * ∑ n ∈ Finset.Icc 1 N,
        exAE_d K ^ n * aeval (exAE_y K) (exAE_B n)) = 2 * ∑' n, a (n + N) := by
      rw [hchi, hpart, ← htail]
      ring
    have hy0 : 0 < exAE_y K := Real.exp_pos _
    have hy1 : exAE_y K ≤ 1 := Real.exp_le_one_iff.2 (by rw [Set.mem_Ici] at hK0; linarith)
    have hbound : ∀ n, ‖a (n + N)‖ ≤ (227 * exAE_d K) ^ (N + 1) * (1 / 2) ^ n := by
      intro n
      have hB := p2K_B_norm_disk (n + N + 1) (exAE_y K : ℂ) (by
        rw [Complex.norm_real, Real.norm_of_nonneg hy0.le]; linarith)
      have hB' : |aeval (exAE_y K) (exAE_B (n + N + 1))| ≤ 227 ^ (n + N + 1) := by
        have hc : (aeval (exAE_y K : ℂ) (exAE_B (n + N + 1)) : ℂ) =
            ((aeval (exAE_y K) (exAE_B (n + N + 1)) : ℝ) : ℂ) := by
          have := aeval_algebraMap_apply ℂ (exAE_y K) (exAE_B (n + N + 1))
          simpa using this
        rw [hc, Complex.norm_real] at hB
        exact hB
      rw [ha, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
      calc exAE_d K ^ (n + N + 1) * |aeval (exAE_y K) (exAE_B (n + N + 1))|
          ≤ exAE_d K ^ (n + N + 1) * 227 ^ (n + N + 1) := by gcongr
        _ = (227 * exAE_d K) ^ (N + 1) * (227 * exAE_d K) ^ n := by ring
        _ ≤ _ := by
            gcongr
            linarith
    have hgeo : HasSum (fun n : ℕ ↦ (227 * exAE_d K) ^ (N + 1) * (1 / 2 : ℝ) ^ n)
        ((227 * exAE_d K) ^ (N + 1) * 2) := hasSum_geometric_two.mul_left _
    have h3 := tsum_of_norm_bounded hgeo hbound
    have ht0 : 0 ≤ Real.tanh K := hd0.trans hd1
    rw [hdiff, norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      Real.norm_of_nonneg (pow_nonneg ht0 (N + 1))]
    calc 2 * ‖∑' n, a (n + N)‖ ≤ 2 * ((227 * exAE_d K) ^ (N + 1) * 2) := by gcongr
      _ ≤ 2 * ((227 * Real.tanh K) ^ (N + 1) * 2) := by gcongr
      _ = 2 * (227 ^ (N + 1) * 2) * Real.tanh K ^ (N + 1) := by ring

/-- (Appendix C, l.88-90) "The edge boundary of any finite set of vertices in `ℤ³` has even
cardinality." -/
theorem p2X_edge_boundary_even (S : Finset Site) :
    Even (∑ i, (lowT_bdry i S).card) ∧ ∑ i, (lowT_bdry i S).card = 2 * isoFld_half S := by
  have h : ∀ i, Even (lowT_bdry i S).card := fun i ↦ lowT_bdry_card_even i S
  have h1 : Even (∑ i, (lowT_bdry i S).card) := Finset.even_sum _ fun i _ ↦ h i
  refine ⟨h1, ?_⟩
  rw [isoFld_half, ← Fin.sum_univ_three fun i ↦ (lowT_bdry i S).card]
  exact (Nat.two_mul_div_two_of_even h1).symm

/-- (Appendix E, l.19-20) "We set `z = (tanh K/tanh K_c)²`. Since `1 - z` has a simple zero at
`K_c`, the specific-heat exponent `α` is unchanged": the exponent of a quantity `c(K)` as `K ↑
K_c`, the limit of `log c/(-log(K_c - K))`, is the same when `K_c - K` is replaced by `1 - z`.
-/
theorem p2X_exponent_unchanged (Kc : ℝ) (hKc : 0 < Kc) :
    (1 - (Real.tanh Kc / Real.tanh Kc) ^ 2 = 0) ∧
    HasDerivAt (fun K ↦ 1 - (Real.tanh K / Real.tanh Kc) ^ 2)
      (-(2 / (Real.tanh Kc * Real.cosh Kc ^ 2))) Kc ∧
    -(2 / (Real.tanh Kc * Real.cosh Kc ^ 2)) ≠ 0 ∧
    ∀ (c : ℝ → ℝ) (α : ℝ),
      Tendsto (fun K ↦ Real.log (c K) / -Real.log (Kc - K)) (𝓝[<] Kc) (𝓝 α) ↔
        Tendsto (fun K ↦ Real.log (c K) / -Real.log (1 - (Real.tanh K / Real.tanh Kc) ^ 2))
          (𝓝[<] Kc) (𝓝 α) := by
  have ht : 0 < Real.tanh Kc := p2X_aux_tanh_pos hKc
  have hch := Real.cosh_pos Kc
  set s := 2 / (Real.tanh Kc * Real.cosh Kc ^ 2) with hs
  have hs0 : 0 < s := by positivity
  have h0 : 1 - (Real.tanh Kc / Real.tanh Kc) ^ 2 = 0 := by rw [div_self ht.ne']; norm_num
  have hder : HasDerivAt (fun K ↦ 1 - (Real.tanh K / Real.tanh Kc) ^ 2) (-s) Kc := by
    have h1 := ((((p2X_aux_tanh_deriv Kc).div_const (Real.tanh Kc)).pow 2).const_sub 1)
    refine h1.congr_deriv ?_
    rw [hs, div_self ht.ne']
    field_simp
    norm_num
  -- the quotient has a positive limit
  have hquot : Tendsto (fun K ↦ (1 - (Real.tanh K / Real.tanh Kc) ^ 2) / (Kc - K)) (𝓝[<] Kc)
      (𝓝 s) := by
    have h1 := (hasDerivAt_iff_tendsto_slope.1 hder).mono_left
      (nhdsWithin_mono Kc (show Set.Iio Kc ⊆ {Kc}ᶜ from fun x hx ↦ ne_of_lt hx))
    have h2 := h1.neg
    rw [neg_neg] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with K hK
    have hK' : K - Kc ≠ 0 := sub_ne_zero.2 (ne_of_lt hK)
    have hK'' : Kc - K ≠ 0 := sub_ne_zero.2 (ne_of_gt hK)
    rw [slope_def_field, h0, sub_zero]
    field_simp
    ring
  have hlogq := (Real.continuousAt_log hs0.ne').tendsto.comp hquot
  have hd0 : Tendsto (fun K ↦ Kc - K) (𝓝[<] Kc) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun K ↦ Kc - K) (𝓝 Kc) (𝓝 (Kc - Kc)) := tendsto_const_nhds.sub tendsto_id
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with K hK
      exact sub_pos.2 (Set.mem_Iio.1 hK)
  have hlogd : Tendsto (fun K ↦ Real.log (Kc - K)) (𝓝[<] Kc) atBot :=
    Real.tendsto_log_nhdsGT_zero.comp hd0
  have hratio : Tendsto (fun K ↦ Real.log (1 - (Real.tanh K / Real.tanh Kc) ^ 2) /
      Real.log (Kc - K)) (𝓝[<] Kc) (𝓝 1) := by
    have h1 := (hlogq.mul hlogd.inv_tendsto_atBot).const_add 1
    rw [mul_zero, add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hquot.eventually (lt_mem_nhds hs0), self_mem_nhdsWithin,
      hlogd.eventually (eventually_lt_atBot 0)] with K hq hK hl
    have hK' : 0 < Kc - K := sub_pos.2 (Set.mem_Iio.1 hK)
    have hz : 1 - (Real.tanh K / Real.tanh Kc) ^ 2 =
        (1 - (Real.tanh K / Real.tanh Kc) ^ 2) / (Kc - K) * (Kc - K) :=
      (div_mul_cancel₀ _ hK'.ne').symm
    conv_rhs => rw [hz, Real.log_mul hq.ne' hK'.ne']
    simp only [Function.comp_apply, Pi.inv_apply]
    rw [add_div, div_self hl.ne, div_eq_mul_inv (Real.log _), add_comm]
  have hne : ∀ᶠ K in 𝓝[<] Kc, Real.log (Kc - K) ≠ 0 ∧
      Real.log (1 - (Real.tanh K / Real.tanh Kc) ^ 2) ≠ 0 := by
    filter_upwards [hlogd.eventually (eventually_lt_atBot 0),
      hratio.eventually (lt_mem_nhds one_pos)] with K h1 h2
    exact ⟨h1.ne, fun h ↦ by rw [h, zero_div] at h2; exact lt_irrefl _ h2⟩
  refine ⟨h0, hder, neg_ne_zero.2 hs0.ne', fun c α ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · have h1 := h.mul (hratio.inv₀ one_ne_zero)
    rw [inv_one, mul_one] at h1
    refine h1.congr' ?_
    filter_upwards [hne] with K hK
    obtain ⟨hK1, hK2⟩ := hK
    generalize Real.log (1 - (Real.tanh K / Real.tanh Kc) ^ 2) = u at hK2 ⊢
    field_simp
  · have h1 := h.mul hratio
    rw [mul_one] at h1
    refine h1.congr' ?_
    filter_upwards [hne] with K hK
    obtain ⟨hK1, hK2⟩ := hK
    generalize Real.log (1 - (Real.tanh K / Real.tanh Kc) ^ 2) = u at hK2 ⊢
    field_simp

/-- (Appendix G, l.263-264) "The same factor `c` from the logarithm of the norm cancels in the
pressure": for `R ∈ ℝ[Z]` monic with `R(0) ≠ 0` (the polynomial `Q_{V_2}^{(2)}(Z, y_1, y_2)` at
real couplings), `V_3 = c V_2` and every Laurent polynomial `a`, in particular `a = 1 - η (2 + Z
+ Z⁻¹)`, `-(1/2V_3) log Nm_{A_c}(a) = -(1/2V_2) log Nm_{A_1}(a)`. -/
theorem p2X_norm_power_cancels (c V : ℕ) (hc : 0 < c) (R : ℝ[X]) (hR : R.Monic) (h0 : R.coeff 0 ≠ 0)
    (a : LaurentPolynomial ℝ) :
    -(1 / (2 * ((c * V : ℕ) : ℝ))) * Real.log (Algebra.norm ℝ (p2N_lau (R ^ c) a)) =
      -(1 / (2 * (V : ℝ))) * Real.log (Algebra.norm ℝ (p2N_lau R a)) := by
  rw [(p2N_lem_power c R hR h0 a).2, Real.log_pow]
  have hc0 : (c : ℝ) ≠ 0 := by positivity
  rcases Nat.eq_zero_or_pos V with rfl | hV
  · simp
  push_cast
  field_simp

/-- (Appendix G, l.271-273) "At `η = 1/4` the bound on `m_n/n` still makes the series for `𝓕_d`
summable. This bound does not imply convergence of `𝓑_d` there": the sequence `m_n = 1/√(n+1)`
satisfies (eq:moment-bound); `Σ m_n/n` converges and `Σ m_n` diverges. -/
theorem p2X_bound_not_summable : ∃ a : ℕ → ℝ, (∀ n, 0 ≤ a n ∧ a n ≤ 1 / Real.sqrt (n + 1)) ∧
    (Summable fun n : ℕ ↦ a (n + 1) / ((n + 1 : ℕ) : ℝ)) ∧ ¬ Summable fun n ↦ a (n + 1) := by
  refine ⟨fun n ↦ 1 / Real.sqrt (n + 1), fun n ↦ ⟨by positivity, le_rfl⟩, ?_, fun h ↦ ?_⟩
  · have h1 : Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) :=
      (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (by norm_num))
    exact Summable.of_nonneg_of_le (fun n ↦ by positivity)
      (fun n ↦ p2F_div_le_rpow _ (n + 1) (by omega) le_rfl) h1
  · have h1 : Summable fun n : ℕ ↦ 1 / Real.sqrt ((n : ℝ)) := by
      refine (summable_nat_add_iff 2).1 (h.congr fun n ↦ ?_)
      push_cast
      ring_nf
    have h2 : Summable fun n : ℕ ↦ 1 / (n : ℝ) ^ (1 / 2 : ℝ) :=
      h1.congr fun n ↦ by rw [Real.sqrt_eq_rpow]
    have := Real.summable_one_div_nat_rpow.1 h2
    norm_num at this

/-- (Appendix H, l.11) "Every vertex of the four-dimensional hypercubic lattice has degree eight";
in dimension `d` the degree is `2d`. -/
theorem p2X_degree_lattice : (∀ (d : ℕ) (x : Fin d → ℤ), {y | (p2J_lat d).Adj x y}.ncard = 2 * d) ∧
    ∀ x : Fin 4 → ℤ, {y | (p2J_lat 4).Adj x y}.ncard = 8 := by
  have h : ∀ (d : ℕ) (x : Fin d → ℤ), {y | (p2J_lat d).Adj x y}.ncard = 2 * d := by
    intro d x
    classical
    let f : Fin d × Bool → (Fin d → ℤ) := fun p ↦ x + Pi.single p.1 (if p.2 then 1 else -1)
    have hf : Function.Injective f := by
      rintro ⟨i, b⟩ ⟨j, b'⟩ hij
      have h1 : (Pi.single i (if b then 1 else -1) : Fin d → ℤ) =
          Pi.single j (if b' then 1 else -1) := add_left_cancel hij
      have h2 := congrFun h1 i
      by_cases hne : i = j
      · subst hne
        rw [Pi.single_eq_same, Pi.single_eq_same] at h2
        cases b <;> cases b' <;> simp at h2 ⊢
      · rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at h2
        cases b <;> simp at h2
    have hset : {y | (p2J_lat d).Adj x y} = Set.range f := by
      ext y
      constructor
      · rintro ⟨i, h | h⟩
        · exact ⟨(i, true), by simp [f, h]⟩
        · refine ⟨(i, false), ?_⟩
          simp only [f, h, Bool.false_eq_true, ite_false]
          rw [add_assoc, ← Pi.single_add]
          simp
      · rintro ⟨⟨i, b⟩, rfl⟩
        refine ⟨i, ?_⟩
        cases b
        · right
          simp only [f, Bool.false_eq_true, ite_false]
          rw [add_assoc, ← Pi.single_add]
          simp
        · left
          simp [f]
    rw [hset, ← Set.image_univ, Set.ncard_image_of_injective _ hf, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]
  exact ⟨h, fun x ↦ h 4 x⟩

/-- (Appendix I, l.50-58) the display of the discrete Loomis–Whitney inequality: for the indicators
`A(j,k)`, `B(i,k)`, `C(i,j)` of the three projections of `S`, `a_j = Σ_k A(j,k)`, `b_i = Σ_k
B(i,k)`, `|S| ≤ Σ_{i,j,k} A(j,k) B(i,k) C(i,j) ≤ Σ_{i,j} C(i,j) √(a_j b_i) ≤ √(P_1 P_2 P_3)`. -/
theorem p2X_loomis_whitney_display (S : Finset Site) (I J K : Finset ℤ)
    (hI : ∀ v ∈ S, v 0 ∈ I) (hJ : ∀ v ∈ S, v 1 ∈ J) (hK : ∀ v ∈ S, v 2 ∈ K)
    (A B C : ℤ → ℤ → ℝ)
    (hA : ∀ j k, A j k = if (j, k) ∈ S.image (fun v ↦ (v 1, v 2)) then 1 else 0)
    (hB : ∀ i k, B i k = if (i, k) ∈ S.image (fun v ↦ (v 0, v 2)) then 1 else 0)
    (hC : ∀ i j, C i j = if (i, j) ∈ S.image (fun v ↦ (v 0, v 1)) then 1 else 0) :
    (S.card : ℝ) ≤ ∑ i ∈ I, ∑ j ∈ J, ∑ k ∈ K, A j k * B i k * C i j ∧
    ∑ i ∈ I, ∑ j ∈ J, ∑ k ∈ K, A j k * B i k * C i j ≤
      ∑ i ∈ I, ∑ j ∈ J, C i j * Real.sqrt ((∑ k ∈ K, A j k) * ∑ k ∈ K, B i k) ∧
    ∑ i ∈ I, ∑ j ∈ J, C i j * Real.sqrt ((∑ k ∈ K, A j k) * ∑ k ∈ K, B i k) ≤
      Real.sqrt ((S.image fun v ↦ (v 1, v 2)).card * (S.image fun v ↦ (v 0, v 2)).card *
        (S.image fun v ↦ (v 0, v 1)).card) := by
  classical
  have hcard : ∀ (P : Finset (ℤ × ℤ)) (X Y : Finset ℤ), P ⊆ X ×ˢ Y →
      ∑ x ∈ X, ∑ y ∈ Y, (if (x, y) ∈ P then (1 : ℝ) else 0) = P.card := by
    intro P X Y hP
    rw [← Finset.sum_product', Finset.sum_boole]
    congr 2
    ext p
    simp only [Finset.mem_filter]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hP h, h⟩⟩
  have hPA : S.image (fun v ↦ (v 1, v 2)) ⊆ J ×ˢ K := by
    intro p hp
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hp
    exact Finset.mem_product.2 ⟨hJ v hv, hK v hv⟩
  have hPB : S.image (fun v ↦ (v 0, v 2)) ⊆ I ×ˢ K := by
    intro p hp
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hp
    exact Finset.mem_product.2 ⟨hI v hv, hK v hv⟩
  have hPC : S.image (fun v ↦ (v 0, v 1)) ⊆ I ×ˢ J := by
    intro p hp
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hp
    exact Finset.mem_product.2 ⟨hI v hv, hJ v hv⟩
  have hA0 : ∀ j k, 0 ≤ A j k := fun j k ↦ by rw [hA]; split_ifs <;> norm_num
  have hB0 : ∀ i k, 0 ≤ B i k := fun i k ↦ by rw [hB]; split_ifs <;> norm_num
  have hC0 : ∀ i j, 0 ≤ C i j := fun i j ↦ by rw [hC]; split_ifs <;> norm_num
  have hAsq : ∀ j k, A j k ^ 2 = A j k := fun j k ↦ by rw [hA]; split_ifs <;> norm_num
  have hBsq : ∀ i k, B i k ^ 2 = B i k := fun i k ↦ by rw [hB]; split_ifs <;> norm_num
  have hCsq : ∀ i j, C i j ^ 2 = C i j := fun i j ↦ by rw [hC]; split_ifs <;> norm_num
  refine ⟨?_, ?_, ?_⟩
  · have h1 : ∑ i ∈ I, ∑ j ∈ J, ∑ k ∈ K, A j k * B i k * C i j =
        ∑ p ∈ I ×ˢ (J ×ˢ K), A p.2.1 p.2.2 * B p.1 p.2.2 * C p.1 p.2.1 := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_product]
    have hinj : Set.InjOn (fun v : Site ↦ (v 0, (v 1, v 2))) S := by
      intro v _ w _ h
      simp only [Prod.mk.injEq] at h
      funext i
      fin_cases i
      · exact h.1
      · exact h.2.1
      · exact h.2.2
    have h2 : (S.card : ℝ) = ∑ p ∈ S.image (fun v : Site ↦ (v 0, (v 1, v 2))),
        A p.2.1 p.2.2 * B p.1 p.2.2 * C p.1 p.2.1 := by
      rw [Finset.sum_image hinj, Finset.card_eq_sum_ones, Nat.cast_sum]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      dsimp only
      rw [hA, hB, hC, ite_eq_left (Finset.mem_image_of_mem (fun v : Site ↦ (v 1, v 2)) hv),
        ite_eq_left (Finset.mem_image_of_mem (fun v : Site ↦ (v 0, v 2)) hv),
        ite_eq_left (Finset.mem_image_of_mem (fun v : Site ↦ (v 0, v 1)) hv)]
      norm_num
    rw [h1, h2]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ ↦
      mul_nonneg (mul_nonneg (hA0 _ _) (hB0 _ _)) (hC0 _ _)
    intro p hp
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hp
    simp only [Finset.mem_product]
    exact ⟨hI v hv, hJ v hv, hK v hv⟩
  · refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    rw [← Finset.sum_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (hC0 i j)
    have h1 := Real.sum_mul_le_sqrt_mul_sqrt K (A j) (B i)
    simp only [hAsq, hBsq] at h1
    rwa [← Real.sqrt_mul (Finset.sum_nonneg fun k _ ↦ hA0 j k)] at h1
  · have hs : ∑ i ∈ I, ∑ j ∈ J, C i j * Real.sqrt ((∑ k ∈ K, A j k) * ∑ k ∈ K, B i k) =
        ∑ p ∈ I ×ˢ J, C p.1 p.2 * Real.sqrt ((∑ k ∈ K, A p.2 k) * ∑ k ∈ K, B p.1 k) := by
      rw [Finset.sum_product]
    have hnn : ∀ p : ℤ × ℤ, 0 ≤ (∑ k ∈ K, A p.2 k) * ∑ k ∈ K, B p.1 k := fun p ↦
      mul_nonneg (Finset.sum_nonneg fun k _ ↦ hA0 _ k) (Finset.sum_nonneg fun k _ ↦ hB0 _ k)
    rw [hs]
    refine (Real.sum_mul_le_sqrt_mul_sqrt (I ×ˢ J) (fun p ↦ C p.1 p.2)
      fun p ↦ Real.sqrt ((∑ k ∈ K, A p.2 k) * ∑ k ∈ K, B p.1 k)).trans (le_of_eq ?_)
    simp only [hCsq, Real.sq_sqrt (hnn _)]
    have h1 : ∑ p ∈ I ×ˢ J, C p.1 p.2 = ((S.image fun v ↦ (v 0, v 1)).card : ℝ) := by
      rw [Finset.sum_product, ← hcard _ I J hPC]
      simp only [hC]
    have h2 : ∑ p ∈ I ×ˢ J, (∑ k ∈ K, A p.2 k) * ∑ k ∈ K, B p.1 k =
        ((S.image fun v ↦ (v 1, v 2)).card : ℝ) * (S.image fun v ↦ (v 0, v 2)).card := by
      rw [Finset.sum_product, ← hcard _ J K hPA, ← hcard _ I K hPB, Finset.sum_mul_sum,
        Finset.sum_comm]
      simp only [hA, hB]
    rw [h1, h2, ← Real.sqrt_mul (Nat.cast_nonneg _), mul_comm]

/-- (Appendix I, l.65-68) "At `s = 3ℓ²`, only the linear term in `Q_{LLL} - 1` can attain degree
`ℓ³`. All its contributions are positive and translated cubes alone give a normalized
coefficient at least `(L - ℓ + 1)³/L³ → 1`." (`isoFld_logXi L = log Q_{LLL}(t, y)`, variable `0`
is `t`, `1` is `y`.) -/
theorem p2X_cube_contribution (l : ℕ) (hl : 1 ≤ l) :
    (∀ L : ℕ, MvPowerSeries.coeff (lowT_mono (l ^ 3) (3 * l ^ 2)) (isoFld_logXi L) =
      (((lowT_cube L).powerset.filter fun S ↦ S.card = l ^ 3 ∧ isoFld_half S = 3 * l ^ 2).card :
        ℚ)) ∧
    (∀ L : ℕ, l ≤ L → ((L : ℚ) - l + 1) ^ 3 / (L : ℚ) ^ 3 ≤
      MvPowerSeries.coeff (lowT_mono (l ^ 3) (3 * l ^ 2)) (isoFld_logXi L) / (L : ℚ) ^ 3) ∧
    Tendsto (fun L : ℕ ↦ ((L : ℝ) - l + 1) ^ 3 / (L : ℝ) ^ 3) atTop (𝓝 1) := by
  classical
  have e0 : (lowT_mono (l ^ 3) (3 * l ^ 2)) 0 = l ^ 3 := by simp [lowT_mono]
  have e1 : (lowT_mono (l ^ 3) (3 * l ^ 2)) 1 = 3 * l ^ 2 := by simp [lowT_mono]
  have hl3 : 1 ≤ l ^ 3 := Nat.one_le_pow _ _ hl
  have h1 : ∀ L : ℕ, MvPowerSeries.coeff (lowT_mono (l ^ 3) (3 * l ^ 2)) (isoFld_logXi L) =
      (((lowT_cube L).powerset.filter fun S ↦ S.card = l ^ 3 ∧ isoFld_half S = 3 * l ^ 2).card :
        ℚ) := by
    intro L
    rw [isoFldM_logXi_eq, isoFldM_coeff_log_top _ (by rw [e0]; exact hl3) (by rw [e0, e1]; ring),
      isoFldM_coeff_ser_sub_one, Finset.sum_boole]
    congr 2
    refine Finset.filter_congr fun S _ ↦ ?_
    constructor
    · rintro ⟨-, h⟩
      rw [← isoFldM_expo_zero, ← isoFldM_expo_one, h, e0, e1]
      exact ⟨rfl, rfl⟩
    · rintro ⟨h2, h3⟩
      refine ⟨Finset.card_pos.1 (by omega), ?_⟩
      ext i
      fin_cases i
      · exact (isoFldM_expo_zero S).trans (h2.trans e0.symm)
      · exact (isoFldM_expo_one S).trans (h3.trans e1.symm)
  refine ⟨h1, fun L hL ↦ ?_, ?_⟩
  · have hcount : (L - l + 1) ^ 3 ≤ ((lowT_cube L).powerset.filter
        fun S ↦ S.card = l ^ 3 ∧ isoFld_half S = 3 * l ^ 2).card := by
      have h2 : (box fun _ : Fin 3 ↦ L - l + 1).card = (L - l + 1) ^ 3 := by
        rw [card_box]
        ring
      rw [← h2]
      have h0mem : (0 : Site) ∈ lowT_cube l := by
        rw [lowT_cube, mem_box]
        intro i
        simp only [Pi.zero_apply]
        omega
      refine Finset.card_le_card_of_injOn (fun a ↦ (lowT_cube l).image (· + a)) ?_ ?_
      · intro a ha
        rw [Finset.mem_coe, mem_box] at ha
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset]
        refine ⟨?_, ?_, ?_⟩
        · intro x hx
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
          rw [lowT_cube, mem_box] at hv ⊢
          intro i
          have := hv i
          have := ha i
          simp only [Pi.add_apply]
          push_cast at *
          omega
        · rw [Finset.card_image_of_injective _ (add_left_injective a), lowT_cube, card_box]
          ring
        · rw [isoFldM_half_image_add, isoFld_cube_half]
      · intro a _ b _ hab
        have hmin : ∀ a b : Site, (lowT_cube l).image (· + a) = (lowT_cube l).image (· + b) →
            ∀ i, b i ≤ a i := by
          intro a b h i
          have h3 : a ∈ (lowT_cube l).image (· + a) :=
            Finset.mem_image.2 ⟨0, h0mem, zero_add a⟩
          rw [h] at h3
          obtain ⟨v, hv, hva⟩ := Finset.mem_image.1 h3
          rw [lowT_cube, mem_box] at hv
          have h4 := congrFun hva i
          have h5 := (hv i).1
          simp only [Pi.add_apply] at h4
          omega
        funext i
        exact le_antisymm (hmin b a hab.symm i) (hmin a b hab i)
    rw [h1]
    gcongr
    have h3 : ((L : ℚ) - l + 1) ^ 3 = (((L - l + 1) ^ 3 : ℕ) : ℚ) := by
      push_cast [Nat.cast_sub hL]
      ring
    rw [h3]
    exact_mod_cast hcount
  · have h := (((tendsto_const_div_atTop_nhds_zero_nat (1 - l : ℝ)).const_add 1).pow 3)
    rw [add_zero, one_pow] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with L hL
    have hL0 : (L : ℝ) ≠ 0 := by positivity
    field_simp
    ring

end Ising3D
