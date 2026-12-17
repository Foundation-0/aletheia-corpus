/- Reading edition
Uses differential orders and pole bounds to construct bounded polynomial numerators for
pluricanonical sections and derive divisibility relations among atlas coordinates.
-/

module
public import P.Arithmetic.C.ChartSystemWeightedQuotients
public import P.Arithmetic.P.PlaneModelDifferentialNumerators
public import P.Arithmetic.H.HomogeneousGenerationFromTwoPlaneCharts
public import P.Arithmetic.P.PolynomialCoversAndCriticalValues

@[expose] public section

noncomputable section

open coordinateData.V FunctionFields Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [hasGraphSizeBound k K] {σ : RectangleRepresentation} {ξ υ : K}
  {G : σ.Γ → k[X][Y]} {N : σ.coefficientSpace → k[X][Y]}

private theorem neg_part_coord_weight_apply (x : K) (P : Place2 k K) : (principalDivisorOfFunction k x)⁻ P = max (-P.ord2 x) 0 := by
  rw [negPart_def, Finsupp.sup_apply, Finsupp.neg_apply, Finsupp.zero_apply, principal_divisor_apply]

omit [IsAlgClosed k] [hasGraphSizeBound k K] in
private theorem coeff_le_degree_of_effective {D : Divisor3 k K} (h : 0 ≤ D) (P : Place2 k K) : D P ≤ D.degree := by
  rw [Finsupp.degree_apply]
  by_cases hP : P ∈ D.support
  · exact Finset.single_le_sum (fun Q _ => by simpa using Finsupp.le_def.1 h Q) hP
  · rw [Finsupp.notMem_support_iff.1 hP]
    exact Finset.sum_nonneg fun Q _ => by simpa using Finsupp.le_def.1 h Q

omit [IsAlgClosed k] [hasGraphSizeBound k K] in
private theorem int_cast_ne_zero_of_pos_le {n : ℕ} (hk : NonzeroNatCastsThrough k n) {e : ℤ} (h0 : 0 < e) (hn : e ≤ n) :
    (e : k) ≠ 0 := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0.le
  rw [Int.cast_natCast]
  exact hk m (by omega) (by omega)

private theorem IsPlaneModel.finite_order_bounds_and_differential {x y : K} {G : k[X][Y]} (h : IsPlaneModel x y G)
    (hk : NonzeroNatCastsThrough k G.natDegree) {P : Place2 k K} (hx : P.1 x ≤ 1) :
    0 < P.ord2 (x - algebraMap k K (P.ev x)) ∧ P.ord2 (x - algebraMap k K (P.ev x)) ≤ G.natDegree ∧
      differentialOrder k x P = P.ord2 (x - algebraMap k K (P.ev x)) - 1 := by
  set t := x - algebraMap k K (P.ev x)
  have htNeZero : t ≠ 0 := fun e => h.transcendental (by
    rw [show x = algebraMap k K (P.ev x) by rw [← sub_eq_zero]; exact e]; exact isAlgebraic_algebraMap _)
  have hpos : 0 < P.ord2 t := (P.order_pos_iff_valuation_lt_one htNeZero).2 (Place2.valuation_sub_ev_lt_one P hx)
  have hle : P.ord2 t ≤ G.natDegree := by
    rw [h.natDegree_eq]; exact order_sub_const_le_finrank h.transcendental P _
  refine ⟨hpos, hle, ?_⟩
  have hd : derivativeWrt k P.u x = derivativeWrt k P.u t := by
    rw [map_sub, Derivation.map_algebraMap, sub_zero]
  rw [differentialOrder, hd, (valuation_derivative_eq_sub_one P htNeZero (int_cast_ne_zero_of_pos_le hk hpos hle)).2]

private theorem IsPlaneModel.pole_order_bounds_and_differential {x y : K} {G : k[X][Y]} (h : IsPlaneModel x y G)
    (hk : NonzeroNatCastsThrough k G.natDegree) {P : Place2 k K} (hx : ¬P.1 x ≤ 1) :
    0 < -P.ord2 x ∧ -P.ord2 x ≤ G.natDegree ∧ differentialOrder k x P = P.ord2 x - 1 := by
  have hx0 : x ≠ 0 := fun e => hx (by simp [e])
  have hpos : 0 < -P.ord2 x := by
    have := (P.order_nonneg_iff_valuation_le_one2 x).not.2 hx; omega
  have hle : -P.ord2 x ≤ G.natDegree := by
    have := coeff_le_degree_of_effective (negPart_nonneg (principalDivisorOfFunction k x)) P
    rw [degree_pole_divisor_eq_finrank h.transcendental, neg_part_coord_weight_apply, ← h.natDegree_eq] at this
    omega
  refine ⟨hpos, hle, ?_⟩
  rw [differentialOrder, (valuation_derivative_eq_sub_one P hx0 (by
    rw [show P.ord2 x = -(-P.ord2 x) by ring, Int.cast_neg, neg_ne_zero]
    exact int_cast_ne_zero_of_pos_le hk hpos hle)).2]

private theorem IsPlaneModel.mul_derivative_pow_mem_pole_space {x y : K} {G : k[X][Y]} (h : IsPlaneModel x y G)
    (hd : TotalDegreeLE G.natDegree G) (hk : NonzeroNatCastsThrough k G.natDegree) (hsep : IsSeparatingElement k x) {w : ℕ} (hw : 0 < w)
    {s : K} (hs : s ∈ pluricanonicalSpace k x w) :
    s * aevalAeval x y (derivative G) ^ (w * G.natDegree - 1) ∈
      riemannRochSpace ((((w * G.natDegree - 1) * (G.natDegree - 1) : ℕ) : ℤ) • (principalDivisorOfFunction k x)⁻) := by
  set n := G.natDegree
  set g := aevalAeval x y (derivative G)
  have hg : g ≠ 0 := h.derivative_ne_zero_iff_separating.2 hsep
  have hx0 : x ≠ 0 := fun e => h.transcendental (e ▸ isAlgebraic_zero)
  have hgMem : g ∈ riemannRochSpace (((n - 1 : ℕ) : ℤ) • (principalDivisorOfFunction k x)⁻) :=
    aevalAeval_mem_weighted_space hx0 (mem_weighted_space_of_monic_relation hx0 h.monic hd h.aeval_eq_zero) hd.derivative2
  rcases eq_or_ne s 0 with rfl | hs0
  · simp
  refine (mem_riemann_roch_iff_neg_le_order (mul_ne_zero hs0 (pow_ne_zero _ hg))).2 fun P => ?_
  have h1 := (mem_riemann_roch_iff_neg_le_order hs0).1 hs P
  have h2 := (mem_riemann_roch_iff_neg_le_order hg).1 hgMem P
  have hnPos10 : 0 < n := h.nat_degree_pos
  set W := w * n - 1 with hW
  simp only [Finsupp.smul_apply, smul_eq_mul, differentialDivisor_apply hsep, neg_part_coord_weight_apply] at h1 h2 ⊢
  rw [P.order_mul3 hs0 (pow_ne_zero _ hg), ← zpow_natCast, P.order_zpow2]
  have hn1 : ((n - 1 : ℕ) : ℤ) = n - 1 := by omega
  have hWNonneg : (0 : ℤ) ≤ W := by positivity
  rw [hn1] at h2
  push_cast [hn1]
  by_cases hx : P.1 x ≤ 1
  · have hxo : 0 ≤ P.ord2 x := (P.order_nonneg_iff_valuation_le_one2 x).2 hx
    rw [max_eq_right (by omega)]
    have hy := valuation_root_le_one_of_monic P h.monic h.aeval_eq_zero hx
    have hg1 : 0 ≤ P.ord2 g := (P.order_nonneg_iff_valuation_le_one2 _).2 (valuation_aevalAeval_le_one P hx hy _)
    obtain ⟨he0, hOrderEq16, hdx⟩ := h.finite_order_bounds_and_differential hk hx
    rcases hg1.eq_or_lt with hg0 | hg0
    · have hValCond : IsRegularChartAt x y G P := ⟨hx, by rw [P.v_eq_sum_V hg, ← hg0, neg_zero, WithZero.exp_zero]⟩
      have := hValCond.differentialOrder_eq_zero h.monic h.aeval_eq_zero h.heightBound22
      rw [this] at h1
      rw [← hg0]
      simp only [mul_zero, neg_zero, add_zero] at h1 ⊢
      exact h1
    · have hWEq : (W : ℤ) = w * n - 1 := by
        have : 1 ≤ w * n := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hw.ne' hnPos10.ne')
        omega
      rw [hdx] at h1
      nlinarith [mul_nonneg hWNonneg (show (0:ℤ) ≤ P.ord2 g - 1 by omega),
        mul_nonneg (show (0:ℤ) ≤ w by positivity) (show (0:ℤ) ≤ n - P.ord2 (x - algebraMap k K (P.ev x)) by omega)]
  · obtain ⟨he0, hOrderEq16, hdx⟩ := h.pole_order_bounds_and_differential hk hx
    rw [max_eq_left (by omega)] at h2 ⊢
    rw [hdx] at h1
    nlinarith [mul_le_mul_of_nonneg_left h2 hWNonneg, show (0:ℤ) ≤ w by positivity]

omit [IsAlgClosed k] [hasGraphSizeBound k K] in
private theorem pow_mem_scaled_pole_space {A : Divisor3 k K} {u : K} (hu : u ∈ riemannRochSpace A) (j : ℕ) : u ^ j ∈ riemannRochSpace ((j : ℤ) • A) := by
  induction j with
  | zero => simp [mem_riemann_roch_iff_valuation_le]
  | succ j ih =>
    rw [pow_succ, Nat.cast_succ, add_smul, one_smul]
    exact mul_mem_combinedStageValue ih hu

omit [IsAlgClosed k] [hasGraphSizeBound k K] in
private theorem normalized_eval_sum {α : Type} (s : Finset α) (x y : K) (G : k[X][Y]) (n w : ℕ) (u : α → k[X][Y]) :
    normalizedEval x y G n w (∑ a ∈ s, u a) = ∑ a ∈ s, normalizedEval x y G n w (u a) := by
  simp only [normalizedEval, map_sum, Finset.sum_div]

private theorem pluricanonical_change_parameter2 {ξ t : K} (hξ : IsSeparatingElement k ξ) (ht : IsSeparatingElement k t) {w : ℕ} {s : K}
    (hs : s ∈ pluricanonicalSpace k ξ w) : s / derivativeWrt k ξ t ^ w ∈ pluricanonicalSpace k t w := by
  have hD : derivativeWrt k ξ t ≠ 0 := (isSeparating_iff_derivative_ne_zero hξ).1 ht
  rcases eq_or_ne s 0 with rfl | hs0
  · simp
  rw [pluricanonicalSpace, mem_riemann_roch_iff_effective hs0] at hs
  rw [pluricanonicalSpace, mem_riemann_roch_iff_effective (div_ne_zero hs0 (pow_ne_zero _ hD)), differentialDivisor_change hξ ht, div_eq_mul_inv,
    principal_divisor_mul hs0 (inv_ne_zero (pow_ne_zero _ hD)), ← zpow_natCast, ← zpow_neg, principal_divisor_zpow]
  convert hs using 1
  rw [smul_add, neg_smul]
  abel

private theorem neg_twice_pole_le_differential_order {x : K} (hx : IsSeparatingElement k x) (P : Place2 k K) : -(2 * (principalDivisorOfFunction k x)⁻ P) ≤ differentialOrder k x P := by
  rw [neg_part_coord_weight_apply]
  by_cases h1 : P.1 x ≤ 1
  · have := (P.order_nonneg_iff_valuation_le_one2 x).2 h1
    have h0 : 0 ≤ differentialOrder k x P := (P.order_nonneg_iff_valuation_le_one2 _).2 (valuation_derivative_le_one P h1)
    rw [max_eq_right (by omega)]
    omega
  · have hneg : P.ord2 x < 0 := by have := (P.order_nonneg_iff_valuation_le_one2 x).not.2 h1; omega
    have hx0 : x ≠ 0 := fun e => h1    (by simp [e])
    have hd : derivativeWrt k P.u x ≠ 0 :=   (isSeparating_iff_derivative_ne_zero (uniformizer_isSeparating P)).1 hx
    have hDegLe := valuation_derivative_le            P hx0
    rw [P.v_eq_sum_V hd, WithZero.exp_le_exp] at hDegLe
    rw [max_eq_left (by omega), differentialOrder]
    omega

theorem IsPlaneModel.exists_bounded_section_numerator {x y : K} {G : k[X][Y]} {n : ℕ} (h : IsPlaneModel x y G)
    (hn : G.natDegree = n) (hd : TotalDegreeLE n G) (hk : NonzeroNatCastsThrough k n) {w : ℕ} (hw : 0 < w) {s : K}
    (hs : s ∈ pluricanonicalSpace k x w) : ∃ u : k[X][Y], u.degree < n ∧ TotalDegreeLE (w * n ^ 2) u ∧ s = normalizedEval x y G n w u := by
  subst hn
  have hnPos10 := h.nat_degree_pos
  have hsep : IsSeparatingElement k x := separating_of_finrank_ne_zero h.transcendental h.heightBound22
    (by rw [← h.natDegree_eq]; exact hk _ hnPos10 le_rfl)
  have hg := h.derivative_ne_zero_iff_separating.2 hsep
  obtain ⟨q, hqMem, hqt, hq⟩ := h.exists_reduced_derivative_numerator hd hsep (h.mul_derivative_pow_mem_pole_space hd hk hsep hw hs)
  have hwn : 1 ≤ w * G.natDegree := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hw.ne' hnPos10.ne')
  refine ⟨q, hqMem, hqt.mono ?_, ?_⟩
  · obtain ⟨b, hb⟩ : ∃ b, G.natDegree = b + 1 := ⟨_, (Nat.sub_add_cancel hnPos10).symm⟩
    rw [hb] at hwn ⊢
    obtain ⟨a, ha⟩ : ∃ a, w * (b + 1) = a + 1 := ⟨_, (Nat.sub_add_cancel hwn).symm⟩
    rw [ha]
    simp only [Nat.add_sub_cancel]
    have e : a * b + (b + 1) - 1 = a * b + b := by omega
    rw [e, sq, ← mul_assoc, ha]
    nlinarith
  · rw [normalizedEval, ← hq, eq_div_iff (pow_ne_zero _ hg), mul_assoc, ← pow_succ, Nat.sub_add_cancel hwn]

namespace RectangleRepresentation

theorem PlaneChartConditions.exists_bounded_chart_numerator (h : σ.PlaneChartConditions ξ υ G N) (hk : NonzeroNatCastsThrough k σ.chartDegree2) (c : σ.Γ) {w : ℕ}
    (hw : 0 < w) {s : K} (hs : s ∈ pluricanonicalSpace k ξ w) :
    ∃ u : k[X][Y], TotalDegreeLE (w * σ.chartDegree2 ^ 2) u ∧ s = σ.chartSectionEval ξ υ G N c w u := by
  obtain ⟨-, hξ, -⟩ := h.base_chart_properties
  have hxc := h.is_separating_parameter2 c
  have hD : derivativeWrt k ξ (σ.chartX3 ξ υ G N c) ≠ 0 := (isSeparating_iff_derivative_ne_zero hξ).1 hxc
  obtain ⟨u, -, hu, e⟩ := (h.isPlaneModel c).exists_bounded_section_numerator (h.natDegree_eq c) (h.isDeg c) hk hw
    (pluricanonical_change_parameter2 hξ hxc hs)
  refine ⟨u, hu, ?_⟩
  rw [chartSectionEval, ← e, div_mul_cancel₀ _ (pow_ne_zero _ hD)]

private theorem IsPlaneAtlas.fourth_derivative_ratio_mem_pole_space (h : σ.IsPlaneAtlas ξ υ G N) (c : σ.Γ) :
    derivativeWrt k ξ (σ.chartX3 ξ υ G N c) ^ 4 / σ.chartTriple ξ υ G N c 0 ∈
      riemannRochSpace (((9 : ℕ) : ℤ) • (principalDivisorOfFunction k (σ.chartX3 ξ υ G N c))⁻) := by
  obtain ⟨-, hξ, -⟩ := h.to_chart_system.base_chart_properties
  have hc := h.chart2 c
  have hxc : IsSeparatingElement k (σ.chartX3 ξ υ G N c) := hc.is_separating_parameter2
  have hD : derivativeWrt k ξ (σ.chartX3 ξ υ G N c) ≠ 0 := (isSeparating_iff_derivative_ne_zero hξ).1 hxc
  have hs0 := hc.ne_zero_of_ne_zero.1
  refine (mem_riemann_roch_iff_neg_le_order (div_ne_zero (pow_ne_zero _ hD) hs0)).2 fun P => ?_
  have e1 := congrArg (· P) hc.chart_x_pole_divisor_eq
  have e2 := congrArg (· P) (differentialDivisor_change hξ hxc)
  have hEval := neg_twice_pole_le_differential_order hxc P
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, principal_divisor_apply, differentialDivisor_apply hxc] at e1 e2 ⊢
  rw [div_eq_mul_inv, P.order_mul3 (pow_ne_zero _ hD) (inv_ne_zero hs0), ← zpow_natCast, P.order_zpow2,
    ← zpow_neg_one, P.order_zpow2]
  push_cast at e1 ⊢
  linarith

theorem IsPlaneAtlas.exists_derivative_power_congruence (h : σ.IsPlaneAtlas ξ υ G N) (c : σ.Γ) {u : k[X][Y]}
    (hu : σ.chartTriple ξ υ G N c 0 = σ.chartSectionEval ξ υ G N c 4 u) :
    ∃ V : k[X][Y], TotalDegreeLE (σ.chartDegree2 + 8) V ∧ G c ∣ derivative (G c) ^ (4 * σ.chartDegree2 + 1) - u * V := by
  obtain ⟨-, hξ, -⟩ := h.to_chart_system.base_chart_properties
  have hc := h.chart2 c
  have hp := hc.isPlaneModel
  have hD : derivativeWrt k ξ (σ.chartX3 ξ υ G N c) ≠ 0 := (isSeparating_iff_derivative_ne_zero hξ).1 hc.is_separating_parameter2
  have hs0 := hc.ne_zero_of_ne_zero.1
  have hg := hp.derivative_ne_zero_iff_separating.2 hc.is_separating_parameter2
  obtain ⟨q, -, hq, e⟩ := hp.exists_reduced_derivative_numerator hc.isDeg hc.is_separating_parameter2 (h.fourth_derivative_ratio_mem_pole_space c)
  rw [h.natDegree_eq c] at hq
  refine ⟨q, hq.mono (by omega), ?_⟩
  rw [chartSectionEval, normalizedEval, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ hg)] at hu
  rw [← hp.aeval_aeval_eq_zero_iff_dvd, map_sub, map_mul, map_pow, ← e, sub_eq_zero, div_mul_eq_mul_div,
    mul_div_assoc', eq_div_iff hs0]
  linear_combination aevalAeval (σ.chartX3 ξ υ G N c) (σ.chartY3 ξ υ G N c) (derivative (G c)) * hu

theorem IsPlaneAtlas.exists_base_chart_power_relation (h : σ.IsPlaneAtlas ξ υ G N) (c : σ.Γ) (j : Fin 3) :
    ∃ A : Fin 2 → k[X][Y], (∀ b, TotalDegreeLE (3 * σ.chartDegree2 + 1) (A b)) ∧
      G σ.baseChart ∣ N (σ.s c j) ^ (4 * σ.chartDegree2 + 1) -
        ∑ b, σ.evalHomogenizedNumerator N (σ.base b) (3 * σ.chartDegree2 + 1) (A b) *
          (N (σ.s (σ.base b) 0) * σ.homogenizedDerivative G N (σ.base b)) := by
  have hpc := h.to_chart_system
  obtain ⟨hp, hξ, -⟩ := hpc.base_chart_properties
  have hA : (((4 : ℕ) : ℤ) • differentialDivisor k ξ).degree = σ.chartDegree2 := by
    have := (h.chart2 c).natDegree_eq3
    rw [h.natDegree_eq c] at this
    exact this.symm
  have hg : 2 * genus2 k K + 1 ≤ σ.chartDegree2 := by
    rw [h.genusEq, chartDegree2]
    have := σ.two_le
    omega
  obtain ⟨q, q', hq, hq', e⟩ := exists_two_chart_homogeneous_decomposition (h.chart2 (σ.base 0)) (h.chart2 (σ.base 1)) hA hg h.cover
    le_rfl (pow_mem_scaled_pole_space ((h.chart2 c).mem j) (4 * σ.chartDegree2 + 1))
  have hm : 4 * σ.chartDegree2 + 1 - σ.chartDegree2 = 3 * σ.chartDegree2 + 1 := by omega
  rw [hm] at hq hq' e
  refine ⟨![q, q'], fun b => by fin_cases b <;> assumption, ?_⟩
  rw [← hp.weightedQuotient_eq_iff_dvd hξ σ.chartDegree2 ((4 * σ.chartDegree2 + 1) * 4), weightedQuotient_pow, normalized_eval_sum,
    Fin.sum_univ_two]
  have e0 := hpc.homogeneous_numerator_eval (σ.base 0) (3 * σ.chartDegree2 + 1) q
  have e1 := hpc.homogeneous_numerator_eval (σ.base 1) (3 * σ.chartDegree2 + 1) q'
  have p0 := hpc.derivative_numerator_eval (σ.base 0)
  have p1 := hpc.derivative_numerator_eval (σ.base 1)
  unfold baseSectionEval at e0 e1 p0 p1
  have hw : (4 * σ.chartDegree2 + 1) * 4 = 4 * (3 * σ.chartDegree2 + 1) + 4 * σ.chartDegree2 := by ring
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hw, weightedQuotient_mul, e0, e1, p0, p1]
  exact e

theorem IsPlaneAtlas.exists_base_power_decomposition (h : σ.IsPlaneAtlas ξ υ G N) :
    ∃ α ∈ pluricanonicalSpace k ξ 40, ∃ γ ∈ pluricanonicalSpace k ξ 40, σ.chartTriple ξ υ G N (σ.base 1) 0 ^ 19 =
      α * σ.chartTriple ξ υ G N σ.baseChart 0 ^ 9 + γ * σ.chartTriple ξ υ G N σ.baseChart 0 ^ 8 := by
  obtain ⟨-, hξ, -⟩ := h.to_chart_system.base_chart_properties
  have hc0 := h.chart2 σ.baseChart
  have hs0 := hc0.ne_zero_of_ne_zero.1
  have hAdmissible := hc0.chart_x_pole_divisor_eq
  have hx : chartX (σ.chartTriple ξ υ G N σ.baseChart) = ξ := h.xEq
  rw [hx] at hAdmissible
  set W := differentialDivisor k ξ with hCast2
  set s0 := σ.chartTriple ξ υ G N σ.baseChart 0 with hSymbolDef
  have hloc : ∀ P : Place2 k K, (P.1 ξ ≤ 1 → 0 ≤ W P ∧ P.ord2 s0 = -(4 * W P)) ∧
      (¬P.1 ξ ≤ 1 → W P = -2 ∧ P.ord2 s0 = 1 - 4 * W P) := by
    intro P
    have e := congrArg (· P) hAdmissible
    have hW : W P = differentialOrder k ξ P := differentialDivisor_apply hξ P
    simp only [neg_part_coord_weight_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, principal_divisor_apply] at e
    push_cast at e
    constructor
    · intro hx1
      have := (P.order_nonneg_iff_valuation_le_one2 ξ).2 hx1
      have h0 : 0 ≤ differentialOrder k ξ P := (P.order_nonneg_iff_valuation_le_one2 _).2 (valuation_derivative_le_one P hx1)
      rw [max_eq_right (by omega)] at e
      omega
    · intro hx1
      have hneg : P.ord2 ξ < 0 := by have := (P.order_nonneg_iff_valuation_le_one2 ξ).not.2 hx1; omega
      have h1 : P.ord2 ξ = -1 := by have := h.degreeEq2 P; omega
      have hXiNeZero : ξ ≠ 0 := fun e0 => hx1 (by simp [e0])
      have hd := (valuation_derivative_eq_sub_one P hXiNeZero (by rw [h1]; simp)).2
      rw [max_eq_left (by omega)] at e
      have hWAtP : W P = -2 := by rw [hW, differentialOrder, hd, h1]; norm_num
      exact ⟨hWAtP, by omega⟩
  have ord_pow : ∀ (P : Place2 k K) (m : ℕ), P.ord2 (s0 ^ m) = m * P.ord2 s0 := fun P m => by
    rw [← zpow_natCast, P.order_zpow2]
  have hmem : ∀ m : ℕ, 8 ≤ m → m ≤ 9 → s0 ^ m ∈ riemannRochSpace ((36 : ℤ) • W) := fun m hm hm' =>
    (mem_riemann_roch_iff_neg_le_order (pow_ne_zero _ hs0)).2 fun P => by
      rw [ord_pow, Finsupp.smul_apply, smul_eq_mul]
      by_cases hx1 : P.1 ξ ≤ 1
      · obtain ⟨h0, h1⟩ := (hloc P).1 hx1
        rw [h1]
        have : (m : ℤ) ≤ 9 := by exact_mod_cast hm'
        nlinarith [mul_nonneg (show (0 : ℤ) ≤ 9 - m by omega) h0]
      · obtain ⟨h0, h1⟩ := (hloc P).2 hx1
        rw [h1, h0]
        have : (8 : ℤ) ≤ m := by exact_mod_cast hm
        nlinarith
  have hPowCases : ∀ P, AttainsDivisorBound ((36 : ℤ) • W) (s0 ^ 9) P ∨ AttainsDivisorBound ((36 : ℤ) • W) (s0 ^ 8) P := fun P => by
    rw [nonvanishing_iff_order_eq (pow_ne_zero _ hs0), nonvanishing_iff_order_eq (pow_ne_zero _ hs0), ord_pow, ord_pow,
      Finsupp.smul_apply, smul_eq_mul]
    by_cases hx1 : P.1 ξ ≤ 1
    · left
      rw [((hloc P).1 hx1).2]
      push_cast
      ring
    · right
      obtain ⟨h0, h1⟩ := (hloc P).2 hx1
      rw [h1, h0]
      norm_num
  have hA : (((4 : ℕ) : ℤ) • W).degree = σ.chartDegree2 := by
    have := hc0.natDegree_eq3
    rw [h.natDegree_eq] at this
    exact this.symm
  have hDegLower : 2 * (genus2 k K : ℤ) - 1 ≤ ((76 : ℤ) • W - (36 : ℤ) • W - (36 : ℤ) • W).degree := by
    have e : (76 : ℤ) • W - (36 : ℤ) • W - (36 : ℤ) • W = ((4 : ℕ) : ℤ) • W := by
      rw [← sub_smul, ← sub_smul]
      norm_num
    rw [e, hA, h.genusEq, chartDegree2]
    have := σ.two_le
    omega
  have hw : σ.chartTriple ξ υ G N (σ.base 1) 0 ^ 19 ∈ riemannRochSpace ((76 : ℤ) • W) := by
    have := pow_mem_scaled_pole_space ((h.chart2 (σ.base 1)).mem 0) 19
    rwa [smul_smul] at this
  obtain ⟨_, ⟨f, hf, rfl⟩, _, ⟨f', hf', rfl⟩, e⟩ := Submodule.mem_sup.1
    ((riemann_roch_eq_sup_of_no_common_zero (hmem 9 (by norm_num) le_rfl) (hmem 8 le_rfl (by norm_num)) (pow_ne_zero _ hs0) (pow_ne_zero _ hs0)
      hPowCases hDegLower).le hw)
  have hSmulSub : (76 : ℤ) • W - (36 : ℤ) • W = ((40 : ℕ) : ℤ) • W := by
    rw [← sub_smul]
    norm_num
  rw [hSmulSub] at hf hf'
  refine ⟨f, hf, f', hf', ?_⟩
  rw [← e]
  simp only [LinearMap.mulLeft_apply]
  ring

end RectangleRepresentation

end ArithmeticCore.FrobeniusProjectiveFiltration
