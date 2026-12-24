/- Reading edition
Computes the pole divisor and extension degree of a chart parameter, relates derivative
sections to good reduction, and represents sections using bounded homogeneous evaluations.
-/

module
public import P.Arithmetic.P.PlaneModelDifferentialNumerators
public import P.Arithmetic.R.RiemannRochGenerationByTwoSections

@[expose] public section

noncomputable section

open coordinateData.V FunctionFields Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [hasGraphSizeBound k L]
variable {A : Divisor3 k L} {s : Fin 3 → L} {G : k[X][Y]}

omit [IsAlgClosed k] [hasGraphSizeBound k L] in
theorem BasePointFreeGeneratingTriple.ne_zero_of_ne_zero (h : BasePointFreeGeneratingTriple A s) : s 0 ≠ 0 ∧ s 1 ≠ 0 := by
  have ht := h.transcendental
  refine ⟨fun e => ht ?_, fun e => ht ?_⟩ <;> simp [chartX, e, isAlgebraic_zero]

omit [IsAlgClosed k] [hasGraphSizeBound k L] in
private theorem divisor_neg_part_apply (D : Divisor3 k L) (P : Place2 k L) : D⁻ P = max (-D P) 0 := by
  rw [negPart_def, Finsupp.sup_apply, Finsupp.neg_apply, Finsupp.zero_apply]

omit [IsAlgClosed k] [hasGraphSizeBound k L] in
private theorem order_eq_of_nonvanishing {D : Divisor3 k L} {s₀ : L} {P : Place2 k L} (h : AttainsDivisorBound D s₀ P) :
    P.ord2 s₀ = -D P := by
  rw [Place2.ord2, h, WithZero.log_exp]

omit [IsAlgClosed k] [hasGraphSizeBound k L] in
private theorem nonvanishing_of_order_eq {D : Divisor3 k L} {s₀ : L} {P : Place2 k L} (hs : s₀ ≠ 0)
    (h : P.ord2 s₀ = -D P) : AttainsDivisorBound D s₀ P := by
  rw [AttainsDivisorBound, P.v_eq_sum_V hs, h, neg_neg]

private theorem principal_divisor_div_pow {s₀ s₁ : L} (h₀ : s₀ ≠ 0) (h₁ : s₁ ≠ 0) (m : ℕ) :
    principalDivisorOfFunction k (s₁ / s₀ ^ m) = principalDivisorOfFunction k s₁ - (m : ℤ) • principalDivisorOfFunction k s₀ := by
  rw [div_eq_mul_inv, principal_divisor_mul h₁ (inv_ne_zero (pow_ne_zero _ h₀)), ← zpow_natCast, ← zpow_neg,
    principal_divisor_zpow, neg_smul, sub_eq_add_neg]

theorem pole_divisor_ratio_of_no_common_zero {s₀ s₁ : L} (h₀ : s₀ ∈ riemannRochSpace A) (h₁ : s₁ ∈ riemannRochSpace A) (hsZeroNe2 : s₀ ≠ 0) (hsOneNe : s₁ ≠ 0)
    (hAttains : ∀ P, AttainsDivisorBound A s₀ P ∨ AttainsDivisorBound A s₁ P) : (principalDivisorOfFunction k (s₁ / s₀))⁻ = principalDivisorOfFunction k s₀ + A := by
  ext P
  have e := principal_divisor_div_pow (k := k) hsZeroNe2 hsOneNe 1
  rw [pow_one] at e
  have a := (mem_riemann_roch_iff_neg_le_order hsZeroNe2).1 h₀ P
  have b := (mem_riemann_roch_iff_neg_le_order hsOneNe).1 h₁ P
  rw [divisor_neg_part_apply, e, Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, principal_divisor_apply,
    principal_divisor_apply]
  rcases hAttains P with c | c <;> have := order_eq_of_nonvanishing c <;> simp <;> omega

theorem BasePointFreeGeneratingTriple.chart_x_pole_divisor_eq (h : BasePointFreeGeneratingTriple A s) : (principalDivisorOfFunction k (chartX s))⁻ = principalDivisorOfFunction k (s 0) + A :=
  pole_divisor_ratio_of_no_common_zero (h.mem 0) (h.mem 1) h.ne_zero_of_ne_zero.1 h.ne_zero_of_ne_zero.2 h.free

theorem BasePointFreeGeneratingTriple.finrank_eq_degree (h : BasePointFreeGeneratingTriple A s) : (finrank k⟮chartX s⟯ L : ℤ) = A.degree := by
  rw [← degree_pole_divisor_eq_finrank h.transcendental, h.chart_x_pole_divisor_eq, map_add, degree_principal_divisor, zero_add]

theorem BasePointFreeGeneratingTriple.valuation_le_one_iff_nonvanishing (h : BasePointFreeGeneratingTriple A s) (P : Place2 k L) :
    P.1 (chartX s) ≤ 1 ↔ AttainsDivisorBound A (s 0) P := by
  have e := congrArg (· P) h.chart_x_pole_divisor_eq
  simp only [divisor_neg_part_apply, Finsupp.add_apply, principal_divisor_apply] at e
  rw [← Place2.order_nonneg_iff_valuation_le_one2]
  constructor
  · intro hx
    exact nonvanishing_of_order_eq h.ne_zero_of_ne_zero.1 (by omega)
  · intro hx
    have := order_eq_of_nonvanishing hx
    omega

theorem BasePointFreeGeneratingTriple.mem_iff_div_pow_mem_pole_space (h : BasePointFreeGeneratingTriple A s) (m : ℕ) (w : L) :
    w ∈ riemannRochSpace ((m : ℤ) • A) ↔ w / s 0 ^ m ∈ riemannRochSpace ((m : ℤ) • (principalDivisorOfFunction k (chartX s))⁻) := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp only [zero_div, Submodule.zero_mem]
  rw [mem_riemann_roch_iff_effective hw, mem_riemann_roch_iff_effective (div_ne_zero hw (pow_ne_zero _ h.ne_zero_of_ne_zero.1)),
    principal_divisor_div_pow h.ne_zero_of_ne_zero.1 hw, h.chart_x_pole_divisor_eq, smul_add]
  abel_nf

theorem BasePointFreeGeneratingTriple.chart_y_mem_pole_space (h : BasePointFreeGeneratingTriple A s) : chartY s ∈ riemannRochSpace (principalDivisorOfFunction k (chartX s))⁻ := by
  simpa [chartY] using (h.mem_iff_div_pow_mem_pole_space 1 (s 2)).1 (by simpa using h.mem 2)

theorem BasePointFreeGeneratingTriple.exists_chart_model (h : BasePointFreeGeneratingTriple A s) (hn : (A.degree : k) ≠ 0) :
    ∃ G, IsSeparatingPlaneChart A s G := by
  have hsep : IsSeparatingElement k (chartX s) := separating_of_finrank_ne_zero h.transcendental
    h.heightBound22 (by rwa [← Int.cast_natCast, h.finrank_eq_degree])
  obtain ⟨G, hG, hd⟩ := exists_plane_model_total_degree hsep h.heightBound22 h.chart_y_mem_pole_space
  exact ⟨G, h, hG, hd, hsep⟩

theorem IsSeparatingPlaneChart.natDegree_eq3 (h : IsSeparatingPlaneChart A s G) : (G.natDegree : ℤ) = A.degree := by
  rw [h.isPlaneModel.natDegree_eq, h.finrank_eq_degree]

omit [IsAlgClosed k] [hasGraphSizeBound k L] in
theorem IsSeparatingPlaneChart.derivative_section_ne_zero (h : IsSeparatingPlaneChart A s G) : scaledPlaneDerivative s G ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ h.ne_zero_of_ne_zero.1) (h.isPlaneModel.derivative_ne_zero_iff_separating.2 h.is_separating_parameter2)

omit [IsAlgClosed k] [hasGraphSizeBound k L] in
theorem IsSeparatingPlaneChart.derivative_section_eq_homogeneous (h : IsSeparatingPlaneChart A s G) :
    scaledPlaneDerivative s G = s 0 * homogeneousEval4 (G.natDegree - 1) (derivative G) (s 0) (s 1) (s 2) := by
  rw [h.isDeg.derivative2.homogeneous_eval_eq_pow_mul_aeval_aeval h.ne_zero_of_ne_zero.1, scaledPlaneDerivative, ← mul_assoc, ← pow_succ',
    Nat.sub_add_cancel h.isPlaneModel.nat_degree_pos]
  rfl

omit [IsAlgClosed k] [hasGraphSizeBound k L] in
private theorem pow_mem_riemann_roch {u : L} (hu : u ∈ riemannRochSpace A) (i : ℕ) : u ^ i ∈ riemannRochSpace ((i : ℤ) • A) := by
  induction i with
  | zero => simpa using mem_riemann_roch_iff_valuation_le.2 fun P => by simp
  | succ i ih => simpa [pow_succ, add_smul] using mul_mem_combinedStageValue ih hu

omit [IsAlgClosed k] [hasGraphSizeBound k L] in
theorem homogeneous_eval_mem_riemann_roch {w u v : L} (hw : w ∈ riemannRochSpace A) (hu : u ∈ riemannRochSpace A) (hWitness : v ∈ riemannRochSpace A) (d : ℕ)
    (q : k[X][Y]) : homogeneousEval4 d q w u v ∈ riemannRochSpace ((d : ℤ) • A) := by
  refine Submodule.sum_mem _ fun j hj => Submodule.sum_mem _ fun i hi => ?_
  simp only [Finset.mem_range] at hi hj
  rw [mul_assoc, mul_assoc, ← Algebra.smul_def, ← mul_assoc]
  refine Submodule.smul_mem _ _ ?_
  have e : (i : ℤ) • A + (j : ℤ) • A + ((d - i - j : ℕ) : ℤ) • A = (d : ℤ) • A := by
    rw [← add_smul, ← add_smul]
    congr 1
    omega
  exact e ▸ mul_mem_combinedStageValue (mul_mem_combinedStageValue (pow_mem_riemann_roch hu i) (pow_mem_riemann_roch hWitness j)) (pow_mem_riemann_roch hw _)

omit [IsAlgClosed k] [hasGraphSizeBound k L] in
theorem IsSeparatingPlaneChart.derivative_section_mem_riemann_roch (h : IsSeparatingPlaneChart A s G) :
    scaledPlaneDerivative s G ∈ riemannRochSpace ((G.natDegree : ℤ) • A) := by
  have e : A + ((G.natDegree - 1 : ℕ) : ℤ) • A = (G.natDegree : ℤ) • A := by
    have := h.isPlaneModel.nat_degree_pos
    rw [show ((G.natDegree : ℕ) : ℤ) = 1 + ((G.natDegree - 1 : ℕ) : ℤ) by omega, add_smul, one_smul]
  rw [h.derivative_section_eq_homogeneous, ← e]
  exact mul_mem_combinedStageValue (h.mem 0) (homogeneous_eval_mem_riemann_roch (h.mem 0) (h.mem 1) (h.mem 2) _ _)

theorem IsSeparatingPlaneChart.nonvanishing_iff_good_reduction (h : IsSeparatingPlaneChart A s G) (P : Place2 k L) :
    AttainsDivisorBound ((G.natDegree : ℤ) • A) (scaledPlaneDerivative s G) P ↔ IsRegularChartAt (chartX s) (chartY s) G P := by
  set n := G.natDegree
  set gy := aevalAeval (chartX s) (chartY s) (derivative G)
  have hn := h.isPlaneModel.nat_degree_pos
  have h0 := h.ne_zero_of_ne_zero.1
  have hg : gy ≠ 0 := h.isPlaneModel.derivative_ne_zero_iff_separating.2 h.is_separating_parameter2
  have hMem : s 0 ^ (n - 1) * gy ∈ riemannRochSpace (((n - 1 : ℕ) : ℤ) • A) := by
    have := homogeneous_eval_mem_riemann_roch (h.mem 0) (h.mem 1) (h.mem 2) (n - 1) (derivative G)
    rwa [h.isDeg.derivative2.homogeneous_eval_eq_pow_mul_aeval_aeval h0] at this
  have b₀ := (mem_riemann_roch_iff_neg_le_order h0).1 (h.mem 0) P
  have b₁ := (mem_riemann_roch_iff_neg_le_order (mul_ne_zero (pow_ne_zero _ h0) hg)).1 hMem P
  have o₁ : P.ord2 (s 0 ^ (n - 1) * gy) = ((n - 1 : ℕ) : ℤ) * P.ord2 (s 0) + P.ord2 gy := by
    rw [P.order_mul3 (pow_ne_zero _ h0) hg, ← zpow_natCast, P.order_zpow2]
  have o : P.ord2 (scaledPlaneDerivative s G) = (n : ℤ) * P.ord2 (s 0) + P.ord2 gy := by
    rw [scaledPlaneDerivative, P.order_mul3 (pow_ne_zero _ h0) hg, ← zpow_natCast, P.order_zpow2]
  have hgy : P.1 gy = 1 ↔ P.ord2 gy = 0 := by
    rw [P.v_eq_sum_V hg, ← WithZero.exp_zero, WithZero.exp_inj, neg_eq_zero]
  rw [IsRegularChartAt, h.valuation_le_one_iff_nonvanishing, hgy]
  simp only [Finsupp.smul_apply, smul_eq_mul] at b₁ ⊢
  have cn : ((n - 1 : ℕ) : ℤ) = n - 1 := by omega
  rw [cn] at o₁ b₁
  constructor
  · intro hx
    have e := order_eq_of_nonvanishing hx
    simp only [Finsupp.smul_apply, smul_eq_mul] at e
    have a₀ : P.ord2 (s 0) = -A P := by nlinarith
    refine ⟨nonvanishing_of_order_eq h0 a₀, ?_⟩
    rw [a₀] at o o₁
    linarith
  · rintro ⟨hx, hy⟩
    refine nonvanishing_of_order_eq (h.derivative_section_ne_zero) ?_
    rw [o, order_eq_of_nonvanishing hx, hy]
    simp only [Finsupp.smul_apply, smul_eq_mul]
    ring

theorem IsSeparatingPlaneChart.exists_homogeneous_derivative_repr (h : IsSeparatingPlaneChart A s G) {m : ℕ} {w : L}
    (hw : w ∈ riemannRochSpace ((m : ℤ) • A)) :
    ∃ q : k[X][Y], q.degree < G.natDegree ∧ TotalDegreeLE (m + G.natDegree - 1) q ∧
      w * homogeneousEval4 (G.natDegree - 1) (derivative G) (s 0) (s 1) (s 2) =
        homogeneousEval4 (m + G.natDegree - 1) q (s 0) (s 1) (s 2) := by
  have h0 := h.ne_zero_of_ne_zero.1
  obtain ⟨q, hq, hd, e⟩ := h.isPlaneModel.exists_reduced_derivative_numerator h.isDeg h.is_separating_parameter2
    ((h.mem_iff_div_pow_mem_pole_space m w).1 hw)
  refine ⟨q, hq, hd, ?_⟩
  rw [h.isDeg.derivative2.homogeneous_eval_eq_pow_mul_aeval_aeval h0, hd.homogeneous_eval_eq_pow_mul_aeval_aeval h0, ← chartX, ← chartY, ← e,
    Nat.add_sub_assoc h.isPlaneModel.nat_degree_pos, pow_add]
  field_simp

end ArithmeticCore.FrobeniusProjectiveFiltration
