/- Reading edition
Bounds orders of sections and polynomial evaluations, establishes a valuation identity on
overlapping good charts, and deduces integrality from nonnegative orders after scalar
extension.
-/

module
public import P.Arithmetic.P.PoleBoundsForFrameSections
public import P.Arithmetic.C.ChartPoleDivisorsAndDerivativeSections
public import P.Arithmetic.P.PlaneModelsWithWeightedDegree
public import P.Arithmetic.D.DifferentialDivisorParameterChange

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module coordinateData.V FunctionFields
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

section Closed

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [hasGraphSizeBound k L]

omit [IsAlgClosed k] [hasGraphSizeBound k L] in
theorem Place2.order_div7 (P : Place2 k L) {f g : L} (hf : f ≠ 0) (hg : g ≠ 0) : P.ord2 (f / g) = P.ord2 f - P.ord2 g := by
  rw [div_eq_mul_inv, P.order_mul3 hf (inv_ne_zero hg), ← zpow_neg_one, Place2.order_zpow2]
  ring

omit [IsAlgClosed k] [hasGraphSizeBound k L] in
theorem Place2.order_pow13 (P : Place2 k L) (f : L) (m : ℕ) : P.ord2 (f ^ m) = m * P.ord2 f := by
  rw [← zpow_natCast, Place2.order_zpow2]

omit [IsAlgClosed k] [hasGraphSizeBound k L] in
theorem coeff_le_degree_of_nonneg {D : Divisor3 k L} (hD : 0 ≤ D) (P : Place2 k L) : D P ≤ D.degree := by
  classical
  rw [Finsupp.degree_apply]
  by_cases hP : P ∈ D.support
  · exact Finset.single_le_sum (fun Q _ => hD Q) hP
  · rw [Finsupp.notMem_support_iff.1 hP]
    exact Finset.sum_nonneg fun Q _ => hD Q

theorem order_le_degree_of_mem_riemannRoch {D : Divisor3 k L} (hD : 0 ≤ D) {f : L} (hf : f ≠ 0) (h : f ∈ riemannRochSpace D) (P : Place2 k L) :
    P.ord2 f ≤ D.degree := by
  have h0 := coeff_le_degree_of_nonneg ((mem_riemann_roch_iff_effective hf).1 h) P
  rw [map_add, degree_principal_divisor, zero_add, Finsupp.add_apply, principal_divisor_apply] at h0
  have h1 : 0 ≤ D P := by simpa using hD P
  linarith

theorem eval_order_le_degree_mul_finrank {x y : L} (hx : Transcendental k x) (hy : y ∈ riemannRochSpace (principalDivisorOfFunction k x)⁻) {m : ℕ} {q : k[X][Y]}
    (hq : TotalDegreeLE m q) (h0 : aevalAeval x y q ≠ 0) (P : Place2 k L) :
    P.ord2 (aevalAeval x y q) ≤ m * finrank k⟮x⟯ L := by
  have h := order_le_degree_of_mem_riemannRoch (smul_nonneg (Int.natCast_nonneg m) (negPart_nonneg _)) h0
    (aevalAeval_mem_weighted_space hx.ne_zero hy hq) P
  rwa [map_zsmul, degree_pole_divisor_eq_finrank hx, smul_eq_mul] at h

theorem chart_transition_valuation_eq_one {A : Divisor3 k L} {s s' : Fin 3 → L} {G G' : k[X][Y]} (h : IsSeparatingPlaneChart A s G)
    (h' : IsSeparatingPlaneChart A s' G') {P : Place2 k L} (hP : IsRegularChartAt (chartX s) (chartY s) G P)
    (hP' : IsRegularChartAt (chartX s') (chartY s') G' P) :
    P.1 (aevalAeval (chartX s) (chartY s) (derivative G) *
      (s' 0 / s 0 * aevalAeval (chartX s) (chartY s) (derivative G)) ^ 2 * derivativeWrt k (chartX s) (chartX s')) = 1 := by
  have e0 := (h.valuation_le_one_iff_nonvanishing P).1 hP.1
  have hPVal := (h'.valuation_le_one_iff_nonvanishing P).1 hP'.1
  have hr : P.1 (s' 0 / s 0) = 1 := by
    rw [map_div₀, e0, hPVal]
    exact div_self WithZero.exp_ne_zero
  have hsep := h.is_separating_parameter2
  have hRingProp := h'.is_separating_parameter2
  have hOrderZero := hP.differentialOrder_eq_zero h.isPlaneModel.monic h.isPlaneModel.aeval_eq_zero h.isPlaneModel.heightBound22
  have hOrderZeroPrime := hP'.differentialOrder_eq_zero h'.isPlaneModel.monic h'.isPlaneModel.aeval_eq_zero h'.isPlaneModel.heightBound22
  have u1 := right_ne_zero_of_mul_eq_one (differential_mul_reciprocal_eq_one hsep P)
  have hRightNe := right_ne_zero_of_mul_eq_one (differential_mul_reciprocal_eq_one hRingProp P)
  have hc := derivative_chain_rule2 (uniformizer_isSeparating P) hsep (chartX s')
  have hPairingNe : derivativeWrt k (chartX s) (chartX s') ≠ 0 := fun h0 => hRightNe (by rw [hc, h0, mul_zero])
  have ho := P.order_mul3 u1 hPairingNe
  rw [← hc] at ho
  unfold differentialOrder at hOrderZero hOrderZeroPrime
  have hd : P.1 (derivativeWrt k (chartX s) (chartX s')) = 1 := by
    rw [P.v_eq_sum_V hPairingNe, show P.ord2 (derivativeWrt k (chartX s) (chartX s')) = 0 by omega, neg_zero, WithZero.exp_zero]
  rw [map_mul, map_mul, map_pow, map_mul, hP.2, hr, hd]
  simp

end Closed

section Descent

variable {F K : Type} (k L : Type) [Field F] [Field K] [Field k] [Field L] [Algebra F K] [Algebra F k]
  [Algebra K L] [Algebra k L] [Algebra F L] [IsScalarTower F K L] [IsScalarTower F k L] [IsAlgClosed k] [hasGraphSizeBound k L]
  [Algebra.IsPushout F K k L] [IsGalois F k] [CharZero F]

private theorem is_integral_of_monic_of_integral_coeffs {R E : Type*} [CommRing R] [Field E] [Algebra R E] {p : E[X]}
    (hp : p.Monic) (hc : ∀ i, IsIntegral R (p.coeff i)) {v : E} (hWitness : p.eval₂ (RingHom.id E) v = 0) :
    IsIntegral R v := by
  obtain ⟨q, hq, -, hqMonic⟩ := lifts_and_natDegree_eq_and_monic (f := algebraMap (integralClosure R E) E)
    ((lifts_iff_coeff_lifts p).2 fun n => ⟨⟨_, hc n⟩, rfl⟩) hp
  rw [← hq, eval₂_map, RingHom.id_comp] at hWitness
  exact isIntegral_trans v ⟨q, hqMonic, hWitness⟩

theorem integral_of_nonneg_orders_base_change {z u : K} (hz : Transcendental F z)
    (h : ∀ P : Place2 k L, 0 ≤ P.ord2 (algebraMap K L z) → 0 ≤ P.ord2 (algebraMap K L u)) :
    IsIntegral (Algebra.adjoin F {z}) u := by
  set R := Algebra.adjoin F {z}
  have hR : ∀ y ∈ Algebra.adjoin k {algebraMap K L z}, IsIntegral R y := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem y hy =>
      rw [Set.mem_singleton_iff.1 hy]
      exact isIntegral_algebraMap (R := R) (x := (⟨z, Algebra.self_mem_adjoin_singleton F z⟩ : R))
    | algebraMap c =>
      exact ((Algebra.IsIntegral.isIntegral (R := F) c).map (IsScalarTower.toAlgHom F k L)).tower_top
    | add _ _ _ _ h1 h2 => exact h1.add h2
    | mul _ _ _ _ h1 h2 => exact h1.mul h2
  obtain ⟨p, pm, hp⟩ := (isIntegral_adjoin_iff_valuation_nonneg (separating_of_transcendental_map k L hz) _).2 h
  have hu : IsIntegral R (algebraMap K L u) :=
    is_integral_of_monic_of_integral_coeffs
      (pm.map (algebraMap (Algebra.adjoin k {algebraMap K L z}) L))
      (fun i => by rw [coeff_map]; exact hR (p.coeff i : L) (p.coeff i).2)
      (by rw [eval₂_map, RingHom.id_comp]; exact hp)
  exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom R K L) (algebraMap K L).injective).1 hu

end Descent

end ArithmeticCore.FrobeniusProjectiveFiltration
