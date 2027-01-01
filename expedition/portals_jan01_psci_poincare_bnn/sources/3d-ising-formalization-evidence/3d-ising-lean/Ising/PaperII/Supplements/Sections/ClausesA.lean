import Ising.PaperII.Arithmetic.Folding.Clauses
import Ising.PaperII.Arithmetic.Folding.Measure
import Ising.PaperII.Arithmetic.Folding.Fold
import Ising.PaperII.Pressure.LeeYang.Limit
import Ising.PaperII.Arithmetic.Locality.Torus
import Ising.PaperII.Pressure.Truncation.Pressure
import Ising.PaperII.Pressure.Analyticity.Series
import Ising.PaperII.MagneticField.Response.Field
import Ising.PaperII.Supplements.Appendices.AdditionalClauses

set_option autoImplicit false

/-!
# Paper II: short clauses found by the line-by-line audit (sections 2-5 and proof steps)

The audit of 2026-12-16 read sections 1-8 from beginning to end and compared every clause with the
library. No labelled statement was missing; the clauses stated here are short assertions in the
running text and in proofs. The statements and proofs were written by the auditor.
-/

open Filter Topology MeasureTheory Polynomial

namespace Ising3D

/-- (Section 2, l.43-45) E_G has 3V edges; adjacency = agree in two coordinates, differ by ±1 in the
third -/
theorem p2Y_torus_graph (L : ℕ) [NeZero L] (hL : 3 ≤ L) :
    (p2G_torusGraph L).edgeFinset.card = 3 * L ^ 3 ∧
    ∀ x y : InfraSite L, (p2G_torusGraph L).Adj x y ↔
      ∃ i, (∀ j, j ≠ i → y j = x j) ∧ (y i = x i + 1 ∨ y i = x i - 1) := by
  constructor
  · have h := (p2G_torusGraph L).sum_degrees_eq_twice_card_edges
    rw [Finset.sum_congr rfl fun o _ ↦ p2G_torus_degree L hL o, Finset.sum_const, Finset.card_univ,
      bulkModTwo_card_site, smul_eq_mul] at h
    omega
  · intro x y
    have h1 : (1 : ZMod L) ≠ 0 := by
      have : Fact (1 < L) := ⟨by omega⟩
      exact one_ne_zero
    constructor
    · rintro ⟨-, i, h | h⟩
      · refine ⟨i, fun j hj ↦ ?_, Or.inl ?_⟩ <;> rw [h] <;> simp [infraUnit, *]
      · refine ⟨i, fun j hj ↦ ?_, Or.inr ?_⟩ <;> rw [h] <;> simp [infraUnit, *]
    · rintro ⟨i, hj, h | h⟩
      · refine ⟨fun e ↦ h1 ?_, i, Or.inl (funext fun j ↦ ?_)⟩
        · rw [← e] at h; simpa using h.symm
        · by_cases e : j = i
          · subst e; simp [infraUnit, h]
          · simp [infraUnit, e, hj j e]
      · refine ⟨fun e ↦ h1 ?_, i, Or.inr (funext fun j ↦ ?_)⟩
        · rw [← e] at h
          have := congrArg (fun z ↦ x i - z) h
          simpa using this.symm
        · by_cases e : j = i
          · subst e; simp [infraUnit, h]
          · simp [infraUnit, e, hj j e]

/-- (Section 2, l.57-60, 142-144) the partition function as a sum over σ : Λ_L → {±1} -/
theorem p2Y_partition_spins (L : ℕ) [NeZero L] (K h : ℝ) :
    exAH_Z L K h = ∑ σ : InfraSite L → ℤˣ,
      Real.exp (K * ∑ b : InfraSite L × Fin 3,
          ((σ b.1 : ℤ) : ℝ) * ((σ (b.1 + infraUnit L b.2) : ℤ) : ℝ) +
        h * ∑ x : InfraSite L, ((σ x : ℤ) : ℝ)) := by
  classical
  rw [exAH_Z]
  have hs : ∀ (S : Finset (InfraSite L)) x,
      (((if x ∈ S then -1 else 1 : ℤˣ) : ℤ) : ℝ) = spin S x := by
    intro S x; unfold spin; split_ifs <;> simp
  refine Finset.sum_bij' (fun S _ ↦ fun x ↦ if x ∈ S then -1 else 1)
    (fun σ _ ↦ Finset.univ.filter fun x ↦ σ x = -1) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ ↦ Finset.mem_univ _) (fun S _ ↦ ?_) (fun σ _ ↦ ?_) (fun S _ ↦ ?_)
  · ext x; by_cases hx : x ∈ S <;> simp [hx]
  · funext x
    rcases Int.units_eq_one_or (σ x) with h1 | h1 <;> simp [h1]
  · simp only [hs]

/-- (Section 2, l.78-86) the ranges of x, t, and y -> 0 as K -> inf; in the temperature T:
`p2Y_temperature_ranges` -/
theorem p2Y_variable_ranges :
    (∀ K : ℝ, 0 < K → 0 < exAE_y K ∧ exAE_y K < 1 ∧ -Real.log (exAE_y K) = 4 * K) ∧
    Tendsto exAE_y atTop (𝓝 0) ∧
    ∀ h : ℝ, (0 < h ↔ Real.exp (-2 * h) < 1) ∧ (h = 0 ↔ Real.exp (-2 * h) = 1) ∧
      (h < 0 ↔ 1 < Real.exp (-2 * h)) := by
  refine ⟨fun K hK ↦ ⟨Real.exp_pos _, Real.exp_lt_one_iff.2 (by linarith), ?_⟩, ?_,
    fun h ↦ ⟨?_, ?_, ?_⟩⟩
  · rw [exAE_y, Real.log_exp]; ring
  · have h : Tendsto (fun K : ℝ ↦ 4 * K) atTop atTop := tendsto_id.const_mul_atTop (by norm_num)
    have h2 := Real.tendsto_exp_neg_atTop_nhds_zero.comp h
    refine h2.congr fun K ↦ ?_
    simp [exAE_y]
  · rw [Real.exp_lt_one_iff]; constructor <;> intro <;> linarith
  · rw [Real.exp_eq_one_iff]; constructor <;> intro <;> linarith
  · rw [Real.one_lt_exp_iff]; constructor <;> intro <;> linarith

/-- (Section 3, l.648-657) the geometric expansion in the proof of prop:Gint, with the degree of
each term -/
theorem p2Y_geometric_expansion (L m : ℕ) [NeZero L] (hm : 1 ≤ m) (hL : 2 * m ≤ L)
    (o : InfraSite L) :
    exAE_q m = -∑ j ∈ Finset.range m, (-1) ^ j * (p2G_QVo L o * (exAH_Q L - 1) ^ j).coeff m ∧
    (∀ s : ℕ, ((p2G_QVo L o).coeff s).natDegree ≤ 3 * s ∧
      ((exAH_Q L - 1).coeff s).natDegree ≤ 3 * s) ∧
    ∀ j : ℕ, ((p2G_QVo L o * (exAH_Q L - 1) ^ j).coeff m).natDegree ≤ 3 * m := by
  have hQ0 : (exAH_Q L).coeff 0 = 1 := exAH_Q_coeff_zero L
  have hdegQ : ∀ s, ((exAH_Q L).coeff s).natDegree ≤ 3 * s := by
    intro s
    rw [exAH_Q, finsetSum_coeff]
    refine natDegree_sum_le_of_forall_le _ _ fun S _ ↦ ?_
    rw [coeff_monomial_apply]
    split_ifs with h
    · rw [natDegree_X_pow]; omega
    · simp
  have hdegO : ∀ s, ((p2G_QVo L o).coeff s).natDegree ≤ 3 * s := by
    intro s
    rw [p2G_QVo, finsetSum_coeff]
    refine natDegree_sum_le_of_forall_le _ _ fun S _ ↦ ?_
    rw [coeff_monomial_apply]
    split_ifs with h
    · rw [natDegree_X_pow]; omega
    · simp
  have hdegU : ∀ s, ((exAH_Q L - 1).coeff s).natDegree ≤ 3 * s := by
    intro s
    rw [coeff_sub, coeff_one]
    split_ifs with h
    · refine (natDegree_sub_le _ _).trans (max_le (hdegQ s) (by simp))
    · simpa using hdegQ s
  have hmul : ∀ P Q : (ℤ[X])[X], (∀ s, (P.coeff s).natDegree ≤ 3 * s) →
      (∀ s, (Q.coeff s).natDegree ≤ 3 * s) → ∀ s, ((P * Q).coeff s).natDegree ≤ 3 * s := by
    intro P Q hP hQ s
    rw [coeff_mul]
    refine natDegree_sum_le_of_forall_le _ _ fun x hx ↦ ?_
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    have h1 := hP x.1; have h2 := hQ x.2
    exact natDegree_mul_le.trans (by omega)
  have hpow : ∀ j s, (((exAH_Q L - 1) ^ j).coeff s).natDegree ≤ 3 * s := by
    intro j
    induction j with
    | zero => intro s; rw [pow_zero, coeff_one]; split_ifs <;> simp
    | succ j ih => rw [pow_succ]; exact hmul _ _ ih hdegU
  refine ⟨?_, fun s ↦ ⟨hdegO s, hdegU s⟩, fun j ↦ hmul _ _ hdegO (hpow j) m⟩
  -- the identity
  set U := exAH_Q L - 1 with hU
  set G := ∑ j ∈ Finset.range m, (-U) ^ j with hG
  have hgeom : exAH_Q L * G = 1 - (-U) ^ m := by
    have h := mul_neg_geom_sum (-U) m
    rw [← h, hG, hU]; congr 1; ring
  have hS := p2B_logDer_spec (exAH_Q L) hQ0
  rw [p2G_torus_euler L o] at hS
  set T := p2B_logDer (exAH_Q L) with hT
  have hUX : (X : (ℤ[X])[X]) ∣ U := by
    rw [X_dvd_iff, hU, coeff_sub, hQ0]; simp
  have hTX : (PowerSeries.X : PowerSeries ℤ[X]) ∣ T := by
    rw [PowerSeries.X_dvd_iff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact p2B_H_zero _
  have h1 : T - T * (((-U) ^ m : (ℤ[X])[X]) : PowerSeries ℤ[X]) =
      ((((L ^ 3 : ℕ) : (ℤ[X])[X]) * p2G_QVo L o * G : (ℤ[X])[X]) : PowerSeries ℤ[X]) := by
    rw [Polynomial.coe_mul, ← hS]
    have h2 := congrArg (fun p : (ℤ[X])[X] ↦ (p : PowerSeries ℤ[X])) hgeom
    simp only [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one] at h2
    calc _ = T * (1 - (((-U) ^ m : (ℤ[X])[X]) : PowerSeries ℤ[X])) := by ring
      _ = _ := by rw [← h2]; ring
  have hord : PowerSeries.coeff m (T * (((-U) ^ m : (ℤ[X])[X]) : PowerSeries ℤ[X])) = 0 := by
    have h3 : (PowerSeries.X : PowerSeries ℤ[X]) ^ (m + 1) ∣
        T * (((-U) ^ m : (ℤ[X])[X]) : PowerSeries ℤ[X]) := by
      rw [pow_succ']
      refine mul_dvd_mul hTX ?_
      rw [Polynomial.coe_pow]
      refine pow_dvd_pow_of_dvd ?_ m
      obtain ⟨W, hW⟩ := hUX
      exact ⟨-(W : PowerSeries ℤ[X]), by rw [hW]; simp⟩
    exact PowerSeries.X_pow_dvd_iff.1 h3 m (Nat.lt_succ_self m)
  have h4 := congrArg (PowerSeries.coeff m) h1
  rw [map_sub, hord, sub_zero, Polynomial.coeff_coe] at h4
  have h5 : PowerSeries.coeff m T = -((L : ℤ[X]) ^ 3 * exAE_q m) := p2B_H_torus L m hm hL
  rw [h5, mul_assoc, show (((L ^ 3 : ℕ) : (ℤ[X])[X])) = C ((L ^ 3 : ℕ) : ℤ[X]) from
    (map_natCast C _).symm, coeff_C_mul, hG, Finset.mul_sum, finsetSum_coeff] at h4
  have hL0 : ((L ^ 3 : ℕ) : ℤ[X]) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero 3 (NeZero.ne L))
  have h6 : exAE_q m = -∑ j ∈ Finset.range m, (p2G_QVo L o * (-U) ^ j).coeff m := by
    refine mul_left_cancel₀ hL0 ?_
    rw [mul_neg, ← h4]; push_cast; ring
  rw [h6]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have : p2G_QVo L o * (-U) ^ j = C ((-1) ^ j) * (p2G_QVo L o * U ^ j) := by
    rw [neg_pow U j, map_pow, map_neg, map_one]
    ring
  rw [this, coeff_C_mul]

/-- (Section 4, l.57, 404-406) 1 - y³ has a simple zero at y = 1 -/
theorem p2Y_simple_zero :
    ((1 - X ^ 3 : ℤ[X]).eval 1 = 0) ∧ (derivative (1 - X ^ 3 : ℤ[X])).eval 1 ≠ 0 := by
  constructor <;> simp

/-- (Section 4, l.152-155) the inverse change of variable is singular at h = 0: dξ/dt vanishes at t
= 1 only -/
theorem p2Y_singular_inverse (y t : ℝ) (hy : y < 1) (ht : 0 < t) :
    HasDerivAt (fun t : ℝ ↦ (1 - y) * t / (1 + t) ^ 2) ((1 - y) * (1 - t) / (1 + t) ^ 3) t ∧
      ((1 - y) * (1 - t) / (1 + t) ^ 3 = 0 ↔ t = 1) := by
  have h1 : 1 + t ≠ 0 := by positivity
  constructor
  · have h := ((hasDerivAt_id t).const_mul (1 - y)).div (((hasDerivAt_id t).const_add 1).pow 2)
      (pow_ne_zero 2 h1)
    refine (h.congr_deriv ?_)
    simp only [id, Pi.pow_apply]
    field_simp
    push_cast
    ring
  · rw [div_eq_zero_iff, mul_eq_zero]
    constructor
    · rintro ((h | h) | h)
      · linarith
      · linarith
      · exact absurd h (pow_ne_zero 3 h1)
    · rintro rfl; simp

/-- (Section 4, l.159-167) folding: 1/ξ(r) = (1+r)²/((1-y)r) = (2+r+1/r)/(1-y); same value exactly
for r, 1/r; 0 at r=-1 -/
theorem p2Y_folding {F : Type*} [Field F] (c : F) (hc : c ≠ 0) (r s : F) (hr : r ≠ 0) (hs : s ≠ 0) :
    ((c * r / (1 + r) ^ 2)⁻¹ = (1 + r) ^ 2 / (c * r)) ∧ (1 + r) ^ 2 / (c * r) = (2 + r + r⁻¹) / c ∧
    ((2 + r + r⁻¹) / c = (2 + s + s⁻¹) / c ↔ s = r ∨ s = r⁻¹) ∧
    (2 + (-1 : F) + (-1)⁻¹) / c = 0 := by
  refine ⟨by rw [inv_div], by field_simp; ring, ?_, by norm_num⟩
  rw [div_left_inj₀ hc]
  constructor
  · intro h
    have h2 : (s - r) * (s * r - 1) = 0 := by
      field_simp at h; linear_combination (-1 : F) * h
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact Or.inl (sub_eq_zero.1 h3)
    · exact Or.inr (eq_inv_of_mul_eq_one_left (sub_eq_zero.1 h3))
  · rintro (rfl | rfl)
    · rfl
    · rw [inv_inv]; ring

/-- (Section 4, l.579-581) w = sech² h is even and increases from 0 to 1 as h decreases from +inf to
0 -/
theorem p2Y_w_monotone :
    (∀ h : ℝ, 1 / Real.cosh (-h) ^ 2 = 1 / Real.cosh h ^ 2) ∧ 1 / Real.cosh 0 ^ 2 = 1 ∧
    StrictAntiOn (fun h : ℝ ↦ 1 / Real.cosh h ^ 2) (Set.Ici 0) ∧
    Tendsto (fun h : ℝ ↦ 1 / Real.cosh h ^ 2) atTop (𝓝 0) := by
  refine ⟨fun h ↦ by rw [Real.cosh_neg], by simp, fun a ha b _ hab ↦ ?_, ?_⟩
  · have h1 : Real.cosh a < Real.cosh b :=
      Real.cosh_lt_cosh.2 (by rw [abs_of_nonneg ha, abs_of_nonneg (le_trans ha hab.le)]; exact hab)
    have h2 := Real.cosh_pos a
    exact one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_left₀ h1 h2.le two_ne_zero)
  · have h1 : Tendsto Real.cosh atTop atTop := by
      refine tendsto_atTop_mono (fun x ↦ ?_) (Real.tendsto_exp_atTop.atTop_div_const two_pos)
      rw [Real.cosh_eq]; have := Real.exp_pos (-x); linarith
    have h2 := ((tendsto_pow_atTop two_ne_zero).comp h1).inv_tendsto_atTop
    refine h2.congr fun x ↦ ?_
    simp

/-- (Section 6, l.158-160; Section 4, l.616-622) |ψ_V(y,h) - ψ_V(y,0)| ≤ |h|, uniformly in V -/
theorem p2Y_field_lipschitz (L : ℕ) [NeZero L] (K h : ℝ) :
    |p2E_psi L K h - p2E_psi L K 0| ≤ |h| := by
  have h1 : LipschitzWith 1 (fun h : ℝ ↦ p2E_psi L K h) := by
    refine lipschitzWith_of_nnNorm_deriv_le (fun x ↦ (p2E_hasDerivAt_psi L K x).differentiableAt)
      fun x ↦ ?_
    rw [(p2E_hasDerivAt_psi L K x).deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
    exact abs_le.2 ⟨p2E_neg_one_le_mag L K x, p2E_mag_le_one L K x⟩
  simpa [Real.dist_eq] using h1.dist_le_mul h 0

/-- (Section 5, l.299-303) the comparison function agrees with λ^n at λ = 1 in value and first
derivative -/
theorem p2Y_tangent (n : ℕ) :
    1 / (((n : ℝ) + 1) * (1 - n / (n + 1) * 1)) = 1 ^ n ∧
    HasDerivAt (fun l : ℝ ↦ 1 / (((n : ℝ) + 1) * (1 - n / (n + 1) * l))) n 1 ∧
    HasDerivAt (fun l : ℝ ↦ l ^ n) n 1 := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have h1 : ((n : ℝ) + 1) * (1 - n / (n + 1) * 1) = 1 := by field_simp; ring
  refine ⟨by rw [h1]; simp, ?_, by simpa using hasDerivAt_pow n (1 : ℝ)⟩
  have h2 : HasDerivAt (fun l : ℝ ↦ ((n : ℝ) + 1) * (1 - n / (n + 1) * l)) (-n) 1 := by
    have h3 := (((hasDerivAt_id (1 : ℝ)).const_mul ((n : ℝ) / (n + 1))).const_sub 1).const_mul
      ((n : ℝ) + 1)
    refine h3.congr_deriv ?_
    field_simp
  have h4 := h2.inv (by rw [h1]; exact one_ne_zero)
  simp only [one_div]
  refine h4.congr_deriv ?_
  rw [h1]; simp

/-- (Section 4, l.615) the majorant Σ 1/(2n) diverges -/
theorem p2Y_majorant_diverges : ¬ Summable (fun n : ℕ ↦ 1 / (2 * (n : ℝ))) := by
  intro h
  refine Real.not_summable_one_div_natCast ((h.mul_left 2).congr fun n ↦ ?_)
  rcases eq_or_ne (n : ℝ) 0 with h0 | h0
  · simp [h0]
  · field_simp

/-- (Section 5, l.433-435) the truncated free energies approach -k_B T ψ from below, at every
temperature -/
theorem p2Y_free_energy_below (kT K : ℝ) (hkT : 0 < kT) (hK : 0 ≤ K) :
    (∀ N : ℕ, 1 ≤ N → -kT * exAP_psiSeries N K 0 ≤ -kT * isoPressure K) ∧
      Tendsto (fun N : ℕ ↦ -kT * exAP_psiSeries N K 0) atTop (𝓝 (-kT * isoPressure K)) := by
  refine ⟨fun N hN ↦ by nlinarith [(p2F_error K hK N hN).1], Tendsto.const_mul _ ?_⟩
  have h0 : Tendsto (fun N : ℕ ↦ 1 / Real.sqrt N) atTop (𝓝 0) := by
    refine (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop.congr
      fun N ↦ ?_
    simp
  have h1 : Tendsto (fun N : ℕ ↦ exAP_psiSeries N K 0 - isoPressure K) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ h0
    · filter_upwards [eventually_ge_atTop 1] with N hN using (p2F_error K hK N hN).1
    · filter_upwards [eventually_ge_atTop 1] with N hN using (p2F_error K hK N hN).2
  simpa using h1.add_const (isoPressure K)

/-- (Section 6, l.390-392) isothermal susceptibility in energy units: (∂m/∂H)_T = (k_B T)⁻¹ ∂_h m -/
theorem p2Y_susceptibility_units (K kT H : ℝ) (hK : 0 < K) (hkT : 0 < kT) (hH : H ≠ 0) :
    HasDerivAt (fun H : ℝ ↦ exAG_mag K (H / kT)) (kT⁻¹ * deriv (exAG_mag K) (H / kT)) H := by
  have h1 :=
    (p2H_susceptibility K hK (H / kT) (div_ne_zero hH hkT.ne')).2.differentiableAt.hasDerivAt
  have h2 := h1.comp H ((hasDerivAt_id H).div_const kT)
  refine h2.congr_deriv ?_
  rw [one_div, mul_comm]

end Ising3D
