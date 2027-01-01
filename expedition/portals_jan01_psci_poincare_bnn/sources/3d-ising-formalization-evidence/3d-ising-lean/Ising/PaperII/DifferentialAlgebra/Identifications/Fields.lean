import Ising.PaperII.Arithmetic.Kernels.Dict
import Ising.PaperII.Supplements.Appendices.Traces
import Ising.PaperII.Supplements.Sections.ClausesH
import Ising.PaperII.Arithmetic.Folding.Fold
import Ising.PaperII.DifferentialAlgebra.Closure.Log
import Ising.PaperII.DifferentialAlgebra.Closure.Main
import Ising.PaperII.DifferentialAlgebra.Layers.Field
import Ising.PaperII.Pressure.TreeExpansion.ZeroFree
import Ising.PaperII.Arithmetic.IsotropicCoefficients.Height
import Ising.PaperII.Pressure.Analyticity.SecondDifference
import Ising.PaperII.Arithmetic.LowOrders.Moment
import Ising.PaperII.DifferentialAlgebra.Identifications.Series

set_option autoImplicit false

/-!
# Paper II: one letter, one object (differential fields, derivations, operators)

The paper uses one letter for one object, while the library has several definitions of it: over
different rings, for different models, as a formal series and as a function. The theorems below
prove that they agree. Statements and proofs by the independent symbol audit of 2026-12-17 (49
symbols, 171 pairs of definitions; table in the evidence folder `symbol_audit/SYMBOLS.md`).
-/

open Filter Topology Polynomial MeasureTheory Metric
open scoped TensorProduct PowerSeries ENNReal

namespace Ising3D

universe u v

/-- (Appendix I, l.73-83, I.12, 261-265) "differentially algebraic over E(ξ)" is one notion: for a
formal series in `ξ`, the polynomial relation with coefficients in `E[ξ]` after clearing
denominators, the relation over the field `E(ξ)`, and membership in `DA_ξ(E(ξ))` of the field of
germs `E((ξ))` in which the representation classes are defined are equivalent. -/
theorem p2I_differentially_algebraic {E : Type u} [Field E] [CharZero E] (G : E⟦X⟧) :
    (p2Q_DAlg G ↔ p2R_DAx (p2R_laurent E 0) (p2R_ser G)) ∧
    (p2Q_DAlgField G ↔ p2R_DAx (p2R_laurent E 0) (p2R_ser G)) := by
  have h : p2Q_DAlg G ↔ p2R_DAx (p2R_laurent E 0) (p2R_ser G) := by
    refine ⟨fun ⟨P, hP0, hP⟩ ↦ ?_, p2R_DAlg_of_expansion (p2R_laurentExpansion E) G⟩
    let 𝒦 := p2R_laurent E 0
    let φ : E[X] →ₐ[E] p2R_rat 𝒦 :=
      Polynomial.aeval (⟨𝒦.x, IntermediateField.mem_adjoin_simple_self E 𝒦.x⟩ : p2R_rat 𝒦)
    have hφ : ∀ p : E[X], ((φ p : p2R_rat 𝒦) : 𝒦.K) = p2R_ser (p : E⟦X⟧) := fun p ↦ by
      rw [← p2R_expandAt_zero, p2R_expandAt_algebraMap]
      exact (Polynomial.aeval_algHom_apply (p2R_rat 𝒦).val _ p).symm
    have hinj : Function.Injective φ := fun p q hpq ↦ by
      refine p2R_aeval_x_injective (0 : E) ?_
      rw [← p2R_expandAt_algebraMap, ← p2R_expandAt_algebraMap, p2R_expandAt_zero,
        p2R_expandAt_zero, ← hφ, ← hφ, hpq]
    refine ⟨MvPolynomial.map (φ : E[X] →+* p2R_rat 𝒦) P, fun h0 ↦ hP0 ?_, ?_⟩
    · exact MvPolynomial.map_injective (φ : E[X] →+* p2R_rat 𝒦) hinj (h0.trans (map_zero _).symm)
    · have h1 := congrArg (p2R_laurentExpansion E).map hP
      rw [map_zero] at h1
      rw [← h1, MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.aeval_def]
      refine Eq.trans ?_ (MvPolynomial.eval₂_comp_left
        ((p2R_laurentExpansion E).map : E⟦X⟧ →+* 𝒦.K) _ _ P).symm
      congr 1
      · exact RingHom.ext fun p ↦ hφ p
      · funext n
        exact p2R_expansion_iterate (p2R_laurentExpansion E) G n
  exact ⟨h, (p2Q_DAlgField_iff G).trans h⟩

/-- (Appendix G, l.134-147, G.16; Section 5, l.37-54, S5.03; Section 4, l.434-436) the operators of
appendix G are those of section 5: `θ_a = t_a ∂_{t_a}`, and on multiaffine polynomials the
factor `1 + (v-1)P_{ab}`, `P_{ab} = (θ_a-θ_b)²`, is the edge operator `v^{(θ_a-θ_b)²}` of
(eq:thermal-evolution). -/
theorem p2I_operators {σ : Type u} {R : Type v} [CommRing R] (v : R) (a b : σ) :
    (p2N_theta a : Module.End R (MvPolynomial σ R)) = p2H_theta R a ∧
    ∀ F : MvPolynomial σ R, p2H_Multiaffine F →
      (1 + (v - 1) • p2N_P a b : Module.End R (MvPolynomial σ R)) F = p2H_edgeOp v a b F := by
  refine ⟨rfl, fun F hF ↦ ?_⟩
  ext m
  rw [p2N_diag_factor a b (v - 1) F m, p2H_edgeOp, p2H_coeff_diag]
  by_cases hm : m ∈ F.support
  · congr 1
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hF m hm a) with ha | ha <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hF m hm b) with hb | hb <;> simp [ha, hb]
  · rw [MvPolynomial.notMem_support_iff.1 hm, mul_zero, mul_zero]

/-- (Section 4, l.193-198, Section 4, l.370, Section 5, l.187-207, Section 5, l.353-358) edges: the
real function `B_{V,n}(y)` of section 5 is `(2V)⁻¹ Σ_j α_j^n` with `α_j = 4λ_j/(1-y)`, which is
`0` at `y = 1` (division by zero), whereas the polynomial `B_{V,1} = B_1` is `3` there; and the
index `n = 0`, outside the paper's range, has different values in the definitions of `B_n` and
`B_{V,n}`. -/
theorem p2I_edge_values (L : ℕ) [NeZero L] (hL : 2 ≤ L) :
    (∀ n : ℕ, 1 ≤ n → p2E_BV L 0 n = 0) ∧
    RatFunc.eval (algebraMap ℚ ℝ) 1 (p2C_BV L 1) = 3 ∧
    (exAE_B 0 = 0 ∧ p2C_BV L 0 = 1 / 2) := by
  refine ⟨fun n hn ↦ ?_, ?_, by simp [exAE_B, exAE_C], ?_⟩
  · have h : ∀ ζ : ℂ, p2E_alpha 0 ζ = 0 := fun ζ ↦ by simp [p2E_alpha, exAE_y]
    simp [p2E_BV, h, zero_pow (by omega : n ≠ 0)]
  · rw [p2C_BV_stable L 1 le_rfl (by omega), p2C_iota, p2C_iotaQ, RingHom.comp_apply,
      RatFunc.eval_algebraMap, coe_mapRingHom, Algebra.algebraMap_self, RingHom.id_apply,
      eval₂_map, eval₂_at_one, p2V_at_one.1.1]
    simp
  · have h := (p2C_trace_to_torus L 0).1
    simpa using h

/-- The part of `Q_V^{(d)}(t, 𝐲)` with the vertex `o` unoccupied. -/
noncomputable def p2I_aux_freeN {d : ℕ} (N : Fin d → ℕ) [∀ i, NeZero (N i)] (o : p2A_TorusSite N) :
    (MvPolynomial (Fin d) ℤ)[X] :=
  ∑ S ∈ (Finset.univ : Finset (Finset (p2A_TorusSite N))).filter (fun S ↦ o ∉ S),
    X ^ S.card * ∏ i, C (MvPolynomial.X i) ^ p2N_pi (p2N_tu N) S i

/-- The unoccupied part has constant term one. -/
theorem p2I_aux_freeN_zero {d : ℕ} (N : Fin d → ℕ) [∀ i, NeZero (N i)] (o : p2A_TorusSite N) :
    (p2I_aux_freeN N o).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, p2I_aux_freeN, eval_finsetSum, Finset.sum_eq_single ∅]
  · simp [p2N_pi_empty]
  · intro S _ hS
    rw [eval_mul, eval_pow, eval_X, zero_pow (Finset.card_ne_zero.2
      (Finset.ne_empty_iff_nonempty.1 hS)), zero_mul]
  · intro h
    simp at h

/-- On the isotropic diagonal of a cube the unoccupied parts agree. -/
theorem p2I_aux_freeN_diag (L : ℕ) [NeZero L] (o : InfraSite L) :
    (p2I_aux_freeN (fun _ : Fin 3 ↦ L) o).map
      (MvPolynomial.aeval (R := ℤ) fun _ : Fin 3 ↦ (X : ℤ[X])).toRingHom = p2I_aux_free L o := by
  have hp : ∀ S : Finset (InfraSite L),
      ∑ i, p2N_pi (p2N_tu fun _ : Fin 3 ↦ L) S i = 3 * S.card - (exAH_torusBonds L S).card := by
    intro S
    have h1 : ∑ i, p2N_ei (p2N_tu fun _ : Fin 3 ↦ L) S i = (exAH_torusBonds L S).card := by
      rw [exAH_torusBonds, Finset.card_filter, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [p2N_ei, Finset.card_filter]
      rfl
    have h3 : ∑ i, (p2N_pi (p2N_tu fun _ : Fin 3 ↦ L) S i +
        p2N_ei (p2N_tu fun _ : Fin 3 ↦ L) S i) = 3 * S.card := by
      rw [Finset.sum_congr rfl fun i _ ↦ p2N_pi_add_ei _ S i, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
    rw [Finset.sum_add_distrib, h1] at h3
    omega
  rw [p2I_aux_freeN, p2I_aux_free, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_prod]
  simp only [Polynomial.map_pow, Polynomial.map_C]
  have h4 : ∀ i : Fin 3, (MvPolynomial.aeval (R := ℤ) fun _ : Fin 3 ↦ (X : ℤ[X])).toRingHom
      (MvPolynomial.X i) = X := fun i ↦ MvPolynomial.aeval_X _ _
  simp only [h4]
  rw [Finset.prod_pow_eq_pow_sum, hp S, ← map_pow, mul_comm, C_mul_X_pow_eq_monomial]

/-- (Appendix G, l.61-87, G.06, G.08; Section 3, l.503-521, Section 3, l.545-555, S3.49, S3.53) "The
recursion for the occupation ratio in section 3.3 now starts with activity tY_d": the
directional `𝓡_o` of appendix G on the cubic torus is a series in `t` with coefficients in
`ℤ[y₁,y₂,y₃]`, and at `y₁ = y₂ = y₃ = y` it is the `𝓡_o` of section 3. -/
theorem p2I_directional_occupation_ratio (L : ℕ) [NeZero L] (hL : 3 ≤ L) (o : InfraSite L) :
    ∃ ρ : (MvPolynomial (Fin 3) ℤ)⟦X⟧,
      PowerSeries.map (p2N_emb 3) ρ = p2N_R (fun _ : Fin 3 ↦ L) o ∧
      PowerSeries.map (p2B_iota.comp
        (MvPolynomial.aeval (R := ℤ) fun _ : Fin 3 ↦ (X : ℤ[X])).toRingHom) ρ =
          p2G_torusR L o := by
  set N : Fin 3 → ℕ := fun _ ↦ L with hN
  have hN2 : ∀ i, 2 ≤ N i := fun _ ↦ (by omega : 2 ≤ L)
  set δ := (MvPolynomial.aeval (R := ℤ) fun _ : Fin 3 ↦ (X : ℤ[X])).toRingHom with hδ
  have h0 : PowerSeries.constantCoeff ((p2I_aux_freeN N o : (MvPolynomial (Fin 3) ℤ)[X]) :
      (MvPolynomial (Fin 3) ℤ)⟦X⟧) = 1 := by
    rw [Polynomial.constantCoeff_coe, p2I_aux_freeN_zero]
  refine ⟨((p2N_QTo N o : (MvPolynomial (Fin 3) ℤ)[X]) : (MvPolynomial (Fin 3) ℤ)⟦X⟧) *
    PowerSeries.invOfUnit ((p2I_aux_freeN N o : (MvPolynomial (Fin 3) ℤ)[X]) :
      (MvPolynomial (Fin 3) ℤ)⟦X⟧) 1, ?_, ?_⟩
  · rw [map_mul, p2N_QTo_gas N hN2 o, p2N_map_invOfUnit _ _ h0, p2N_R, p2G_ratio]
    congr 2
    rw [← Polynomial.polynomial_map_coe, p2I_aux_freeN, Polynomial.map_sum, p2G_P,
      ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
    refine Finset.sum_congr ?_ fun S _ ↦ ?_
    · ext S
      simp only [Finset.mem_powerset, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h x hx
        exact Finset.mem_erase.2 ⟨fun hxo ↦ h (hxo ▸ hx), Finset.mem_univ _⟩
      · intro h ho
        exact absurd (h ho) (Finset.notMem_erase o _)
    · rw [← p2N_term_wt N hN2 S, Polynomial.coeToPowerSeries.ringHom_apply]
      congr 1
      rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_prod]
      simp only [Polynomial.map_pow, Polynomial.map_C]
      rfl
  · have h1 : ∀ P : (MvPolynomial (Fin 3) ℤ)[X], PowerSeries.map (p2B_iota.comp δ)
        ((P : (MvPolynomial (Fin 3) ℤ)[X]) : (MvPolynomial (Fin 3) ℤ)⟦X⟧) =
        PowerSeries.map p2B_iota ((P.map δ : (ℤ[X])[X]) : (ℤ[X])⟦X⟧) := fun P ↦ by
      ext n
      simp
    have h2 : PowerSeries.constantCoeff ((p2I_aux_free L o : (ℤ[X])[X]) : (ℤ[X])⟦X⟧) = 1 := by
      rw [Polynomial.constantCoeff_coe, ← p2I_aux_freeN_diag, coeff_map, p2I_aux_freeN_zero,
        map_one]
    rw [map_mul, p2N_map_invOfUnit _ _ h0, h1, h1, p2I_aux_torusR L hL, map_mul,
      p2N_map_invOfUnit _ _ h2, p2I_aux_freeN_diag,
      p2I_multifugacity_forms.{0}.2.2.2 L o]

/-- The numerator of `∂_h(N/D) = -2t ∂_t(N/D)`, with denominator `D²`. -/
noncomputable def p2I_aux_num (N D : (ℤ[X])[X]) : (ℤ[X])[X] :=
  -2 * X * (derivative N * D - N * derivative D)

/-- The image in `E(t)` of a polynomial in `t` over `ℤ[y]`. -/
noncomputable def p2I_aux_toE (N : (ℤ[X])[X]) : RatFunc (RatFunc ℚ) :=
  algebraMap (RatFunc ℚ)[X] (RatFunc (RatFunc ℚ)) (N.map p2B_iota)

/-- The value of a polynomial over `ℤ[y]` at `y = e^{-4K}`, `t = e^{-2h}`. -/
noncomputable def p2I_aux_val (N : (ℤ[X])[X]) (K h : ℝ) : ℝ :=
  (N.map (eval₂RingHom (Int.castRingHom ℝ) (exAE_y K))).eval (Real.exp (-2 * h))

/-- The derivation `∂_h` of `E(t)` on a fraction. -/
theorem p2I_aux_dh (N D : (ℤ[X])[X]) (hD : p2I_aux_toE D ≠ 0) :
    p2B_dh (RatFunc ℚ) (p2I_aux_toE N / p2I_aux_toE D) =
      p2I_aux_toE (p2I_aux_num N D) / p2I_aux_toE (D ^ 2) := by
  have hder : ∀ P : (ℤ[X])[X], cubAX_abs_ratDeriv (RatFunc ℚ) (p2I_aux_toE P) =
      p2I_aux_toE (derivative P) := fun P ↦ by
    rw [p2I_aux_toE, p2I_aux_toE, cubAX_abs_ratDeriv_algebraMap, ← derivative_map]
  have h1 : p2I_aux_toE N / p2I_aux_toE D * p2I_aux_toE D = p2I_aux_toE N := div_mul_cancel₀ _ hD
  have h2 := congrArg (cubAX_abs_ratDeriv (RatFunc ℚ)) h1
  rw [Derivation.leibniz, hder, hder, smul_eq_mul, smul_eq_mul] at h2
  have h3 : p2I_aux_toE (p2I_aux_num N D) = -2 * RatFunc.X *
      (p2I_aux_toE (derivative N) * p2I_aux_toE D -
        p2I_aux_toE N * p2I_aux_toE (derivative D)) := by
    let Φ : (ℤ[X])[X] →+* RatFunc (RatFunc ℚ) :=
      (algebraMap (RatFunc ℚ)[X] (RatFunc (RatFunc ℚ))).comp (mapRingHom p2B_iota)
    have hΦ : ∀ P : (ℤ[X])[X], p2I_aux_toE P = Φ P := fun _ ↦ rfl
    have hX : Φ X = RatFunc.X := by simp [Φ, RatFunc.algebraMap_X]
    rw [p2I_aux_num]
    simp only [hΦ, map_mul, map_sub, map_neg, map_ofNat, hX]
  have h4 : p2I_aux_toE (D ^ 2) = p2I_aux_toE D ^ 2 := by simp [p2I_aux_toE]
  rw [p2B_dh_apply, h3, h4, eq_div_iff (pow_ne_zero 2 hD)]
  have h5 : cubAX_abs_ratDeriv (RatFunc ℚ) (p2I_aux_toE N / p2I_aux_toE D) * p2I_aux_toE D =
      p2I_aux_toE (derivative N) - p2I_aux_toE N / p2I_aux_toE D * p2I_aux_toE (derivative D) := by
    linear_combination h2
  calc _ = -2 * RatFunc.X * ((cubAX_abs_ratDeriv (RatFunc ℚ) (p2I_aux_toE N / p2I_aux_toE D) *
        p2I_aux_toE D) * p2I_aux_toE D) := by ring
    _ = -2 * RatFunc.X * (p2I_aux_toE (derivative N) * p2I_aux_toE D -
        (p2I_aux_toE N / p2I_aux_toE D * p2I_aux_toE D) * p2I_aux_toE (derivative D)) := by
          rw [h5]; ring
    _ = _ := by rw [h1]

/-- The real derivative in `h` of the same fraction at `t = e^{-2h}`. -/
theorem p2I_aux_dh_real (N D : (ℤ[X])[X]) (K h : ℝ) (hD : p2I_aux_val D K h ≠ 0) :
    HasDerivAt (fun h : ℝ ↦ p2I_aux_val N K h / p2I_aux_val D K h)
      (p2I_aux_val (p2I_aux_num N D) K h / p2I_aux_val (D ^ 2) K h) h := by
  have he : HasDerivAt (fun h : ℝ ↦ Real.exp (-2 * h)) (-2 * Real.exp (-2 * h)) h := by
    have h1 := ((hasDerivAt_id h).const_mul (-2)).exp
    simpa [mul_comm] using h1
  have hP : ∀ P : (ℤ[X])[X], HasDerivAt (fun h : ℝ ↦ p2I_aux_val P K h)
      (p2I_aux_val (derivative P) K h * (-2 * Real.exp (-2 * h))) h := fun P ↦ by
    have h1 := ((P.map (eval₂RingHom (Int.castRingHom ℝ) (exAE_y K))).hasDerivAt
      (Real.exp (-2 * h))).comp h he
    rw [derivative_map] at h1
    exact h1
  refine ((hP N).div (hP D) hD).congr_deriv ?_
  have h3 : p2I_aux_val (p2I_aux_num N D) K h = -2 * Real.exp (-2 * h) *
      (p2I_aux_val (derivative N) K h * p2I_aux_val D K h -
        p2I_aux_val N K h * p2I_aux_val (derivative D) K h) := by
    simp [p2I_aux_val, p2I_aux_num]
  have h4 : p2I_aux_val (D ^ 2) K h = p2I_aux_val D K h ^ 2 := by simp [p2I_aux_val]
  rw [h3, h4]
  congr 1
  ring

/-- (Section 6, l.32-40, Section 6, l.56-68, S6.02, S6.05, S6.06; Section 2, l.212-217) the
derivation `∂_h = -2t∂_t` of the field `E(t)` is the derivative with respect to the real field
`h` after `t = e^{-2h}`, `y = e^{-4K}`, on every fraction of polynomials over `ℤ[y]`; in
particular the element `∂_h(uT_V)` of `E(ξ)` specializes to `∂_h²ψ_V(y,h)` ("the second belongs
to E(ξ) before specialization"). -/
theorem p2I_field_derivation :
    (∀ N D : (ℤ[X])[X], p2I_aux_toE D ≠ 0 → ∃ N' D' : (ℤ[X])[X],
      p2B_dh (RatFunc ℚ) (p2I_aux_toE N / p2I_aux_toE D) = p2I_aux_toE N' / p2I_aux_toE D' ∧
      ∀ K h : ℝ, p2I_aux_val D K h ≠ 0 → p2I_aux_val D' K h ≠ 0 ∧
        HasDerivAt (fun h : ℝ ↦ p2I_aux_val N K h / p2I_aux_val D K h)
          (p2I_aux_val N' K h / p2I_aux_val D' K h) h) ∧
    ∀ (L : ℕ) [NeZero L], ∃ N D : (ℤ[X])[X], p2I_aux_toE D ≠ 0 ∧
      p2B_dh (RatFunc ℚ) (p2E_magE L) = p2I_aux_toE N / p2I_aux_toE D ∧
      ∀ K h : ℝ, 0 < p2I_aux_val D K h ∧
        deriv (deriv fun h' : ℝ ↦ p2E_psi L K h') h = p2I_aux_val N K h / p2I_aux_val D K h := by
  have hsq : ∀ (D : (ℤ[X])[X]) (K h : ℝ), p2I_aux_val (D ^ 2) K h = p2I_aux_val D K h ^ 2 :=
    fun D K h ↦ by simp [p2I_aux_val]
  refine ⟨fun N D hD ↦ ⟨_, _, p2I_aux_dh N D hD, fun K h hv ↦
    ⟨by rw [hsq]; exact pow_ne_zero 2 hv, p2I_aux_dh_real N D K h hv⟩⟩, fun L _ ↦ ?_⟩
  obtain ⟨N, D, hD, hND, hval⟩ := p2Y_magnetization_specialization L
  refine ⟨p2I_aux_num N D, D ^ 2, ?_, ?_, fun K h ↦ ?_⟩
  · have : p2I_aux_toE (D ^ 2) = p2I_aux_toE D ^ 2 := by simp [p2I_aux_toE]
    rw [this]
    exact pow_ne_zero 2 hD
  · rw [hND]
    exact p2I_aux_dh N D hD
  · have hpos : 0 < p2I_aux_val D K h := (hval K h).1
    refine ⟨by rw [hsq]; positivity, ?_⟩
    have h1 : (deriv fun h' : ℝ ↦ p2E_psi L K h') =
        fun h : ℝ ↦ p2I_aux_val N K h / p2I_aux_val D K h := by
      funext h'
      exact (p2E_deriv_psi L K h').trans (hval K h').2
    rw [h1]
    exact (p2I_aux_dh_real N D K h hpos.ne').deriv

/-- The quotient `DQ/Q` in `E(t)`, `D = t∂_t`, expands as the formal logarithmic derivative. -/
theorem p2I_aux_logDer {E : Type*} [Field E] (Q : E[X]) (hQ : Q.coeff 0 = 1) :
    p2Q_toLaurent E (p2B_euler E (algebraMap E[X] (RatFunc E) Q) /
      algebraMap E[X] (RatFunc E) Q) = HahnSeries.ofPowerSeries ℤ E (p2B_logDer Q) := by
  have hQ0 : HahnSeries.ofPowerSeries ℤ E (Q : E⟦X⟧) ≠ 0 := by
    intro h0
    have h1 := (map_eq_zero_iff _ HahnSeries.ofPowerSeries_injective).1 h0
    have h2 := congrArg PowerSeries.constantCoeff h1
    rw [Polynomial.constantCoeff_coe, hQ, map_zero] at h2
    exact one_ne_zero h2
  have h3 : p2B_euler E (algebraMap E[X] (RatFunc E) Q) =
      algebraMap E[X] (RatFunc E) (X * derivative Q) := by
    rw [map_mul, RatFunc.algebraMap_X, ← cubAX_abs_ratDeriv_algebraMap]
    rfl
  rw [h3, map_div₀, p2Q_toLaurent_algebraMap, p2Q_toLaurent_algebraMap, div_eq_iff hQ0,
    ← p2B_logDer_spec Q hQ, map_mul, mul_comm]

/-- (Section 3, l.342-346, Section 3, l.415-424, S3.32, S3.40; Section 2, l.236-245; Section 2,
l.212-217) "H_m[Q] = [t^m] DQ/Q": the quotient `DQ/Q` of the field `E(t)`, `D = t∂_t`, whose
traces are taken in section 3.2, expands at `t = 0` as the formal logarithmic derivative `Σ_m
H_m[Q] t^m`; and the magnetization `1 - (2/V) DQ_V/Q_V` of `E(t)` expands as `1 - (2/V) Σ_m
H_m[Q_V] t^m`. -/
theorem p2I_logarithmic_derivative :
    (∀ {E : Type u} [Field E] (Q : E[X]), Q.coeff 0 = 1 →
      p2Q_toLaurent E (p2B_euler E (algebraMap E[X] (RatFunc E) Q) /
        algebraMap E[X] (RatFunc E) Q) = HahnSeries.ofPowerSeries ℤ E (p2B_logDer Q) ∧
      p2B_logDer Q = PowerSeries.mk (p2B_H Q)) ∧
    ∀ (L : ℕ) [NeZero L], p2Q_toLaurent (RatFunc ℚ) (p2E_magE L) =
      HahnSeries.ofPowerSeries ℤ (RatFunc ℚ)
        (1 - PowerSeries.C (2 / (L : RatFunc ℚ) ^ 3) * p2B_logDer (p2B_QV L)) := by
  refine ⟨fun Q hQ ↦ ⟨p2I_aux_logDer Q hQ, p2B_logDer_eq_mk Q⟩, fun L _ ↦ ?_⟩
  have hL : (L : RatFunc (RatFunc ℚ)) ^ 3 ≠ 0 :=
    pow_ne_zero 3 (Nat.cast_ne_zero.2 (NeZero.ne L))
  have h1 : p2E_magE L = 1 - RatFunc.C (2 / (L : RatFunc ℚ) ^ 3) *
      (p2B_euler (RatFunc ℚ) (algebraMap (RatFunc ℚ)[X] (RatFunc (RatFunc ℚ)) (p2B_QV L)) /
        algebraMap (RatFunc ℚ)[X] (RatFunc (RatFunc ℚ)) (p2B_QV L)) := by
    have h2 : p2B_euler (RatFunc ℚ) (algebraMap (RatFunc ℚ)[X] (RatFunc (RatFunc ℚ)) (p2B_QV L)) =
        RatFunc.X * algebraMap (RatFunc ℚ)[X] (RatFunc (RatFunc ℚ)) (derivative (p2B_QV L)) := by
      rw [← cubAX_abs_ratDeriv_algebraMap]
      rfl
    rw [p2E_magE, h2, map_div₀, map_pow, map_natCast, map_ofNat]
  have hC : p2Q_toLaurent (RatFunc ℚ) (RatFunc.C (2 / (L : RatFunc ℚ) ^ 3)) =
      HahnSeries.ofPowerSeries ℤ _ (PowerSeries.C (2 / (L : RatFunc ℚ) ^ 3)) := by
    rw [← RatFunc.algebraMap_C, p2Q_toLaurent_algebraMap, Polynomial.coe_C]
  rw [h1, map_sub, map_one, map_mul, hC, p2I_aux_logDer _ (p2B_QV_monic L).2.2, map_sub, map_one,
    map_mul]

end Ising3D
