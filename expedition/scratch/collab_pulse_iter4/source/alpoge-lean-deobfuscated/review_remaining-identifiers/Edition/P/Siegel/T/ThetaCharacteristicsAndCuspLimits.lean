/- Reading edition
Relates scaled theta values to characteristic theta constants, proves integrality and
scheme properties, closure of integral analytic functions, and existence of limits of such
functions along the imaginary axis.
-/

import P.Siegel.T.ThetaPeriodicityUpperHalfPlane
import P.Siegel.R.ReindexingAndExponentBounds
import P.Siegel.V.ValuationBoundsForThetaSchemes
import P.Siegel.A.AnalyticFamiliesAndAlgebraicBounds
set_option autoImplicit false

noncomputable section
namespace Siegel2.uniformHeightOrSubspace.R
open Matrix Complex Filter Topology
open Siegel2.AnalyticUniformization (Point3 sym upperTriangularCoords heightSubmodule ParameterFiberPair StepFiber IsEquivariantSheetCover upperHalf actFiber act5 imagPartMatrix)
open Siegel2.FrobeniusProjectiveFiltration (IC integralHull integralClosureSubring baseKernel val intPolyEval ImportedModel diagonalEqualizer HasPermutationExpansion)
variable {g M m n : ℕ}

theorem exists_char_decomposition (hM : 0 < M) (h4 : 4 ∣ M) (b : AuxVar2 g) : ∃ (c : LayeredIndex g M) (b₀ k : AuxVar2 g), b = b₀ + (4 : ℤ) • k ∧
    ∀ i, 4 * ((c i : ℕ) : ℤ) = M * b₀ i := by
  obtain ⟨e, rfl⟩ := h4
  have h : ∀ i, ∃ a : ℕ, a < 4 ∧ (a : ℤ) = b i % 4 := fun i => ⟨(b i % 4).toNat, by omega, by omega⟩
  choose a h1 h2 using h
  refine ⟨fun i => ⟨a i * e, Nat.mul_lt_mul_of_pos_right (h1 i) (by omega)⟩, fun i => a i, fun i => b i / 4,
    funext fun i => ?_, fun i => by push_cast; ring⟩
  have := h2 i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; omega
theorem scheme_shift_by_four {F : Type} [CommRing F] {l : ℤ} {ζ : ℤ → F} {u : AuxVar2 g → F} (S : Scheme2 (2 * l) ζ u) (b k : AuxVar2 g) :
    ∃ j, u (l • (b + (4 : ℤ) • k)) = ζ j * u (l • b) :=
  ⟨_, by rw [← S.remaining_condition (l • b) k]; congr 1; module⟩
theorem theta_scaled_eq_char (hM : 0 < M) {l : ℕ} (hl : 0 < l) {c : LayeredIndex g M} {b : AuxVar2 g} (h : ∀ i, 4 * ((c i : ℕ) : ℤ) = M * b i)
    (τ : CoordinateFamily g) : hShiftIndep2 (2 * l) τ ((l : ℤ) • b) = thetaConstantAtLevel M τ c := by
  rw [hShiftIndep2, thetaConstantAtLevel]; congr 1; ext i
  have : (4 : ℚ) * (c i : ℕ) = M * b i := by exact_mod_cast h i
  simp only [Pi.smul_apply, smul_eq_mul]
  push_cast; field_simp; linear_combination -this
theorem thetaRatio_scaled_eq (hM : 0 < M) {l : ℕ} (hl : 0 < l) {c : LayeredIndex g M} {b : AuxVar2 g} (h : ∀ i, 4 * ((c i : ℕ) : ℤ) = M * b i)
    (c₀ : LayeredIndex g M) (τ : CoordinateFamily g) : modular_uniform_below_budget l c₀ τ ((l : ℤ) • b) = valueRatio M c₀ τ c := by rw [modular_uniform_below_budget, theta_scaled_eq_char hM hl h, valueRatio]
theorem theta_scheme_of_siegel (H : AdaptedProfileScheme) {l : ℕ} (hl : 0 < l) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) :
    Scheme2 (2 * (l : ℤ)) (intToComplex (2 * l)) (hShiftIndep2 (2 * l) τ) ∧ arithmeticSubgroup (2 * (l : ℤ)) (hShiftIndep2 (2 * l) τ) := H g (2 * l) (by omega) τ hτ
theorem thetaRatio_scheme (H : AdaptedProfileScheme) {l : ℕ} (hl : 0 < l) (c₀ : LayeredIndex g M) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) :
    Scheme2 (2 * (l : ℤ)) (intToComplex (2 * l)) (modular_uniform_below_budget l c₀ τ) := by
  have : modular_uniform_below_budget l c₀ τ = fun a => (thetaConstantAtLevel M τ c₀)⁻¹ * hShiftIndep2 (2 * l) τ a := by ext a; rw [modular_uniform_below_budget, div_eq_inv_mul]
  rw [this]; exact ValuationGaloisDescent.scheme_const_mul (theta_scheme_of_siegel H hl hτ).1 _
theorem roots_integral_of_char_values {F : Type} [Field F] (hM : 0 < M) (h4 : 4 ∣ M) {l : ℤ} (hl : l ≠ 0) {ζ : ℤ → F} {u : AuxVar2 g → F}
    (S : Scheme2 (2 * l) ζ u) (s : Set F)
    (h : ∀ (b : AuxVar2 g) (c : LayeredIndex g M), (∀ i, 4 * ((c i : ℕ) : ℤ) = M * b i) → u (l • b) ∈ IC s) :
    (∀ k, ζ k ∈ IC s) ∧ ∀ a, 2 ^ g * u a ∈ IC s := by
  have h0 : 2 * l ≠ 0 := by omega
  refine ⟨fun k => FrobeniusProjectiveFiltration.mem_ic_iff.2 fun O _ => (O.valuation_le_one_iff _).1 (ValuationGaloisDescent.valuation_char_eq_one _ S h0 k).le,
    fun a => FrobeniusProjectiveFiltration.mem_ic_iff.2 fun O hO => (O.valuation_le_one_iff _).1 (ValuationGaloisDescent.valuation_two_pow_mul_le_of_bound _ S h0 (fun x => ?_) a)⟩
  obtain ⟨c, b, k, e, hc⟩ := exists_char_decomposition hM h4 ((2 : ℤ) • x)
  obtain ⟨j, hj⟩ := scheme_shift_by_four S b k
  rw [mul_comm, mul_smul, e, hj, map_mul, ValuationGaloisDescent.valuation_char_eq_one _ S h0, one_mul]
  exact (O.valuation_le_one_iff _).2 (FrobeniusProjectiveFiltration.mem_ic_iff.1 (h b c hc) O hO)

theorem isIntegral_aeval_iff_mem {σ L : Type} [Field L] [CharZero L] {T : σ → L} {a : L} :
    (MvPolynomial.aeval T : MvPolynomial σ ℚ →ₐ[ℚ] L).toRingHom.IsIntegralElem a ↔ a ∈ integralClosureSubring T := by
  rw [FrobeniusProjectiveFiltration.mem_all_valuation_iff_integral, FrobeniusProjectiveFiltration.mem_rational_hull_iff]
  refine ⟨fun h O h1 h2 => h O fun x => ?_, fun h O h1 => h O (fun i => by simpa using h1 (MvPolynomial.X i))
    fun q => by simpa using h1 (MvPolynomial.C q)⟩
  induction x using MvPolynomial.induction_on with
  | C q => simpa using h2 q
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul]; exact mul_mem hp (by simpa using h1 i)
theorem ringHom_mem_integralClosure {σ L : Type} [Field L] [CharZero L] {T : σ → L} (φ : integralClosureSubring T →+* ℂ) {a : L} (h : a ∈ integralClosureSubring T) :
    val φ a ∈ integralClosureSubring fun i => val φ (T i) := by
  obtain ⟨P, hP, e⟩ := isIntegral_aeval_iff_mem.2 h
  let j := (MvPolynomial.aeval T : MvPolynomial σ ℚ →ₐ[ℚ] L).toRingHom.codRestrict (integralClosureSubring T) fun x =>
    isIntegral_aeval_iff_mem.1 (RingHom.isIntegralElem_map _)
  have h1 : P.eval₂ j ⟨a, h⟩ = 0 := Subtype.ext ((Polynomial.hom_eval₂ P j (integralClosureSubring T).subtype _).trans e)
  have h2 : (MvPolynomial.aeval fun i => val φ (T i) : MvPolynomial σ ℚ →ₐ[ℚ] ℂ).toRingHom = φ.comp j :=
    MvPolynomial.ringHom_ext' (Subsingleton.elim _ _) fun i => by
      refine (MvPolynomial.aeval_X _ i).trans ((FrobeniusProjectiveFiltration.val_of_cleared_denominator φ (FrobeniusProjectiveFiltration.var_mem_rational_hull T i)).trans (congrArg φ (Subtype.ext ?_)))
      exact (MvPolynomial.aeval_X T i).symm
  refine isIntegral_aeval_iff_mem.1 ⟨P, hP, ?_⟩
  rw [h2, FrobeniusProjectiveFiltration.val_of_cleared_denominator φ h, ← Polynomial.hom_eval₂, h1, map_zero]
theorem isTagged_map {L : Type} [Field L] {A : Subring L} (φ : A →+* ℂ) {I : BoundedIndexData g M m} {X : ℕ} {ξ : Fin m → L}
    (hξ : ∀ i, ξ i ∈ A) {t : IsPrimrecBoundedIndex g M} (h : Is I X ξ t) : Is I X (fun i => val φ (ξ i)) t := by
  rcases t with ⟨T, c₁⟩ | ⟨Z, a, c₁⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := h
    refine ⟨h1, ?_, ?_, ?_, fun c => ?_⟩
    · rw [← FrobeniusProjectiveFiltration.val_prod φ T fun c _ => hξ _, ← FrobeniusProjectiveFiltration.val_mul52 φ (hξ _) (prod_mem fun c _ => hξ _), h2, FrobeniusProjectiveFiltration.val_one2]
    · rw [← FrobeniusProjectiveFiltration.val_prod φ T fun c _ => hξ _, ← FrobeniusProjectiveFiltration.val_mul52 φ (hξ _) (prod_mem fun c _ => hξ _), h3, FrobeniusProjectiveFiltration.val_one2]
    · exact (congrArg (val φ) h4).trans (FrobeniusProjectiveFiltration.val_sub19 φ (hξ _) (hξ _))
    · exact (FrobeniusProjectiveFiltration.val_sub19 φ (hξ _) (hξ _)).symm.trans ((congrArg (val φ) (h5 c)).trans (FrobeniusProjectiveFiltration.val_mul52 φ (hξ _) (hξ _)))
  · obtain ⟨h1, h2, h3, h4, h5, hFieldEq, h7, hLastCond⟩ := h
    refine ⟨h1, h2, h3, congrArg (val φ) h4, fun c => congrArg (val φ) (h5 c),
      fun c hc => (congrArg (val φ) (hFieldEq c hc)).trans (FrobeniusProjectiveFiltration.val_zero2 φ), fun c hc => ⟨?_, ?_⟩, hLastCond⟩
    · rw [← FrobeniusProjectiveFiltration.valuation_pow2 φ (hξ _), ← FrobeniusProjectiveFiltration.valuation_pow2 φ (hξ _), ← FrobeniusProjectiveFiltration.val_mul52 φ (pow_mem (hξ _) _) (hξ _), (h7 c hc).1]
    · rw [← FrobeniusProjectiveFiltration.val_mul52 φ (hξ _) (hξ _), (h7 c hc).2, FrobeniusProjectiveFiltration.val_one2]

section
variable {d : Type} [Fintype d] {r : ℝ} {y : d → ℂ} {f f' : ℂ → ℂ}
theorem iff_analytic_mem_closure : isAlgebraicAlongCurve r y f ↔ AnalyticOnNhd ℂ f upperHalf ∧ ∀ u ∈ upperHalf, f u ∈ integralClosureSubring (upperRay r y u) := by
  refine ⟨fun ⟨a, P, b, c⟩ => ⟨a, fun u hu => isIntegral_aeval_iff_mem.1 ⟨P, b, c u hu⟩⟩, fun ⟨a, b⟩ => ⟨a, GaloisActionOnDomainPoints.exists_monic_relation_of_integral3
    (isOpen_lt continuous_const continuous_im) ((convex_halfSpace_im_gt 0).isConnected ⟨I, by simp⟩) ?_ a
    fun u hu => isIntegral_aeval_iff_mem.2 (b u hu)⟩⟩
  rintro (_ | i)
  · exact fun u _ => (GaloisActionOnDomainPoints.ex_differentiable.const_mul (r : ℂ)).analyticAt u
  · exact analyticOnNhd_const
theorem mul36 (h : isAlgebraicAlongCurve r y f) (h' : isAlgebraicAlongCurve r y f') : isAlgebraicAlongCurve r y fun u => f u * f' u :=
  iff_analytic_mem_closure.2 ⟨h.1.mul h'.1, fun u hu => mul_mem ((iff_analytic_mem_closure.1 h).2 u hu) ((iff_analytic_mem_closure.1 h').2 u hu)⟩
theorem isIntegralAnalytic_sub (h : isAlgebraicAlongCurve r y f) (h' : isAlgebraicAlongCurve r y f') : isAlgebraicAlongCurve r y fun u => f u - f' u :=
  iff_analytic_mem_closure.2 ⟨h.1.sub h'.1, fun u hu => sub_mem ((iff_analytic_mem_closure.1 h).2 u hu) ((iff_analytic_mem_closure.1 h').2 u hu)⟩
theorem isIntegralAnalytic_pow (h : isAlgebraicAlongCurve r y f) (k : ℕ) : isAlgebraicAlongCurve r y fun u => f u ^ k :=
  iff_analytic_mem_closure.2 ⟨h.1.pow k, fun u hu => pow_mem ((iff_analytic_mem_closure.1 h).2 u hu) k⟩
theorem isIntegralAnalytic_ratConst (q : ℚ) : isAlgebraicAlongCurve r y fun _ => (q : ℂ) := iff_analytic_mem_closure.2 ⟨analyticOnNhd_const, fun _ _ => FrobeniusProjectiveFiltration.rat_mem_rational_hull _ q⟩
theorem isIntegralAnalytic_congr (h : isAlgebraicAlongCurve r y f) (e : ∀ u ∈ upperHalf, f u = f' u) : isAlgebraicAlongCurve r y f' :=
  iff_analytic_mem_closure.2 ⟨h.1.congr (isOpen_lt continuous_const continuous_im) e, fun u hu => e u hu ▸ (iff_analytic_mem_closure.1 h).2 u hu⟩
theorem growth_pow {q : ℚ} (h : hasExpAsymptotic f q) (k : ℕ) : hasExpAsymptotic (fun u => f u ^ k) (k * q) := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c ^ k, pow_ne_zero k hc, (h.pow k).congr fun u => ?_⟩
  rw [div_pow, ← zpow_natCast (ex _), ← GaloisActionOnDomainPoints.ex_int_mul2]; congr 2; push_cast; ring
theorem tendsto_mul_I : Tendsto (fun t : ℝ => (t : ℂ) * I) atTop (comap im atTop) :=
  tendsto_comap_iff.2 (tendsto_id.congr fun t => by simp)
theorem tendsto_zero_of_pos_growth {q : ℚ} (h : hasExpAsymptotic f q) (hq : 0 < q) : Tendsto (fun t : ℝ => f (t * I)) atTop (𝓝 0) := by
  obtain ⟨c, -, h⟩ := h
  have h1 : Tendsto (fun t : ℝ => ex (q * (t * I))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (r := 2 * Real.pi * q) (by positivity))).congr fun t => ?_
    simp [GaloisActionOnDomainPoints.norm_ex2, mul_assoc]
  have := (h.comp tendsto_mul_I).mul h1
  rw [mul_zero] at this
  exact this.congr fun t => div_mul_cancel₀ _ (GaloisActionOnDomainPoints.ex_ne_zero _)
theorem tendsto_nonzero_of_zero_growth (h : hasExpAsymptotic f 0) : ∃ c, c ≠ 0 ∧ Tendsto (fun t : ℝ => f (t * I)) atTop (𝓝 c) := by
  obtain ⟨c, hc, h⟩ := h
  exact ⟨c, hc, (h.comp tendsto_mul_I).congr fun t => by simp [GaloisActionOnDomainPoints.ex_zero]⟩
theorem exists_limit_along_imag_axis (pu : AlgebraicFunctionHasExpOrder) (h : isAlgebraicAlongCurve r y f) : ∃ c, Tendsto (fun t : ℝ => f (t * I)) atTop (𝓝 c) := by
  by_cases h0 : ∃ u ∈ upperHalf, f u ≠ 0
  · obtain ⟨q, hq, a⟩ := pu d r y f h h0
    rcases hq.eq_or_lt with rfl | hq
    · exact let ⟨c, _, b⟩ := tendsto_nonzero_of_zero_growth a; ⟨c, b⟩
    · exact ⟨0, tendsto_zero_of_pos_growth a hq⟩
  · refine ⟨0, tendsto_const_nhds.congr' ((tendsto_mul_I.eventually eventually_mem_upperHalfPlane_comap_im).mono fun t ht => ?_)⟩
    by_contra e; exact h0 ⟨_, ht, Ne.symm e⟩
end
theorem sym_of_isSymm {τ : CoordinateFamily g} (h : τ.IsSymm) : sym (upperTriangularCoords τ) = τ := by
  ext i j; simp only [sym, upperTriangularCoords, of_apply]; split_ifs
  exacts [rfl, h.apply i j]
theorem chart_sym (v : Point3 g) : upperTriangularCoords (sym v) = v := by ext p; simp [sym, upperTriangularCoords, p.2]
theorem tendsto_theta_along_imag (canonical_height_bound_proof : jacobianIdentity) {β : ℂ → Point3 g} {b : Point3 g} (h : HasTaggedMatrixLimit β b) (x : SymplecticIndex g → ℚ) :
    Tendsto (fun t : ℝ => exceptionRateNNReal (sym (β (t * I))) x) atTop (𝓝 (exceptionRateNNReal (sym b) x)) :=
  (canonical_height_bound_proof g x b h.1).continuousAt.tendsto.comp h.2

end Siegel2.uniformHeightOrSubspace.R
