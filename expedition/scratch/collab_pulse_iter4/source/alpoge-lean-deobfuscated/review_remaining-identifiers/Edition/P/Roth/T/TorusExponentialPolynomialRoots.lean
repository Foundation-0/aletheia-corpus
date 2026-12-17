/- Reading edition
Study trigonometric sums and the characteristic polynomial associated to critical values.
Under the stated inputs a real-valued Laurent polynomial on the unit torus is either
nonnegative everywhere or takes a negative value separated from zero by an explicit bound.
-/

module
public import P.Roth.S.SimpleRecurrencePositivitySpecs

@[expose] public section

namespace ArithmeticCore.Roth2.Subspace2
open NumberField Polynomial

private lemma abs_cos_sum_le_two_mul {s : ℕ} (D : ℕ) {x : Fin s → ℂ} (hx : IsOnUnitTorus x) :
    |cosineSumTest D x| ≤ 2 * s := by
  unfold cosineSumTest
  calc |∑ j, (x j ^ (D : ℤ) + x j ^ (-(D : ℤ))).re|
      ≤ ∑ j, |(x j ^ (D : ℤ) + x j ^ (-(D : ℤ))).re| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin s, (2 : ℝ) := by
        refine Finset.sum_le_sum fun j _ => ?_
        calc |(x j ^ (D : ℤ) + x j ^ (-(D : ℤ))).re|
            ≤ ‖x j ^ (D : ℤ) + x j ^ (-(D : ℤ))‖ := Complex.abs_re_le_norm _
          _ ≤ ‖x j ^ (D : ℤ)‖ + ‖x j ^ (-(D : ℤ))‖ := norm_add_le _ _
          _ = 2 := by rw [norm_zpow, norm_zpow, hx j]; norm_num
    _ = 2 * s := by simp [mul_comm]

private lemma continuous_at_laurent_poly_re {s m : ℕ} (c : Fin m → ℂ) (e : Fin m → Fin s → ℤ)
    {x : Fin s → ℂ} (hx : ∀ j, x j ≠ 0) :
    ContinuousAt (fun y => (laurentPolyEval c e y).re) x := by
  unfold laurentPolyEval monomialEval
  refine Complex.continuous_re.continuousAt.comp ?_
  refine tendsto_finsetSum _ fun i _ => ?_
  refine continuousAt_const.mul ?_
  refine tendsto_finsetProd _ fun j _ => ?_
  exact (continuous_apply j).continuousAt.zpow₀ _ (Or.inl (hx j))

private lemma unit_torus_compact (s : ℕ) : IsCompact {x : Fin s → ℂ | IsOnUnitTorus x} := by
  have h : {x : Fin s → ℂ | IsOnUnitTorus x} = Set.pi Set.univ (fun _ => Metric.sphere (0 : ℂ) 1) := by
    ext x
    simp [IsOnUnitTorus]
  rw [h]
  exact isCompact_univ_pi fun _ => isCompact_sphere 0 1

private lemma bivariate_char_poly_eval {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ[X])
    (y u : ℂ) : ((polyCharPoly A).map (evalRingHom y)).eval u =
      (Matrix.of fun a b => (if a = b then y else 0) - (A a b).eval u).det := by
  have hC : (evalRingHom y).comp (C : ℂ →+* ℂ[X]) = RingHom.id ℂ := RingHom.ext fun z => by simp
  have h := RingHom.map_det ((evalRingHom u).comp (mapRingHom (evalRingHom y)))
    (Matrix.of fun a b => (if a = b then C X else 0) - (A a b).map (C : ℂ →+* ℂ[X]))
  unfold polyCharPoly
  simp only [RingHom.coe_comp, Function.comp_apply, coe_evalRingHom, coe_mapRingHom] at h
  rw [h]
  congr 1
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, RingHom.coe_comp,
    Function.comp_apply, coe_evalRingHom, coe_mapRingHom]
  split_ifs <;> simp [Polynomial.map_map, hC]

private lemma bivariate_char_poly_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {ι : Type}
    [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R[X]) :
    polyCharPoly (A.map (Polynomial.map f)) = (polyCharPoly A).map (mapRingHom f) := by
  have hC : (mapRingHom f).comp (C : R →+* R[X]) = (C : S →+* S[X]).comp f :=
    RingHom.ext fun z => by simp
  have h := RingHom.map_det (mapRingHom (mapRingHom f))
    (Matrix.of fun a b => (if a = b then C X else 0) - (A a b).map (C : R →+* R[X]))
  rw [coe_mapRingHom] at h
  unfold polyCharPoly
  rw [h]
  congr 1
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp [Polynomial.map_map, hC]

private lemma bivariate_char_poly_ne_zero {R : Type} [CommRing R] [Nontrivial R] {ι : Type} [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι R[X]) : polyCharPoly A ≠ 0 := by
  have h1 : (polyCharPoly A).coeff 0 = (Matrix.of fun a b => (A a b).coeff 0).charpoly := by
    unfold polyCharPoly
    rw [coeff_zero_eq_eval_zero, ← coe_evalRingHom, RingHom.map_det]
    unfold Matrix.charpoly
    congr 1
    ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
      Matrix.charmatrix_apply, Matrix.diagonal_apply]
    split_ifs <;> simp [eval_map, eval₂_at_zero]
  intro h0
  have h2 := (Matrix.charpoly_monic (Matrix.of fun a b => (A a b).coeff 0)).ne_zero
  rw [← h1, h0, coeff_zero] at h2
  exact h2 rfl

private lemma bivariate_char_poly_eval_eq_zero {s D : ℕ} (hD : 0 < D)
    (A : Matrix (Fin s → Fin (2 * D)) (Fin s → Fin (2 * D)) ℂ[X]) (u y : ℂ) (x : Fin s → ℂ)
    (hrel : ∀ a, ∑ b, (A a b).eval u * monomialEval x (centeredIntegerVector D b) =
      y * monomialEval x (centeredIntegerVector D a)) :
    ((polyCharPoly A).map (evalRingHom y)).eval u = 0 := by
  rw [bivariate_char_poly_eval]
  refine Matrix.exists_mulVec_eq_zero_iff.mp
    ⟨fun b => monomialEval x (centeredIntegerVector D b), fun hFunEq => ?_, ?_⟩
  · have h := congrFun hFunEq (fun _ => ⟨D, by omega⟩)
    simp [centeredIntegerVector, monomialEval] at h
  · ext a
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Pi.zero_apply, hrel a,
      sub_self]

theorem torus_laurent_negativity_gap_reduction : TorusLaurentNegativityGapReduction := by
  intro hVanishingPoint hMainApp hRelLead hDet hRoot _ K _ _ σ s m D₀ h c e he hc hNormProd
  have hTorusNonempty : ({x : Fin s → ℂ | IsOnUnitTorus x}).Nonempty := ⟨fun _ => 1, fun _ => by simp⟩
  have hcont : ContinuousOn (fun x => (laurentPolyEval (fun i => σ (c i)) e x).re)
      {x | IsOnUnitTorus x} :=
    continuousOn_of_forall_continuousAt fun x hx =>
      continuous_at_laurent_poly_re _ e fun j h0 => by
        have h1 := hx j
        rw [h0, norm_zero] at h1
        exact zero_ne_one h1
  obtain ⟨xs, hxs, hMinOn⟩ := (unit_torus_compact s).exists_isMinOn hTorusNonempty hcont
  rw [isMinOn_iff] at hMinOn
  by_cases hpos : 0 ≤ (laurentPolyEval (fun i => σ (c i)) e xs).re
  · exact Or.inl fun x hx => hpos.trans (hMinOn x hx)
  right
  push Not at hpos
  refine ⟨xs, hxs, ?_⟩
  obtain ⟨A, hANonzero, hAHeightBound, hAApprox⟩ := hMainApp K σ s m D₀ h c e he hc
  have hExpPos : 0 < exponentRange s D₀ := by simp [exponentRange]
  have key : ∀ t : ℝ, 0 < t → ∃ x : Fin s → ℂ,
      (laurentPolyEval (fun i => σ (c i)) e xs).re ≤ (laurentPolyEval (fun i => σ (c i)) e x).re ∧
      (laurentPolyEval (fun i => σ (c i)) e x).re ≤
        (laurentPolyEval (fun i => σ (c i)) e xs).re + 4 * s * t ∧
      (laurentPolyEval (fun i => σ (c i)) e x).im = 0 ∧
      ((polyCharPoly (A.map (Polynomial.map σ))).map
        (evalRingHom (laurentPolyEval (fun i => σ (c i)) e x))).eval
          (1 / ((t : ℂ) * (exponentRange s D₀ : ℂ))) = 0 := by
    intro t ht
    obtain ⟨x, hx, hxTorus, hxEval⟩ := hVanishingPoint s m (fun i => σ (c i)) e hNormProd (exponentRange s D₀) t ht
    refine ⟨x, hMinOn x hx, ?_, hNormProd x hx, ?_⟩
    · have h1 := hxTorus xs hxs
      have h2 := abs_le.mp (abs_cos_sum_le_two_mul (exponentRange s D₀) hx)
      have h3 := abs_le.mp (abs_cos_sum_le_two_mul (exponentRange s D₀) hxs)
      have h4 : cosineSumTest (exponentRange s D₀) xs - cosineSumTest (exponentRange s D₀) x ≤ 4 * s := by
        linarith [h2.1, h3.2]
      nlinarith [mul_le_mul_of_nonneg_left h4 ht.le]
    · refine bivariate_char_poly_eval_eq_zero hExpPos _ _ _ x fun a => ?_
      have hx0 : ∀ j, x j ≠ 0 := fun j h0 => by
        have h1 := hx j
        rw [h0, norm_zero] at h1
        exact zero_ne_one h1
      exact hAApprox _ x hx0 (fun j => hxEval j) a
  have hRelLeadApp := hRelLead (Fin s → Fin (2 * exponentRange s D₀)) (A.map (Polynomial.map σ))
    ((laurentPolyEval (fun i => σ (c i)) e xs).re : ℂ) fun ε hε U => by
      obtain ⟨V, hV⟩ : ∃ V : ℝ, V = |U| + 4 * s / ε + 1 := ⟨_, rfl⟩
      have hVPos : 0 < V := by rw [hV]; positivity
      have hExpGeOne : (1 : ℝ) ≤ (exponentRange s D₀ : ℝ) := by exact_mod_cast hExpPos
      obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 1 / ((exponentRange s D₀ : ℝ) * V) := ⟨_, rfl⟩
      have htPos : 0 < t := by rw [ht]; positivity
      have htMul : t * ((exponentRange s D₀ : ℝ) * V) = 1 := by
        rw [ht]
        field_simp
      obtain ⟨x, h1, h2, h3, h4⟩ := key t htPos
      refine ⟨1 / ((t : ℂ) * (exponentRange s D₀ : ℂ)), laurentPolyEval (fun i => σ (c i)) e x, ?_, ?_,
        h4⟩
      · have hu : 1 / ((t : ℂ) * (exponentRange s D₀ : ℂ)) = ((V : ℝ) : ℂ) := by
          have hV' : V = 1 / (t * (exponentRange s D₀ : ℝ)) := by
            field_simp
            linarith
          rw [hV']
          push_cast
          rfl
        rw [hu, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hVPos, hV]
        have : 0 ≤ 4 * (s : ℝ) / ε := by positivity
        linarith [le_abs_self U]
      · have hfx : laurentPolyEval (fun i => σ (c i)) e x =
            ((laurentPolyEval (fun i => σ (c i)) e x).re : ℂ) := by
          apply Complex.ext <;> simp [h3]
        rw [hfx, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by linarith)]
        have hEpsCancel : ε * (4 * s / ε) = 4 * s := by field_simp
        have hSLt : 4 * (s : ℝ) < ε * V := by
          rw [hV]
          nlinarith [abs_nonneg U, mul_nonneg hε.le (abs_nonneg U)]
        have htV : t * V ≤ 1 := by
          nlinarith [mul_le_mul_of_nonneg_left hExpGeOne (mul_pos htPos hVPos).le]
        nlinarith [mul_lt_mul_of_pos_right hSLt htPos, mul_le_mul_of_nonneg_left htV hε.le]
  rw [bivariate_char_poly_map σ A, leadingCoeff_map_of_injective (map_injective σ σ.injective),
    coe_mapRingHom] at hRelLeadApp
  obtain ⟨hH, hDetBound⟩ := hDet K (Fin s → Fin (2 * exponentRange s D₀)) (monomialCountBound s D₀)
    (coeffHeightBound s m D₀ h) A hANonzero hAHeightBound
  have hcard : Fintype.card (Fin s → Fin (2 * exponentRange s D₀)) = (2 * exponentRange s D₀) ^ s := by simp
  rw [hcard] at hH hDetBound
  have hp : (polyCharPoly A).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (bivariate_char_poly_ne_zero A)
  have hReNeZero : ((laurentPolyEval (fun i => σ (c i)) e xs).re : ℂ) ≠ 0 := by exact_mod_cast hpos.ne
  have hR := hRoot K σ (polyCharPoly A).leadingCoeff _ hp (fun l => hH _ l) _ hReNeZero hRelLeadApp
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg hpos] at hR
  have hG : ((polyCharPoly A).leadingCoeff.natDegree + 1 : ℝ) * 3 ^ (2 * Module.finrank ℚ K *
      determinantHeightBound ((2 * exponentRange s D₀) ^ s) (monomialCountBound s D₀) (coeffHeightBound s m D₀ h)) ≤
      (nonvanishingDepth (Module.finrank ℚ K) s m D₀ h : ℝ) := by
    unfold nonvanishingDepth
    push_cast
    gcongr
    exact_mod_cast hDetBound _
  have hFactorPos : 0 < ((polyCharPoly A).leadingCoeff.natDegree + 1 : ℝ) * 3 ^ (2 * Module.finrank ℚ K *
      determinantHeightBound ((2 * exponentRange s D₀) ^ s) (monomialCountBound s D₀) (coeffHeightBound s m D₀ h)) := by
    positivity
  have h1 := one_div_le_one_div_of_le hFactorPos hG
  rw [neg_div]
  linarith

end ArithmeticCore.Roth2.Subspace2
