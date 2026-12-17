/- Reading edition
Introduces Hermite-type polynomials up to degree four in normalized coordinates, shows
they grow exponentially and appear as generating coefficients, and bounds the theta
moments against them in the growth class.
-/

import P.AdditionalResults.T.ThetaMomentAndDerivativeIdentities

set_option autoImplicit false
noncomputable section
namespace GrowthBounds.P
open Siegel2 Matrix Complex
open Siegel2.AnalyticUniformization (Point3 archimedeanSum sym upperTriangularCoords heightSubmodule)
variable {g : ℕ}

theorem BoxInputIndex.scaled_adjoint_product_nonneg {M : ℕ} (h : BoxInputIndex g M) : 0 < M := lt_of_lt_of_le (Nat.two_pow_pos _) h.1
theorem BoxInputIndex.abs_weighted_sum_le2 {M : ℕ} (h : BoxInputIndex g M) : 2 ∣ M := dvd_trans ⟨2, rfl⟩ h.2

theorem quartic_product_expansion (profileMoment : ThetaAnalyticFoundations) (thetaDecomposition_holds : ThetaDecomposition2) (theta_quartic_addition_holds : ThetaQuarticAdditionFormula) {M : ℕ} (hM : BoxInputIndex g M) (c : LayeredIndex g M) :
    ∃ z : (LayeredIndex g M × LayeredIndex g M × LayeredIndex g M) × (Fin 4 → LayeredIndex g M) → ℂ, ∀ v ∈ heightSubmodule g, ∀ s t : sameValueAt g,
      InputCodeIndex M c (expDot s) v * thetaChar M 0 0 (expDot t) v * thetaChar M 0 (fun i => c i) 1 v * zeroCharTheta M v =
      ∑ d, z d * (InputCodeIndex M (d.2 0) (expDot ((1 / 2 : ℂ) • (s + t))) v * InputCodeIndex M (d.2 1) (expDot ((1 / 2 : ℂ) • (s + t))) v *
        (InputCodeIndex M (d.2 2) (expDot ((1 / 2 : ℂ) • (s - t))) v * InputCodeIndex M (d.2 3) (expDot ((1 / 2 : ℂ) • (s - t))) v)) := by
  obtain ⟨z0, p0, h0⟩ := thetaDecomposition_holds g M 0 0 hM.scaled_adjoint_product_nonneg hM.abs_weighted_sum_le2
  obtain ⟨zWitness, p1, h1⟩ := thetaDecomposition_holds g M 0 (fun i => c i) hM.scaled_adjoint_product_nonneg hM.abs_weighted_sum_le2
  have : ∀ a : LayeredIndex g M × LayeredIndex g M × LayeredIndex g M, ∃ Z : (Fin 4 → LayeredIndex g M) → ℂ, ∀ v ∈ heightSubmodule g, ∀ s t : sameValueAt g,
      InputCodeIndex M c (expDot s) v * (z0 a.1 * InputCodeIndex M a.1 (expDot t) v) * (zWitness a.2.1 * InputCodeIndex M a.2.1 1 v) * (z0 a.2.2 * InputCodeIndex M a.2.2 1 v) =
      ∑ d, Z d * (InputCodeIndex M (d 0) (expDot ((1 / 2 : ℂ) • (s + t))) v * InputCodeIndex M (d 1) (expDot ((1 / 2 : ℂ) • (s + t))) v *
        (InputCodeIndex M (d 2) (expDot ((1 / 2 : ℂ) • (s - t))) v * InputCodeIndex M (d 3) (expDot ((1 / 2 : ℂ) • (s - t))) v)) := by
    rintro ⟨a, b, e⟩
    by_cases h : z0 a * zWitness b * z0 e = 0
    · refine ⟨0, fun v _ s t => ?_⟩
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero]
      linear_combination InputCodeIndex M c (expDot s) v * InputCodeIndex M a (expDot t) v * InputCodeIndex M b 1 v * InputCodeIndex M e 1 v * h
    · simp only [mul_eq_zero, not_or] at h
      obtain ⟨Z, hZSpec⟩ := theta_quartic_addition_holds g M ![c, a, b, e] hM.scaled_adjoint_product_nonneg hM.abs_weighted_sum_le2 fun i => by
        have hFirstBound := p0 a h.1.1 i
        have k2 := p1 b h.1.2 i
        have hLower8 := p0 e h.2 i
        simp only [Fin.sum_univ_four, Pi.zero_apply] at hFirstBound hLower8 ⊢
        show 2 ∣ (c i : ℕ) + a i + b i + e i
        omega
      refine ⟨fun d => z0 a * zWitness b * z0 e * Z d, fun v hWitness s t => ?_⟩
      have k : InputCodeIndex M c (expDot s) v * InputCodeIndex M a (expDot t) v * InputCodeIndex M b 1 v * InputCodeIndex M e 1 v = _ := hZSpec v hWitness s t
      simp only [mul_assoc (z0 a * zWitness b * z0 e), ← Finset.mul_sum]
      rw [← k]; ring
  choose Z hZSpec using this
  refine ⟨fun d => Z d.1 d.2, fun v hWitness s t => ?_⟩
  rw [Fintype.sum_prod_type, zeroCharTheta, h0 _ (exp_growth_associated_function profileMoment t) v hWitness, h1 _ (exp_growth_one profileMoment) v hWitness, h0 _ (exp_growth_one profileMoment) v hWitness]
  simp only [← hZSpec _ v hWitness s t, Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]

variable (M : ℕ)
def hy3 (w : sameValueAt g) (v : Point3 g) (u : sameValueAt g) : ℂ := u ⬝ᵥ (firstMomentMatrix M v)⁻¹ *ᵥ w
def quadEval (w : sameValueAt g) (v : Point3 g) : ℂ := w ⬝ᵥ logHeight2 M v *ᵥ w
def weightedMomentSeries (μ : (sameValueAt g → ℂ) → Point3 g → ℂ) (w : sameValueAt g) (v : Point3 g) : ℕ → ℂ → ℂ := gaussianDeriv (quadEval M w v) (zeroCharTheta M v) fun k x =>
  μ (fun u => (u ⬝ᵥ (firstMomentMatrix M v)⁻¹ *ᵥ w) ^ k * exp (u ⬝ᵥ x • (firstMomentMatrix M v)⁻¹ *ᵥ w)) v
def hVanish13 (w : sameValueAt g) (v : Point3 g) : ℕ → sameValueAt g → ℂ
  | 0 => 1
  | 1 => hy3 M w v
  | 2 => fun u => hy3 M w v u ^ 2 - quadEval M w v * 1
  | 3 => fun u => hy3 M w v u ^ 3 - 3 * quadEval M w v * hy3 M w v u
  | _ + 4 => fun u => hy3 M w v u ^ 4 - 6 * quadEval M w v * hy3 M w v u ^ 2 + 3 * quadEval M w v ^ 2 * 1
variable {M}
theorem expGrowth_hermitePoly (profileMoment : ThetaAnalyticFoundations) (w : sameValueAt g) (v : Point3 g) : ∀ k, HasExpGrowthOnReals (hVanish13 M w v k)
  | 0 => exp_growth_one profileMoment
  | 1 => exp_growth_dot_product profileMoment _
  | 2 => exp_growth_sub profileMoment (exp_growth_pow profileMoment (exp_growth_dot_product profileMoment _) 2) (exp_growth_const profileMoment _)
  | 3 => exp_growth_sub profileMoment (exp_growth_pow profileMoment (exp_growth_dot_product profileMoment _) 3) (exp_growth_mul profileMoment (exp_growth_const profileMoment _) (exp_growth_dot_product profileMoment _))
  | _ + 4 => exp_growth_add profileMoment (exp_growth_sub profileMoment (exp_growth_pow profileMoment (exp_growth_dot_product profileMoment _) 4) (exp_growth_mul profileMoment (exp_growth_const profileMoment _) (exp_growth_pow profileMoment (exp_growth_dot_product profileMoment _) 2)))
      (exp_growth_const profileMoment _)

theorem generating_coeff_eq_hermite_moment (profileMoment : ThetaAnalyticFoundations) {μ : (sameValueAt g → ℂ) → Point3 g → ℂ} (hμ : HeatEquationFunctional μ) (w : sameValueAt g) {v : Point3 g} (hWitness : v ∈ heightSubmodule g) (k : ℕ)
    (hk : k < 5) : weightedMomentSeries M μ w v k 0 = μ (hVanish13 M w v k) v / zeroCharTheta M v := by
  have y : HasExpGrowthOnReals (hy3 M w v) := exp_growth_dot_product profileMoment _
  have c := fun z => exp_growth_const (g := g) profileMoment z
  have o : μ (fun _ => 1) v = μ 1 v := rfl
  interval_cases k
  · simp [weightedMomentSeries, gaussianDeriv, hVanish13, o]
  · simp only [weightedMomentSeries, gaussianDeriv, hVanish13]; simp; rfl
  · simp only [hVanish13]
    rw [hμ.sub' profileMoment hWitness (exp_growth_pow profileMoment y 2) (c _), hμ.computable_nat_mul]
    simp only [weightedMomentSeries, gaussianDeriv, hy3]; simp [sub_eq_add_neg]
  · simp only [hVanish13]
    rw [hμ.sub' profileMoment hWitness (exp_growth_pow profileMoment y 3) (exp_growth_mul profileMoment (c _) y), hμ.computable_nat_mul]
    simp only [weightedMomentSeries, gaussianDeriv]; simp [sub_eq_add_neg]; rfl
  · simp only [hVanish13]
    rw [hμ.add' hWitness (exp_growth_sub profileMoment (exp_growth_pow profileMoment y 4) (exp_growth_mul profileMoment (c _) (exp_growth_pow profileMoment y 2))) (c _),
      hμ.sub' profileMoment hWitness (exp_growth_pow profileMoment y 4) (exp_growth_mul profileMoment (c _) (exp_growth_pow profileMoment y 2)), hμ.computable_nat_mul, hμ.computable_nat_mul]
    simp only [weightedMomentSeries, gaussianDeriv, hy3]; simp [sub_eq_add_neg]

theorem linearForm_eq_sum_coords (w : sameValueAt g) (v : Point3 g) (u : sameValueAt g) : hy3 M w v u = ∑ i, w i * hLt2 M v i u := by
  rw [hy3, dotProduct_mulVec, dotProduct_comm]; rfl

theorem theta_char_ne_zero (auxInput5 : NormalizedThetaEstimates) (hM : BoxInputIndex g M) {v : Point3 g} (hWitness : v ∈ LevelFunction g) (c : SymplecticIndex g → ℕ) : thetaChar M 0 c 1 v ≠ 0 := by
  simpa [hIdem4] using ((auxInput5 g M hM).2.2 v hWitness).1 none none c

theorem theta_second_hermite_eq_zero (profileMoment : ThetaAnalyticFoundations) (auxInput5 : NormalizedThetaEstimates) (hM : BoxInputIndex g M) (w : sameValueAt g) {v : Point3 g} (hWitness : v ∈ LevelFunction g) :
    thetaChar M 0 0 (hVanish13 M w v 2) v = 0 := by
  have hH := mem_analytic_domain_of_mem_level_set profileMoment hWitness
  have f := indexed_moment_properties profileMoment hM 0 0
  have h0 : zeroCharTheta M v ≠ 0 := theta_char_ne_zero auxInput5 hM hWitness 0
  set W := (firstMomentMatrix M v)⁻¹ *ᵥ w with hW
  have e1 : (fun u => hy3 M w v u ^ 2) = fun u : sameValueAt g => ∑ p : Fin g × Fin g, W p.1 * W p.2 * (u p.1 * u p.2) := by
    funext u
    rw [hy3, ← hW, sq, dotProduct, Finset.sum_mul_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have e2 : quadEval M w v = W ⬝ᵥ mul_supported M v *ᵥ W := by
    rw [quadEval, logHeight2, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec w, vecMul_transpose]
  simp only [hVanish13]
  rw [f.sub' profileMoment hH (exp_growth_pow profileMoment (show HasExpGrowthOnReals (hy3 M w v) from exp_growth_dot_product profileMoment _) 2) (exp_growth_const profileMoment _), f.computable_nat_mul, e1,
    f.sum2 profileMoment hH _ (fun p : Fin g × Fin g => W p.1 * W p.2) fun p => exp_growth_mul profileMoment (exp_growth_coord profileMoment p.1) (exp_growth_coord profileMoment p.2), e2, sub_eq_zero, Fintype.sum_prod_type]
  show _ = _ * zeroCharTheta M v
  simp only [dotProduct, mulVec, mul_supported, of_apply, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by field_simp

theorem hermite_moment_growth (profileMoment : ThetaAnalyticFoundations) (thetaDecomposition_holds : ThetaDecomposition2) (theta_quartic_addition_holds : ThetaQuarticAdditionFormula) (auxInput5 : NormalizedThetaEstimates) (hM : BoxInputIndex g M) (w : sameValueAt g) (c : LayeredIndex g M) (k : ℕ) (hk : k < 5) :
    Place2 (twistedBlock M) 90 fun v => InputCodeIndex M c (hVanish13 M w v k) v / zeroCharTheta M v := by
  let a : LayeredIndex g M → ℕ → Point3 g → ℂ := fun c k v => weightedMomentSeries M (InputCodeIndex M c) w v k 0
  have hCoeffEq : ∀ c k, k < 5 → ∀ v ∈ LevelFunction g, a c k v = InputCodeIndex M c (hVanish13 M w v k) v / zeroCharTheta M v := fun c k hk v hWitness =>
    generating_coeff_eq_hermite_moment profileMoment (theta_moment_properties profileMoment M c) w (mem_analytic_domain_of_mem_level_set profileMoment hWitness) k hk
  have a0 : ∀ c, Place2 (twistedBlock M) 1 (a c 0) := fun c => (Place2.coord3 (φ := twistedBlock M) (Sum.inl c)).congr fun v hWitness => hCoeffEq c 0 (by norm_num) v hWitness
  have a1 : ∀ c, Place2 (twistedBlock M) 1 (a c 1) := fun c =>
    (Place2.sum2 Finset.univ fun i => (Place2.coord3 (φ := twistedBlock M) (.inr (.inl (c, i)))).computable_nat_mul (w i)).congr fun v hWitness => by
      rw [hCoeffEq c 1 (by norm_num) v hWitness, hVanish13, funext (linearForm_eq_sum_coords w v), (theta_moment_properties profileMoment M c).sum2 profileMoment (mem_analytic_domain_of_mem_level_set profileMoment hWitness) _ _ (exp_growth_inverse_column_form profileMoment M v),
        Finset.sum_div]
      simp only [twistedBlock, mul_div_assoc]
  have K : ∀ c, ∃ z : (LayeredIndex g M × LayeredIndex g M × LayeredIndex g M) × (Fin 4 → LayeredIndex g M) → ℂ, ∀ v ∈ LevelFunction g,
      let G := fun (d : _ × (Fin 4 → LayeredIndex g M)) k => prob (weightedMomentSeries M (InputCodeIndex M (d.2 0)) w v) (weightedMomentSeries M (InputCodeIndex M (d.2 1)) w v) k 0
      let G' := fun (d : _ × (Fin 4 → LayeredIndex g M)) k => prob (weightedMomentSeries M (InputCodeIndex M (d.2 2)) w v) (weightedMomentSeries M (InputCodeIndex M (d.2 3)) w v) k 0
      let r := twistedBlock M (.inr (.inr ((none, none), c))) v
      a c 2 v = (∑ d, z d * (G d 1 * G' d 1)) * r ∧ a c 3 v = (∑ d, z d * (1 / 2 * (G d 2 * G' d 1 + G d 1 * G' d 2))) * r ∧
        a c 4 v = (∑ d, z d * (1 / 4 * (G d 3 * G' d 1 + 2 * (G d 2 * G' d 2) + G d 1 * G' d 3))) * r := by
    intro c
    obtain ⟨z, hz⟩ := quartic_product_expansion profileMoment thetaDecomposition_holds theta_quartic_addition_holds hM c
    refine ⟨z, fun v hWitness => ?_⟩
    have hH := mem_analytic_domain_of_mem_level_set profileMoment hWitness
    have h0 : zeroCharTheta M v ≠ 0 := theta_char_ne_zero auxInput5 hM hWitness 0
    have h1 := theta_char_ne_zero auxInput5 hM hWitness fun i => c i
    have ch : ∀ {μ}, HeatEquationFunctional μ → LocalAlgebraicChart (weightedMomentSeries M μ w v) 4 := fun f => LocalAlgebraicChart.gaussianDeriv _ _ fun k x => f.gen _ k v hH x
    have hProfileMoment := fun c => ch (theta_moment_properties profileMoment M c)
    obtain ⟨k2, hLower8, hUpperBound⟩ := change_support_weight_bound z (thetaChar M 0 (fun i => c i) 1 v / zeroCharTheta M v) (hProfileMoment c) (ch (indexed_moment_properties profileMoment hM 0 0))
      (fun d => (hProfileMoment (d.2 0)).prob (hProfileMoment (d.2 1))) (fun d => (hProfileMoment (d.2 2)).prob (hProfileMoment (d.2 3)))
      (by rw [generating_coeff_eq_hermite_moment profileMoment (indexed_moment_properties profileMoment hM 0 0) w hH 0 (by norm_num)]; exact div_self h0)
      (by rw [generating_coeff_eq_hermite_moment profileMoment (indexed_moment_properties profileMoment hM 0 0) w hH 2 (by norm_num), theta_second_hermite_eq_zero profileMoment auxInput5 hM w hWitness, zero_div]) fun s t => by
        have q := hz v hH (s • (firstMomentMatrix M v)⁻¹ *ᵥ w) (t • (firstMomentMatrix M v)⁻¹ *ᵥ w)
        rw [← add_smul, ← sub_smul, smul_smul, smul_smul, show 1 / 2 * (s + t) = (s + t) / 2 by ring,
          show 1 / 2 * (s - t) = (s + -1 * t) / 2 by ring] at q
        have ge : exp (-quadEval M w v * s ^ 2 / 2) * exp (-quadEval M w v * t ^ 2 / 2) =
            exp (-quadEval M w v * ((s + t) / 2) ^ 2 / 2) ^ 2 * exp (-quadEval M w v * ((s + -1 * t) / 2) ^ 2 / 2) ^ 2 := by
          simp only [sq (exp _), ← exp_add]; congr 1; ring
        have e0 : ∀ μ x, weightedMomentSeries M μ w v 0 x = exp (-quadEval M w v * x ^ 2 / 2) * μ (expDot (x • (firstMomentMatrix M v)⁻¹ *ᵥ w)) v / zeroCharTheta M v :=
          fun μ x => by simp only [weightedMomentSeries, gaussianDeriv, pow_zero, one_mul]; rfl
        simp only [prob, e0]
        calc _ = exp (-quadEval M w v * s ^ 2 / 2) * exp (-quadEval M w v * t ^ 2 / 2) / zeroCharTheta M v ^ 4 * (_ * _ * _ * zeroCharTheta M v) := ?_
          _ = _ := by
            rw [q, ge, Finset.mul_sum]
            exact Finset.sum_congr rfl fun d _ => by ring
        field_simp
    have r : ∀ x y : ℂ, x * (thetaChar M 0 (fun i => c i) 1 v / zeroCharTheta M v) = y → x = y * twistedBlock M (.inr (.inr ((none, none), c))) v := by
      rintro x _ rfl
      simp only [twistedBlock, hIdem4, Option.elim, add_zero]
      field_simp
    exact ⟨r _ _ k2, r _ _ (hLower8.trans (Finset.sum_congr rfl fun d _ => by ring)),
      r _ _ (hUpperBound.trans (Finset.sum_congr rfl fun d _ => by ring))⟩
  choose z hz using K
  have g1 := fun c d => ((a1 c).mul (a0 d)).add ((a0 c).mul (a1 d))
  have a2 : ∀ c, Place2 (twistedBlock M) 5 (a c 2) := fun c =>
    ((Place2.sum2 _ fun d => ((g1 _ _).mul (g1 _ _)).computable_nat_mul (z c d)).mul (Place2.coord3 _)).congr fun v hWitness => (hz c v hWitness).1
  have g2 := fun c d => (((a2 c).mul (a0 d)).add (((a1 c).mul (a1 d)).computable_nat_mul 2).mono).add ((a0 c).mul (a2 d))
  have a3 : ∀ c, Place2 (twistedBlock M) 9 (a c 3) := fun c =>
    ((Place2.sum2 _ fun d => ((((g2 _ _).mul (g1 _ _)).add ((g1 _ _).mul (g2 _ _))).computable_nat_mul _).computable_nat_mul (z c d)).mul (Place2.coord3 _)).congr
      fun v hWitness => (hz c v hWitness).2.1
  have hProductDef := fun c d => ((((a3 c).mul (a0 d)).add (((a2 c).mul (a1 d)).computable_nat_mul 3).mono).add
    (((a1 c).mul (a2 d)).computable_nat_mul 3).mono).add ((a0 c).mul (a3 d))
  have hRankDist : Place2 (twistedBlock M) 13 (a c 4) :=
    ((Place2.sum2 _ fun d => (((((hProductDef _ _).mul (g1 _ _)).add (((g2 _ _).mul (g2 _ _)).computable_nat_mul 2)).add
      ((g1 _ _).mul (hProductDef _ _))).computable_nat_mul _).computable_nat_mul (z c d)).mul (Place2.coord3 _)).congr fun v hWitness => (hz c v hWitness).2.2
  refine Place2.congr ?_ fun v hWitness => (hCoeffEq c k hk v hWitness).symm
  interval_cases k
  exacts [(a0 c).mono, (a1 c).mono, (a2 c).mono, (a3 c).mono, hRankDist.mono]

theorem quartic_relation_proof : GrowthStatementFromInputs := by
  intro profileMoment thetaDecomposition_holds theta_quartic_addition_holds auxInput5 g M hM c i j k l
  have hGeneralBound : ∀ (n m : ℕ) (z : Fin n → ℂ) (w : Fin n → sameValueAt g) (F : Point3 g → sameValueAt g → ℂ), m < 5 →
      (∀ v u, F v u = ∑ r, z r * hVanish13 M (w r) v m u) → Place2 (twistedBlock M) 90 fun v => InputCodeIndex M c (F v) v / zeroCharTheta M v :=
    fun n m z w F hm e => (Place2.sum2 Finset.univ fun r => (hermite_moment_growth profileMoment thetaDecomposition_holds theta_quartic_addition_holds auxInput5 hM (w r) c m hm).computable_nat_mul (z r)).congr fun v hWitness => by
      rw [funext (e v), (theta_moment_properties profileMoment M c).sum2 profileMoment (mem_analytic_domain_of_mem_level_set profileMoment hWitness) _ _ fun r => expGrowth_hermitePoly profileMoment (w r) v m, Finset.sum_div]
      simp only [mul_div_assoc]
  let e : Fin g → sameValueAt g := fun i => Pi.single i 1
  have hInvDotEq : ∀ v i u, u ⬝ᵥ (firstMomentMatrix M v)⁻¹ *ᵥ e i = hLt2 M v i u := fun v i u => by
    rw [dotProduct_mulVec]; simp [e, hLt2]
  have h1 : ∀ v i j, e i ⬝ᵥ logHeight2 M v *ᵥ e j = logHeight2 M v i j := fun v i j => by simp [e]
  refine ⟨hGeneralBound 2 2 ![1 / 4, -1 / 4] ![e i + e j, e i - e j] _ (by norm_num) fun v u => ?_,
    hGeneralBound 4 3 ![1 / 24, -1 / 24, -1 / 24, 1 / 24] ![e i + e j + e k, e i + e j - e k, e i - e j + e k, e i - e j - e k] _
      (by norm_num) fun v u => ?_,
    hGeneralBound 8 4 ![1 / 192, -1 / 192, -1 / 192, 1 / 192, -1 / 192, 1 / 192, 1 / 192, -1 / 192]
      ![e i + e j + e k + e l, e i + e j + e k - e l, e i + e j - e k + e l, e i + e j - e k - e l,
        e i - e j + e k + e l, e i - e j + e k - e l, e i - e j - e k + e l, e i - e j - e k - e l] _
      (by norm_num) fun v u => ?_⟩
  all_goals
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, cons_val_zero, cons_val_succ, hVanish13, hy3, quadEval, periodVector3, correctedCubicProduct, hScaleLe4, mulVec_add,
      mulVec_sub, dotProduct_add, dotProduct_sub, add_dotProduct, sub_dotProduct, hInvDotEq, h1, normalized_moment_matrix_symmetric M v i j, normalized_moment_matrix_symmetric M v i k,
      normalized_moment_matrix_symmetric M v i l, normalized_moment_matrix_symmetric M v j k, normalized_moment_matrix_symmetric M v j l, normalized_moment_matrix_symmetric M v k l]
    ring

end GrowthBounds.P
