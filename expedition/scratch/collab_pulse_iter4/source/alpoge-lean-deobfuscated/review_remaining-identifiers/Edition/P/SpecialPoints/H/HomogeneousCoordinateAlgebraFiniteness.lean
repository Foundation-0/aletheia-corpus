/- Reading edition
Proves finite-dimensionality and polynomial decomposition results for weighted homogeneous
function spaces, and assembles these into bounded theta-type coordinate systems with
controlled weights and dimensions.
-/

import P.SpecialPoints.P.ProductLinearFormsAndOrbitWords
import P.SpecialPoints.C.CoefficientPolynomialsAndBoundedWitnesses
import P.SpecialPoints.S.SmallPointActionBoundedness

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.ThetaCoordinateBounds.HomogeneousCoordinateAlgebra
open PureShimura2 PureShimura2.Datum2 PureShimuraBounds2.K MvPolynomial Matrix PureShimura2.W.Closure4 PureShimura2.ModelValuationsAndHeights.A PureShimura2.ModelValuationsAndHeights.K PureShimura2.SubdataAndModularForms.FieldPredicate2 PureShimura2.EntrywiseAnalyticAt.P
open W (Int IsNondegenerate2 domainComplexDimension)
open SubdataAndModularForms.IsFreeSeparatingTheta (mem_coefficientSpace_iff2)
variable {D : Datum2} {M w r j h Δ N δ : ℕ} {z : Vec2 D.n ℝ → Fin r → ℂ} {f : Vec2 D.n ℝ → ℂ} {β : Fin (domainComplexDimension D) → Vec2 D.n ℂ}
  {cd : Vec2 D.n ℝ → Fin (domainComplexDimension D) → ℂ}
theorem weight_zero_form_constant (hDistLe6 : ThetaBaseExistence) (m0 : 0 < M) (base_ad_cube_mul_vec : 3 ∣ M) (hf : D.IsAutomorphicForm M 0 f) : ∃ c, ∀ y ∈ D.X, f y = c := by
  obtain ⟨_, θ, _, b⟩ := hDistLe6 D M m0 base_ad_cube_mul_vec
  obtain ⟨k, -, hk⟩ := b.full
  obtain ⟨P, p, e⟩ := (hk 0 f).1 hf
  exact ⟨_, fun y m => by rw [e y m, totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 p.totalDegree_le), eval_C]⟩
theorem hMax2 {k : ℕ} (hDim10 : ∀ n (f : _ → Fin n → ℂ), (∀ i, D.IsAutomorphicForm M k (f · i)) → LinearIndependentCoords D f → n ≤ N) : ∃ n ≤ N, (∃ η : _ → Fin n → ℂ,
    (∀ i, D.IsAutomorphicForm M k (η · i)) ∧ LinearIndependentCoords D η) ∧ ∀ η : _ → Fin n → ℂ, (∀ i, D.IsAutomorphicForm M k (η · i)) → LinearIndependentCoords D η → ∀ f, D.IsAutomorphicForm M k f →
      ∃ c : Fin n → ℂ, ∀ y ∈ D.X, f y = ∑ i, c i * η y i := by
  classical
  let P := fun n => ∃ η : _ → Fin n → ℂ, (∀ i, D.IsAutomorphicForm M k (η · i)) ∧ LinearIndependentCoords D η
  refine ⟨_, Nat.findGreatest_le (P := P) N, Nat.findGreatest_spec (P := P) N.zero_le ⟨fun _ => 0, (·.elim0), linearIndependent_empty_type⟩,
    fun η a b f hf => ?_⟩
  obtain ⟨c, e⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ (v := fun i (y : D.X) => η y i) (x := fun y => f y)).1 (by_contra fun n => by
    have p : P (_ + 1) := ⟨fun y => Fin.cons (f y) (η y), fun i => by cases i using Fin.cases; exacts [hf, a _], by
      unfold LinearIndependentCoords
      convert LinearIndependent.finCons b n using 1
      funext i
      cases i using Fin.cases <;> rfl⟩
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (p.elim fun g u => hDim10 _ g u.1 u.2) p)
  exact ⟨c, fun y m => by simpa using (congrFun e ⟨y, m⟩).symm⟩
theorem SeparatingHomogeneousCoordinates.wt (S : SeparatingHomogeneousCoordinates D M w z) (hDistLe6 : ThetaBaseExistence) {n : ℕ} {η : _ → Fin n → ℂ} (h0 : 0 < h) (a : ∀ i, D.IsAutomorphicForm M (w * h) (η · i))
    (b : ∀ f, D.IsAutomorphicForm M (w * h) f → ∃ c : Fin n → ℂ, ∀ y ∈ D.X, f y = ∑ i, c i * η y i)
    (dec : ∀ j f, D.IsAutomorphicForm M (w * j) f → ∃ (m : ℕ) (d : Fin m → ℕ) (c : Fin m → MvPolynomial (Fin r) ℂ) (φ : Fin m → _ → ℂ),
      (∀ t, d t ≤ h ∧ (c t).IsHomogeneous (j - d t) ∧ D.IsAutomorphicForm M (w * d t) (φ t)) ∧ ∀ y ∈ D.X, f y = ∑ t, eval (z y) (c t) * φ t y) :
    HasLocalProductExpansion.LaurentPoly D M η (w * h) := by
  have p1 : ∀ f, D.IsAutomorphicForm M (w * h) f → ∃ P : MvPolynomial (Fin n) ℂ, P.IsHomogeneous 1 ∧ ∀ y ∈ D.X, f y = eval (η y) P := fun f hf =>
    (b f hf).elim fun c e => ⟨_, linearForm_isHomogeneous_one3 (fun p : Unit × _ => c p.2) (), fun y m => (e y m).trans (eval_linearForm2 (fun p : Unit × _ => c p.2) (η y) ()).symm⟩
  have k : ∀ d ≤ h, ∀ φ, D.IsAutomorphicForm M (w * d) φ → ∀ i (c : MvPolynomial (Fin r) ℂ), c.IsHomogeneous (h - d + h * i) →
      ∃ P : MvPolynomial (Fin n) ℂ, P.IsHomogeneous (i + 1) ∧ ∀ y ∈ D.X, eval (z y) c * φ y = eval (η y) P := fun d l φ q i => by
    induction i with
    | zero => exact fun c u => p1 _ (by simpa only [← mul_add, mul_zero, add_zero, Nat.sub_add_cancel l] using homogeneous_mul (S.ev u) q)
    | succ i ih =>
      intro c u
      rw [← mem_homogeneousSubmodule, mul_add_one, ← add_assoc, ← homogeneousSubmodule_one_pow, pow_add, homogeneousSubmodule_one_pow,
        homogeneousSubmodule_one_pow] at u
      refine Submodule.mul_induction_on (C := fun c => ∃ P : MvPolynomial (Fin n) ℂ, P.IsHomogeneous (i + 1 + 1) ∧
        ∀ y ∈ D.X, eval (z y) c * φ y = eval (η y) P) u (fun c u c' u' => ?_) fun c c' ⟨P, u, v⟩ ⟨P', u', v'⟩ =>
          ⟨_, u.add u', fun y m => by rw [map_add, add_mul, v y m, v' y m, map_add]⟩
      obtain ⟨⟨P, u, v⟩, P', u', v'⟩ := And.intro (ih c u) (p1 _ (S.ev u'))
      exact ⟨_, u.mul u', fun y m => by rw [map_mul, mul_right_comm, v y m, map_mul, ← v' y m]⟩
  refine ⟨Nat.mul_pos S.w0 h0, fun j f => ⟨fun hf => ?_, fun ⟨P, p, e⟩ => homogeneous_congr (homogeneous_eval_weighted (wt := 1) (by simpa using a) p) e⟩⟩
  obtain _ | j := j
  · exact (weight_zero_form_constant hDistLe6 S.m0 S.base_ad_cube_mul_vec hf).elim fun c e => ⟨C c, isHomogeneous_C _ c, fun y m => (e y m).trans (eval_C c).symm⟩
  obtain ⟨m, d, c, φ, e1, e2⟩ := dec _ f (mul_assoc w h _ ▸ hf)
  choose P u v using fun t => k _ (e1 t).1 _ (e1 t).2.2 j _ (by
    convert (e1 t).2.1 using 1
    have := (e1 t).1
    rw [mul_add_one]; omega)
  exact ⟨_, IsHomogeneous.sum Finset.univ P _ fun t _ => u t, fun y m => by simp only [e2 y m, v _ y m, map_sum]⟩
variable (c : complementDigitSum D β cd)
include c
theorem SeparatingHomogeneousCoordinates.exists_polynomial_simple_root (S : SeparatingHomogeneousCoordinates D M w z) {A₀ : Matrix (Fin (domainComplexDimension D + 1)) (Fin r) ℂ} (ind : IsNondegenerate2 D.X fun y => A₀ *ᵥ z y)
    (it : ∀ k f, D.IsAutomorphicForm M (w * k) f → Int D.X Set.univ k f fun y => A₀ *ᵥ z y) (hf : D.IsAutomorphicForm M (w * j) f)
    (dg : DegreeBound4 D.X (optionWeights j) (fun y o => o.elim (f y) (z y)) (domainComplexDimension D) Δ) : ∃ n ≤ Δ * (domainComplexDimension D + 1) ^ domainComplexDimension D, ∃ p : ℕ → MvPolynomial (Fin r) ℂ,
      (∀ i, (p i).IsHomogeneous ((n - i) * j)) ∧ ∀ y ∈ D.X, f y ^ n + ∑ i : Fin n, eval (z y) (p i) * f y ^ (i : ℕ) = 0 := by
  have hyPolar := S.hyPolar hf
  have := c.hermitianDomain2 hyPolar.coordForm
  let g : Fin (domainComplexDimension D + 1) → MvPolynomial (Option (Fin r)) ℂ := fun o => ∑ i, C (A₀ o i) * X (some i)
  have g1 : ∀ o, IsWeightedHomogeneous (optionWeights j) (g o) 1 := fun o => IsWeightedHomogeneous.sum _ _ _ fun i _ =>
    (isWeightedHomogeneous_C _ _).mul (isWeightedHomogeneous_X ℂ _ (some i))
  have g2 : (fun y o => eval (fun o : Option _ => o.elim (f y) (z y)) (g o)) = fun y => A₀ *ᵥ z y := by
    funext y o; simp [g, mulVec, dotProduct]
  obtain ⟨-, n, n1, H, normExponent, hHProp⟩ := squareZeroMap dg _ ((algebraicIndependent_iff2 g1).2 (g2 ▸ ind)) j (fun o => o.elim (X none) g)
    (fun o => by cases o; exacts [isWeightedHomogeneous_X ℂ _ none, g1 _]) fun T t s => gen T fun o =>
      mem_of_integral_homogeneous (a := 1) (k := optionWeights j o) g1 ((one_mul (optionWeights j o)).symm ▸ isWeightedHomogeneous_X ℂ _ o) (by
        rw [g2]; simpa only [eval_X] using it _ _ (hyPolar.coordForm o)) t s
  refine ⟨n, n1, fun i => aeval (L fun p => A₀ p.1 p.2) ((optionEquivLeft ℂ _ H).coeff i), fun i => aeval_linearForm_isHomogeneous _ (normExponent.co i), fun y m => ?_⟩
  have := (exists_coordinate_polynomial H _).trans ((eval_aeval13 _ _ H).symm.trans (cayley_eq_iff.1 ((hHProp H).2 dvd_rfl) (fun o : Option _ => o.elim (f y) (z y)) ⟨y, m, 1, by simp⟩))
  rw [toFamily2, Polynomial.eval_map, normExponent.mon.as_sum, normExponent.deg, show _ ∘ some = _ from congrFun g2 y, Finset.sum_range] at this
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_finset_sum, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow,
    Option.elim, eval_X] at this
  simp only [eval_aeval_linearForm]
  exact this
theorem cut2 {g : Vec2 D.n ℝ → ℂ} (a : D.IsHolomorphicAtIdentity f) (b : D.IsHolomorphicAtIdentity g) (n : ∃ y ∈ D.X, g y ≠ 0) (e : ∀ y ∈ D.X, g y ≠ 0 → f y = 0) : ∀ y ∈ D.X, f y = 0 := by
  exact (c.eq_zero_of_eventually_zero_convex a b fun y m => mul_eq_zero.2 (or_iff_not_imp_right.2 (e y m))).resolve_right fun k => n.elim fun y m => m.2 (k y m.1)
theorem SeparatingHomogeneousCoordinates.faithful_of_theta_system (S : SeparatingHomogeneousCoordinates D M w z) (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (hEntrywiseAnalytic : EntrywiseAnalyticAt.automorphicFormsClosure) (hDivMul5 : ModularFunctionBounds.HolomorphicDivision2) (hDistLe6 : ThetaBaseExistence) (f1 : ModularFunctionBounds.LinearProjectiveEmbedding) {F : ℕ → ℕ} (g : MonotoneWithAckermannLowerBound F) {B m : ℕ}
    (Q : BoundedFormData F D B) (hMLeB3 : M ≤ B) (m0 : 0 < m) (m1 : m ≤ B) (hWidthBound : w ≤ F^[4] B) (r1 : r ≤ F^[4] B) (va : Val F^[9] D B z) :
    ∃ (w r : ℕ) (η : _ → Fin r → ℂ), m ∣ w ∧ w + r ≤ hxPolar F B ∧ IndependentExpansion D M w η ∧ Val (hxPolar F) D B η := by
  classical
  have exists_model_with_given_periods := Q.sd.1
  have up : ∀ j B', B ≤ B' → B ≤ F^[j] B' := fun j B' b => b.trans (ground_iterate_mono_index g j.zero_le B')
  have : levelPowerOperator (scaleOfGrowthBound g exists_model_with_given_periods) w 4 := ⟨hWidthBound⟩
  have : levelPowerOperator (scaleOfGrowthBound g exists_model_with_given_periods) M 0 := ⟨hMLeB3⟩
  have : levelPowerOperator (scaleOfGrowthBound g exists_model_with_given_periods) m 0 := ⟨m1⟩
  have : levelPowerOperator (scaleOfGrowthBound g exists_model_with_given_periods) D.n 0 := ⟨Q.sd.2.1.1⟩
  have : levelPowerOperator (scaleOfGrowthBound g exists_model_with_given_periods) (domainComplexDimension D) 0 := ⟨ModularFunctionBounds.GradedRelations.dimension_le.trans Q.sd.2.1.1⟩
  have : levelPowerOperator (scaleOfGrowthBound g exists_model_with_given_periods) (F (F^[2] B)) 3 := ⟨le_rfl⟩
  have hMain := ModularFunctionBounds.GradedRelations.grading_rep (D := D) S.m0 S.base_ad_cube_mul_vec
  have hDim10 := fun k n (f : _ → Fin n → ℂ) (a : ∀ i, D.IsAutomorphicForm M k (f · i)) =>
    Q.dim _ (up 2 B le_rfl) _ k n f (subgroup_bound_mono hMain (le_affineLineGrading_of_le (scaleOfGrowthBound g exists_model_with_given_periods) _ 2)) fun i => mem_coefficientSpace_iff2.2 (a i)
  have dg : ∀ (σ : Type) wt (u : _ → σ → ℂ), (∀ o, D.IsAutomorphicForm M (w * wt o) (u · o)) → DegreeBound4 D.X wt u (domainComplexDimension D) (F (F^[2] B) * w ^ domainComplexDimension D) :=
    fun σ wt u a j n P p q => (hDim10 _ n (fun y i => eval (u y) (P i)) (fun i => homogeneous_eval_weighted a (p i)) q).trans (by
      rw [mul_assoc, ← mul_pow, mul_add_one]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_left S.w0 _) _))
  obtain ⟨A₀, ind, it⟩ := f1 D M w r z S.m0 S.base_ad_cube_mul_vec S.w0 S.coordForm S.rowSchedule
  replace it := fun k f (a : D.IsAutomorphicForm M (w * k) f) => it _ _ k f hMain (mem_coefficientSpace_iff2.2 a)
  obtain ⟨δ, 𝒟, hDivisor, d1, d0, nm⟩ := IsPlaneNorm.homog_integral_closure_bound _ _ _ _ D.X z (fun j j' P P' a b e => c.eq_zero_of_eventually_zero_convex (S.ev a).1.1 (S.ev b).1.1 fun y m =>
    (map_mul _ _ _).symm.trans (e y m)) (dg _ 1 z (by simpa using S.coordForm)) ⟨A₀, ind⟩
  have eq := fun j f (a : D.IsAutomorphicForm M (w * j) f) => S.exists_polynomial_simple_root c ind it a (dg _ _ _ (S.hyPolar a).coordForm)
  have hScaleFirst : levelPowerOperator (scaleOfGrowthBound g exists_model_with_given_periods) (F (F^[2] B) * w ^ domainComplexDimension D * (domainComplexDimension D + 1) ^ domainComplexDimension D) 7 := ⟨le_affineLineGrading_of_le _ _ 7⟩
  beta_reduce at nm
  generalize F (F^[2] B) * w ^ domainComplexDimension D * (domainComplexDimension D + 1) ^ domainComplexDimension D = n₀ at hScaleFirst eq nm hDivisor
  have hScaleIter : levelPowerOperator (scaleOfGrowthBound g exists_model_with_given_periods) ((ack 5)^[8] (n₀ + domainComplexDimension D + 16)) 10 := ⟨((ack_mono_right 6).le_iterate_of_le (fun y => ack_mono_left y
    (by omega : 5 ≤ 6)) 8 _).trans ((ack_iterate_mono_index2 (by omega : 8 ≤ 9) _).trans ((g.le _).trans ((g.mono (le_affineLineGrading_of_le (scaleOfGrowthBound g exists_model_with_given_periods) _ 9)).trans ((scaleOfGrowthBound g exists_model_with_given_periods).succ_of_scale_by_q 9).ge)))⟩
  generalize (ack 5)^[8] (n₀ + domainComplexDimension D + 16) = N₀ at hScaleIter nm
  obtain ⟨h, hh⟩ : ∃ h, h = m * (N₀ + 1) := ⟨_, rfl⟩
  have h1 : N₀ < h := hh ▸ Nat.le_mul_of_pos_left _ m0
  have : levelPowerOperator (scaleOfGrowthBound g exists_model_with_given_periods) h 12 := ⟨hh ▸ le_affineLineGrading_of_le _ _ 12⟩
  have dec : ∀ j f, D.IsAutomorphicForm M (w * j) f → (∃ (m : ℕ) (d : Fin m → ℕ) (c : Fin m → MvPolynomial (Fin r) ℂ) (φ : Fin m → _ → ℂ),
      (∀ t, d t ≤ h ∧ (c t).IsHomogeneous (j - d t) ∧ D.IsAutomorphicForm M (w * d t) (φ t)) ∧ ∀ y ∈ D.X, f y = ∑ t, eval (z y) (c t) * φ t y) ∧
      ∃ R : MvPolynomial (Fin r) ℂ, R.IsHomogeneous (δ + j) ∧ ∀ y ∈ D.X, eval (z y) R = f y * eval (z y) 𝒟 := fun j f a => by
    obtain ⟨i, P, P', p1, p2, hPEq, hPRest⟩ := S.form_homogeneous_quotient c hDistLe6 (fun k f a => integral_of_linear_coordinates (it k f a)) a
    obtain ⟨m, d, e, R, e1, e2⟩ := nm j f i P P' (integral_of_linear_coordinates (it j f a)) p1 p2 hPEq hPRest
    choose φ e3 eventually_chart_bound using fun t => S.exists_quotient_of_integral c cn hEntrywiseAnalytic hDivMul5 (e1 t).2.2.2.1 d1 d0 (e1 t).2.2.2.2
    have hHoloDiff : D.IsHolomorphicAtIdentity fun y => f y - ∑ t, eval (z y) (e t) * φ t y := (holomorphicAtIdentitySubalgebra D).sub_mem a.1.1
      (adjustedPlaceLogSum _ fun t => (homogeneous_mul (S.ev (e1 t).2.2.1) (e3 t)).1).1
    have hEq := fun y m => sub_eq_zero.1 (cut2 c hHoloDiff (S.ev d1).1.1 d0 (fun y m n => (mul_eq_zero.1 (cut2 c ((holomorphicAtIdentitySubalgebra D).mul_mem hHoloDiff (S.ev d1).1.1)
      (S.ev p2).1.1 hPEq (fun y m n => by
        simp only [Pi.mul_apply, sub_mul, e2 y m n, Finset.sum_mul, eventually_chart_bound _ y m, mul_assoc, sub_self]) y m)).resolve_right n) y m)
    refine ⟨⟨m, d, e, φ, fun t => ⟨(e1 t).1.trans h1.le, (e1 t).2.2.1, e3 t⟩, hEq⟩, ∑ t, e t * R t, IsHomogeneous.sum _ _ _ fun t _ => ?_,
      fun y m => by simp only [map_sum, map_mul, hEq y m, Finset.sum_mul, eventually_chart_bound _ y m, mul_assoc]⟩
    convert (e1 t).2.2.1.mul (e1 t).2.2.2.1 using 1
    have := (e1 t).2.1
    omega
  obtain ⟨r₀, r2, ⟨hRZero, a1, a2⟩, sp⟩ := hMax2 (hDim10 (w * h))
  have : levelPowerOperator (scaleOfGrowthBound g exists_model_with_given_periods) r₀ 16 := ⟨r2.trans (le_affineLineGrading_of_le _ _ 16)⟩
  choose n n1 p p1 p2 using fun t => eq h _ (a1 t)
  choose R hSizeBound8 hVolumeBound using fun t => (dec h _ (a1 t)).2
  obtain ⟨N, hN⟩ : ∃ N, N = (n₀ + h + 1) * (n₀ + 1) := ⟨_, rfl⟩
  have : levelPowerOperator (scaleOfGrowthBound g exists_model_with_given_periods) N 15 := ⟨hN ▸ le_affineLineGrading_of_le _ _ 15⟩
  have hNLt : ∀ t, (δ + h) * n t + (δ + h) + n t < N := fun t => by
    nlinarith [Nat.mul_le_mul (Nat.add_le_add_right hDivisor h) (n1 t), n1 t]
  have N2 : δ + h < N := by nlinarith [Nat.zero_le ((n₀ + h + 1) * n₀)]
  have l : ∀ t, n t ≤ N := fun t => by have := hNLt t; omega
  obtain ⟨u₁, u1⟩ := exists_coeffs_of_isHomogeneous (N := N) d1 (by omega)
  choose secondSeq hLeMul3 using fun t => exists_coeffs_of_isHomogeneous (hSizeBound8 t) N2
  choose u₃ hMemCover2 using fun t (i : Fin N) => exists_coeffs_of_isHomogeneous (N := N) (p1 t i) (by
    nlinarith [hNLt t, Nat.mul_le_mul_right h (Nat.sub_le (n t) i), Nat.zero_le (δ * n t)])
  choose s s0 s1 using fun y : {y // fiberTranslationCentralizer D (F (F^[16] B)) y} => (va _ ((up 16 B le_rfl).trans (le_apply_of_ground_relation g _)) y y.2).2
  have hHomIff : ∀ j ≤ N, ∀ P : MvPolynomial (Fin r) ℂ, P.IsHomogeneous j → ((∀ y : D.X, eval (z y) P = 0) ↔ ∀ y, eval (s y • z y) P = 0) :=
    fun j l P a => ⟨fun e y => by rw [eval_smul_of_isHomogeneous11 a, e ⟨y, y.2.1.1⟩, mul_zero], fun e y => Q.growthBound_scale _ (up 16 B le_rfl) _ _
      ((Nat.mul_le_mul_left w l).trans (le_affineLineGrading_of_le (scaleOfGrowthBound g exists_model_with_given_periods) _ 16)) _ (subgroup_bound_mono hMain (le_affineLineGrading_of_le (scaleOfGrowthBound g exists_model_with_given_periods) _ 16)) (mem_coefficientSpace_iff2.2 (S.ev a)) (fun y m =>
        (mul_eq_zero.1 ((eval_smul_of_isHomogeneous11 a _ _).symm.trans (e ⟨y, m⟩))).resolve_left (pow_ne_zero _ (s0 _))) y y.2⟩
  have t1 := fun t => (le_of_add_le_left (le_of_add_le_left (hNLt t).le))
  obtain ⟨⟨v₁, v₂, v₃⟩, v1, v2⟩ := (gammaLower.translateWitt (l := l) (x := fun y : D.X => z y) (p := (u₁, secondSeq, u₃)) ⟨fun e => d0.elim fun y m => m.2 (u1 ▸ e ⟨y, m.1⟩),
    fun a e => funext (Fintype.linearIndependent_iff.1 a2 a (funext fun y => by
      simpa using cut2 c (homogeneous_sum2 Finset.univ fun t _ => homogeneous_const_mul (a t) (a1 t)).1.1 (S.ev d1).1.1 d0 (fun y m n => mul_right_cancel₀ n (by
        simpa only [hLeMul3, hVolumeBound _ y m, Finset.sum_mul, mul_assoc, zero_mul] using e ⟨y, m⟩)) y y.2)), fun t y => by
      rw [← zero_mul (eval (z y) 𝒟 ^ n t), ← p2 t y y.2, add_mul, Finset.sum_mul]
      simp only [u1, hLeMul3, hVolumeBound _ _ y.2, mul_pow]
      refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
      rw [show smooth_hypersurfaces_result ((n t - i) * h) _ = p t i from hMemCover2 t (i.castLE (l t)), ← pow_mul_pow_sub (eval (z y) 𝒟) i.2.le]
      ring⟩ t1 N2.le hHomIff).output (R := F^[26] B) ((scaleOfGrowthBound g exists_model_with_given_periods).exists_model_with_given_periods 26) ((Fintype.card_fin r).le.trans (r1.trans (ground_iterate_mono_index g (by omega) B)))
    (le_affineLineGrading_of_le (scaleOfGrowthBound g exists_model_with_given_periods) _ 26) (le_affineLineGrading_of_le (scaleOfGrowthBound g exists_model_with_given_periods) _ 26) fun y i => s1 y i.1
  obtain ⟨v3, hInitialBound, hValBound⟩ := v1.translateWitt (x' := fun y : D.X => z y) t1 N2.le fun j l P a => (hHomIff j l P a).symm
  replace v3 : ∃ y ∈ D.X, eval (z y) (smooth_hypersurfaces_result δ v₁) ≠ 0 := by simpa using v3
  have v6 : ∀ t, ∀ y ∈ D.X, ∀ τ, eval (z y) (smooth_hypersurfaces_result δ v₁) ≠ 0 → eval (z y) (smooth_hypersurfaces_result (δ + h) (v₂ t)) = τ * eval (z y) (smooth_hypersurfaces_result δ v₁) →
      τ ^ n t + ∑ i : Fin (n t), eval (z y) (smooth_hypersurfaces_result ((n t - i) * h) (v₃ t (i.castLE (l t)))) * τ ^ (i : ℕ) = 0 := fun t y m τ a e => by
    refine mul_right_cancel₀ (pow_ne_zero (n t) a) ?_
    rw [zero_mul, ← hValBound t ⟨y, m⟩, add_mul, Finset.sum_mul]
    simp only [e, mul_pow]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [← pow_mul_pow_sub (eval (z y) (smooth_hypersurfaces_result δ v₁)) i.2.le]
    ring
  choose η b1 b2 using fun t => S.exists_quotient_of_integral c cn hEntrywiseAnalytic hDivMul5 (homogenize_isHomogeneous9 _ (v₂ t)) (homogenize_isHomogeneous9 _ v₁) v3 (integral_of_monic_relation (fun i => homogenize_isHomogeneous9 _ _) fun y m =>
    v6 t y m.1 _ m.2 (div_mul_cancel₀ _ m.2).symm)
  have hLinIndep : LinearIndependentCoords D fun y t => η t y := Fintype.linearIndependent_iff.2 fun a e => congrFun (hInitialBound a fun y => by
    simpa [b2 _ _ y.2, ← mul_assoc, ← Finset.sum_mul] using Or.inl (by simpa using congrFun e y))
  have hSp := sp _ b1 hLinIndep
  refine ⟨w * h, r₀, fun y t => η t y, (hh ▸ dvd_mul_right m _ : m ∣ h).mul_left w, le_affineLineGrading_of_le (scaleOfGrowthBound g exists_model_with_given_periods) _ 99,
    ⟨hLinIndep, S.wt hDistLe6 (by omega) b1 hSp fun j f a => (dec j f a).1⟩, fun B' b y k => ?_⟩
  obtain ⟨z0, σ, hSigma, σ1⟩ := va B' b y k
  obtain ⟨i, hi⟩ := Function.ne_iff.1 z0
  obtain ⟨a, e⟩ := hSp _ (mul_comm h w ▸ homogeneous_pow3 (S.coordForm i) h)
  have normExponent : ∀ x j, x ≤ F^[j] B → j ≤ 33 → x ≤ F^[33] B' := fun x j a l => a.trans ((ground_iterate_monotone g j b).trans (ground_iterate_mono_index g l B'))
  refine ⟨fun o => pow_ne_zero h hi (by simp [e y k.1.1, show ∀ t, η t y = 0 from congrFun o]), σ ^ h, pow_ne_zero h hSigma, fun t =>
    weight_mono4 (exists_root_of_pow_eq (c := fun i : Fin (n t) => v₃ t (i.castLE (l t))) (x := σ • z y) (e := fun i => (n t - i) * h) (le_trans exists_model_with_given_periods (up 33 B' b))
      ((Fintype.card_fin r).le.trans (normExponent _ 4 r1 (by omega))) (normExponent _ 15 (le_affineLineGrading_of_le (scaleOfGrowthBound g exists_model_with_given_periods) _ 15) (by omega))
      ((l t).trans (normExponent _ 15 (le_affineLineGrading_of_le (scaleOfGrowthBound g exists_model_with_given_periods) _ 15) (by omega))) (fun q => weight_mono4 (v2 (.inr (.inr (t, q.1.castLE (l t), q.2))))
        (normExponent _ 33 ((ack_le_iterate2 g 7 _).trans (Function.iterate_add_apply F 7 26 B).ge) le_rfl)) (fun q => weight_mono4 (σ1 q.1) (ground_iterate_mono_index g (by omega) B')) ?_)
      ((ack_le_iterate2 g 3 _).trans ((Function.iterate_add_apply F 3 33 B').ge.trans (ground_iterate_mono_index g (by omega) B')))⟩
  rw [← mul_zero ((σ ^ h) ^ n t), ← cut2 c ((holomorphicAtIdentitySubalgebra D).add_mem (homogeneous_pow3 (b1 t) (n t)).1.1 (adjustedPlaceLogSum _ fun i => (homogeneous_mul (S.ev (homogenize_isHomogeneous9 _ _))
    (homogeneous_pow3 (b1 t) _)).1).1) (S.ev (homogenize_isHomogeneous9 δ v₁)).1.1 v3 (fun y m a => v6 t y m _ a (b2 t y m)) y k.1.1, Pi.add_apply, mul_add,
    Finset.mul_sum, mul_pow]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [eval_smul_of_isHomogeneous11 (homogenize_isHomogeneous9 _ _), mul_comm _ h, pow_mul, ← pow_sub_mul_pow (σ ^ h) i.2.le]
  ring
omit c in
theorem pull (hDistLe6 : ThetaBaseExistence) (monoElt : ModelValuationsAndHeights.ModelChartReductionBridge) (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (hEntrywiseAnalytic : EntrywiseAnalyticAt.automorphicFormsClosure) (hDivMul5 : ModularFunctionBounds.HolomorphicDivision2) (f1 : ModularFunctionBounds.LinearProjectiveEmbedding) (complexDimension2 : HeightDominationExtension) (isAlgebraic_of_galois_equivariant : ArithmeticActionHeightBound)
    {F : ℕ → ℕ} (g : MonotoneWithAckermannLowerBound F) : FaithfulEmbeddingsFromColumns F := by
  intro D R Q s B b M m v m0 m1
  obtain ⟨β, hβ⟩ := (monoElt D).1
  obtain ⟨cd, c⟩ := ModelValuationsAndHeights.K.ex monoElt hβ
  obtain ⟨Γ, l, k, r, u, S⟩ := s B b M v
  obtain ⟨w, r, z, S, hWidthBound, r1, va⟩ := exists_bounded_projective_coordinates cn hEntrywiseAnalytic complexDimension2 isAlgebraic_of_galois_equivariant g (isBoundedDatum_mono3 Q.sd b) v (Q.gen B b M v) l S
  exact S.faithful_of_theta_system c cn hEntrywiseAnalytic hDivMul5 hDistLe6 f1 g (Q.mono (fun _ => le_rfl) b) v.2.2 m0 m1 hWidthBound r1 va
omit c in
theorem isAlgebraic_of_galois_equivariant (lv : PureShimura2.F.CanonicalHeights2) (overflow_le_bucket_capacity : PureShimura2.F.SpecialLieStructure) (map_arithmeticAction2 : PureShimura2.F.LieDomainTransportByIsomorphism) (frameworkInput : PureShimura2.F.SpecialPointCountabilityAndDensity) : ArithmeticActionHeightBound := by
  exact fun _ _ _ _ _ => Morphism3.small_point_action_bounded lv overflow_le_bucket_capacity map_arithmeticAction2 frameworkInput

end PureShimuraBounds2.ThetaCoordinateBounds.HomogeneousCoordinateAlgebra
