/- Reading edition
Bounds congruence levels and shows forms vanishing on small points vanish everywhere, then
combines this with Laurent data to obtain scaled homogeneous expansions of finite families
of forms.
-/

import P.SpecialPoints.P.ProportionalAutomorphicFamilies
import P.SpecialPoints.M.MonotonicityOfTorsionValueBounds
import P.SpecialPoints.D.DoubleAckermannScaleAndPolynomialBounds

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
namespace PureShimuraBounds2.ThetaCoordinateBounds.Morphism3
open PureShimura2 PureShimuraBounds2.K Matrix MvPolynomial
open SubdataAndModularForms.J (mem_coeff_space_inf_level grading_rep)
variable {D : Datum2} {κ : Type} [Fintype κ] {F : ℕ → ℕ} {M w r j k R B Z : ℕ} (lv : PureShimura2.F.CanonicalHeights2) (hDistLe6 : ThetaBaseExistence) (it : HasLocalProductExpansion.AlgebraicRelationProperty) (ho : HasLocalProductExpansion.HolomorphicFunctionAxioms)

theorem FirstAuxIndex (g : MonotoneWithAckermannLowerBound F) (h : k ≤ A 1 B) : k ≤ F B := h.trans ((ack_iterate_mono_index2 (by omega) B).trans (g.le B))
theorem finiteIndex (g : MonotoneWithAckermannLowerBound F) (s : isBoundedDatum D B) (m : logT M B) : M ^ D.n ^ 2 ≤ F B :=
  have : levelPowerOperator (hFrame7 s.1) M 0 := ⟨m.2.2⟩
  have : levelPowerOperator (hFrame7 s.1) D.n 0 := ⟨s.2.1.1⟩
  FirstAuxIndex g (le_ack_six_of_scale_bound s.1 _)
include lv
theorem growthBound_scale (g : MonotoneWithAckermannLowerBound F) (q : BoundedFormData F D R) (b : R ≤ B) (m : logT M B) (l : k ≤ F B) {u} (h : D.IsAutomorphicForm M k u) :
    (∀ y, fiberTranslationCentralizer D (F (F B)) y → u y = 0) → ∀ y ∈ D.X, u y = 0 :=
  q.growthBound_scale (F B) (b.trans (le_apply_of_ground_relation g B)) _ k l u (subgroup_bound_mono (grading_rep lv m.1) (finiteIndex g (isBoundedDatum_mono3 q.sd b) m)) (mem_coeff_space_inf_level h)
include hDistLe6 it ho
theorem vanishing_of_bounds {η : Vec2 D.n ℝ → Fin r → ℂ} {f : Vec2 D.n ℝ → κ → ℂ} {𝒞 : Vec2 D.n ℝ → Prop} (p : 0 < M) (z : ScaleAtLeast65536 Z)
    (l : r ≤ Z ∧ j ≤ Z ∧ Fintype.card κ ≤ Z) (W : HasLocalProductExpansion.LaurentPoly D M η w) (m : ∀ i, D.IsAutomorphicForm M (w * j) (f · i)) (d : Db D (w * j) f)
    (s : ∀ k ≤ w * j + w * j, ∀ u, D.IsAutomorphicForm M k u → (∀ y, 𝒞 y → u y = 0) → ∀ y ∈ D.X, u y = 0)
    (v : ∀ y, 𝒞 y → y ∈ D.X ∧ HasBoundedProjectiveCoords Z (η y) ∧ HasBoundedProjectiveCoords Z (f y)) : HasScaledHomogeneousExpansion D (flagWeightsSatisfy (A 4 Z)) j η f := by
  classical
  obtain ⟨y₀, c₀⟩ : ∃ y, 𝒞 y := by_contra fun n => one_ne_zero (s 0 (Nat.zero_le _) (fun _ => 1) ⟨HasLocalProductExpansion.const_mem_holomorphic_growth 1, fun _ _ _ _ => by simp⟩
    (fun y c => absurd ⟨y, c⟩ n) _ (mem_connectedComponentIn D.mem))
  obtain ⟨i₀, n₀⟩ := Function.ne_iff.1 (v y₀ c₀).2.2.1
  choose σ liftHom9 σ1 using fun y : {y // 𝒞 y} => (v y y.2).2.1.2
  choose τ tauPoint hNoExcess using fun y : {y // 𝒞 y} => (v y y.2).2.2.2
  choose P hMulBound6 BinaryPolynomial2 using fun i => (W.2 j _).1 (m i)
  obtain ⟨x, hx⟩ : ∃ x : {y // 𝒞 y} → Fin r → ℂ, ∀ y, x y = fun i => σ y * η y i := ⟨_, fun _ => rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : {y // 𝒞 y} → κ → ℂ, ∀ y i, u y i = τ y * f y i := ⟨_, fun _ _ => rfl⟩
  have : levelPowerOperator (hFrame7 z) r 0 := ⟨l.1⟩
  have : levelPowerOperator (hFrame7 z) j 0 := ⟨l.2.1⟩
  have : levelPowerOperator (hFrame7 z) (Fintype.card κ) 0 := ⟨l.2.2⟩
  have : ∀ y, smallCols ℂ (hFrame7 z) (x y) 0 := fun y => ⟨fun i => by rw [hx]; exact σ1 y i.1⟩
  have : ∀ y i, smallCols ℂ (hFrame7 z) (u y i) 0 := fun y i => ⟨fun _ => by rw [hu]; exact hNoExcess y i⟩
  have hSolvable : coeffBound2 (A 1 Z) fun c : Unit × (κ → polynomialGrowthLiftSubring (Fin r) j → ℂ) =>
      (∀ i (μ : {μ : polynomialGrowthLiftSubring (Fin r) j // Finsupp.weight 1 (normExponent μ) ≠ j}), c.2 i μ.1 = 0) ∧
      (∀ y i i', eval (x y) (normalize_permutation_endpoints (c.2 i)) * u y i' = eval (x y) (normalize_permutation_endpoints (c.2 i')) * u y i) ∧ eval (x ⟨y₀, c₀⟩) (normalize_permutation_endpoints (c.2 i₀)) ≠ 0 := predicate_bound_ack_six z
  have cc : lexKey ℂ (κ → polynomialGrowthLiftSubring (Fin r) j → ℂ) ≤ A 1 Z := le_ack_six_of_scale_bound z _
  have e0 : ∀ y i, eval (x y) (normalize_permutation_endpoints fun μ : polynomialGrowthLiftSubring (Fin r) j => (P i).coeff (normExponent μ)) = σ y ^ j * f y i := fun y i => by
    rw [polynomial_of_coeffs_eq_self2 (hMulBound6 i).totalDegree_le, hx, hom (hMulBound6 i), ← BinaryPolynomial2 i y (v y y.2).1]
  obtain ⟨c, ⟨c1, c2, hc3⟩, hcSpec⟩ := (everyAtom.complex_fiber_witnesses Unit _ (A 1 Z) ((hcLe3 z).exists_model_with_given_periods 1) (Nat.zero_le _) cc _ hSolvable () () (fun i μ => (P i).coeff (normExponent μ))
    ⟨fun i μ => by_contra fun n => μ.2 (hMulBound6 i n), fun y i i' => by simp only [e0, hu]; ring,
      (e0 _ _).trans_ne (mul_ne_zero (pow_ne_zero _ (liftHom9 _)) n₀)⟩).1
  rw [ack_iterate_comp] at hcSpec
  have al : hasBoundedCoords ℂ (A 1 (A 3 Z)) c := everyAtom.coordinate_height_transfer.1 Unit _ _ ((hcLe3 z).exists_model_with_given_periods 3) (Nat.zero_le _) (cc.trans (ack_iterate_mono_index2 (by omega) Z)) _ _ (·.elim) hcSpec
  rw [ack_iterate_comp] at al
  have hm : ∀ i, (normalize_permutation_endpoints (c i)).IsHomogeneous j := fun i μ n => by
    obtain ⟨μ, rfl⟩ : μ ∈ Set.range normExponent := by_contra fun q => n (coeff_zero_outside_exponent_range _ q)
    exact by_contra fun q => n ((coeff_polynomial_of_coeffs _ _).trans (c1 i ⟨μ, q⟩))
  have fa := fun i => (W.2 j fun y => eval (η y) (normalize_permutation_endpoints (c i))).2 ⟨_, hm i, fun _ _ => rfl⟩
  obtain ⟨t, ht⟩ := proportional_of_cross_products_eq2 lv hDistLe6 it ho (a := fun y i => eval (η y) (normalize_permutation_endpoints (c i))) (grading_rep lv p) (fun i => ⟨mem_coeff_space_inf_level (fa i), mem_coeff_space_inf_level (m i)⟩) d
    fun y q i i' => sub_eq_zero.1 (s _ le_rfl (fun y => eval (η y) (normalize_permutation_endpoints (c i)) * f y i' - eval (η y) (normalize_permutation_endpoints (c i')) * f y i)
      ⟨(HasLocalProductExpansion.hFinMod D).sub_mem ((HasLocalProductExpansion.hFinMod D).mul_mem (fa i).1 (m i').1) ((HasLocalProductExpansion.hFinMod D).mul_mem (fa i').1 (m i).1), fun γ g y q =>
        (congrArg₂ (· - ·) (congrArg₂ (· * ·) ((fa i).2 γ g y q) ((m i').2 γ g y q))
          (congrArg₂ (· * ·) ((fa i').2 γ g y q) ((m i).2 γ g y q))).trans (by ring)⟩ (fun y e => by
        have := c2 ⟨y, e⟩ i i'
        simp only [hx, hom (hm _), hu] at this
        exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero j (liftHom9 ⟨y, e⟩)) (tauPoint ⟨y, e⟩)) (by linear_combination this)) y q)
  have t0 : t ≠ 0 := fun e => hc3 (by
    simp only [hx, hom (hm _)]
    exact mul_eq_zero_of_right _ ((congrFun (ht y₀ (v y₀ c₀).1) i₀).trans (mul_eq_zero_of_left e _)))
  exact ⟨t⁻¹, fun i => normalize_permutation_endpoints (c i), inv_ne_zero t0, fun i => ⟨hm i, (polynomial_bound_of_coeff_bounds (fun μ => al (i, μ, ())) ((le_ack_six_of_scale_bound z _).trans (ack_iterate_mono_index2 (by omega) Z))).2,
    fun y q => (eq_inv_mul_iff_mul_eq₀ t0).2 (congrFun (ht y q) i).symm⟩⟩
theorem kernel_test_holds (g : MonotoneWithAckermannLowerBound F) : FiniteFamilyFormExpansion F := fun D R q B b M w r η j κ _ f m l u v hv d v' => by
  have z : ScaleAtLeast65536 B := le_trans q.sd.1 b
  have a : B ≤ F (F B) := (le_apply_of_ground_relation g _).trans (le_apply_of_ground_relation g _)
  have a' := a.trans (le_apply_of_ground_relation g _)
  have : levelPowerOperator (hFrame7 z) w 0 := ⟨le_trans (by omega) l⟩
  have : levelPowerOperator (hFrame7 z) j 0 := ⟨le_trans (by omega) l⟩
  exact (vanishing_of_bounds lv hDistLe6 it ho m.1 (le_trans z a') (by omega) u.2 hv d (fun k e _ => growthBound_scale lv g q b m (e.trans (FirstAuxIndex g (le_ack_six_of_scale_bound z _))))
    fun y c => ⟨c.1.1, v _ a y c, v' _ a y c⟩).mono fun _ h =>
      weight_mono4 h (((ack_iterate_mono_index2 (by omega) _).trans (g.le _)).trans (ground_iterate_mono_index g (j := 4) (k := 9) (by omega) B))

end PureShimuraBounds2.ThetaCoordinateBounds.Morphism3
