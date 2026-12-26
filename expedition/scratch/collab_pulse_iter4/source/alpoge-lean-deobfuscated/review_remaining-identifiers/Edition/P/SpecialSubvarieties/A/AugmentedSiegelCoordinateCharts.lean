/- Reading edition
Constructs a bijective real parametrization of the auxiliary complex region and combines
exponential identities with degree estimates to obtain bounded charts for augmented Siegel
coordinates.
-/

import P.SpecialSubvarieties.R.ReducedSiegelBoxGenerators
import P.SpecialSubvarieties.A.AlgebraicReparametrizationOfCharts
import P.SpecialPoints.E.ExponentialCoordinateExtension

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds.Proof3
open ZilberPink3 ZilberPink3.C Siegel2 GrowthBounds GrowthBounds.P GrowthBounds.GraphParametrization Matrix Complex Finset
open ZilberPink3.C.EffectiveThetaRepresentationBound hiding isReducedSiegelMatrix_rescale composed_coordinate_bound_le_ack
open Siegel2.AnalyticUniformization (Point3 archimedeanSum sym upperTriangularCoords)
open MixedShimura2 (siegelBlockMatrices tau2)
open PfaffianCounting (hasGraphSizeBound HasBoundedPartials pull W)
open PureShimuraBounds2.HeightSizeComparisons (V)
open scoped ContDiff
variable {g r a : ℕ}

def paramMap (u : Fin a ⊕ Fin a → ℝ) : V a := fun j => ⟨shiftedCentralBlock (u (.inl j)), ad_period_on_grade_two (u (.inr j)) - 7 / 12⟩
theorem chart_mem_region (u : Fin a ⊕ Fin a → ℝ) : paramMap u ∈ PureShimuraBounds2.HeightSizeComparisons.BoundedWittIndex a := fun j => ⟨abs_sigmoid_lt_one _, by
  show _ < ad_period_on_grade_two _ - 7 / 12; linarith [one_third_lt_shiftedExp (u (.inr j))]⟩
theorem surjective_paramMap {w : V a} (h : w ∈ PureShimuraBounds2.HeightSizeComparisons.BoundedWittIndex a) : ∃ u, paramMap u = w := by
  choose x hx using fun j => exists_scaled_sigmoid_eq (h j).1
  refine ⟨Sum.elim x fun j => Real.sinh (Real.log ((w j).im + 1 / 4)), funext fun j => Complex.ext ((one_mul _).symm.trans (hx j)) ?_⟩
  show ad_period_on_grade_two (Real.sinh _) - 7 / 12 = _
  rw [shiftedExp_eq_exp_arsinh, Real.arsinh_sinh, Real.exp_log (by linarith [(h j).2])]
  ring
theorem chart_injective2 {u v : Fin a ⊕ Fin a → ℝ} (h : paramMap u = paramMap v) : u = v := funext fun l => by
  rcases l with j | j
  · exact sigmoid_injective (congrArg re (congrFun h j))
  · have e : ad_period_on_grade_two (u (.inr j)) - 7 / 12 = ad_period_on_grade_two (v (.inr j)) - 7 / 12 := congrArg im (congrFun h j)
    rw [shiftedExp_eq_exp_arsinh, shiftedExp_eq_exp_arsinh] at e
    exact Real.arsinh_injective (Real.exp_injective (by linarith))

theorem inv_sqrt_one_add_sq_mem {J : Type} [Fintype J] (l : J) : (fun x : J → ℝ => (√(1 + x l * x l))⁻¹) ∈ inverseSqrtGenerators J :=
  List.mem_map.2 ⟨l, mem_toList.2 (mem_univ l), rfl⟩
theorem degree_bound_reindex_inv_sqrt {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] (e : I → J) {D : ℕ} {f : ComplexFunction I} (h : ComplexDegreeBound (inverseSqrtGenerators I) D f) :
    ComplexDegreeBound (inverseSqrtGenerators J) D fun x => f (x ∘ e) := by
  have p := (PfaffianCounting.A.function_span_algebra.1 I (inverseSqrtGenerators I) 0 D).2.2.1 J e
  have s : ∀ u ∈ (inverseSqrtGenerators I).map (pull e), u ∈ inverseSqrtGenerators J := fun u hu => by
    obtain ⟨_, h1, rfl⟩ := List.mem_map.1 hu
    obtain ⟨l, -, rfl⟩ := List.mem_map.1 h1
    exact inv_sqrt_one_add_sq_mem (e l)
  exact ⟨PfaffianCounting.A.sub2 s (p _ h.1), PfaffianCounting.A.sub2 s (p _ h.2)⟩
theorem inverse_sqrt_generators_cont_diff {J : Type} [Fintype J] : ∀ f ∈ inverseSqrtGenerators J, ContDiff ℝ ω f := fun f hf => by
  obtain ⟨l, -, rfl⟩ := List.mem_map.1 hf
  exact (ContDiff.sqrt (by fun_prop) fun x => (one_add_mul_self_pos _).ne').inv fun x => (Real.sqrt_pos.2 (one_add_mul_self_pos _)).ne'

def coordinateForm3 (o : Fin a ⊕ Fin a ⊕ Fin a) (z : V a) : ℂ := o.elim (2 * z ·) (Sum.elim (-2 * z ·) fun j => I * (z j).im)

theorem chart_coordinate_degree_le_three {J : Type} [Fintype J] (e : Fin a ⊕ Fin a → J) (j : Fin a) : ComplexDegreeBound (inverseSqrtGenerators J) 3 fun x => paramMap (x ∘ e) j :=
  ⟨PfaffianCounting.A.up (show 2 ≤ 3 by norm_num) (Set.mem_of_eq_of_mem (funext fun _ => (one_mul _).symm) (scaled_sigmoid_mem_pow_two inv_sqrt_one_add_sq_mem 1 (e (.inl j)))),
    sub_mem (shiftedExp_mem_pow_three inv_sqrt_one_add_sq_mem (e (.inr j))) (PfaffianCounting.A.const_mem_pow _)⟩
theorem box_zero_cond_product_key (τ : CoordinateFamily g) {z : V a} (h : z ∈ PureShimuraBounds2.HeightSizeComparisons.BoundedWittIndex a) (o : Fin a ⊕ Fin a ⊕ Fin a) (c : Bool) : Box τ 0 (cond c 0 (coordinateForm3 o z)) := by
  have hGNonneg : (0 : ℝ) ≤ g := g.cast_nonneg
  refine ⟨0, by simp, by simp [funext_iff], fun i => by simp [sq_nonneg], le_trans (b := 2) ?_ (by nlinarith)⟩
  rcases c with _ | _
  · rcases o with j | j | j
    · simpa [coordinateForm3, abs_mul] using (h j).1.le
    · simpa [coordinateForm3, abs_mul] using (h j).1.le
    · simp [coordinateForm3]
  · simp
theorem product_key_exponential_identities (z : V a) (j : Fin a) : ex (coordinateForm3 (.inl j) z / 2) = PureShimuraBounds2.HeightSizeComparisons.hIdem4 z j ∧ ex (coordinateForm3 (.inr (.inl j)) z / 2) = (PureShimuraBounds2.HeightSizeComparisons.hIdem4 z j)⁻¹ ∧
    Real.exp (-Real.pi * (z j).im) = (ex (coordinateForm3 (.inr (.inr j)) z / 2)).re := by
  rw [PureShimuraBounds2.HeightSizeComparisons.NormalizedModelCoordinates.expTwoPiI_inv_eq, ← exp_ofReal_re]
  refine ⟨congrArg exp ?_, congrArg exp ?_, congrArg (fun u => (exp u).re) ?_⟩ <;> simp only [coordinateForm3, Sum.elim_inl, Sum.elim_inr]
  · ring
  · ring
  · push_cast
    linear_combination (-(Real.pi : ℂ) * (z j).im) * I_mul_I

theorem exists_bounded_augmented_chart (profileMoment : ThetaAnalyticFoundations) (thetaDecomposition_holds : ThetaDecomposition2) (auxInput5 : NormalizedThetaEstimates) (adj : AlgebraicExtensionZeroBound) (degreeHyp : ComplexDegreeClosureRules) (reduced_siegel_parametrization : ReducedSiegelParametrization) (ch : BoundedFrobeniusPrime) (exists_int_lift_of_reduction : BoundedResidueBasisDegree) (nz : arithmeticSubgroup) (coe : PeriodDomainCompatibility)
    (thetaDifferentialClosure_proof : ThetaDifferentialClosure) (auxiliary_bound_of_function_estimate : LocalIntegrality2) (lim : TaggedLimitProperty) {M b R B : ℕ} (hRelation3 : GrowthBounds.Good (g + 1) M b) (hb : b ≤ R) (hr : g + r + a ≤ R) (hB : E 4 R ≤ B) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (L : List (hasGraphSizeBound I)) (Y : (I → ℝ) → CoordinateFamily (g + r)) (z : (I → ℝ) → V a) (s : ComplexFunction I),
      Fintype.card I ≤ B ∧ TowerZeroBound L 14 B ∧ PureShimuraBounds2.HeightSizeComparisons.NormalizedModelCoordinates.ExpansionTermIndex L z B ∧ (Function.Injective fun t => (Y t, z t)) ∧
      (∀ t, Y t ∈ siegelBlockMatrices g r ∧ s t ≠ 0) ∧ (∀ p, IsBoundedApproximation R p → ∀ w ∈ PureShimuraBounds2.HeightSizeComparisons.BoundedWittIndex a, ∃ t, Y t = p ∧ z t = w) ∧
      (∀ i j, ComplexDegreeBound L B fun t => Y t i j) ∧ ∀ k, ComplexDegreeBound L B fun t => s t * MixedShimura2.co M (Y t) k := by
  classical
  have hM : BoxInputIndex g M := ⟨(tower_mono_base 3 (by omega)).trans hRelation3.low, dvd_trans ⟨16, rfl⟩ hRelation3.dvd⟩
  obtain ⟨I₀, _, _, Y, hOneLeY, -, hCubeAux, hDeltaFourthPow, hAuxiliary, hAddBound⟩ := ch g r
  have h65536LeR : 65536 ≤ R := hRelation3.hundred_le_lam.mono hb
  have h65536MulLe : 65536 * R ≤ R * R := Nat.mul_le_mul_right R h65536LeR
  have hBoundPart := (composed_coordinate_bound_le_ack hRelation3 hb (Nat.zero_le _) (Nat.zero_le _)).2.1
  have hCardLe : Fintype.card (I₀ ⊕ Fin a ⊕ Fin a) ≤ 9 * (R * R) := by
    have := hOneLeY.trans (Nat.mul_le_mul_left 2 (sq R ▸ Nat.pow_le_pow_left (show g + r ≤ R by omega) 2))
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have cN : Fintype.card (Option (archimedeanSum r) ⊕ Fin a ⊕ Fin a ⊕ Fin a) ≤ R * R + 1 := by
    have h1 : Fintype.card (archimedeanSum r) ≤ r * r := by simpa using Fintype.card_subtype_le fun p : Fin r × Fin r => p.1 ≤ p.2
    have h2 := Nat.mul_le_mul_left r (show r ≤ R by omega)
    have h3 := Nat.mul_le_mul_left a (show 3 ≤ R by omega)
    have h4 := Nat.mul_le_mul_right R (show r + a ≤ R by omega)
    rw [add_mul] at h4
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_option]; omega
  have y2 : HasBoundedPartials 4 (inverseSqrtGenerators (I₀ ⊕ Fin a ⊕ Fin a)) := hasBoundedPartials_sqrt_inv inv_sqrt_one_add_sq_mem fun f hf => let ⟨l, _, e⟩ := List.mem_map.1 hf; ⟨l, e⟩
  have hInlBound := fun i j => degree_bound_reindex_inv_sqrt (J := I₀ ⊕ Fin a ⊕ Fin a) .inl (hDeltaFourthPow i j)
  have hInrBound := chart_coordinate_degree_le_three (a := a) (J := I₀ ⊕ Fin a ⊕ Fin a) Sum.inr
  obtain ⟨L, l1, hRoutingLower, hRoutingCount, hGatherAt, hOverflowLe, hHSuccLe⟩ := gen profileMoment thetaDecomposition_holds auxInput5 adj degreeHyp reduced_siegel_parametrization exists_int_lift_of_reduction nz thetaDifferentialClosure_proof auxiliary_bound_of_function_estimate lim hRelation3 hb hCardLe cN y2 (τ := fun x => tau2 (Y (x ∘ Sum.inl)))
    (Z := fun k x => k.1.elim (fun o => pairLinearTerm (o, k.2) (Y (x ∘ Sum.inl))) fun _ => 0)
    (U := fun k x => k.1.elim (fun o => pairQuadraticTerm (o, k.2) (Y (x ∘ Sum.inl))) fun o => cond k.2 0 (coordinateForm3 o (paramMap (x ∘ Sum.inr))))
    (fun i j => hInlBound _ _) (by
      rintro ⟨o | o, _ | _⟩ i
      exacts [complexDegreeBound_const _ 0, complexDegreeBound_sum univ fun j => complexDegreeBound_mul (hInlBound _ _) (complexDegreeBound_const 0 (pairIndicator2 o j)), complexDegreeBound_const _ 0, complexDegreeBound_const _ 0])
    (by
      rintro ⟨o | j | j | j, _ | _⟩
      exacts [complexDegreeBound_sum univ fun i => complexDegreeBound_const_mul (pairIndicator2 o i) (complexDegreeBound_sum univ fun j => complexDegreeBound_mul (hInlBound _ _) (complexDegreeBound_const 0 (pairIndicator2 o j))), complexDegreeBound_const _ 0,
        complexDegreeBound_mono_degree (complexDegreeBound_const_mul 2 (hInrBound j)) (by omega), complexDegreeBound_const _ 0, complexDegreeBound_mono_degree (complexDegreeBound_const_mul (-2) (hInrBound j)) (by omega), complexDegreeBound_const _ 0,
        complexDegreeBound_mono_degree (complexDegreeBound_const_mul I (complexDegreeBound_ofReal (hInrBound j).2)) (by omega), complexDegreeBound_const _ 0])
    (fun x => (hAuxiliary _).2.1) (by
      rintro ⟨o | o, c⟩ x
      exacts [box (hAuxiliary _) (o, c), box_zero_cond_product_key _ (chart_mem_region _) o c])
    (by rintro (o | o) x <;> rfl) (by rintro (o | o) x <;> rfl) (.inl none)
    fun x => by simp only [Sum.elim_inl, pairQuadraticTerm, cond, show pairIndicator2 (r := r) none = 0 from rfl, zero_dotProduct]
  refine ⟨_, inferInstance, inferInstance, L, fun x => Y (x ∘ Sum.inl), fun x => paramMap (x ∘ Sum.inr),
    fun x => (P.zeroCharTheta M (upperTriangularCoords (tau2 (Y (x ∘ Sum.inl)))))⁻¹, by omega, tower_zero_bound_mono hRoutingCount hB,
    ⟨hasBoundedPartials_mono hRoutingLower hB, contDiff_pi.2 fun j => contDiff_of_complexDegreeBound inverse_sqrt_generators_cont_diff (hInrBound j), Set.ext fun w => ⟨fun ⟨x, e⟩ => e ▸ chart_mem_region _, fun h => ?_⟩,
      fun j => ⟨complexDegreeBound_mono_degree (complexDegreeBound_mono_list l1 (hInrBound j)) (by omega), ?_, ?_, ?_⟩⟩, fun x x' h => funext fun l => ?_,
    fun x => ⟨⟨(hAuxiliary _).1, show tau2 (Y _) ∈ siegelProof g from sym_of_transpose_eq (hAuxiliary _).2.1.1 ▸ mem_analytic_domain_of_mem_level_set profileMoment (hGatherAt x)⟩, inv_ne_zero (theta_char_ne_zero auxInput5 hM (hGatherAt x) 0)⟩,
    fun p hp w h => ?_, fun i j => complexDegreeBound_mono_degree (complexDegreeBound_mono_list l1 (hInlBound i j)) (by omega), fun k => ?_⟩
  · obtain ⟨u, e⟩ := surjective_paramMap h
    exact ⟨Sum.elim 0 u, e⟩
  · exact Eq.mp (congrArg _ (funext fun x => (product_key_exponential_identities _ j).1)) (complexDegreeBound_mono_degree (hHSuccLe (.inr (.inl j))) (show 1 ≤ B by omega))
  · exact Eq.mp (congrArg _ (funext fun x => (product_key_exponential_identities _ j).2.1)) (complexDegreeBound_mono_degree (hHSuccLe (.inr (.inr (.inl j)))) (show 1 ≤ B by omega))
  · exact Set.mem_of_eq_of_mem (funext fun x => (product_key_exponential_identities _ j).2.2) (complexDegreeBound_mono_degree (hHSuccLe (.inr (.inr (.inr j)))) (show 1 ≤ B by omega)).1
  · rcases l with l | l
    exacts [congrFun (hCubeAux (congrArg Prod.fst h)) l, congrFun (chart_injective2 (congrArg Prod.snd h)) l]
  · obtain ⟨x, e⟩ := hAddBound R (hM.1.trans (hRelation3.le.1.trans hb)) p hp
    obtain ⟨u, e'⟩ := surjective_paramMap h
    exact ⟨Sum.elim x u, e, e'⟩
  · refine Eq.mp (congrArg _ (funext fun x => ?_))
      (complexDegreeBound_mono_degree (complexDegreeBound_mul (hHSuccLe (.inl k.1)) (hOverflowLe (.inl k.1) (k.2, none, none))) (show 1 + 1 ≤ B by omega))
    simp only [coe g r M _ k (hAuxiliary _).1, Sum.elim_inl, normExponent, optionalCoordinate, Option.elim, one_mul, pairLinearTerm, pairQuadraticTerm, cond]
    ring

end ShimuraComponentBounds.Proof3
