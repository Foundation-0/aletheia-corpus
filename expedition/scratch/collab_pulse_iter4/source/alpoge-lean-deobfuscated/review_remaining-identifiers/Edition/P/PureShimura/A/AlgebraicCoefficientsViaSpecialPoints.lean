/- Reading edition
Proves closure properties of modular forms of a given level, density of special points,
and that projective maps given by modular forms are expressed by homogeneous theta
polynomials with algebraic coefficients.
-/

import P.PureShimura.M.ModularFormDivisionStatement
import P.PureShimura.D.DifferentialBasisChangeAndAlgebraicity
import P.PureShimura.M.ModelChartBridgeFromLie
import P.PureShimura.S.SpecialPointDensityCriterion
import P.PureShimura.K.KillingProjectionsAndAnalyticLines
import P.PureShimura.F.FullRankThetaSelection

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.SubdataAndModularForms.SpecialPointAlgebraicity
open Matrix MvPolynomial Filter Topology PureShimura2.EntrywiseAnalyticAt.P PureShimura2.L
open PureShimura2.heightSubmodule (flagWeightsSatisfy)
open PureShimura2.heightSubmodule.P (mem_algebraicNumbers_iff3)
open PureShimura2.FunctionalTranscendence (ThetaCoordinateChange)
open PureShimura2.FunctionalTranscendence.HasBoundedAnnihilatingPolynomial (isAut_of_mem_congruence)
open Siegel2.F (AlgNumbers embed2)
open W (isIrreducibleDatum CoordinateRankEmbedding HolomorphicGrowth HasBoundedRepresentative scaledOrbitSet)
variable {D : Datum2} {M k k' : ℕ} {f f' : Vec2 D.n ℝ → ℂ}

theorem grading_rep (p : 0 < M) (d : 3 ∣ M) : GradingRep D (D.level2 M) ((D.level2 M).relIndex (D.level2 3)) := by
  have : NeZero M := ⟨p.ne'⟩
  let ψ : SquareMatrix D.n ℤ →+* SquareMatrix D.n (ZMod M) := (Int.castRingHom (ZMod M)).mapMatrix
  have : Finite (SquareMatrix D.n (ZMod M)) := inferInstanceAs (Finite (Fin D.n → Fin D.n → ZMod M))
  have le : ((Units.map ψ.toMonoidHom).comp (D.level2 3).subtype).ker ≤ (D.level2 M).subgroupOf (D.level2 3) := fun γ h => by
    have z : ψ (γ.1.1 - 1) = 0 := by rw [map_sub, map_one, sub_eq_zero]; exact congrArg Units.val h
    exact Subgroup.subset_closure ⟨isAut_of_mem_congruence γ.2, fun i j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).1 (congrFun₂ z i j)⟩
  exact ⟨Subgroup.closure_mono fun γ h => ⟨h.1, fun i j => (Int.natCast_dvd_natCast.2 d).trans (h.2 i j)⟩,
    Nat.pos_of_ne_zero (Subgroup.finiteIndex_of_le le).index_ne_zero, le_rfl⟩
theorem homogeneous_mul (h : D.IsAutomorphicForm M k f) (h' : D.IsAutomorphicForm M k' f') : D.IsAutomorphicForm M (k + k') fun y => f y * f' y :=
  ⟨(relMatrix D).mul_mem h.1 h'.1, fun γ m y hy => by
    beta_reduce
    rw [h.2 γ m y hy, h'.2 γ m y hy, pow_add, mul_mul_mul_comm]⟩
theorem modularForms_sub (h : D.IsAutomorphicForm M k f) (h' : D.IsAutomorphicForm M k f') : D.IsAutomorphicForm M k fun y => f y - f' y :=
  ⟨(relMatrix D).sub_mem h.1 h'.1, fun γ m y hy => by
    beta_reduce
    rw [h.2 γ m y hy, h'.2 γ m y hy, mul_sub]⟩
theorem homogeneous_pow3 (h : D.IsAutomorphicForm M k f) (a : ℕ) : D.IsAutomorphicForm M (k * a) fun y => f y ^ a :=
  ⟨(relMatrix D).pow_mem h.1 a, fun γ m y hy => by
    beta_reduce
    rw [h.2 γ m y hy, mul_pow, pow_mul]⟩
theorem mem_span_iff {r : ℕ} {z : Vec2 D.n ℝ → Fin r → ℂ} (s : Span D D.X (D.IsAutomorphicForm M k) z) :
    D.IsAutomorphicForm M k f ↔ ∃ f' ∈ Submodule.span ℂ (Set.range fun i y => z y i), Set.EqOn f f' D.X := by
  refine ⟨fun h => ?_, fun ⟨f', m, e⟩ => ?_⟩
  · obtain ⟨b, hb⟩ := s.2 f h
    exact ⟨_, (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨b, rfl⟩, fun y hy => (hb y hy).trans (Finset.sum_apply y _ fun i => b i • fun y => z y i).symm⟩
  obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 m
  refine ⟨mem_polynomialGrowth_of_eqOn (sum_mem (S := relMatrix D) fun i _ => (relMatrix D).smul_mem (s.1 i).1 (b i)) e, fun γ m y hy => ?_⟩
  rw [e hy, e (arithmeticAction_mem_of_terms (isAut_of_mem_congruence m) hy), Finset.sum_apply, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (congrArg (b i * ·) ((s.1 i).2 γ m y hy)).trans (mul_left_comm _ _ _)
theorem frameworkInput : F.SpecialPointCountabilityAndDensity := special_points_countable_dense cayley_param_bijection lie_domain_chart_structure
theorem subset_closure_special_points : D.X ⊆ closure {x | D.IsSpecialPoint x} := fun x hx =>
  closure_mono (fun _ => And.right) ((frameworkInput D).2.2 ⊤ x ⟨hx, fun _ _ _ _ => trivial, mem_realSpan_top⟩)
theorem weightedProductSum {κ : Type} [Fintype κ] {θ : Vec2 D.n ℝ → κ → ℂ} {x : Vec2 D.n ℝ} {i : κ} (n : θ x i ≠ 0) {Q : MvPolynomial κ ℂ}
    (q : Q.IsHomogeneous k) : eval (θ x) Q = θ x i ^ k * eval (embed2 θ i x) Q :=
  (congrArg (eval · Q) (show θ x = θ x i • embed2 θ i x from _root_.funext fun _ => (mul_div_cancel₀ _ n).symm)).trans (TranscendenceData.toFiltration_smul2 q _ _)

theorem exists_algebraic_projective_polynomials (hInput41 : holomorphicQuotientIsModular) (c : ThetaCoordinateChange D) (b : HasNonscalarAdjointCommutant D) {w r Δ g e : ℕ} {z : Vec2 D.n ℝ → Fin r → ℂ} (E : CoordinateRankEmbedding D M w z Δ) (hNeZero56 : ∀ y ∈ D.X, z y ≠ 0)
    {A : Set _} {B : ℝ} (isFormula_set_eq : HolomorphicGrowth D M (2 * w) A) (hA : ∀ y ∈ A, D.sd y = 0 ∧ HasBoundedRepresentative B (z y)) {κ ι : Type} [Fintype κ] {θ : Vec2 D.n ℝ → κ → ℂ}
    (wt : HasLocalProductExpansion.LaurentPoly D M θ k) (al : ∀ x, D.IsSpecialPoint x → ∃ i, θ x i ≠ 0 ∧ ∀ j, flagWeightsSatisfy (embed2 θ i x j)) {G : ι → Vec2 D.n ℝ → ℂ} (g1 : ∀ J, D.IsAutomorphicForm M g (G J))
    (g2 : ∀ y ∈ D.X, ∃ J, G J y ≠ 0) (hComp10 : ∀ x, D.IsSpecialPoint x → ∀ I J, flagWeightsSatisfy (G I x / G J x)) (hWeight19 : w + g = k * e) :
    ∃ P : Fin r → MvPolynomial κ ℂ, (∀ i, (P i).IsHomogeneous e ∧ ∀ μ, IsAlgebraic ℚ ((P i).coeff μ)) ∧
      (∃ y ∈ D.X, ∃ i, eval (θ y) (P i) ≠ 0) ∧ ∀ y ∈ D.X, ∃ s : ℂ, (fun i => eval (θ y) (P i)) = s • z y := by
  choose P p1 p2 using fun i J => (wt.2 e _).1 (hWeight19 ▸ homogeneous_mul (E.coordForm i) (g1 J))
  obtain ⟨x₀, x0⟩ := closure_nonempty_iff.1 ⟨_, subset_closure_special_points (base_point_mem_domain (D := D))⟩
  obtain ⟨i₀, n1⟩ := Function.ne_iff.1 (hNeZero56 x₀ x0.1)
  obtain ⟨J₀, hJ0Spec⟩ := g2 x₀ x0.1
  obtain ⟨c₀, hC0Mem, hC0Spec⟩ := al x₀ x0
  obtain ⟨l, Λ, l1, hLambdaProj, hLambdaEval⟩ := heightSubmodule.P.proj κ (right_ne_zero_of_mul (((p2 i₀ J₀ x₀ x0.1).trans (weightedProductSum hC0Mem (p1 i₀ J₀))).symm.trans_ne
    (mul_ne_zero n1 hJ0Spec)))
  have cartanForm_map_one := fun i J => (hLambdaEval (P i J)).1 e (p1 i J)
  have key : ∀ x, D.IsSpecialPoint x → ∀ i I j J α β, flagWeightsSatisfy α → flagWeightsSatisfy β → z x i * G I x * α = z x j * G J x * β →
      eval (θ x) (map AlgNumbers.subtype (Λ (P i I))) * α = eval (θ x) (map AlgNumbers.subtype (Λ (P j J))) * β := fun x h i I j J α β a a' u => by
    obtain ⟨t, t1, t2⟩ := al x h
    rw [p2 i I x h.1, p2 j J x h.1, weightedProductSum t1 (p1 i I), weightedProductSum t1 (p1 j J), mul_assoc, mul_assoc] at u
    rw [weightedProductSum t1 (cartanForm_map_one i I), weightedProductSum t1 (cartanForm_map_one j J), mul_assoc, mul_assoc, (hLambdaEval _).2 _ t2, (hLambdaEval _).2 _ t2, ← hLambdaProj _ _ a, ← hLambdaProj _ _ a',
      mul_left_cancel₀ (pow_ne_zero _ t1) u]
  have hEvalNe : eval (θ x₀) (map AlgNumbers.subtype (Λ (P i₀ J₀))) ≠ 0 := by
    rw [weightedProductSum hC0Mem (cartanForm_map_one _ _), (hLambdaEval _).2 _ hC0Spec, l1, mul_one]; exact pow_ne_zero _ hC0Mem
  have complement_mul_add : ∀ i μ, IsAlgebraic ℚ ((map AlgNumbers.subtype (Λ (P i J₀))).coeff μ) := fun i μ => by
    rw [coeff_map]; exact mem_algebraicNumbers_iff3.1 (Subtype.prop _)
  obtain ⟨Q, hQ⟩ : ∃ Q : Fin r → ι → MvPolynomial κ ℂ, ∀ i J, map AlgNumbers.subtype (Λ (P i J)) = Q i J := ⟨_, fun _ _ => rfl⟩
  simp only [hQ] at cartanForm_map_one complement_mul_add key hEvalNe
  have hQWeight : ∀ i J, D.IsAutomorphicForm M (w + g) fun y => eval (θ y) (Q i J) := fun i J => hWeight19 ▸ (wt.2 e _).2 ⟨_, cartanForm_map_one i J, fun _ _ => rfl⟩
  have : Nonempty ι := ⟨J₀⟩
  choose! τ hτ using g2
  have con : ∀ i I J, Set.EqOn (fun x => eval (θ x) (Q i I) * G J x) (fun x => eval (θ x) (Q i J) * G I x) D.X := fun i I J =>
    Set.EqOn.of_subset_closure (s := {x | D.IsSpecialPoint x}) (fun x h => by
      have := key x h i I i J _ _ (hComp10 x h J (τ x)) (hComp10 x h I (τ x)) (by ring)
      rwa [mul_div_assoc', mul_div_assoc', div_left_inj' (hτ x h.1)] at this) (continuousOn_of_holomorphic2 c (homogeneous_mul (hQWeight i I) (g1 J)).1.1)
      (continuousOn_of_holomorphic2 c (homogeneous_mul (hQWeight i J) (g1 I)).1.1) (fun _ q => q.1) subset_closure_special_points
  obtain ⟨u, hu⟩ : ∃ u : Fin r → Vec2 D.n ℝ → ℂ, ∀ i J, ∀ y ∈ D.X, eval (θ y) (Q i J) = u i y * G J y :=
    ⟨fun i y => eval (θ y) (Q i (τ y)) / G (τ y) y, fun i J y hy => by
      rw [div_mul_eq_mul_div, eq_div_iff (hτ y hy)]; exact con i J (τ y) hy⟩
  have hUWeight : ∀ i, D.IsAutomorphicForm M w (u i) := fun i => mem_coefficientSpace_iff2.1 (hInput41 D _ _ w g _ _ _ E.pos.1 b (grading_rep E.pos.2.1 E.pos.2.2.1) (mem_coefficientSpace_iff2.2 (hQWeight i J₀))
    (mem_coefficientSpace_iff2.2 (g1 J₀)) ⟨x₀, x0.1, hJ0Spec⟩ ((holomorphic_iff_chart c).2 fun v hV => by
      have n := hτ _ (c.bij.1 v hV).1
      have a := analyticOnNhd_comp_chart c (g1 (τ (c.pt v))).1.1 v hV
      exact (((analyticOnNhd_comp_chart c (hQWeight i (τ (c.pt v))).1.1 v hV).div a n).congr (((a.continuousAt.eventually_ne n).and
        (c.op.1.eventually_mem hV)).mono fun v' m => (div_eq_iff m.1).2
          (hu i _ _ (c.bij.1 v' m.2).1))).differentiableAt.differentiableWithinAt) (hu i J₀))
  refine ⟨fun i => Q i J₀, fun i => ⟨cartanForm_map_one i J₀, complement_mul_add i⟩, ⟨x₀, x0.1, i₀, hEvalNe⟩, fun y hy => ?_⟩
  obtain ⟨j, n⟩ := Function.ne_iff.1 (hNeZero56 y hy)
  refine ⟨u j y * G J₀ y / z y j, _root_.funext fun i => ?_⟩
  have par := isFormula_set_eq.2 _ (two_mul w).ge _ (modularForms_sub (homogeneous_mul (hUWeight i) (E.coordForm j)) (homogeneous_mul (hUWeight j) (E.coordForm i))) (fun x m => by
    obtain ⟨a1, -, s, s0, a2⟩ := hA x m
    have hx := isFormula_set_eq.1 m
    have := key x (((frameworkInput D).2.1 x hx).2 a1) i (τ x) j (τ x) _ _ ((a2 j).1.isAlgebraic.extendScalars Int.cast_injective)
      ((a2 i).1.isAlgebraic.extendScalars Int.cast_injective) (by ring)
    rw [hu _ _ x hx, hu _ _ x hx] at this
    exact mul_left_cancel₀ (mul_ne_zero (hτ x hx) s0) (by linear_combination this)) y hy
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff n, hu _ _ y hy]
  linear_combination G J₀ y * par

theorem xs2 (a2 : Siegel2.F.GaloisTransitivity) (inertia_of_inputs : F.InertiaFiniteness) (height_bound_of_offdiag : FunctionalTranscendence.PeriodCoordinateTopology) (wo : FunctionalTranscendence.BoundedWronskianPowerExpansion) (disjoint_center : LinearGroup.WronskianGaloisEquivariance) (pc : LinearGroup.hasSizeBound) (hk : LinearGroup.ProjectiveHeightLaws) (hInput41 : holomorphicQuotientIsModular) (S : Scheme2) : thetaFrameFromSpanningSections S :=
  fun D M w r z Δ A B b E sp isFormula_set_eq hA => by
  generalize S.C D = C
  obtain ⟨-, p, d, hDPos, -⟩ := E.pos
  obtain ⟨c, -⟩ := height_bound_of_offdiag D
  have hInter := polynomial_perturbation_bounds_hold cayley_param_bijection lie_domain_chart_structure bounded_frobenius_prime_holds domain_automorphism_properties3
  have wz := LinearGroup.Ab.finiteness_main cayley_param_bijection lie_domain_chart_structure hInter
  have bs := (C.base M p d).1
  obtain ⟨k, wt⟩ := bs.full
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero wt.1.ne'
  obtain ⟨a, a0, ha⟩ := heightSubmodule.P.exists_homogeneous_form c a2 canonical_heights_holds3 hInter frameworkInput inertia_of_inputs wo wz disjoint_center pc hk p d wt
  obtain ⟨⟨β, hβ⟩, -⟩ := ModelValuationsAndHeights.ModelChartBridge.model_chart_reduction_bridge_holds cayley_param_bijection lie_domain_chart_structure height_bound_of_offdiag D
  have al : ∀ x, D.IsSpecialPoint x → ∃ i, C.θ M x i ≠ 0 ∧ ∀ j, flagWeightsSatisfy (embed2 (C.θ M) i x j) := fun x h => (Function.ne_iff.1 (bs.model.ne x h.1)).imp
    fun i n => ⟨n, heightSubmodule.P.isAlgebraic_projectiveEmbedding a2 frameworkInput inertia_of_inputs pc hk p d h ((canonical_heights_holds3 D 1).2 1 (isAut_of_mem_congruence (D.level2 1).one_mem)) i⟩
  have coordForm : ∀ i, D.IsAutomorphicForm M (k + 1) fun y => C.θ M y i := fun i =>
    mul_one (k + 1) ▸ (wt.2 1 _).2 ⟨X i, isHomogeneous_X ℂ i, fun y _ => (eval_X i).symm⟩
  refine ⟨hDPos, fun f => mem_span_iff sp, w * (1 + k * (c.N + 1)), exists_algebraic_projective_polynomials hInput41 c b E (fun y hy n => ?_) isFormula_set_eq hA wt al
    (G := fun (J : Fin (c.N + 1) → _) y => LinearGroup.chartJetDet c (fun i x => C.θ M x (J i)) y ^ (k * w))
    (fun J => homogeneous_pow3 (wo D c M _ (fun i x => C.θ M x (J i)) fun i => coordForm _) _) (fun y hy => ?_) (fun x h I J => ?_) (by ring)⟩
  · obtain ⟨J, hJSpec⟩ := E.theta_tangent_eq_zero_of_proportional β hβ y hy
    exact hJSpec (det_eq_zero_of_column_eq_zero 0 fun j => congrFun n (J j))
  · have : ∃ J : Fin (c.N + 1) → _, LinearGroup.chartJetDet c (fun i x => C.θ M x (J i)) y ≠ 0 := by
      first | exact (wz D M _ _ _ p d bs c y hy).2 | exact (wz D M _ _ _ bs c y hy).2 | exact (wz D M _ _ _ p bs c y hy).2
    exact this.imp fun J n => pow_ne_zero _ n
  obtain ⟨i, n, t⟩ := al x h
  obtain ⟨Q, cartanForm_map_one, complement_mul_add, hQSpec⟩ := ha I
  obtain ⟨Q', r1, r2, hQAltSpec⟩ := ha J
  have ev : ∀ Q : MvPolynomial _ ℂ, (∀ ν, flagWeightsSatisfy (Q.coeff ν)) → eval (embed2 (C.θ M) i x) Q ∈ AlgNumbers := fun Q h => by
    rw [eval_eq]
    exact sum_mem fun ν _ => mul_mem (mem_algebraicNumbers_iff3.2 (h ν)) (prod_mem fun j _ => pow_mem (mem_algebraicNumbers_iff3.2 (t j)) _)
  rw [← div_pow]
  refine (IsAlgebraic.of_pow wt.1 ?_).pow _
  rw [div_pow, hQSpec x h.1, hQAltSpec x h.1, mul_div_mul_left _ _ a0, weightedProductSum n cartanForm_map_one, weightedProductSum n r1, mul_div_mul_left _ _ (pow_ne_zero _ n)]
  exact mem_algebraicNumbers_iff3.1 (div_mem (ev Q complement_mul_add) (ev Q' r2))

end PureShimura2.SubdataAndModularForms.SpecialPointAlgebraicity
