/- Reading edition
Studies holomorphic discs in the domain, showing closed sets lie in the domain, discs have
positive-dimensional Zariski closures, and combines many framework inputs into the final
size bounds.
-/

import P.PureShimura.P.PolynomialCoordinatesOfPeriodPerturbation

set_option autoImplicit false
noncomputable section
namespace PureShimura2.negStep
open Matrix Complex PureShimura2.Datum2 Metric Filter
open MvPolynomial (eval)
open Siegel2 (HasTranscendenceDegreeAtMost partitionEntropy NonzeroScalarProportional)

variable {D : Datum2} {κ : Type} {θ : Vec2 D.n ℝ → κ → ℂ} {y : ℂ → Vec2 D.n ℝ}

theorem hNormHeight2 (ch : N.BoundedFrobeniusPrime) (idealUnit : N.domainAutomorphismProperties) (h : D.LocalModelGrowth y) {r : ℝ} (hPos37 : 0 < r) (r1 : r ≤ 1) : ¬ (y '' ball 0 r).Countable := by
  intro c
  obtain ⟨h1, h2, t, ht, h3⟩ := h
  have x0 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have e : D.co D.y₀ (y t) = D.co D.y₀ (y 0) := funext fun i =>
    ((h1 i).analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_ball 0 1).isPreconnected (mem_ball_self one_pos) (mem_of_superset (ball_mem_nhds 0 hPos37) fun s hs =>
        (c.image fun x => D.co D.y₀ x i).isTotallyDisconnected _ (Set.image_image _ _ _).ge
          ((convex_ball 0 r).isPreconnected.image _ ((h1 i).continuousOn.mono (ball_subset_ball r1))) ⟨s, hs, rfl⟩
            ⟨0, mem_ball_self hPos37, rfl⟩) ht
  obtain ⟨-, a, b⟩ := chart2 ch idealUnit x0 (h2 0 (mem_ball_self one_pos))
  exact h3 ((((idealUnit D).2.2 _ x0).2.2.2 _ _ a b).1 _ (e ▸ (chart2 ch idealUnit x0 (h2 t ht)).2.2))

theorem mem_of_closed_of_orthogonal {V : Set (Vec2 D.n ℝ)} (h : Siegel2.F.Closed2 D.X (Siegel2.F.coordForm θ) V) {p q : Vec2 D.n ℝ} (hp : p ∈ V) (hq : q ∈ D.X)
    (e : NonzeroScalarProportional (θ p) (θ q)) : q ∈ V := by
  obtain ⟨T, t, rfl⟩ := h
  obtain ⟨s, -, e⟩ := e
  refine ⟨hq, fun f hf => ?_⟩
  obtain ⟨k, P, a, -, rfl⟩ := t hf
  have : eval (s • θ p) P = s ^ k * eval (θ p) P := by
    rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    simp only [a.degree_eq_sum_deg_support hm, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum]
    ring
  exact (congrArg (eval · P) e).trans (this.trans (mul_eq_zero_of_right _ (hp.2 _ hf)))

theorem orthogonal_symm2 {a b : κ → ℂ} (h : NonzeroScalarProportional a b) : NonzeroScalarProportional b a :=
  h.elim fun s u => ⟨s⁻¹, inv_ne_zero u.1, by rw [u.2, inv_smul_smul₀ u.1]⟩
theorem arithmeticAction_one_apply {n : ℕ} (x : Vec2 n ℝ) : act2 1 x = x := by simp [act2]
theorem subset_of_slice {V : Set (Vec2 D.n ℝ)} (h : Siegel2.F.Closed2 D.X (Siegel2.F.coordForm θ) V) : V ⊆ D.X := by
  obtain ⟨T, -, rfl⟩ := h
  exact fun _ u => u.1

section
variable [Fintype κ] {𝒯 : Finset (Finset κ)} {W : Set (Vec2 D.n ℝ)}

theorem logDetDefect (B : D.Base 3 θ 𝒯) (hy : D.LocalModelGrowth y) (P : MvPolynomial κ ℂ) :
    DifferentiableOn ℂ (fun t => eval (θ (y t)) P) (ball 0 1) := by
  simp only [MvPolynomial.eval_eq]
  refine .fun_sum fun m _ => .const_mul (.fun_finsetProd fun i _ => .fun_pow ?_ _) _
  obtain ⟨φ, a, b⟩ := (B.holomorphic i).1
  exact (a.comp (differentiableOn_pi.2 hy.1) fun t ht => ⟨_, hy.2.1 t ht, rfl⟩).congr fun t ht => b _ (hy.2.1 t ht)

theorem exists_rescaled_nonvanishing_coord (ch : N.BoundedFrobeniusPrime) (idealUnit : N.domainAutomorphismProperties) (B : D.Base 3 θ 𝒯) (hy : D.LocalModelGrowth y) : ∃ (c₀ : κ) (r : ℂ),
    (∀ t ∈ ball (0 : ℂ) 1, r * t ∈ ball (0 : ℂ) 1 ∧ θ (y (r * t)) c₀ ≠ 0) ∧ D.LocalModelGrowth fun t => y (r * t) := by
  have exists_injective_family_of_distinct_fibers : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  obtain ⟨c₀, c1⟩ := Function.ne_iff.1 (B.model.ne _ (hy.2.1 0 exists_injective_family_of_distinct_fibers))
  obtain ⟨r, hPos37, r1, r2⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ t ∈ ball (0 : ℂ) r, θ (y t) c₀ ≠ 0 := by
    have := logDetDefect B hy (.X c₀)
    simp only [MvPolynomial.eval_X] at this
    obtain ⟨ε, a, b⟩ := Metric.eventually_nhds_iff_ball.1
      ((this.differentiableAt (isOpen_ball.mem_nhds exists_injective_family_of_distinct_fibers)).continuousAt.eventually_ne c1)
    exact ⟨min ε 1, lt_min a one_pos, min_le_right _ _, fun t ht => b t (ball_subset_ball (min_le_left _ _) ht)⟩
  have im : (fun t : ℂ => r * t) '' ball 0 1 = ball 0 r := (smul_unitBall (ofReal_ne_zero.2 hPos37.ne')).trans (by
    rw [norm_real, Real.norm_of_nonneg hPos37.le])
  have m0 : ∀ t ∈ ball (0 : ℂ) 1, r * t ∈ ball (0 : ℂ) r := fun t ht => im.le ⟨t, ht, rfl⟩
  have m1 := fun t ht => ball_subset_ball r1 (m0 t ht)
  have hNormHeight2 := hNormHeight2 ch idealUnit hy hPos37 r1
  rw [← im, Set.image_image] at hNormHeight2
  exact ⟨c₀, r, fun t ht => ⟨m1 t ht, r2 _ (m0 t ht)⟩, fun i => (hy.1 i).comp (differentiable_id.const_mul _).differentiableOn m1,
    fun t ht => hy.2.1 _ (m1 t ht), by_contra fun u =>
      hNormHeight2 ((Set.countable_singleton _).mono (Set.forall_mem_image.2 fun t ht => by_contra fun z => u ⟨t, ht, z⟩))⟩

theorem hull2 (k2 : Siegel2.F.OperatorAnticommutators) (B : D.Base 3 θ 𝒯) (hy : D.LocalModelGrowth y) : ∃ W, Siegel2.F.Subvariety2 D.X (Siegel2.F.coordForm θ) W ∧
    (∀ t ∈ ball (0 : ℂ) 1, y t ∈ W) ∧ ∀ Z, Siegel2.F.Closed2 D.X (Siegel2.F.coordForm θ) Z → (∀ t ∈ ball (0 : ℂ) 1, y t ∈ Z) → W ⊆ Z := by
  have d1 := logDetDefect B hy
  have hImageSub : ∀ x ∈ y '' ball 0 1, x ∈ D.X := Set.forall_mem_image.2 hy.2.1
  have hWLe3 := (k2 _ _ _ _ _ B.model).1 _ hImageSub ⟨_, 0, mem_ball_self one_pos, rfl⟩ (by
    rintro _ ⟨_, P, -, -, rfl⟩ _ ⟨_, Q, -, -, rfl⟩ e
    exact (((d1 P).analyticOnNhd isOpen_ball).eq_zero_or_eq_zero_of_mul_eq_zero ((d1 Q).analyticOnNhd isOpen_ball)
      (fun t ht => e _ ⟨t, ht, rfl⟩) (convex_ball 0 1).isPreconnected).imp Set.forall_mem_image.2 Set.forall_mem_image.2)
  refine ⟨_, hWLe3, fun t a => ⟨hy.2.1 t a, fun f _ b => b _ ⟨t, a, rfl⟩⟩, ?_⟩
  rintro _ ⟨T, a, rfl⟩ b x c
  exact ⟨c.1, fun f e => c.2 f (a e) (Set.forall_mem_image.2 fun t ht => (b t ht).2 f e)⟩

theorem analytic_disc_dim_bound (k1_2 : Siegel2.F.AdjointPairs) (k2 : Siegel2.F.OperatorAnticommutators) (tensor2 : Siegel2.F.ModelDimensionFormula) (B : D.Base 3 θ 𝒯) (hWLe3 : Siegel2.F.Subvariety2 D.X (Siegel2.F.coordForm θ) W)
    {c₀ : κ} (h : ∀ t ∈ ball (0 : ℂ) 1, y t ∈ W ∧ θ (y t) c₀ ≠ 0) :
    HasTranscendenceDegreeAtMost (Siegel2.F.dim D.X (Siegel2.F.coordForm θ) W) fun t => Siegel2.F.embed2 θ c₀ (y t) := fun j => by
  have h0 : ∃ τ ∈ W, θ τ c₀ ≠ 0 := ⟨_, h 0 (mem_ball_self one_pos)⟩
  have hModel := (tensor2 _ _ _ _ _ B.model).2 W c₀ hWLe3 h0
  have pr := (((k2 _ _ _ _ _ B.model).2 c₀).1 W hWLe3 h0).1
  generalize Siegel2.F.dim D.X (Siegel2.F.coordForm θ) W = d at j hModel
  by_contra e
  have : d + 1 ≤ Siegel2.F.transcendenceRank2 (Siegel2.F.hSegment θ c₀ W) := by
    refine ((k1_2 _ _ pr).1 _).2 ⟨j, fun R a => by_contra fun b => e ⟨R, b, fun t ht => ?_⟩⟩
    have c := MvPolynomial.mem_vanishingIdeal_iff.1 a _ ⟨_, h t ht, rfl⟩
    rw [MvPolynomial.aeval_rename, MvPolynomial.aeval_eq_eval] at c
    exact c
  omega

theorem eq_zero_of_mem_reduce_bot {n : ℕ} {x : Vec2 n ℝ} (a : x ∈ project2 (⊥ : RationalSubspace n)) : x = 0 :=
  (Submodule.span_le (p := ⊥)).2 (Set.forall_mem_image.2 (by
    rintro _ rfl; exact funext fun _ => Rat.cast_zero)) a

theorem dim_pos_of_disk_in_subvariety (ch : N.BoundedFrobeniusPrime) (idealUnit : N.domainAutomorphismProperties) (al : ThetaAlgebraicityFromTorsion) (tensor2 : Siegel2.F.ModelDimensionFormula) (n1 : Siegel2.F.hNPos4) (B : D.Base 3 θ 𝒯) (hy : D.LocalModelGrowth y)
    (hWLe3 : Siegel2.F.Subvariety2 D.X (Siegel2.F.coordForm θ) W) (hPowDiv2 : ∀ t ∈ ball (0 : ℂ) 1, y t ∈ W) : 0 < Siegel2.F.dim D.X (Siegel2.F.coordForm θ) W := by
  have exists_injective_family_of_distinct_fibers : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have x0 := hy.2.1 0 exists_injective_family_of_distinct_fibers
  obtain ⟨no, -⟩ := tensor2 _ _ _ _ _ B.model
  have nb : D.TorsionMatrixCompatibility ⊥ (y 0) := by
    refine ⟨x0, fun _ _ _ e => ?_, fun x e => ?_⟩
    · rw [(Submodule.mem_bot ℚ).1 e, mulVec_zero]; exact zero_mem _
    · rw [eq_zero_of_mem_reduce_bot (cast_mem_realSpan e), mulVec_zero]; exact zero_mem _
  obtain ⟨o, -⟩ := al D 3 κ θ 𝒯 three_pos dvd_rfl B ⊥ (y 0) nb
  have hOrbitRep : ∀ x ∈ orbitSet (D.level2 3) (D.subspaceSlice ⊥ (y 0)), ∃ γ ∈ D.level2 3, x = act2 γ (y 0) := by
    rintro x ⟨γ, a, z, b, c⟩
    exact ⟨γ, a, c.trans (congrArg (act2 γ) (sub_eq_zero.1 (eq_zero_of_mem_reduce_bot b.2)))⟩
  refine Nat.zero_lt_of_lt (((n1 _ _ _ no).2.2.2.2 _ o).2 W hWLe3
    ⟨fun x a => mem_of_closed_of_orthogonal hWLe3.1 (hPowDiv2 0 exists_injective_family_of_distinct_fibers) (subset_of_slice o.1 a) ((B.sep _ x0 _ (subset_of_slice o.1 a)).2 (hOrbitRep x a)),
      fun a => hNormHeight2 ch idealUnit hy one_pos le_rfl ?_⟩)
  have : Countable (SquareMatrix D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
  refine (Set.countable_range fun γ : SquareMatrix D.n ℤ => γ.map (Int.cast : ℤ → ℝ) *ᵥ y 0).mono ?_
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨γ, -, c⟩ := hOrbitRep _ (a (hPowDiv2 t ht))
  exact ⟨γ.1, c.symm⟩
end

theorem slice_eq (overflow_le_bucket_capacity : F.SpecialLieStructure) {U : RationalSubspace D.n} {x : Vec2 D.n ℝ} (hU : D.IsAdmissibleExtension U x) (hm : D.hFinMod U x = D.sd x) :
    D.slice (D.partner x) x = D.slice U x := by
  have a := overflow_le_bucket_capacity D _ _ (torsionCompat_of_admissible hU)
  have b := (overflow_le_bucket_capacity D _ _ (torsionCompat_of_admissible a.2.2.2.2.1)).2.2.2.2.2.2.1
  have c : D.partner x ≤ U := sInf_le (s := {U | D.Sub U ∧ x ∈ project2 U}) hU.2
  have d : D.slice (D.partner x) x ≤ D.slice U x := inf_le_inf_right _ (Submodule.span_mono (Set.image_mono c))
  exact Submodule.eq_of_le_of_finrank_eq d (b.trans (hm.symm.trans a.2.2.2.2.2.2.1.symm))

theorem special_closure_of_analytic_curve (overflow_le_bucket_capacity : F.SpecialLieStructure) (hBlock5 : F.BlockLieProducts) (ch : N.BoundedFrobeniusPrime) (idealUnit : N.domainAutomorphismProperties) (al : ThetaAlgebraicityFromTorsion) (as : AnalyticUniformization) (k1_2 : Siegel2.F.AdjointPairs) (k2 : Siegel2.F.OperatorAnticommutators)
    (tensor2 : Siegel2.F.ModelDimensionFormula) (n1 : Siegel2.F.hNPos4) (t0 : F.LevelThreeSpecialSetDescription) (t1 : F.HeightSizeComparisons) : F.hMulLe17 := by
  rintro D _ κ _ θ 𝒯 M0 hNilpotentComm B rfl V U N v y w hV hy hw rk w0 hWitness hU hm h
  replace t0 := t0 D 3 κ θ 𝒯 M0 hNilpotentComm B rfl
  obtain ⟨c₀, y', w', e0, a1, c1, hw, rk, w0, h⟩ : ∃ (c₀ : κ) (y' : ℂ → Vec2 D.n ℝ) (w' : ℂ → SquareMatrix D.n ℂ), y 0 = y' 0 ∧
      D.LocalModelGrowth y' ∧ (∀ t ∈ ball (0 : ℂ) 1, θ (y' t) c₀ ≠ 0) ∧ Siegel2.IsHolomorphicAtIdentity (partitionEntropy w') ∧ HasTranscendenceDegreeAtMost 1 (partitionEntropy w') ∧
      w' 0 = v.map (Int.cast : ℤ → ℂ) ∧ ∀ t ∈ ball (0 : ℂ) 1, y' t ∈ V ∧ D.PreservesPeriodFlag (w' t) (y' t) := by
    obtain ⟨c₀, r, m, a1⟩ := exists_rescaled_nonvanishing_coord ch idealUnit B hy
    refine ⟨c₀, fun t => y (r * t), fun t => w (r * t), congrArg y (mul_zero r).symm, a1, fun t ht => (m t ht).2, fun i =>
      (hw i).comp (differentiable_id.const_mul r).differentiableOn fun t ht => (m t ht).1, fun j => ?_,
      (congrArg w (mul_zero r)).trans w0, fun t ht => h _ (m t ht).1⟩
    exact (rk j).imp fun P a => ⟨a.1, fun t ht => a.2 _ (m t ht).1⟩
  rw [e0] at hU hm ⊢
  clear e0 hy
  obtain ⟨U', u1, hLeMul, hTripleDiffZero⟩ := as D 3 κ θ 𝒯 M0 hNilpotentComm B _ c₀ a1 c1
  have hT1 := t1 D U U' N v y' w' a1 hw rk w0 hWitness hU u1 fun t ht => ⟨hLeMul t ht, (h t ht).2⟩
  obtain ⟨W, hWLe3, hPowDiv2, hImageEq⟩ := hull2 k2 B a1
  have hTripleZero := hTripleDiffZero _ _ hT1 (analytic_disc_dim_bound k1_2 k2 tensor2 B hWLe3 fun t ht => ⟨hPowDiv2 t ht, c1 t ht⟩)
  obtain ⟨s1, s2⟩ := (hBlock5 D U' _).2 u1
  rw [slice_eq overflow_le_bucket_capacity hU hm] at s2
  obtain ⟨hAlSpec, hAlEq⟩ := al D 3 κ θ 𝒯 M0 hNilpotentComm B _ _ (torsionCompat_of_admissible s1)
  obtain ⟨no, -⟩ := tensor2 _ _ _ _ _ B.model
  refine ⟨W, hWLe3, hPowDiv2 0 (mem_ball_self one_pos), hImageEq V hV fun t ht => (h t ht).1, dim_pos_of_disk_in_subvariety ch idealUnit al tensor2 n1 B a1 hWLe3 hPowDiv2,
    fun x hx => ?_⟩
  have hMem := hImageEq _ hAlSpec.1 (fun t ht =>
    ⟨1, one_mem _, _, ⟨(hLeMul t ht).1, lie_image_span_mono le_sup_left (hLeMul t ht).2⟩, (arithmeticAction_one_apply _).symm⟩) hx
  have hT0 := (t0.2 x (subset_of_slice hWLe3.1 hx)).1.2 ⟨(t0.1 _).2 ⟨_, _, s1, rfl⟩, hMem⟩
  have hN1 := (n1 _ _ _ no).2.2.2.1 _ _ hT0
  have hT0U := (t0.2 _ hU.1).2.1
  rw [hAlEq] at hN1
  rw [hT0U]
  omega

theorem main_of_inputs10 (overflow_le_bucket_capacity : F.SpecialLieStructure) (energyBounds : F.SubvarietyBasicProperties) (hBlock5 : F.BlockLieProducts) (al : ThetaAlgebraicityFromTorsion) (re : AdaptedPolynomialBasis) (hCoverExists : UniformGenusBound) (smul_of_isIntegral : QuadraticProjectionBound) (co : CountingImpliesAnalyticArc)
    (t0 : F.LevelThreeSpecialSetDescription) (t2 : F.hMulLe17) : AdaptedValuationEstimates := by
  intro D κ _ θ 𝒯 B V hV ε e0
  classical
  replace t0 := t0 D 3 κ θ 𝒯 three_pos dvd_rfl B rfl
  have sp : ∀ p ∈ D.X, ∀ q ∈ D.X, NonzeroScalarProportional (θ p) (θ q) → D.pointSpecialClosure q ⊆ D.pointSpecialClosure p := fun p a q b e => by
    obtain ⟨u, w⟩ := (t0.2 p a).1.1
    obtain ⟨U, x, c, d⟩ := (t0.1 _).1 u
    exact (t0.2 q b).1.2 ⟨u, mem_of_closed_of_orthogonal (d ▸ (al D 3 κ θ 𝒯 three_pos dvd_rfl B U x (torsionCompat_of_admissible c)).1.1) w b e⟩
  obtain ⟨c, PP, c0, re⟩ := re D
  choose 𝒞 s1 s2 using fun P => hCoverExists D P c c0
  choose L smul_of_isIntegral using fun P => smul_of_isIntegral D P c c0
  choose C co using fun a => co D 3 κ θ 𝒯 three_pos dvd_rfl B a V (ε / 2) hV (half_pos e0)
  obtain ⟨K, K1, K2⟩ : ∃ K : ℝ, 1 ≤ K ∧ ∀ P ∈ PP, L P ≤ K := (PP.finite_toSet.image L).bddAbove.elim fun K h =>
    ⟨max 1 K, le_max_left _ _, fun P u => le_max_of_le_right (h ⟨P, u, rfl⟩)⟩
  obtain ⟨A, hA⟩ : ∃ A : Finset D.NilpotentConeData, ∀ P ∈ PP, ∀ a ∈ 𝒞 P, a ∈ A := ⟨PP.biUnion fun P => (s1 P).toFinset,
    fun P u a w => Finset.mem_biUnion.2 ⟨P, u, (s1 P).mem_toFinset.2 w⟩⟩
  refine ⟨(∑ a ∈ A, C a) * K ^ (ε / 2), fun r T S T1 hS hp hc => ?_⟩
  have hMulLe17 : (1 : ℝ) ≤ T := Nat.one_le_cast.2 T1
  choose! q cartanForm_map_one complement_mul_add theta_structure_properties using fun p (u : p ∈ S) => show ∃ q, NonzeroScalarProportional (θ p) (θ q) ∧ D.pointSpecialClosure q = D.pointSpecialClosure p ∧
      ∃ P ∈ PP, D.IntegralChangeOfBasis P c q by
    have a := subset_of_slice hV (hS p u).1
    obtain ⟨γ, b, P, d, e⟩ := re p a
    have f := (B.sep _ a _ e.1).2 ⟨γ, b, rfl⟩
    exact ⟨_, f, (sp _ a _ e.1 f).antisymm (sp _ e.1 _ a (orthogonal_symm2 f)), P, d, e⟩
  choose! v hWitness using fun x (u : x ∈ S.image q) => show ∃ v : SquareMatrix D.n ℤ, (x ∈ V ∧ D.sd x = r ∧ ∃ a ∈ A, x ∈ a.set) ∧
      (∀ i j, |(v i j : ℝ)| ≤ K * T ^ 2) ∧ ∃ U N, D.IsAdmissibleExtension U x ∧ D.hFinMod U x = D.sd x ∧ D.IsCellProjection U N v by
    obtain ⟨p, u', rfl⟩ := Finset.mem_image.1 u
    replace u := u'
    obtain ⟨a1, a2, N, a3, hMulLeftLe⟩ := hS p u
    obtain ⟨P, b1, hPBound⟩ := theta_structure_properties p u
    rw [← complement_mul_add p u] at a2 hMulLeftLe
    obtain ⟨U, c1, c2, hUSpec⟩ := ((t0.2 _ hPBound.1).2.2 N).1 hMulLeftLe
    obtain ⟨v, d1, d2⟩ := smul_of_isIntegral P U _ N hPBound (torsionCompat_of_admissible c1) hUSpec
    exact ⟨v, ⟨mem_of_closed_of_orthogonal hV a1 hPBound.1 (cartanForm_map_one p u), (t0.2 _ hPBound.1).2.1.symm.trans a2, (s2 P _ hPBound).imp fun a w =>
      ⟨hA P b1 a w.1, w.2⟩⟩, fun i j => (d1 i j).trans (by have := K2 P b1; gcongr), U, N, c1, c2, hUSpec.1, d2⟩
  obtain ⟨a, -, ha⟩ := Finset.exists_lt_of_sum_lt (s := A) (f := fun a => C a * (K * T ^ 2) ^ (ε / 2))
    (g := fun a => (((S.image q).filter (· ∈ a.set)).card : ℝ)) (by
      rw [← Finset.sum_mul, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity), ← mul_assoc, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero]
      refine hc.trans_le ?_
      rw [← Finset.card_image_of_injOn (f := q) fun p u p' u' e => hp p u p' u' (by
        obtain ⟨s, a, b⟩ := cartanForm_map_one p u
        obtain ⟨s', a', b'⟩ := orthogonal_symm2 (cartanForm_map_one p' u')
        exact ⟨s' * s, mul_ne_zero a' a, by rw [b', ← e, b, smul_smul]⟩)]
      exact_mod_cast (Finset.card_le_card fun x u => Finset.mem_biUnion.2 ((hWitness x u).1.2.2.imp fun a w =>
        ⟨w.1, Finset.mem_filter.2 ⟨u, w.2⟩⟩)).trans Finset.card_biUnion_le)
  obtain ⟨x, x1, x', hXMem, y, w, hOneLeY, y2, rfl, hCubeAux, hTripleLeQuadruple, hAuxiliary⟩ := co a _ _ v (by nlinarith) (fun x u => by
    obtain ⟨a1, a2, U, N, a3, -, hMulLeftLe⟩ := hWitness x (Finset.mem_filter.1 u).1
    exact ⟨a1.1, (Finset.mem_filter.1 u).2, ((overflow_le_bucket_capacity D U x (torsionCompat_of_admissible a3)).2.2.2.2.2.2.2.2 N _ hMulLeftLe x a3.1).2 (torsionCompat_of_admissible a3), a2⟩) ha
  replace x1 := (Finset.mem_filter.1 x1).1
  obtain ⟨a1, -, U, N, a3, hMulLeftLe, hSpecTail⟩ := hWitness x' (Finset.mem_filter.1 hXMem).1
  have exists_injective_family_of_distinct_fibers : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have b1 := mem_lie_domain_iff_admissible overflow_le_bucket_capacity energyBounds a3 (((overflow_le_bucket_capacity D U _ (torsionCompat_of_admissible a3)).2.2.2.2.2.2.2.2 N _ hSpecTail _ (hOneLeY.2.1 0 exists_injective_family_of_distinct_fibers)).1 (hCubeAux ▸ (hAuxiliary 0 exists_injective_family_of_distinct_fibers).2))
  obtain ⟨W, hFirstCond, hSum, hThirdCond⟩ := t2 D 3 κ θ 𝒯 three_pos dvd_rfl B rfl V U N _ y w hV hOneLeY y2 hTripleLeQuadruple hCubeAux hSpecTail (((hBlock5 D U _).1 a3).1 _ b1)
    (((energyBounds D U _ (torsionCompat_of_admissible a3)).1 _ b1).2.trans (hMulLeftLe.trans (a1.2.1.trans (hWitness _ x1).1.2.1.symm))) hAuxiliary
  obtain ⟨p, u, e⟩ := Finset.mem_image.1 x1
  rw [← e] at hSum hThirdCond
  exact ⟨p, u, W, hFirstCond, mem_of_closed_of_orthogonal hFirstCond.1 hSum (subset_of_slice hV (hS p u).1) (orthogonal_symm2 (cartanForm_map_one p u)), complement_mul_add p u ▸ hThirdCond⟩

end PureShimura2.negStep
