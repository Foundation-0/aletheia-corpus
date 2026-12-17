/- Reading edition
Proves the projection and complex-structure relations on the domain, holomorphy of
homogeneous functions along sections, and vanishing of derivatives when the coordinate
derivatives vanish. These feed a reduction statement built from adapted valuation
estimates.
-/

import P.PureShimura.M.ModularSectionsAndPrimeFieldClosure

set_option autoImplicit false
noncomputable section
namespace PureShimura2.Lattice3.Reduction25
open Matrix MvPowerSeries PureShimura2.MatrixGroup PureShimura2.ModPFrobenius
open PureShimura2.MatrixGroup.AuxiliaryBounds hiding X ext
open normProduct (Place2 IsBoundedIsogeny Eqv isAdaptedTripleBlock IsAdaptedSelfCentralizingSubspace queryKey ratMatrixToComplex translateWitt coprimeLevelSet inSomeLocalChart LocalAlgebraicChart Control UniformResiduesBelowDepth ResidueProductClosure commonUnitTranslate)
open Filter Topology Complex PureShimura2.L
variable {D : Datum2} {C : D.ThetaFamilyData} {T : AuxiliaryBounds} {o : TorsionExponents T D} {m : T.termModel} {M p j : ℕ} {c y : Vec2 D.n ℝ} {V : ValuationSubring ℂ} {ξ : Vec2 D.n ℂ}

theorem projection_complexStructure_relations (h : y ∈ D.X) : D.pm y * D.complexAdjoint y = -I • D.pm y ∧ D.pm y * D.pm y = D.pm y := by
  have a : D.pm y * D.complexAdjoint y = -I • D.pm y := by
    rw [Datum2.pm, smul_mul_assoc, sub_mul, smul_mul_assoc, ← pow_succ, ← sq, show D.complexAdjoint y ^ (2 + 1) = -D.complexAdjoint y from ad_complex_cube (connectedComponentIn_subset _ _ h)]
    match_scalars <;> ring_nf
    simp; norm_num
  refine ⟨a, ?_⟩
  nth_rw 2 [Datum2.pm]
  rw [mul_smul_comm, mul_sub, mul_smul_comm, sq, ← mul_assoc, a, smul_mul_assoc, a]
  match_scalars; ring_nf; simp
theorem holomorphic_ev_section_of_homogeneous {f : T.R} (d : T.extendedDegree j f) : D.IsHolomorphicAtIdentity fun y => T.ev (o.sec y) f :=
  let ⟨_, a, b⟩ := T.exists_finite_valuation_conditions f
  let ⟨M, M0, h⟩ := (o.op _).1 a
  ((o.coordForm M j _ M0).2 ⟨1, 1, fun _ => f, fun _ => ⟨d, fun a γ k e => b a (h a γ k e)⟩, by simp⟩).1.1
theorem deriv_eq_zero2 (u0 : UniformConstantsImplication) (G : TaggedIndex m V p) {a I} (k : a ∈ m.χ) {γ : ℂ → T.X} (u : T.ev (γ 0) (logHeight2 m a I) ≠ 0)
    (h : ∀ j f, T.extendedDegree j f → DifferentiableAt ℂ (fun s => T.ev (γ s) f) 0) (z : ∀ b, deriv (fun s => T.ev (γ s) (m.z (I b))) 0 = 0) (f : T.R) :
    deriv (fun s => T.ev (γ s) f) 0 = 0 := by
  have d : ∀ f, DifferentiableAt ℂ (fun s => T.ev (γ s) f) 0 := fun f => by
    obtain ⟨N, g, a, rfl⟩ := T.inducedMap f
    simp only [map_sum]
    exact .fun_sum fun j _ => h j _ (a j)
  letI : Module T.R ℂ := Module.compHom ℂ (T.ev (γ 0) : T.R →+* ℂ)
  obtain ⟨N, z⟩ := (u0 T m V p G a k I ℂ).1 (AddMonoidHom.mk' (fun f => deriv (fun s => T.ev (γ s) f) 0) fun f g => by
      simp only [map_add, deriv_fun_add (d f) (d g)]) (fun f g => by
      show deriv _ _ = T.ev (γ 0) f * deriv _ _ + T.ev (γ 0) g * deriv _ _
      simp only [map_mul, deriv_fun_mul (d f) (d g)]; ring)
    (fun a => show deriv _ _ = 0 by simp only [AlgHom.commutes, deriv_const]) z f
  exact (mul_eq_zero.1 z).resolve_left fun t => u (pow_eq_zero_iff'.1 ((map_pow (T.ev (γ 0)) _ N).symm.trans t)).1
theorem hVertical (M0 : 0 < M) (hCubeMul : 3 ∣ M) (is : Is o 1 C M m) {w} (a : D.LocalModelGrowth w) {γ : ℂ → T.X} (e : ∀ᶠ t in 𝓝 0, o.pr (γ t) = w t)
    (h : ∀ i, HasDerivAt (fun s => T.ev (γ s) (m.z i)) 0 0) (i) : deriv (fun t => D.co D.y₀ (w t) i) 0 = 0 := by
  obtain ⟨n, ε, v, -⟩ := is.hVertical
  have B := (C.base M M0 hCubeMul).1
  obtain ⟨i₀, i0⟩ := exists_ev_ne_zero m (γ 0)
  have d := fun k => (differentiableAt_comp_of_holomorphic2 (B.holomorphic k).1 a.2.1 (differentiableAt_coord_basepoint a)).hasDerivAt
  simp only [show ∀ y, translateWitt (D' := D) 1 y = y from fun y => (congrArg (· *ᵥ y) realMatrix_one).trans (one_mulVec y), Fin.prod_univ_succ] at v
  have z : C.θ M (w 0) (ε i₀ 0) ≠ 0 := let ⟨_, v⟩ := v (γ 0); e.self_of_nhds ▸ left_ne_zero_of_mul (right_ne_zero_of_mul (v i₀ ▸ i0))
  refine B.theta_tangent_eq_zero_of_proportional w a (deriv (fun t => C.θ M (w t) (ε i₀ 0)) 0 / C.θ M (w 0) (ε i₀ 0)) (fun k => ?_) i
  have q : (fun s => T.ev (γ s) (m.z i₀) * C.θ M (w s) k) =ᶠ[𝓝 0]
      fun s => T.ev (γ s) (m.z (ε.symm (Fin.cons k (Fin.tail (ε i₀))))) * C.θ M (w s) (ε i₀ 0) := e.mono fun s e => by
    obtain ⟨u, v⟩ := v (γ s)
    simp only [v, e, ε.apply_symm_apply, Fin.cons_zero, Fin.cons_succ, Fin.tail]; ring
  have q0 := q.self_of_nhds
  have := ((h i₀).fun_mul (d k)).unique (((h _).fun_mul (d _)).congr_of_eventuallyEq q)
  rw [div_mul_eq_mul_div, eq_div_iff z]
  refine mul_left_cancel₀ i0 ?_
  linear_combination C.θ M (w 0) (ε i₀ 0) * this - deriv (fun t => C.θ M (w t) (ε i₀ 0)) 0 * q0
variable (ch : N.BoundedFrobeniusPrime) (idealUnit : N.domainAutomorphismProperties)
include ch idealUnit
theorem admissible_e2_coord (h : y ∈ D.X) (k : c ∈ D.X) : N.isAutomorphismMatrix D (D.e2 (D.co y c)) := (idealUnit D).1 _ (((idealUnit D).2.2 _ h).2.1 _ (((ch D).1 _ h).2 c k).1)
theorem chart2 (hbMem : N.AdaptedValuationEstimates) {y₁ y₂} (h₁ : y₁ ∈ D.X) (h₂ : y₂ ∈ D.X) (h : c ∈ D.X) : ∃ Ψ : Vec2 D.n ℂ → Vec2 D.n ℂ, ∀ᶠ ξ in 𝓝 (D.co y₁ c),
    DifferentiableAt ℂ Ψ ξ ∧ ∀ x ∈ D.X, D.co y₁ x = ξ → D.co y₂ x = Ψ ξ := by
  have k := ((ch D).1 _ h₁).2
  have u := fun x => admissible_e2_coord ch idealUnit (c := x) h₁
  obtain ⟨Φ, hPhiCondition, -, ev⟩ := hbMem D _ h₂ _ h
  have i := mul_nonsing_inv _ (u _ h).1
  have i' := harm.inv2 (u _ h).2 i
  generalize (D.e2 (D.co y₁ c))⁻¹ = B at i i'
  have d : Differentiable ℂ fun ξ i j => (D.e2 ξ * B) i j := differentiable_pi.2 fun i => differentiable_pi.2 fun j => by
    simp only [Datum2.e2, ad, sq, mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    fun_prop
  refine ⟨Φ ∘ fun ξ i j => (D.e2 ξ * B) i j, ((d.continuous.tendsto _).eventually (Eq.mpr (congrArg (Filter.Eventually _ <| 𝓝 ·) i)
    (hPhiCondition.eventually_analyticAt.and (ev _ self_mem_nhdsWithin)))).mono fun ξ e => ⟨e.1.differentiableAt.comp ξ (d ξ), ?_⟩⟩
  rintro x b rfl
  have g : N.isAutomorphismMatrix D (D.e2 (D.co y₁ x) * B) := ⟨det_mul _ B ▸ (u _ b).1.mul (isUnit_det_of_left_inverse i), harm.mul (u _ b).2 i'⟩
  obtain ⟨y, -, e1, e2⟩ := e.2 g
  exact (congrArg _ ((((idealUnit D).2.2 _ h).2.2.2 _ y g e1).1 x (((((idealUnit D).2.2 _ h₁).2.2.2 _ _ (u _ h) (k _ h).2.1).2.1 _ _ g).2 (by
    rw [mul_assoc, mul_eq_one_comm.1 i, mul_one]; exact (k _ b).2.1)))).trans e2
theorem joinedRays (hbMem : N.AdaptedValuationEstimates) (h : c ∈ D.X) : ∃ Λ : Vec2 D.n ℂ →L[ℂ] Vec2 D.n ℂ, ∀ ξ, D.pm c *ᵥ ξ = ξ → ξ ≠ 0 → Λ ξ ≠ 0 ∧ ∃ (r : ℂ) (w : _), r ≠ 0 ∧ D.LocalModelGrowth w ∧
    w 0 = c ∧ (∀ t ∈ Metric.ball (0 : ℂ) 1, D.co c (w t) = (t * r) • ξ) ∧ HasDerivAt (fun t => D.co D.y₀ (w t)) (r • Λ ξ) 0 := by
  have m0 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have c0 : D.co c c = 0 := by simp [Datum2.co, Datum2.pm, Datum2.complexAdjoint, sq, smul_mulVec, sub_mulVec, ← mulVec_mulVec, ad_mulVec_self]
  obtain ⟨Ψ, a⟩ := chart2 ch idealUnit hbMem h m0 h
  obtain ⟨hComparison, a'⟩ := chart2 ch idealUnit hbMem m0 h h
  have k := ((ch D).1 _ h).2
  have n := (k c h).2.2.2 _ self_mem_nhdsWithin
  rw [c0] at a n
  refine ⟨fderiv ℂ Ψ 0, fun ξ e z => ?_⟩
  have l : Tendsto (fun t : ℂ => t • ξ) (𝓝 0) (𝓝 0) := (continuous_id.smul continuous_const).tendsto' _ _ (zero_smul ℂ ξ)
  obtain ⟨r, hRPos11, b⟩ := Metric.eventually_nhds_iff_ball.1 ((l.eventually a).and ((tendsto_nhdsWithin_iff.2 ⟨l, .of_forall fun t =>
    show D.pm c *ᵥ t • ξ = t • ξ by rw [mulVec_smul, e]⟩).eventually n))
  replace b := fun t (u : t ∈ Metric.ball (0 : ℂ) 1) => b (t * r) (by simpa [abs_of_pos hRPos11, hRPos11] using u)
  choose! w hWidthBound hWEq13 using fun t u => (b t u).2
  have o := Metric.mem_ball_self (x := (0 : ℂ)) one_pos
  have B := Metric.ball_mem_nhds (0 : ℂ) one_pos
  have r1 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hRPos11.ne'
  have w0 : w 0 = c := (((idealUnit D).2.2 _ h).2.2.2 _ c (admissible_e2_coord ch idealUnit h h) (k c h).2.1).1 _ (by
    rw [c0.trans ((hWEq13 0 o).trans (by simp)).symm]; exact (k _ (hWidthBound 0 o)).2.1)
  have s : ∀ t : ℂ, HasDerivAt (fun t : ℂ => (t * r) • ξ) ((r : ℂ) • ξ) t := fun t => (hasDerivAt_mul_const (r : ℂ)).smul_const ξ
  have q : ∀ t ∈ Metric.ball (0 : ℂ) 1, D.co D.y₀ (w t) = Ψ ((t * r) • ξ) := fun t u => (b t u).1.2 _ (hWidthBound t u) (hWEq13 t u)
  have d : HasDerivAt (fun t => D.co D.y₀ (w t)) ((r : ℂ) • fderiv ℂ Ψ 0 ξ) 0 := by
    simpa using ((b 0 o).1.1.hasFDerivAt.comp_hasDerivAt 0 (s 0)).congr_of_eventuallyEq (mem_of_superset B q)
  refine ⟨fun t => smul_ne_zero r1 z ?_, r, w, r1, ⟨differentiableOn_pi.1 fun t u =>
    (((b t u).1.1.comp t (s t).differentiableAt).differentiableWithinAt).congr q (q t u), hWidthBound, 1 / 2, by norm_num, fun t =>
    smul_ne_zero (mul_ne_zero (by norm_num) r1) z ((hWEq13 (1 / 2) (by norm_num)).symm.trans (by rw [t, w0, c0]))⟩, w0, hWEq13, d⟩
  rw [← w0] at a'
  refine ((s 0).unique ((a'.self_of_nhds.1.hasFDerivAt.comp_hasDerivAt 0 d).congr_of_eventuallyEq ?_)).trans (by simp [t])
  filter_upwards [d.continuousAt.tendsto.eventually a', B] with t u v
  exact (hWEq13 t v).symm.trans (w0 ▸ u.2 _ (hWidthBound t v) rfl)

theorem reduction_statement_of_inputs (hbMem : N.AdaptedValuationEstimates) (overflow_le_bucket_capacity : F.SpecialLieStructure) (energyBounds : F.SubvarietyBasicProperties) (full_model_reduction_of_tower : isBoundedMeasurable2.FullModelReductionAbove) (u0 : UniformConstantsImplication) : TangentExpressionsSpanAll := by
  intro D C M T o m M0 hCubeMul is c 𝔱 hTCondition a k J u
  have h := hTCondition.1.1
  obtain ⟨p, V, G, -⟩ := exists_common_prime_valuation (full_model_reduction_of_tower T m o.can.1) (full_model_reduction_of_tower T m o.can.1)
  obtain ⟨Λ, hΛ⟩ := joinedRays ch idealUnit hbMem h
  choose φ hPhiDiff4 hPhiEq17 using fun i => holomorphic_ev_section_of_homogeneous (o := o) (m.hOneLeZ2 i)
  have B := Metric.ball_mem_nhds (0 : ℂ) one_pos
  obtain ⟨d, hd⟩ : ∃ d : Vec2 D.n ℂ →ₗ[ℂ] Fin (T.n + 1) → ℂ, ∀ w (r : ℂ) ξ, D.LocalModelGrowth w → w 0 = c → HasDerivAt (fun t => D.co D.y₀ (w t)) (r • Λ ξ) 0 →
      ∀ b, HasDerivAt (fun t => T.ev (o.sec (w t)) (m.z (J b))) (r * d ξ b) 0 :=
    ⟨LinearMap.pi fun b => (fderivWithin ℂ (φ (J b)) (D.co D.y₀ '' D.X) (D.co D.y₀ c)).toLinearMap ∘ₗ Λ.toLinearMap, by
      rintro w r ξ a rfl e b
      simpa using (((hPhiDiff4 (J b) _ ⟨_, h, rfl⟩).hasFDerivWithinAt.comp_hasDerivWithinAt 0 (e.hasDerivWithinAt (s := Metric.ball 0 1)) fun t u =>
        Set.mem_image_of_mem _ (a.2.1 t u)).hasDerivAt B).congr_of_eventuallyEq (mem_of_superset B fun t u => hPhiEq17 _ _ (a.2.1 t u))⟩
  have pp : ∀ η, D.pm c *ᵥ D.pm c *ᵥ η = D.pm c *ᵥ η := fun η => by rw [mulVec_mulVec, (projection_complexStructure_relations h).2]
  generalize hW : Submodule.span ℂ (⋃ U, ⋃ _ : isAdaptedTripleBlock c 𝔱 U, LatticeExpression c o m J U) = W
  have hGeneratorsMemW : ∀ U, isAdaptedTripleBlock c 𝔱 U → ∀ ξ ∈ LatticeExpression c o m J U, ξ ∈ W := fun U k ξ e => hW ▸ Submodule.subset_span (Set.mem_iUnion₂.2 ⟨U, k, e⟩)
  have hImageMemW : ∀ x, d (D.pm c *ᵥ permutationTags (ad D.L ℝ c *ᵥ x)) ∈ W := fun x => hTCondition.2.2.trans (iSup₂_le (a := (W.restrictScalars ℝ).comap
      ((d ∘ₗ (D.pm c).mulVecLin).restrictScalars ℝ ∘ₗ ofRealAm.toLinearMap.compLeft _)) fun U k x b => show d (D.pm c *ᵥ permutationTags x) ∈ W by
    by_cases z : D.pm c *ᵥ permutationTags x = 0
    · rw [z, map_zero]; exact zero_mem _
    obtain ⟨-, r, w, hRPos11, a, w0, e, e'⟩ := hΛ _ (pp _) z
    have s : ∀ x ∈ project2 U, permutationTags x ∈ degreeBlock U := fun x m => mem_rationalSpan_iff_forall_functional.2 fun φ => mem_real_span_iff_rho_add_central.1 m (φ.comp (ofRealAm.toLinearMap.restrictScalars ℚ))
    have n := ad_mulVec_mem_of_generators k.1.1.2.2
    refine (W.smul_mem_iff hRPos11).1 (hGeneratorsMemW U k _ (.inr ⟨w, a, w0, fun t v => ((overflow_le_bucket_capacity D U c k.1.1).2.2.2.2.2.1 _ (a.2.1 t v)).2
      (e t v ▸ Submodule.smul_mem _ _ ⟨?_, _, rfl⟩), funext fun b => (hd w r _ a w0 e' b).deriv.symm⟩))
    simp only [Datum2.pm, Datum2.complexAdjoint, sq, smul_mulVec, sub_mulVec, ← mulVec_mulVec, ad_complexify, ← complexify_mulVec2]
    exact Submodule.smul_mem _ _ (sub_mem (Submodule.smul_mem _ _ (s _ (n _ b))) (s _ (n _ (n _ b))))) ⟨x, rfl⟩
  have hTopCondition : ∀ y ∈ D.X, D.TorsionMatrixCompatibility ⊤ y := fun y h => ⟨h, fun _ _ _ _ => trivial, fun _ _ => mem_realSpan_top⟩
  let E := (LinearMap.toSpanSingleton ℂ _ fun b => T.ev (o.sec c) (m.z (J b))).coprod (d ∘ₗ (D.slice ⊤ c).subtype)
  have : Function.Surjective E := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    rw [Module.finrank_prod, (overflow_le_bucket_capacity D ⊤ c (hTopCondition c h)).2.2.2.2.2.2.1, ((energyBounds D ⊤ _ (hTopCondition _ (mem_connectedComponentIn D.mem))).1 c ⟨h, mem_realSpan_top⟩).2, Datum2.hFinMod,
      show project2 ⊤ = ⊤ from eq_top_iff.2 fun _ _ => mem_realSpan_top, top_inf_eq, Module.finrank_self, Module.finrank_fin_fun, add_comm, o.can.2]; rfl)).1
    ((injective_iff_map_eq_zero E).2 (by
      rintro ⟨s, _, q, η, rfl⟩ e
      replace e : ∀ b, s * T.ev (o.sec c) (m.z (J b)) + d (D.pm c *ᵥ η) b = 0 := congrFun e
      have z : D.pm c *ᵥ η = 0 := by_contra fun z => by
        obtain ⟨n, r, w, hRPos11, a, rfl, -, e'⟩ := hΛ _ (pp _) z
        have x := (hasDerivAt_mul_const (x := 0) (r * s)).cexp
        have dg : ∀ j f, T.extendedDegree j f → DifferentiableAt ℂ (fun t => T.ev (Units.mk0 _ (exp_ne_zero (t * (r * s))) • o.sec (w t)) f) 0 := fun j f g => by
          simp only [show ∀ s y, T.ev (s • y) f = _ from g]
          exact (x.differentiableAt.fun_pow j).fun_mul (differentiableAt_comp_of_holomorphic2 (holomorphic_ev_section_of_homogeneous g) a.2.1 (differentiableAt_coord_basepoint a))
        have := deriv_eq_zero2 u0 G k (I := J) (by simpa using u) dg fun b => by
          simp only [ev_smul_coord]
          exact (x.fun_mul (hd w r _ a rfl e' b)).deriv.trans (by simp; linear_combination r * e b)
        exact smul_ne_zero hRPos11 n (funext fun i => (hasDerivAt_pi.1 e' i).deriv.symm.trans (hVertical M0 hCubeMul is a
          (mem_of_superset B fun t v => (pr_smul4 _ _).trans (o.sc _ (a.2.1 t v)).1) (fun i => this _ ▸ (dg 1 _ (m.hOneLeZ2 i)).hasDerivAt) i))
      refine Prod.ext ((mul_eq_zero.1 (by simpa [z] using e 0)).resolve_right fun t => u (by simp [logHeight2, t])) (Subtype.ext z)))
  refine eq_top_iff.2 fun v _ => ?_
  obtain ⟨⟨s, _, q, η, rfl⟩, rfl⟩ := this v
  refine add_mem (W.smul_mem s (hGeneratorsMemW ⊥ ⟨⟨⟨h, fun _ _ _ b => ?_, fun _ b => ?_⟩, fun _ _ _ => bot_le⟩, fun _ _ _ b => ?_, by simp, fun _ b _ => b⟩ _
    (.inl rfl))) (show d (D.pm c *ᵥ η) ∈ W from ?_)
  · rw [b, mulVec_zero]; exact zero_mem _
  · rw [b, show countable_algebraicClosure_rat (0 : Vec2 D.n ℚ) = 0 from funext fun _ => Rat.cast_zero, mulVec_zero]; exact zero_mem _
  · rw [b, mulVec_zero]; exact zero_mem _
  simp only [complexify_mulVec2, ← ad_complexify, mulVec_mulVec, show D.pm c * ad D.L ℂ (permutationTags c) = _ from (projection_complexStructure_relations h).1, smul_mulVec, map_smul,
    W.smul_mem_iff (neg_ne_zero.2 I_ne_zero)] at hImageMemW
  rw [show η = permutationTags (re ∘ η) + I • permutationTags (im ∘ η) from funext fun i => (re_add_im (η i)).symm.trans (congrArg _ (mul_comm _ _)), mulVec_add,
    mulVec_smul, map_add, map_smul]
  exact add_mem (hImageMemW _) (W.smul_mem _ (hImageMemW _))

end PureShimura2.Lattice3.Reduction25
