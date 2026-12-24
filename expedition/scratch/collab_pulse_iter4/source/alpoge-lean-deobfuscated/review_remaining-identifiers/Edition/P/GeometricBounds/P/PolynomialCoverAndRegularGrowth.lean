/- Reading edition
Combines finite polynomial fibers, holomorphic local branches, and growth estimates to
establish a finite cover with regular evaluation functions on its complex points.
-/

import P.GeometricBounds.L.LogFormReductionAssembly
import P.Hyperbolicity.P.PolynomialEvaluationGrowthBounds
import P.Hyperbolicity.P.PolynomialGrowthLipschitzDuplicate

noncomputable section

open Metric Set Filter Topology

namespace ArithmeticCore.MilnorWood2.ArithmeticModel
open Hyperbolic2 (ComplexVec normSq2 PeriodRepresentation RootMonodromy evalAt4 evalPolynomialAtParams complexifyPolynomial)

variable {n : ℕ}

private theorem finite_period_equation_fiber (Z : PeriodRepresentation n) (basePoint28 : ComplexVec n) :
    {p : ComplexVec n × ℂ | p.1 = basePoint28 ∧ evalAt4 Z.eqn p = 0}.Finite := by
  refine ((Polynomial.finite_setOfPred_isRoot ((Z.monic.map (MvPolynomial.eval basePoint28)).ne_zero)).image
    fun s => (basePoint28, s)).subset ?_
  rintro ⟨ξ, s⟩ ⟨rfl, hs⟩
  refine ⟨s, ?_, rfl⟩
  simpa [Polynomial.IsRoot, Polynomial.eval_map, evalAt4] using hs

private theorem is_local_homeomorph_of_local_inverses {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {g : E → X}
    (hg : Continuous g) (h : ∀ x : E, ∃ B : Set X, IsOpen B ∧ g x ∈ B ∧ ∃ σ : X → E, ContinuousOn σ B ∧
      (∀ y ∈ B, g (σ y) = y) ∧ ∀ᶠ x' in 𝓝 x, σ (g x') = x') : IsLocalHomeomorph g := by
  refine IsLocalHomeomorph.mk g fun x => ?_
  obtain ⟨B, hB, hxB, σ, hSigmaCont2, hSectionProp, homogeneousEvaluation⟩ := h x
  obtain ⟨V, hVSubset, hV, hxV⟩ := mem_nhds_iff.1 homogeneousEvaluation
  let e : OpenPartialHomeomorph E X :=
    { toFun := g
      invFun := σ
      source := V ∩ g ⁻¹' B
      target := B ∩ σ ⁻¹' V
      map_source' := fun x' hx' => ⟨hx'.2, by
        show σ (g x') ∈ V
        rw [show σ (g x') = x' from hVSubset hx'.1]; exact hx'.1⟩
      map_target' := fun y hy => ⟨hy.2, by
        show g (σ y) ∈ B
        rw [hSectionProp y hy.1]; exact hy.1⟩
      left_inv' := fun x' hx' => hVSubset hx'.1
      right_inv' := fun y hy => hSectionProp y hy.1
      open_source := hV.inter (hB.preimage hg)
      open_target := hSigmaCont2.isOpen_inter_preimage hB hV
      continuousOn_toFun := hg.continuousOn
      continuousOn_invFun := hSigmaCont2.mono inter_subset_left }
  exact ⟨e, ⟨hxV, hxB⟩, fun _ _ => rfl⟩

private theorem is_covering_map_on_period_projection (hS : RootMonodromy) (Z : PeriodRepresentation n) :
    IsCoveringMapOn (fun q : Z.periodPoints2 => q.1.1) {ξ | MvPolynomial.eval ξ Z.additional_joint_input_proof ≠ 0} := by
  set S : Set (ComplexVec n) := {ξ | MvPolynomial.eval ξ Z.additional_joint_input_proof ≠ 0}
  have hSo : IsOpen S := isOpen_ne_fun (MvPolynomial.continuous_eval Z.additional_joint_input_proof) continuous_const
  have hcont : Continuous (evalAt4 Z.eqn) := (Hyperbolic2.eqn_spec.differentiable_eval_two_params_vars Z.eqn).continuous
  refine IsCoveringMapOn.of_isCoveringMap_subtype hSo (fun q => q.2.2) ?_
  set g : Z.periodPoints2 → S := fun q => ⟨q.1.1, q.2.2⟩
  have hContinuousG : Continuous g := (continuous_fst.comp continuous_subtype_val).subtype_mk _
  have hclosed : IsClosedMap g := by
    refine (isProperMap_iff_isCompact_preimage.2 ⟨hContinuousG, fun K hK => ?_⟩).isClosedMap
    have hK' : IsCompact (Subtype.val '' K : Set (ComplexVec n)) := hK.image continuous_subtype_val
    obtain ⟨rootBound, rightFactor, hRootAux, hRootBound9⟩ := Hyperbolic2.eqn_spec.exists_root_bound_of_monic Z.eqn Z.monic
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 hK'.isBounded
    have himage : Subtype.val '' (g ⁻¹' K) = {p : ComplexVec n × ℂ | p.1 ∈ Subtype.val '' K ∧ evalAt4 Z.eqn p = 0} := by
      ext p
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨⟨g q, hq, rfl⟩, q.2.1⟩
      · rintro ⟨⟨y, hy, hyp⟩, hp⟩
        have hmem : p ∈ Z.periodPoints2 := ⟨hp, by rw [← hyp]; exact y.2⟩
        refine ⟨⟨p, hmem⟩, ?_, rfl⟩
        have : g ⟨p, hmem⟩ = y := Subtype.ext hyp.symm
        show g ⟨p, hmem⟩ ∈ K
        rw [this]; exact hy
    rw [Subtype.isCompact_iff, himage]
    refine Metric.isCompact_of_isClosed_isBounded
      ((hK'.isClosed.preimage continuous_fst).inter (isClosed_eq hcont continuous_const)) ?_
    refine (hK'.isBounded.prod (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := rootBound * (1 + M) ^ rightFactor))).subset ?_
    rintro p ⟨hp1, hp2⟩
    refine ⟨hp1, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (hRootBound9 p.1 p.2 hp2).trans ?_
    have := hM p.1 hp1
    gcongr
  have hfin : ∀ y ∈ (univ : Set S), (g ⁻¹' {y}).Finite := by
    intro y _
    refine Set.Finite.of_finite_image ?_ Subtype.val_injective.injOn
    refine (finite_period_equation_fiber Z y.1).subset ?_
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨congrArg Subtype.val hq, q.2.1⟩
  have hloc : IsLocalHomeomorph g := by
    classical
    refine is_local_homeomorph_of_local_inverses hContinuousG fun q => ?_
    obtain ⟨a, ha⟩ := ((hS n 0 0 Z Fin.elim0).2.2).exists
    obtain ⟨-, -, t, hTBound, hTEval, -⟩ := ha q.1 q.2
    set r := Z.scaledEvalPower a q.1.1
    have hNormSqNonneg5 : 0 ≤ normSq2 q.1.1 := Finset.sum_nonneg fun _ _ => by positivity
    have hr0 : 0 < r := pow_pos (div_pos (norm_pos_iff.2 q.2.2) (pow_pos (by linarith) _)) _
    have huniq := (hS n 0 0 Z Fin.elim0).2.1 q.1 q.2 _ t hTBound (mem_ball_self hr0) hTEval
    let σ : S → Z.periodPoints2 := fun y => if h : y.1 ∈ ball q.1.1 r then ⟨(y.1, t y.1), hTBound.2.2 y.1 h⟩ else q
    refine ⟨Subtype.val ⁻¹' ball q.1.1 r, isOpen_ball.preimage continuous_subtype_val, mem_ball_self hr0, σ,
      ?_, ?_, ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      have heq : (Subtype.val ⁻¹' ball q.1.1 r).domRestrict σ =
          fun y => ⟨(y.1.1, t y.1.1), hTBound.2.2 y.1.1 y.2⟩ := by
        funext y
        have hy : dist y.1.1 q.1.1 < r := y.2
        simp [σ, Set.domRestrict, hy]
      rw [heq]
      exact ((continuous_subtype_val.comp continuous_subtype_val).prodMk
        (hTBound.2.1.continuousOn.comp_continuous (continuous_subtype_val.comp continuous_subtype_val) fun y => y.2)).subtype_mk _
    · intro y hy
      apply Subtype.ext
      have hy' : dist y.1 q.1.1 < r := hy
      simp [σ, g, hy']
    · rw [nhdsWithin_eq_map_subtype_coe q.2, Filter.eventually_map] at huniq
      filter_upwards [huniq, (isOpen_ball.preimage (continuous_fst.comp continuous_subtype_val)).mem_nhds
        (show q.1.1 ∈ ball q.1.1 r from mem_ball_self hr0)] with q' h1 h2
      apply Subtype.ext
      simp only [σ, g, show q'.1.1 ∈ ball q.1.1 r from h2, dite_true]
      exact Prod.ext rfl h1
  refine isCoveringMap_iff_isCoveringMapOn_univ.2
    (hclosed.isCoveringMapOn_of_isLocalHomeomorphOn hfin ?_)
  simpa using hloc.isLocalHomeomorphOn

private theorem differentiable_on_continuous_branch (hS : RootMonodromy) (Z : PeriodRepresentation n) {O : Set (ComplexVec n)} {τ : ComplexVec n → ℂ}
    (hO : IsOpen O) (hτ : ContinuousOn τ O) (hmem : ∀ ζ ∈ O, (ζ, τ ζ) ∈ Z.periodPoints2) : DifferentiableOn ℂ τ O := by
  intro zetaZero hZetaZero
  obtain ⟨-, hloc, homogeneousEvaluation⟩ := hS n 0 0 Z Fin.elim0
  obtain ⟨a, ha⟩ := homogeneousEvaluation.exists
  obtain ⟨-, -, t', ht', hEvalT, -⟩ := ha (zetaZero, τ zetaZero) (hmem zetaZero hZetaZero)
  have hNormSqNonneg5 : 0 ≤ normSq2 zetaZero := Finset.sum_nonneg fun _ _ => by positivity
  have hr : 0 < Z.scaledEvalPower a zetaZero :=
    pow_pos (div_pos (norm_pos_iff.2 (hmem zetaZero hZetaZero).2) (pow_pos (by linarith) _)) _
  have hLocApplied := hloc (zetaZero, τ zetaZero) (hmem zetaZero hZetaZero) _ t' ht' (mem_ball_self hr) hEvalT
  have htend : Tendsto (fun ζ => (ζ, τ ζ)) (𝓝 zetaZero) (𝓝[Z.periodPoints2] (zetaZero, τ zetaZero)) :=
    tendsto_nhdsWithin_iff.2 ⟨continuousAt_id.prodMk (hτ.continuousAt (hO.mem_nhds hZetaZero)),
      Filter.mem_of_superset (hO.mem_nhds hZetaZero) fun ζ hζ => hmem ζ hζ⟩
  have heq : τ =ᶠ[𝓝 zetaZero] t' := (htend.eventually hLocApplied).mono fun _ h => h.symm
  have hd : DifferentiableAt ℂ t' zetaZero :=
    (ht'.2.1 zetaZero (mem_ball_self hr)).differentiableAt (ball_mem_nhds _ hr)
  exact (hd.congr_of_eventuallyEq heq).differentiableWithinAt

private theorem norm_coord_le_one_add_sq_norm (x : ComplexVec n) (i : Fin n) : ‖x i‖ ≤ 1 + normSq2 x := by
  have h : ‖x i‖ ^ 2 ≤ normSq2 x := by
    unfold normSq2
    exact Finset.single_le_sum (f := fun j => ‖x j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
  nlinarith [norm_nonneg (x i)]

private theorem norm_le_one_add_sum_norm_sq (x : ComplexVec n) : ‖x‖ ≤ 1 + normSq2 x :=
  (pi_norm_le_iff_of_nonneg (by unfold normSq2; positivity)).2 fun i => norm_coord_le_one_add_sq_norm x i

private theorem norm_eval_le_coeff_sum_mul_growth (D : MvPolynomial (Fin n) ℂ) (x : ComplexVec n) :
    ‖MvPolynomial.eval x D‖ ≤ (∑ d ∈ D.support, ‖D.coeff d‖) * (1 + normSq2 x) ^ D.totalDegree := by
  have hm : 1 ≤ 1 + normSq2 x := by unfold normSq2; linarith [show 0 ≤ ∑ i, ‖x i‖ ^ 2 by positivity]
  rw [MvPolynomial.eval_eq, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  rw [norm_mul, norm_prod]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc ∏ i ∈ d.support, ‖x i ^ d i‖ ≤ ∏ i ∈ d.support, (1 + normSq2 x) ^ d i := by
        refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_coord_le_one_add_sq_norm x i) _
    _ = (1 + normSq2 x) ^ (d.sum fun _ e => e) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ (1 + normSq2 x) ^ D.totalDegree := pow_le_pow_right₀ hm (MvPolynomial.le_totalDegree hd)

private theorem growth_bound_of_polynomial_repr (Z : PeriodRepresentation n) (S : Polynomial (MvPolynomial (Fin n) ℂ)) (e : ℕ) :
    ∃ (a : ℕ) (C : ℝ), ∀ p ∈ Z.periodPoints2, ∀ v : ℂ, MvPolynomial.eval p.1 Z.additional_joint_input_proof ^ e * v = evalAt4 S p →
      ‖MvPolynomial.eval p.1 Z.additional_joint_input_proof‖ ^ a * ‖v‖ ≤ C * (1 + normSq2 p.1) ^ (a * (Z.additional_joint_input_proof.totalDegree + 1)) := by
  obtain ⟨C₁, k, hC₁⟩ := Hyperbolic2.baseData21.PairedPointwiseConditionStep.PolynomialEvalGrowth.exists_polynomial_growth_bound_eval_two S
  obtain ⟨C₂, D₂, hC₂, hRootBound9⟩ := Hyperbolic2.eqn_spec.exists_root_bound_of_monic Z.eqn Z.monic
  set c := ∑ d ∈ Z.additional_joint_input_proof.support, ‖Z.additional_joint_input_proof.coeff d‖
  set T := Z.additional_joint_input_proof.totalDegree
  set N := k + k * D₂
  set B := max C₁ 0 * (1 + C₂) ^ k * 2 ^ N
  have hc : 0 ≤ c := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨e + N, c ^ N * B, fun p hp v hVMem => ?_⟩
  set x := p.1
  set m := 1 + normSq2 x
  have hm : 1 ≤ m := by
    simp only [m, normSq2]; linarith [show 0 ≤ ∑ i, ‖x i‖ ^ 2 by positivity]
  have hOneLeNorm : 1 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
  have hL : 1 + ‖x‖ ≤ 2 * m := by linarith [norm_le_one_add_sum_norm_sq x]
  have hs : ‖p.2‖ ≤ C₂ * (1 + ‖x‖) ^ D₂ := hRootBound9 x p.2 hp.1
  have hs' : 1 + ‖p.2‖ ≤ (1 + C₂) * (1 + ‖x‖) ^ D₂ := by
    have : 1 ≤ (1 + ‖x‖) ^ D₂ := one_le_pow₀ hOneLeNorm
    nlinarith
  have hSp : ‖evalAt4 S p‖ ≤ B * m ^ N := by
    have h1 : ‖evalAt4 S p‖ ≤ max C₁ 0 * (1 + ‖x‖) ^ k * (1 + ‖p.2‖) ^ k :=
      (hC₁ x p.2).trans (by gcongr; exact le_max_left _ _)
    calc ‖evalAt4 S p‖ ≤ max C₁ 0 * (1 + ‖x‖) ^ k * ((1 + C₂) * (1 + ‖x‖) ^ D₂) ^ k := by
          refine h1.trans ?_
          gcongr
      _ = max C₁ 0 * (1 + C₂) ^ k * (1 + ‖x‖) ^ N := by
          simp only [N, mul_pow, ← pow_mul, pow_add, mul_comm D₂ k]; ring_nf
      _ ≤ max C₁ 0 * (1 + C₂) ^ k * (2 * m) ^ N := by gcongr
      _ = B * m ^ N := by simp only [B]; ring_nf
  have hB : 0 ≤ B := by positivity
  have hΔ : ‖MvPolynomial.eval x Z.additional_joint_input_proof‖ ≤ c * m ^ T := norm_eval_le_coeff_sum_mul_growth Z.additional_joint_input_proof x
  have hv' : ‖MvPolynomial.eval x Z.additional_joint_input_proof‖ ^ e * ‖v‖ = ‖evalAt4 S p‖ := by
    rw [← norm_pow, ← norm_mul, hVMem]
  calc ‖MvPolynomial.eval x Z.additional_joint_input_proof‖ ^ (e + N) * ‖v‖
        = ‖MvPolynomial.eval x Z.additional_joint_input_proof‖ ^ N * (‖MvPolynomial.eval x Z.additional_joint_input_proof‖ ^ e * ‖v‖) := by ring_nf
    _ ≤ (c * m ^ T) ^ N * (B * m ^ N) := by
        rw [hv']
        gcongr
    _ = c ^ N * B * m ^ (T * N + N) := by ring_nf
    _ ≤ c ^ N * B * m ^ ((e + N) * (T + 1)) := by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm (by nlinarith)) (by positivity)

variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra k ℂ]

private theorem val_mul47 {R : Subalgebra k K} (φ : ComplexPoint R) {x y : K} (hx : x ∈ R) (hy : y ∈ R) :
    φ.val (x * y) = φ.val x * φ.val y := by
  simp only [ComplexPoint.val, hx, hy, R.mul_mem hx hy, ↓reduceDIte]
  exact map_mul (show R →ₐ[k] ℂ from φ) ⟨x, hx⟩ ⟨y, hy⟩

private theorem val_pow2 {R : Subalgebra k K} (φ : ComplexPoint R) {x : K} (hx : x ∈ R) (m : ℕ) :
    φ.val (x ^ m) = φ.val x ^ m := by
  induction m with
  | zero =>
    simp only [ComplexPoint.val, pow_zero, R.one_mem, ↓reduceDIte]
    exact map_one (show R →ₐ[k] ℂ from φ)
  | succ m ih => rw [pow_succ, val_mul47 φ (R.pow_mem hx m) hx, ih, pow_succ]

theorem finite_cover_and_regular_evaluations : PolynomialCoverReduction := by
  intro hS hP k K _ _ _ _ n ξ t Δ Z fibreInterpInt
  obtain ⟨hEmbedding, hrange, -, signBit, hMvPolyExists⟩ := hP k K n ξ t Δ Z fibreInterpInt
  have hdisc : Z.additional_joint_input_proof = MvPolynomial.map (algebraMap k ℂ) Δ := fibreInterpInt.1
  have hPairMem : ∀ φ : ComplexPoint (primitiveAlgebra ξ t Δ), (φ.evalFamily ξ, φ.val t) ∈ Z.periodPoints2 := fun φ => hrange ▸ ⟨φ, rfl⟩
  have hDeltaMem : MvPolynomial.aeval ξ Δ ∈ primitiveAlgebra ξ t Δ := by
    simpa [evalPolynomialAtParams] using (signBit (Polynomial.C Δ)).1
  have hD : ∀ φ : ComplexPoint (primitiveAlgebra ξ t Δ), φ.val (MvPolynomial.aeval ξ Δ) = MvPolynomial.eval (φ.evalFamily ξ) Z.additional_joint_input_proof := by
    intro φ
    have := (signBit (Polynomial.C Δ)).2 φ
    simpa [evalPolynomialAtParams, complexifyPolynomial, evalAt4, hdisc] using this
  let H : ComplexPoint (primitiveAlgebra ξ t Δ) ≃ₜ Z.periodPoints2 := hEmbedding.toHomeomorph.trans (Homeomorph.setCongr hrange)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · show MvPolynomial.map (algebraMap k ℂ) Δ ≠ 0
    rw [← hdisc]
    exact Z.hDisc7
  · intro φ _
    show MvPolynomial.eval (φ.evalFamily ξ) (MvPolynomial.map (algebraMap k ℂ) Δ) ≠ 0
    rw [← hdisc]
    exact (hPairMem φ).2
  · have h := (is_covering_map_on_period_projection hS Z).comp_homeomorph ((Homeomorph.Set.univ _).trans H)
    rw [hdisc] at h
    exact h
  · intro basePoint28
    refine Set.Finite.of_finite_image (f := fun φ : ComplexPoint (primitiveAlgebra ξ t Δ) => (φ.evalFamily ξ, φ.val t)) ?_
      (hEmbedding.injective.injOn)
    refine (finite_period_equation_fiber Z basePoint28).subset ?_
    rintro _ ⟨φ, ⟨-, hφ⟩, rfl⟩
    exact ⟨hφ, (hPairMem φ).1⟩
  · obtain ⟨p, hp⟩ := (hS n 0 0 Z Fin.elim0).1
    rw [← hrange] at hp
    obtain ⟨φ, -⟩ := hp
    exact ⟨φ⟩
  · intro s hs
    obtain ⟨m, S, hS'⟩ := (hMvPolyExists s hs).exists
    have hEvalRelation : ∀ φ : ComplexPoint (primitiveAlgebra ξ t Δ),
        MvPolynomial.eval (φ.evalFamily ξ) Z.additional_joint_input_proof ^ m * φ.val s = evalAt4 (complexifyPolynomial S) (φ.evalFamily ξ, φ.val t) := by
      intro φ
      rw [← (signBit S).2 φ, hS', val_mul47 φ (Subalgebra.pow_mem _ hDeltaMem m) hs, val_pow2 φ hDeltaMem, hD]
    refine ⟨?_, ?_⟩
    · intro O σ hσ
      obtain ⟨hO, hSigmaCont2, hSigmaSpec⟩ := hσ
      have hSigmaValEq : ∀ ζ ∈ O, (σ ζ).evalFamily ξ = ζ := fun ζ hζ => (hSigmaSpec ζ hζ).2
      have hcont : Continuous fun φ : ComplexPoint (primitiveAlgebra ξ t Δ) => φ.val t :=
        continuous_snd.comp hEmbedding.continuous
      have hτ : DifferentiableOn ℂ (fun ζ => (σ ζ).val t) O := by
        refine differentiable_on_continuous_branch hS Z hO (hcont.comp_continuousOn hSigmaCont2) fun ζ hζ => ?_
        simpa [hSigmaValEq ζ hζ] using hPairMem (σ ζ)
      intro ζ hζ
      have hDeltaEval2 : MvPolynomial.eval ζ Z.additional_joint_input_proof ≠ 0 := by simpa [hSigmaValEq ζ hζ] using (hPairMem (σ ζ)).2
      have h1 : DifferentiableAt ℂ (fun ζ' => evalAt4 (complexifyPolynomial S) (ζ', (σ ζ').val t)) ζ :=
        Hyperbolic2.baseData21.PairedPointwiseConditionStep.PolynomialEvalGrowth.differentiableAt_eval2_comp (complexifyPolynomial S)
          ((hτ ζ hζ).differentiableAt (hO.mem_nhds hζ))
      have h2 : DifferentiableAt ℂ (fun ζ' => MvPolynomial.eval ζ' Z.additional_joint_input_proof ^ m) ζ :=
        (Hyperbolic2.baseData21.PairedPointwiseConditionStep.PolynomialEvalGrowth.differentiable_mv_polynomial_eval4 Z.additional_joint_input_proof ζ).pow m
      have hPowNeZero : (fun ζ' => MvPolynomial.eval ζ' Z.additional_joint_input_proof ^ m) ζ ≠ 0 := pow_ne_zero m hDeltaEval2
      have hf : DifferentiableAt ℂ (fun ζ' => evalAt4 (complexifyPolynomial S) (ζ', (σ ζ').val t) *
          (MvPolynomial.eval ζ' Z.additional_joint_input_proof ^ m)⁻¹) ζ := h1.mul (h2.inv hPowNeZero)
      refine (hf.congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [hO.mem_nhds hζ] with ζ' hζ'
      have h := hEvalRelation (σ ζ')
      rw [hSigmaValEq ζ' hζ'] at h
      have hEvalNeZero : MvPolynomial.eval ζ' Z.additional_joint_input_proof ≠ 0 := by simpa [hSigmaValEq ζ' hζ'] using (hPairMem (σ ζ')).2
      simp only [Function.comp_apply]
      rw [← div_eq_mul_inv, eq_div_iff (pow_ne_zero m hEvalNeZero), mul_comm, h]
    · obtain ⟨a, C, hC⟩ := growth_bound_of_polynomial_repr Z (complexifyPolynomial S) m
      refine ⟨a, C, fun φ _ => ?_⟩
      have := hC _ (hPairMem φ) (φ.val s) (hEvalRelation φ)
      rw [hdisc] at this
      exact this

end ArithmeticCore.MilnorWood2.ArithmeticModel
