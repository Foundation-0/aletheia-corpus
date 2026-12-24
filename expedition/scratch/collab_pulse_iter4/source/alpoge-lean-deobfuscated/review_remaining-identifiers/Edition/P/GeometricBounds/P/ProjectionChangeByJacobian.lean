/- Reading edition
Relates analytic Jacobians to evaluated derivation determinants and uses coordinate
independence and finite cover restrictions to construct a new projection.
-/

import P.GeometricBounds.L.LogFormReductionAssembly

noncomputable section

open Metric Set Topology Filter

namespace ArithmeticCore.MilnorWood2.ArithmeticModel
open Hyperbolic2 (ComplexVec normSq2 restrictToVar)

variable {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K] {n : ℕ}

private lemma exists_eval_ne_zero_mem_nhds {Q : MvPolynomial (Fin n) ℂ} (hQ : Q ≠ 0) {S : Set (ComplexVec n)}
    {w : ComplexVec n} (hS : S ∈ 𝓝 w) : ∃ ζ ∈ S, MvPolynomial.eval ζ Q ≠ 0 := by
  by_contra hcon
  simp only [not_exists, not_and, not_not] at hcon
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hS
  refine hQ (MvPolynomial.funext_set (fun i => ball (w i) ε)
    (fun i => infinite_of_mem_nhds (w i) (ball_mem_nhds (w i) hε)) fun x hx => ?_)
  rw [map_zero]
  apply hcon x
  apply hball
  rw [ball_pi w hε]
  exact hx

private lemma exists_nonneg_norm_eval_bound (H : MvPolynomial (Fin n) ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ζ : ComplexVec n, ‖MvPolynomial.eval ζ H‖ ≤ C * (1 + normSq2 ζ) ^ H.totalDegree := by
  refine ⟨∑ s ∈ H.support, ‖H.coeff s‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun ζ => ?_⟩
  have hNonneg : 0 ≤ normSq2 ζ := Finset.sum_nonneg fun _ _ => by positivity
  have hT : 1 ≤ 1 + normSq2 ζ := by linarith
  have hCoordNormLe : ∀ i, ‖ζ i‖ ≤ 1 + normSq2 ζ := fun i => by
    have hi : ‖ζ i‖ ^ 2 ≤ normSq2 ζ :=
      Finset.single_le_sum (f := fun j => ‖ζ j‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i)
    nlinarith [sq_nonneg (‖ζ i‖ - 1)]
  rw [MvPolynomial.eval_eq', Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s hs => ?_)
  rw [norm_mul, norm_prod]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc ∏ i, ‖ζ i ^ s i‖ ≤ ∏ i, (1 + normSq2 ζ) ^ s i := by
        simp_rw [norm_pow]
        gcongr with i
        exact hCoordNormLe i
    _ = (1 + normSq2 ζ) ^ ∑ i, s i := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ (1 + normSq2 ζ) ^ H.totalDegree := by
        refine pow_le_pow_right₀ hT ?_
        have := MvPolynomial.le_totalDegree hs
        rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this

private lemma val_one2 {R : Subalgebra k K} (φ : ComplexPoint R) : φ.val 1 = 1 := by
  simp only [ComplexPoint.val, R.one_mem, ↓reduceDIte]
  exact map_one (show R →ₐ[k] ℂ from φ)

private lemma val_mul46 {R : Subalgebra k K} {a b : K} (ha : a ∈ R) (hb : b ∈ R) (φ : ComplexPoint R) :
    φ.val (a * b) = φ.val a * φ.val b := by
  simp only [ComplexPoint.val, ha, hb, R.mul_mem ha hb, ↓reduceDIte]
  exact map_mul (show R →ₐ[k] ℂ from φ) ⟨a, ha⟩ ⟨b, hb⟩

private lemma jacobian_mem_and_val {R : Subalgebra k K} {z : Fin n → K} {D : Fin n → Derivation k K K}
    (h : ∀ i j, D j (z i) ∈ R) :
    base_scale_input D z ∈ R ∧ ∀ φ : ComplexPoint R, φ.val (base_scale_input D z) = (Matrix.of fun i j => φ.val (D j (z i))).det := by
  let M : Matrix (Fin n) (Fin n) R := Matrix.of fun i j => ⟨D j (z i), h i j⟩
  have e : ((M.det : R) : K) = base_scale_input D z := by
    change (R.val : R →+* K) M.det = _
    rw [RingHom.map_det]
    rfl
  refine ⟨e ▸ M.det.2, fun φ => ?_⟩
  have hmem : base_scale_input D z ∈ R := e ▸ M.det.2
  simp only [ComplexPoint.val, hmem, ↓reduceDIte]
  have e' : (⟨base_scale_input D z, hmem⟩ : R) = M.det := Subtype.ext e.symm
  rw [e', show (show R →ₐ[k] ℂ from φ) M.det = ((show R →ₐ[k] ℂ from φ) : R →+* ℂ) M.det from rfl,
    RingHom.map_det]
  congr 1
  ext i j
  simp [M, h i j]
  rfl

private lemma affine_points_t2_space (R : Subalgebra k K) : T2Space (ComplexPoint R) := by
  refine T2Space.of_injective_continuous (f := fun (φ : ComplexPoint R) (s : K) => φ.val s) (fun φ ψ hφψ => ?_)
    continuous_induced_dom
  refine AlgHom.ext (φ₁ := (show R →ₐ[k] ℂ from φ)) (φ₂ := (show R →ₐ[k] ℂ from ψ)) fun s => ?_
  have := congrFun hφψ s
  simpa [ComplexPoint.val, s.2] using this

private lemma continuous_eval_coordinates {R : Subalgebra k K} {ι : Type} (s : ι → K) :
    Continuous (ComplexPoint.evalFamily s : ComplexPoint R → ι → ℂ) :=
  continuous_pi fun i => (continuous_apply (s i)).comp
    (continuous_induced_dom (f := fun (φ : ComplexPoint R) (t : K) => φ.val t))

private lemma det_fderiv_eq_val_jacobian {R : Subalgebra k K} {U : BranchedDomain (ComplexPoint R) n} {z : Fin n → K}
    {D : Fin n → Derivation k K K} (hD : DerivationsCompatible U D) (hz : ∀ i, z i ∈ R) (hHolomorphic2 : ∀ i, U.IsRegularAlong (ComplexPoint.val (z i)))
    {O : Set (ComplexVec n)} {σ : ComplexVec n → ComplexPoint R} (hσ : U.IsLocalSection O σ) {ζ : ComplexVec n} (hζ : ζ ∈ O) :
    (fderiv ℂ (ComplexPoint.evalFamily z ∘ σ) ζ).det = (σ ζ).val (base_scale_input D z) := by
  have hdiff : ∀ i, DifferentiableAt ℂ (ComplexPoint.val (z i) ∘ σ) ζ := fun i =>
    ((hHolomorphic2 i) O σ hσ ζ hζ).differentiableAt (hσ.1.mem_nhds hζ)
  have hF : (ComplexPoint.evalFamily z ∘ σ) = fun w i => (ComplexPoint.val (z i) ∘ σ) w := rfl
  rw [hF, fderiv_pi hdiff, ContinuousLinearMap.det, ← LinearMap.det_toMatrix',
    (jacobian_mem_and_val fun i j => (hD (z i) (hz i) j).1).2]
  congr 1
  ext i j
  rw [LinearMap.toMatrix'_apply]
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.pi_apply, Matrix.of_apply]
  exact (hD (z i) (hz i) j).2 O σ hσ ζ hζ

private lemma regular_mv_polynomial_eval (hData27 : RegularFunctionFacts) {X : Type} [TopologicalSpace X] {U : BranchedDomain X n}
    (hU : U.IsFiniteCover) {f : Fin n → X → ℂ} (hf : ∀ i, U.IsRegularFunction (f i)) (H : MvPolynomial (Fin n) ℂ) :
    U.IsRegularFunction fun x => MvPolynomial.eval (fun i => f i x) H := by
  obtain ⟨hRegular, hPolyExists, -⟩ := hData27 n X U hU
  induction H using MvPolynomial.induction_on with
  | C a => simpa using hRegular (MvPolynomial.C a)
  | add p q hp hq =>
    convert (hPolyExists _ _ hp hq).1 using 1
    funext x
    simp
  | mul_X p i hp =>
    convert (hPolyExists _ _ hp (hf i)).2 using 1
    funext x
    simp

private lemma indep_of_jacobian_nonvanishing (additionLawsExistIff : BoxEstimates) {R : Subalgebra k K} {U : BranchedDomain (ComplexPoint R) n}
    {ξ z : Fin n → K} {D : Fin n → Derivation k K K} (hU : IsGoodAnalyticModel U ξ D) (hz : ∀ i, z i ∈ R)
    (hNonzero : ∀ φ : ComplexPoint R, φ.val (base_scale_input D z) ≠ 0) : U.Indep (fun i => ComplexPoint.val (z i)) 1 := by
  intro Q hQ
  obtain ⟨hOpen, hconn⟩ := hU.regular8
  obtain ⟨x₀, hx₀⟩ := hconn.nonempty
  have hEval2 := hOpen.2.1 x₀ hx₀
  have hopen : IsOpen {ζ : ComplexVec n | MvPolynomial.eval ζ U.Δ ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen _ hEval2
  obtain ⟨-, -, hCont, -⟩ := additionLawsExistIff.hAddition3 n (ComplexPoint R) U hOpen
  obtain ⟨σ, hσ, hbij⟩ := hCont (ball (U.p x₀) r) isOpen_ball (convex_ball _ _) fun ζ hζ => hball hζ
  obtain ⟨i, -, hi⟩ := (hbij _ (mem_ball_self hr)).surjOn (show x₀ ∈ U.stableLead (U.p x₀) from ⟨hx₀, rfl⟩)
  have hHolomorphic2 : ∀ j, U.IsRegularAlong (ComplexPoint.val (z j)) := fun j => (hU.hData27 _ (hz j)).1
  have hAnalytic : AnalyticAt ℂ (ComplexPoint.evalFamily z ∘ σ i) (U.p x₀) := by
    have : ∀ j, AnalyticAt ℂ (ComplexPoint.val (z j) ∘ σ i) (U.p x₀) := fun j =>
      ((additionLawsExistIff.hyperbolic_inputs_hold.holomorphicDiscAlgebra n _ isOpen_ball).1 _ (hHolomorphic2 j _ _ (hσ i))).1 _ (mem_ball_self hr)
    exact AnalyticAt.pi this
  have hDetNe : (fderiv ℂ (ComplexPoint.evalFamily z ∘ σ i) (U.p x₀)).det ≠ 0 := by
    rw [det_fderiv_eq_val_jacobian hU.setup4 hz hHolomorphic2 (hσ i) (mem_ball_self hr)]
    exact hNonzero _
  let e := (LinearMap.equivOfDetNeZero _ hDetNe).toContinuousLinearEquiv
  have hstrict : HasStrictFDerivAt (ComplexPoint.evalFamily z ∘ σ i) (e : ComplexVec n →L[ℂ] ComplexVec n) (U.p x₀) :=
    hAnalytic.hasStrictFDerivAt
  have hmem : (ComplexPoint.evalFamily z ∘ σ i) '' ball (U.p x₀) r ∈ 𝓝 ((ComplexPoint.evalFamily z ∘ σ i) (U.p x₀)) := by
    rw [← hstrict.map_nhds_eq_of_equiv]
    exact image_mem_map (ball_mem_nhds _ hr)
  obtain ⟨w, ⟨ζ, hζ, rfl⟩, hw⟩ := exists_eval_ne_zero_mem_nhds hQ hmem
  refine ⟨σ i ζ, ((hσ i).2.2 ζ hζ).1, one_ne_zero, ?_⟩
  simp only [Pi.one_apply, div_one]
  exact hw

private lemma finite_cover_mul_discriminant {X : Type} [TopologicalSpace X] {V : BranchedDomain X n} (hV : V.IsFiniteCover) {q : X → ComplexVec n}
    (hq : ∀ x ∈ V.Ω, V.p x = q x) {H : MvPolynomial (Fin n) ℂ} (hH : H ≠ 0)
    (hEvalNeZero38 : ∀ x ∈ V.Ω, MvPolynomial.eval (q x) H ≠ 0) : (⟨V.Ω, q, V.Δ * H⟩ : BranchedDomain X n).IsFiniteCover := by
  obtain ⟨hΔ, hHx, hcov, hfin⟩ := hV
  refine ⟨mul_ne_zero hΔ hH, fun x hx => ?_, fun ξ hξ => ?_, fun ξ => (hfin ξ).subset ?_⟩
  · show MvPolynomial.eval (q x) (V.Δ * H) ≠ 0
    rw [MvPolynomial.eval_mul, ← hq x hx]
    exact mul_ne_zero (hHx x hx) (by rw [hq x hx]; exact hEvalNeZero38 x hx)
  · have hres : (V.Ω.domRestrict q : V.Ω → ComplexVec n) = V.Ω.domRestrict V.p :=
      funext fun x => (hq x.1 x.2).symm
    have hEvalNe : MvPolynomial.eval ξ (V.Δ * H) ≠ 0 := hξ
    rw [MvPolynomial.eval_mul] at hEvalNe
    show IsEvenlyCovered (V.Ω.domRestrict q) ξ _
    rw [hres]
    exact hcov ξ (left_ne_zero_of_mul hEvalNe)
  · rintro x ⟨hx, hQx⟩
    exact ⟨hx, by rw [mem_preimage, hq x hx]; exact hQx⟩

private lemma regular_of_proj_eq_on_delta_mul {X : Type} [TopologicalSpace X] {V : BranchedDomain X n} (hΔ : V.Δ ≠ 0) {q : X → ComplexVec n}
    (hq : ∀ x ∈ V.Ω, V.p x = q x) {H : MvPolynomial (Fin n) ℂ} (hH : H ≠ 0) {f : X → ℂ} (hf : V.IsRegularFunction f) :
    (⟨V.Ω, q, V.Δ * H⟩ : BranchedDomain X n).IsRegularFunction f := by
  obtain ⟨hHolomorphic2, a, C, hC⟩ := hf
  obtain ⟨C', hCPrime, hC'⟩ := exists_nonneg_norm_eval_bound H
  refine ⟨fun O σ hσ => hHolomorphic2 O σ ⟨hσ.1, hσ.2.1, fun ξ hξ => ⟨(hσ.2.2 ξ hξ).1, ?_⟩⟩, a, C' ^ a * max C 0,
    fun x hx => ?_⟩
  · rw [hq _ (hσ.2.2 ξ hξ).1]
    exact (hσ.2.2 ξ hξ).2
  · show ‖MvPolynomial.eval (q x) (V.Δ * H)‖ ^ a * ‖f x‖ ≤
      C' ^ a * max C 0 * (1 + normSq2 (q x)) ^ (a * ((V.Δ * H).totalDegree + 1))
    have h1 := hC x hx
    rw [hq x hx] at h1
    have hT : 1 ≤ 1 + normSq2 (q x) := by
      have : 0 ≤ normSq2 (q x) := Finset.sum_nonneg fun _ _ => by positivity
      linarith
    rw [MvPolynomial.eval_mul, norm_mul, mul_pow, MvPolynomial.totalDegree_mul_of_isDomain hΔ hH]
    have h2 : ‖MvPolynomial.eval (q x) H‖ ^ a ≤ (C' * (1 + normSq2 (q x)) ^ H.totalDegree) ^ a :=
      pow_le_pow_left₀ (norm_nonneg _) (hC' _) _
    have h3 : ‖MvPolynomial.eval (q x) V.Δ‖ ^ a * ‖f x‖ ≤
        max C 0 * (1 + normSq2 (q x)) ^ (a * (V.Δ.totalDegree + 1)) :=
      h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    calc ‖MvPolynomial.eval (q x) V.Δ‖ ^ a * ‖MvPolynomial.eval (q x) H‖ ^ a * ‖f x‖
        = ‖MvPolynomial.eval (q x) H‖ ^ a * (‖MvPolynomial.eval (q x) V.Δ‖ ^ a * ‖f x‖) := by ring
      _ ≤ (C' * (1 + normSq2 (q x)) ^ H.totalDegree) ^ a *
          (max C 0 * (1 + normSq2 (q x)) ^ (a * (V.Δ.totalDegree + 1))) :=
        mul_le_mul h2 h3 (by positivity) (by positivity)
      _ = C' ^ a * max C 0 * (1 + normSq2 (q x)) ^ (a * (V.Δ.totalDegree + H.totalDegree + 1)) := by
        rw [mul_pow, ← pow_mul]
        rw [show a * (V.Δ.totalDegree + H.totalDegree + 1) = H.totalDegree * a + a * (V.Δ.totalDegree + 1) by ring,
          pow_add]
        ring

private lemma mem_domain_of_mem_closure_eval_ne_zero (exists_local_sheets_of_covering : BranchedDomainBasicProperties) {X : Type} [TopologicalSpace X] [T2Space X] {V : BranchedDomain X n}
    (hV : V.IsFiniteCover) {q : X → ComplexVec n} (hqc : Continuous q) (hq : ∀ x ∈ V.Ω, V.p x = q x) {x : X}
    (hx : x ∈ closure V.Ω) (hΔ : MvPolynomial.eval (q x) V.Δ ≠ 0) : x ∈ V.Ω := by
  obtain ⟨-, -, hContDelta, -⟩ := exists_local_sheets_of_covering n X V hV
  have hopen : IsOpen {ζ : ComplexVec n | MvPolynomial.eval ζ V.Δ ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval V.Δ) continuous_const
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen (q x) hΔ
  obtain ⟨σ, hσ, hbij⟩ := hContDelta (ball (q x) ε) isOpen_ball (convex_ball _ _) fun ξ hξ => hball hξ
  have hr : ε / 2 < ε := half_lt_self hε
  have hsub : closedBall (q x) (ε / 2) ⊆ ball (q x) ε := closedBall_subset_ball hr
  set C : Set X := ⋃ i, σ i '' closedBall (q x) (ε / 2)
  have hC : IsCompact C := isCompact_iUnion fun i =>
    (isCompact_closedBall (q x) (ε / 2)).image_of_continuousOn ((hσ i).2.1.mono hsub)
  have hSub : C ⊆ V.Ω := by
    rintro _ ⟨_, ⟨i, rfl⟩, ζ, hζ, rfl⟩
    exact ((hσ i).2.2 ζ (hsub hζ)).1
  have hBallSub : V.Ω ∩ q ⁻¹' ball (q x) (ε / 2) ⊆ C := by
    rintro y ⟨hy, hDist⟩
    have hBallEps : q y ∈ ball (q x) ε := ball_subset_ball hr.le hDist
    have hFiber : y ∈ V.stableLead (q y) := ⟨hy, by simp [hq y hy]⟩
    obtain ⟨i, -, hi⟩ := (hbij (q y) hBallEps).surjOn hFiber
    exact mem_iUnion.2 ⟨i, q y, ball_subset_closedBall hDist, hi⟩
  have hxq : x ∈ q ⁻¹' ball (q x) (ε / 2) := mem_ball_self (half_pos hε)
  have hClosure : x ∈ closure (q ⁻¹' ball (q x) (ε / 2) ∩ V.Ω) :=
    (isOpen_ball.preimage hqc).inter_closure ⟨hxq, hx⟩
  rw [inter_comm] at hClosure
  exact hSub (hC.isClosed.closure_subset_iff.2 hBallSub hClosure)

theorem projection_lift_of_jacobian : JacobianChartChangeReduction := by
  intro additionLawsExistIff _ k K _ _ _ _ n R U ξ z D hU hz hZ hinv
  have hDerivMem8 : ∀ i j, D j (z i) ∈ R := fun i j => (hU.setup4 (z i) (hz i) j).1
  obtain ⟨hEval, -⟩ := jacobian_mem_and_val hDerivMem8
  have hNonzero : ∀ φ : ComplexPoint R, φ.val (base_scale_input D z) ≠ 0 := by
    intro φ h
    have := val_mul46 hEval hinv φ
    rw [mul_inv_cancel₀ hZ, val_one2, h, zero_mul] at this
    exact one_ne_zero this
  have hind : U.Indep (fun i => ComplexPoint.val (z i)) 1 := indep_of_jacobian_nonvanishing additionLawsExistIff hU hz hNonzero
  refine ⟨hind, fun H hH => ?_⟩
  have hValRegular : ∀ i, U.IsRegularFunction (ComplexPoint.val (z i)) := fun i => hU.hData27 _ (hz i)
  have hEvalRegular : U.IsRegularFunction fun φ : ComplexPoint R => MvPolynomial.eval (φ.evalFamily z) H :=
    regular_mv_polynomial_eval additionLawsExistIff.hData27 hU.regular8.1 hValRegular H
  have hgne : ∃ x ∈ U.Ω, MvPolynomial.eval (x.evalFamily z) H ≠ 0 := by
    obtain ⟨x, hx, -, hQ⟩ := hind H hH
    simp only [Pi.one_apply, div_one] at hQ
    exact ⟨x, hx, hQ⟩
  have hOne : U.IsRegularFunction (1 : ComplexPoint R → ℂ) := by
    have := hU.hData27 1 R.one_mem
    convert this using 1
    funext φ
    exact (val_one2 φ).symm
  obtain ⟨-, hOpen2⟩ := additionLawsExistIff.extensionBound2 n (ComplexPoint R) U (fun φ => MvPolynomial.eval (φ.evalFamily z) H) hU.regular8 hEvalRegular hgne
  obtain ⟨V, J, hJ, hV⟩ := hOpen2 (fun i => ComplexPoint.val (z i)) 1 hValRegular hOne hind
  have hPEq : ∀ x ∈ V.Ω, V.p x = x.evalFamily z := fun x hx => funext fun i => by
    simpa [ComplexPoint.evalFamily] using (hV x hx).2.2 i
  obtain ⟨hVs, hVNontrivial, ⟨h, hhProperty, hDeltaV, hCoordNormLe⟩, hDomain, -, -, -⟩ := hJ
  have hEvalNe2 : ∀ x ∈ V.Ω, MvPolynomial.eval (x.evalFamily z) H ≠ 0 := fun x hx => (hV x hx).1
  have := affine_points_t2_space R
  refine ⟨⟨V.Ω, ComplexPoint.evalFamily z, V.Δ * H⟩, ComplexPoint.val (base_scale_input D z), ⟨finite_cover_mul_discriminant hVs hPEq hH hEvalNe2, hVNontrivial,
    ⟨h, hhProperty, hDeltaV, fun i => ?_⟩, fun f hf => regular_of_proj_eq_on_delta_mul hVs.1 hPEq hH (hDomain f hf),
    regular_of_proj_eq_on_delta_mul hVs.1 hPEq hH (hDomain _ (hU.hData27 _ hEval)), fun x _ => hNonzero x,
    fun O σ hσ ζ hζ _ => det_fderiv_eq_val_jacobian hU.setup4 hz (fun i => (hValRegular i).1) hσ hζ⟩, ?_, ?_,
    fun φ _ => ⟨rfl, rfl⟩⟩
  · obtain ⟨f, hf, hfe⟩ := hCoordNormLe i
    refine ⟨f, hf, fun x hx => ?_⟩
    show x.evalFamily z i * h x = f x
    rw [← hPEq x hx]
    exact hfe x hx
  · ext x
    constructor
    · intro hx
      have hxU : x ∈ U.Ω := by rw [hDeltaV] at hx; exact hx.1
      refine ⟨hxU, ?_⟩
      rw [MvPolynomial.eval_mul]
      exact mul_ne_zero (by rw [← hPEq x hx]; exact hVs.2.1 x hx) (hEvalNe2 x hx)
    · rintro ⟨hxU, hx⟩
      rw [MvPolynomial.eval_mul] at hx
      have hClosure2 : x ∈ closure V.Ω := by
        obtain ⟨y, hy⟩ := hVNontrivial
        have hy' := hy
        rw [hDeltaV] at hy'
        have := (additionLawsExistIff.hAddition3 n (ComplexPoint R) U hU.regular8.1).2.2.2.2.2.2.1 hU.regular8.2.isPreconnected h hhProperty.1
          ⟨y, hy'.1, hy'.2⟩ |>.1 hxU
        rwa [hDeltaV]
      exact mem_domain_of_mem_closure_eval_ne_zero additionLawsExistIff.hAddition3 hVs (continuous_eval_coordinates z) hPEq hClosure2 (left_ne_zero_of_mul hx)
  · intro ζ hζ
    rw [MvPolynomial.eval_mul] at hζ
    exact right_ne_zero_of_mul hζ

end ArithmeticCore.MilnorWood2.ArithmeticModel
