/- Reading edition
Combines atlas weight hypotheses with continuity of logarithmic norms, evaluation of chart
monomials and bounds on chart units to establish the analytic chart conditions.
-/

import P.GeometricBounds.M.MonomialChartsAndAnalyticSectionBounds
import P.GeometricBounds.V.ValuationInputsForSolutionCounting

noncomputable section

open Set Metric

namespace ArithmeticCore.MilnorWood2.Cone
open ArithmeticModel
open Hyperbolic2 (ComplexVec normSq2 Dominates2)

variable {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K] {R : Subalgebra k K}

private lemma val_of_mem16 (φ : ComplexPoint R) {s : K} (h : s ∈ R) :
    φ.val s = (show R →ₐ[k] ℂ from φ) ⟨s, h⟩ := by
  simp [ComplexPoint.val, h]

private lemma val_mul40 (φ : ComplexPoint R) {s t : K} (hs : s ∈ R) (ht : t ∈ R) :
    φ.val (s * t) = φ.val s * φ.val t := by
  rw [val_of_mem16 φ hs, val_of_mem16 φ ht, val_of_mem16 φ (mul_mem hs ht), ← map_mul]
  rfl

private lemma val_one2 (φ : ComplexPoint R) : φ.val (1 : K) = 1 := by
  rw [val_of_mem16 φ (one_mem R), ← map_one (show R →ₐ[k] ℂ from φ)]
  rfl

private lemma val_zero2 (φ : ComplexPoint R) : φ.val (0 : K) = 0 := by
  rw [val_of_mem16 φ (zero_mem R), ← map_zero (show R →ₐ[k] ℂ from φ)]
  rfl

private lemma val_pow2 (φ : ComplexPoint R) {s : K} (hs : s ∈ R) (e : ℕ) : φ.val (s ^ e) = φ.val s ^ e := by
  induction e with
  | zero => simp [val_one2]
  | succ e ih => rw [pow_succ, val_mul40 φ (pow_mem hs e) hs, ih, pow_succ]

private lemma val_prod (φ : ComplexPoint R) {ι : Type} (t : Finset ι) (f : ι → K) (h : ∀ i, f i ∈ R) :
    φ.val (∏ i ∈ t, f i) = ∏ i ∈ t, φ.val (f i) := by
  classical
  refine Finset.induction_on t ?_ ?_
  · simp [val_one2]
  · intro j t hj ih
    rw [Finset.prod_insert hj, Finset.prod_insert hj, val_mul40 φ (h j) (prod_mem fun i _ => h i), ih]

private lemma val_mul_val_inv_eq_one (φ : ComplexPoint R) {s : K} (hs : s ∈ R) (hs' : s⁻¹ ∈ R) (h0 : s ≠ 0) :
    φ.val s * φ.val s⁻¹ = 1 := by
  rw [← val_mul40 φ hs hs', mul_inv_cancel₀ h0, val_one2]

private lemma val_ne_zero7 (φ : ComplexPoint R) {s : K} (hs : s ∈ R) (hs' : s⁻¹ ∈ R) (h0 : s ≠ 0) : φ.val s ≠ 0 :=
  left_ne_zero_of_mul_eq_one (val_mul_val_inv_eq_one φ hs hs' h0)

private lemma val_inv19 (φ : ComplexPoint R) {s : K} (hs : s ∈ R) (hs' : s⁻¹ ∈ R) : φ.val s⁻¹ = (φ.val s)⁻¹ := by
  rcases eq_or_ne s 0 with rfl | h0
  · simp [val_zero2]
  · exact (inv_eq_of_mul_eq_one_right (val_mul_val_inv_eq_one φ hs hs' h0)).symm

private lemma continuous_val2 (s : K) : Continuous fun φ : ComplexPoint R => φ.val s :=
  show Continuous ((fun f : K → ℂ => f s) ∘ fun φ : ComplexPoint R => fun s => φ.val s) from
    (continuous_apply s).comp continuous_induced_dom

private lemma normSq_nonneg7 {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ normSq2 v :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma continuous_sq_norm_eval {ι : Type} [Fintype ι] (w : ι → K) :
    Continuous fun φ : ComplexPoint R => normSq2 (φ.evalFamily w) :=
  continuous_finsetSum _ fun i _ => ((continuous_val2 (w i)).norm.pow 2)

private lemma sq_norm_eval_pos_of_unit_coord (φ : ComplexPoint R) {ι : Type} [Fintype ι] {w : ι → K}
    (hw : ∃ j, w j ∈ R ∧ (w j)⁻¹ ∈ R ∧ w j ≠ 0) : 0 < normSq2 (φ.evalFamily w) := by
  obtain ⟨j, h1, h2, h3⟩ := hw
  have hj : 0 < ‖φ.val (w j)‖ ^ 2 := pow_pos (norm_pos_iff.2 (val_ne_zero7 φ h1 h2 h3)) 2
  exact hj.trans_le (Finset.single_le_sum (f := fun i => ‖φ.val (w i)‖ ^ 2) (fun i _ => by positivity)
    (Finset.mem_univ j))

private lemma continuous_log_sq_norm_eval {ι : Type} [Fintype ι] {w : ι → K}
    (hw : ∃ j, w j ∈ R ∧ (w j)⁻¹ ∈ R ∧ w j ≠ 0) : Continuous fun φ : ComplexPoint R => Real.log (normSq2 (φ.evalFamily w)) :=
  (continuous_sq_norm_eval w).log fun φ => (sq_norm_eval_pos_of_unit_coord φ hw).ne'

private lemma log_sq_norm_eval_bound {n : ℕ} {U : BranchedDomain (ComplexPoint R) n} (hValMem6 : ∀ s ∈ R, U.IsRegularFunction (ComplexPoint.val s)) {r : ℕ}
    {w : Fin r → K} (hw : ∀ j, w j ∈ R) (h : ∃ j, w j ∈ R ∧ (w j)⁻¹ ∈ R ∧ w j ≠ 0) :
    U.IsLogSumOfSquares fun φ => Real.log (normSq2 (φ.evalFamily w)) :=
  ⟨r, fun j => ComplexPoint.val (w j), fun j => hValMem6 _ (hw j), fun x _ => ⟨sq_norm_eval_pos_of_unit_coord x h, rfl⟩⟩

omit [Algebra k ℂ] in
private lemma inv_prod_mem_of_inv_mem {ι : Type} (t : Finset ι) (f : ι → K) (h : ∀ i, (f i)⁻¹ ∈ R) :
    (∏ i ∈ t, f i)⁻¹ ∈ R := by
  rw [← Finset.prod_inv_distrib]
  exact prod_mem fun i _ => h i

section Disc
variable {X : Type} {n : ℕ}

private lemma comparison_of_bounded_log_difference {T : LocalChart3 X n} {φ : X → ℝ} {l l' : ComplexVec n → ℂ} (h : T.HasBoundedLogDifference φ l)
    (h' : ∃ C, ∀ ζ ∈ T.regularLocus, l' ζ ≠ 0 ∧ |Real.log (‖l ζ‖ ^ 2) - Real.log (‖l' ζ‖ ^ 2)| ≤ C) : T.HasBoundedLogDifference φ l' := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨C', hC'⟩ := h'
  refine ⟨C + C', fun ζ hζ => ⟨(hC' ζ hζ).1, ?_⟩⟩
  have h1 := (hC ζ hζ).2
  have h2 := (hC' ζ hζ).2
  calc |φ (T.ι ζ) - Real.log (‖l' ζ‖ ^ 2)|
      = |(φ (T.ι ζ) - Real.log (‖l ζ‖ ^ 2)) + (Real.log (‖l ζ‖ ^ 2) - Real.log (‖l' ζ‖ ^ 2))| := by
        congr 1; ring
    _ ≤ C + C' := (abs_add_le _ _).trans (add_le_add h1 h2)

private lemma comparison_of_eq_on {T : LocalChart3 X n} {φ : X → ℝ} {l l' : ComplexVec n → ℂ} (h : T.HasBoundedLogDifference φ l)
    (h' : EqOn l l' T.regularLocus) : T.HasBoundedLogDifference φ l' := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, fun ζ hζ => by rw [← h' hζ]; exact hC ζ hζ⟩

private lemma smul_le_smul [TopologicalSpace X] {U : BranchedDomain X n} {f g : X → ℝ} (h : U.Le f g) {t : ℝ} (ht : 0 ≤ t) :
    U.Le (t • f) (t • g) := by
  obtain ⟨C, hC⟩ := h
  exact ⟨t * C, fun x hx => by
    simp only [Pi.smul_apply, smul_eq_mul]
    nlinarith [hC x hx]⟩

end Disc

section Atlas
variable {n d : ℕ} {y : Fin d → K} (A : MonomialChartModel k y n)

omit [Algebra k ℂ] in
private lemma chart_coord_mem_chart_ring (b : Fin A.N) (i : Fin n) : A.z b i ∈ A.ring b := ((A.chart2 b).2.mem i).1

omit [Algebra k ℂ] in
private lemma chart_coord_ne_zero (b : Fin A.N) (i : Fin n) : A.z b i ≠ 0 := ((A.chart2 b).2.mem i).2

omit [Algebra k ℂ] in
private lemma ring_le2 (hA : A.AdmissibleScale R) (b : Fin A.N) : A.ring b ≤ R := by
  show Algebra.adjoin k _ ≤ R
  refine Algebra.adjoin_le ?_
  rintro _ ⟨i, rfl⟩
  simp only [SetLike.mem_coe, div_eq_mul_inv]
  exact mul_mem (hA.1 i) (hA.2.2 b).1

omit [Algebra k ℂ] in
private lemma chart_coord_mem_subalgebra (hA : A.AdmissibleScale R) (b : Fin A.N) (i : Fin n) : A.z b i ∈ R := ring_le2 A hA b (chart_coord_mem_chart_ring A b i)

omit [Algebra k ℂ] in
private lemma chart_coord_inv_mem_subalgebra (hA : A.AdmissibleScale R) (b : Fin A.N) (i : Fin n) : (A.z b i)⁻¹ ∈ R := (hA.2.2 b).2.2.2 i

variable {U : BranchedDomain (ComplexPoint R) n} {b : Fin A.N} {T : LocalChart3 (ComplexPoint R) n}

private lemma chart_coord_eval_eq (hT : A.IsSmoothFormDisk b T) (hAdapted22 : T.Adapted2 U) {ζ : ComplexVec n} (hζ : ζ ∈ T.regularLocus) (i : Fin n) :
    (T.ι ζ).val (A.z b i) = ζ i := by
  have h1 := hAdapted22.2.2.2.2 ζ hζ
  have h2 := (hT.1 _ h1.1).1
  rw [h1.2] at h2
  exact (congrFun h2 i).symm

private lemma chart_grid_node_eval_eq (hA : A.AdmissibleScale R) (hT : A.IsSmoothFormDisk b T) (hAdapted22 : T.Adapted2 U) {ζ : ComplexVec n} (hζ : ζ ∈ T.regularLocus)
    (e : Fin n → ℕ) : (T.ι ζ).val (supportProduct e (A.z b)) = supportProduct e ζ := by
  unfold supportProduct
  rw [val_prod _ _ _ (chart_coord_mem_subalgebra A hA b)]
  exact Finset.prod_congr rfl fun i _ => chart_coord_eval_eq A hT hAdapted22 hζ i

private lemma val_monomial_eq (hA : A.AdmissibleScale R) (hT : A.IsSmoothFormDisk b T) (hAdapted22 : T.Adapted2 U) {ζ : ComplexVec n} (hζ : ζ ∈ T.regularLocus)
    (e : Fin n → ℕ) : (T.ι ζ).val (∏ i, A.z b i ^ e i) = ∏ i, ζ i ^ e i := by
  rw [val_prod _ _ _ fun i => pow_mem (chart_coord_mem_subalgebra A hA b i) _]
  exact Finset.prod_congr rfl fun i _ => by rw [val_pow2 _ (chart_coord_mem_subalgebra A hA b i), chart_coord_eval_eq A hT hAdapted22 hζ i]

private lemma log_norm_unit_bounded (hT : A.IsSmoothFormDisk b T) {u u' : K} (hu : u ∈ A.ring b) (hu' : u' ∈ A.ring b)
    (h : u * u' = 1) : ∃ C, ∀ ζ ∈ T.regularLocus, (T.ι ζ).val u' ≠ 0 ∧ |Real.log (‖(T.ι ζ).val u'‖ ^ 2)| ≤ C := by
  obtain ⟨Φ, hΦ, -, hι⟩ := hT.2
  have hK : IsCompact (closedBall T.c (2 * T.r)) := isCompact_closedBall _ _
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn ((continuous_val2 u').comp_continuousOn hΦ)
  obtain ⟨M', hM'⟩ := hK.exists_bound_of_continuousOn ((continuous_val2 u).comp_continuousOn hΦ)
  refine ⟨2 * (|Real.log M| + |Real.log M'|), fun ζ hζ => ?_⟩
  have hb : ζ ∈ closedBall T.c (2 * T.r) := ball_subset_closedBall hζ.1
  have hMulOne : (Φ ζ).val u * (Φ ζ).val u' = 1 := by
    rw [← val_mul40 (Φ ζ) hu hu', h, val_one2]
  rw [hι ζ hζ u' hu']
  have hx : (Φ ζ).val u' ≠ 0 := right_ne_zero_of_mul_eq_one hMulOne
  have hy : (Φ ζ).val u ≠ 0 := left_ne_zero_of_mul_eq_one hMulOne
  refine ⟨hx, ?_⟩
  have hNormInvBound : ‖(Φ ζ).val u'‖ ≤ M := hM ζ hb
  have hNormBound : ‖(Φ ζ).val u‖ ≤ M' := hM' ζ hb
  have hxy : ‖(Φ ζ).val u‖ * ‖(Φ ζ).val u'‖ = 1 := by rw [← norm_mul, hMulOne, norm_one]
  have hx0 : 0 < ‖(Φ ζ).val u'‖ := norm_pos_iff.2 hx
  have hy0 : 0 < ‖(Φ ζ).val u‖ := norm_pos_iff.2 hy
  have h1 : Real.log ‖(Φ ζ).val u'‖ ≤ |Real.log M| := (Real.log_le_log hx0 hNormInvBound).trans (le_abs_self _)
  have hs : Real.log ‖(Φ ζ).val u‖ + Real.log ‖(Φ ζ).val u'‖ = 0 := by
    rw [← Real.log_mul hy0.ne' hx0.ne', hxy, Real.log_one]
  have h2 : Real.log ‖(Φ ζ).val u‖ ≤ |Real.log M'| := (Real.log_le_log hy0 hNormBound).trans (le_abs_self _)
  rw [Real.log_pow, abs_le]
  push_cast
  constructor <;> linarith [abs_nonneg (Real.log M), abs_nonneg (Real.log M')]

end Atlas


theorem analytic_charts_from_atlas_weights : AnalyticChartsFromAtlasWeights := by
  intro G hPolyClosure hLeMul k K _ _ _ _ n c P A a l R U hMemAll hGlue hLogBound28 hlead hAdmissible hR hNormProd hm
  have hy : Function.Injective (![0, 1] : Fin (0 + 2) → K) := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  obtain ⟨N, b, T, hcov, hdisc⟩ := G.canonicalHeight7 k K n 0 c ![0, 1] A R U hy rfl (by simp) hGlue hAdmissible hNormProd
  obtain ⟨commonForm, hCommonForm⟩ := G.CommonForm k K n 0 c ![0, 1] A R U hy rfl (by simp) hGlue hAdmissible hNormProd
  have hat := hCommonForm N b T hcov hdisc
  obtain ⟨coeffWitness, hCoeffSpec⟩ := hLeMul k K n c A R U hGlue hAdmissible hNormProd
  have hw : ∀ i j, P.w i j ∈ R := fun i j => (hR i j).1
  have hwi : ∀ i j, (P.w i j)⁻¹ ∈ R := fun i j => (hR i j).2
  obtain ⟨b₀, -⟩ := hGlue.1 ⊤ fun _ => ValuationSubring.mem_top _
  have hUnitCoeffs : ∀ i, ∃ j, P.w i j ∈ R ∧ (P.w i j)⁻¹ ∈ R ∧ P.w i j ≠ 0 :=
    fun i => ⟨l b₀ i, hw _ _, hwi _ _, ((hMemAll b₀).1 i).1⟩
  have hNotTorsion : ∀ i, U.IsLogSumOfSquares (P.logNormSq i) := fun i => log_sq_norm_eval_bound hNormProd.hData27 (hw i) (hUnitCoeffs i)
  have hcons : ∀ j, (Fin.cons 1 (P.w 4) : Fin (P.len + 1) → K) j ∈ R := by
    intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp
    · simpa using hw 4 j
  have hLogNormEq : (P.logOneAddNormSq : ComplexPoint R → ℝ) =
      fun φ => Real.log (normSq2 (φ.evalFamily (Fin.cons 1 (P.w 4) : Fin (P.len + 1) → K))) := by
    funext φ
    simp only [RepresentsUpperLevels.logOneAddNormSq, normSq2, ComplexPoint.evalFamily, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, val_one2, norm_one,
      one_pow]
  have hLogNormBounded : U.IsLogSumOfSquares P.logOneAddNormSq := by
    rw [hLogNormEq]
    exact log_sq_norm_eval_bound hNormProd.hData27 hcons ⟨0, by simp, by simp, by simp⟩
  set ω : Fin A.N → K := fun b => P.w 0 (l b 0) / P.w 1 (l b 1) with hω
  have hOmegaUnit : ∀ b, ω b ∈ R ∧ (ω b)⁻¹ ∈ R := fun b =>
    ⟨by simpa only [hω, div_eq_mul_inv] using mul_mem (hw 0 (l b 0)) (hwi 1 (l b 1)),
      by
        show (P.w 0 (l b 0) / P.w 1 (l b 1))⁻¹ ∈ R
        rw [inv_div, div_eq_mul_inv]
        exact mul_mem (hw 1 (l b 1)) (hwi 0 (l b 0))⟩
  have hConeUnitMem : ∀ b, Cone.monomialVolumeRatio A a b ∈ R ∧ (Cone.monomialVolumeRatio A a b)⁻¹ ∈ R := fun b => by
    have hWitness := (hAdmissible.2.2 b).2.1
    have hMemR := (hAdmissible.2.2 b).2.2.1
    have hwl : supportProduct (a b) (A.z b) ∈ R := by
      unfold supportProduct
      exact prod_mem fun i _ => chart_coord_mem_subalgebra A hAdmissible b i
    have hGridInvMem : (supportProduct (a b) (A.z b))⁻¹ ∈ R := by
      unfold supportProduct
      exact inv_prod_mem_of_inv_mem _ _ fun i => chart_coord_inv_mem_subalgebra A hAdmissible b i
    simp only [Cone.monomialVolumeRatio, div_eq_mul_inv, mul_inv, inv_inv]
    exact ⟨mul_mem hWitness hGridInvMem, mul_mem hMemR hwl⟩
  obtain ⟨hLeadBasis, hExpFactorOmega⟩ := coeffWitness ω hlead hOmegaUnit
  obtain ⟨hKappaBound, hExpFactor⟩ := coeffWitness _ hLogBound28 hConeUnitMem
  have hAdapted22 : ∀ γ, (T γ).Adapted2 U := hcov.1
  have hdiff : ∀ γ, ∀ s ∈ R, DifferentiableOn ℂ (ComplexPoint.val s ∘ (T γ).ι) (T γ).regularLocus :=
    fun γ => (hCoeffSpec (b γ) (T γ) (hdisc γ) (hAdapted22 γ)).1
  have hSeqIso : ∀ γ (i : Fin 5), (T γ).HasBoundedLogDifference (P.logNormSq i) (ComplexPoint.val (P.w i (l (b γ) i)) ∘ (T γ).ι) := fun γ i =>
    (hCoeffSpec (b γ) (T γ) (hdisc γ) (hAdapted22 γ)).2 _ (P.w i) _ ((hMemAll (b γ)).1 i).1 (hw _ _) (hwi _ _)
      ((hMemAll (b γ)).1 i).2
      ⟨l (b γ) i, by rw [div_self ((hMemAll (b γ)).1 i).1]; exact one_mem _, ((hMemAll (b γ)).1 i).1⟩
  have hSeqIsoDiff : ∀ γ, (T γ).HasBoundedLogDifference (P.logNormSq 0 - P.logNormSq 1) (ComplexPoint.val (ω (b γ)) ∘ (T γ).ι) := fun γ => by
    have hJointIso := (hPolyClosure n (ComplexPoint R) U (P.logNormSq 0) (P.logNormSq 1)).1 (T γ) _ _ (-1) (hSeqIso γ 0) (hSeqIso γ 1)
    have he : (P.logNormSq 0 - P.logNormSq 1 : ComplexPoint R → ℝ) = P.logNormSq 0 + ((-1 : ℤ) : ℝ) • P.logNormSq 1 := by
      funext φ
      simp [sub_eq_add_neg]
    rw [he]
    refine comparison_of_eq_on hJointIso fun ζ _ => ?_
    simp only [Function.comp_apply, zpow_neg_one, hω]
    rw [div_eq_mul_inv, val_mul40 _ (hw _ _) (hwi _ _), val_inv19 _ (hw _ _) (hwi _ _)]
  have hκ : ∀ γ, (T γ).HasBoundedLogDifference (weightedLogNorm A U c (Cone.monomialVolumeRatio A a))
      fun ζ => (T γ).J ((T γ).ι ζ) / supportProduct (a (b γ)) ζ := fun γ => by
    refine comparison_of_eq_on (hExpFactor (b γ) (T γ) (hdisc γ) (hAdapted22 γ)) fun ζ hζ => ?_
    have hSmallBound := (hAdapted22 γ).2.2.2.2 ζ hζ
    have hWitness := (hAdmissible.2.2 (b γ)).2.1
    have hwl : supportProduct (a (b γ)) (A.z (b γ)) ∈ R := by
      unfold supportProduct
      exact prod_mem fun i _ => chart_coord_mem_subalgebra A hAdmissible (b γ) i
    have hGridInvMem : (supportProduct (a (b γ)) (A.z (b γ)))⁻¹ ∈ R := by
      unfold supportProduct
      exact inv_prod_mem_of_inv_mem _ _ fun i => chart_coord_inv_mem_subalgebra A hAdmissible (b γ) i
    simp only [Function.comp_apply, Cone.monomialVolumeRatio]
    rw [((hdisc γ).1 _ hSmallBound.1).2, div_eq_mul_inv, val_mul40 _ hWitness hGridInvMem, val_inv19 _ hwl hGridInvMem,
      chart_grid_node_eval_eq A hAdmissible (hdisc γ) (hAdapted22 γ) hζ, div_eq_mul_inv]
  have hθ : ∀ γ, (T γ).HasBoundedLogDifference P.θ fun ζ => (∏ i, ζ i ^ a (b γ) i)⁻¹ := fun γ => by
    have F := hMemAll (b γ)
    have h23 := (hPolyClosure n (ComplexPoint R) U (P.logNormSq 2) (P.logNormSq 3)).1 (T γ) _ _ (-1) (hSeqIso γ 2) (hSeqIso γ 3)
    have he : (P.θ : ComplexPoint R → ℝ) = P.logNormSq 2 + ((-1 : ℤ) : ℝ) • P.logNormSq 3 := by
      funext φ
      simp [RepresentsUpperLevels.θ, sub_eq_add_neg]
    rw [he]
    refine comparison_of_bounded_log_difference h23 ?_
    have hx2 := (F.1 2).1
    have hx3 := (F.1 3).1
    have hp0 : ∏ i, A.z (b γ) i ^ a (b γ) i ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (chart_coord_ne_zero A (b γ) i)
    have hRatioNeZero : P.w 3 (l (b γ) 3) / P.w 2 (l (b γ) 2) ≠ 0 := div_ne_zero hx3 hx2
    obtain ⟨C, hC⟩ := log_norm_unit_bounded A (hdisc γ) F.2.2.1 F.2.2.2 (by
      rw [div_mul_div_comm, mul_comm (P.w 3 (l (b γ) 3) / P.w 2 (l (b γ) 2)), div_self (mul_ne_zero hp0 hRatioNeZero)])
    refine ⟨C, fun ζ hζ => ?_⟩
    obtain ⟨hne', hInvMem21⟩ := hC ζ hζ
    have hProdMem : ∏ i, A.z (b γ) i ^ a (b γ) i ∈ R := prod_mem fun i _ => pow_mem (chart_coord_mem_subalgebra A hAdmissible (b γ) i) _
    have hmono := val_monomial_eq A hAdmissible (hdisc γ) (hAdapted22 γ) hζ (a (b γ))
    have hpz : ∏ i, ζ i ^ a (b γ) i ≠ 0 := by
      rw [← hmono]
      refine val_ne_zero7 _ hProdMem ?_ hp0
      rw [← Finset.prod_inv_distrib]
      exact prod_mem fun i _ => by rw [← inv_pow]; exact pow_mem (chart_coord_inv_mem_subalgebra A hAdmissible (b γ) i) _
    have hValEq : ((T γ).ι ζ).val ((∏ i, A.z (b γ) i ^ a (b γ) i) /
        (P.w 3 (l (b γ) 3) / P.w 2 (l (b γ) 2))) = (∏ i, ζ i ^ a (b γ) i) *
          (((T γ).ι ζ).val (P.w 2 (l (b γ) 2)) * (((T γ).ι ζ).val (P.w 3 (l (b γ) 3)))⁻¹) := by
      rw [div_eq_mul_inv, inv_div, div_eq_mul_inv, val_mul40 _ hProdMem (mul_mem (hw _ _) (hwi _ _)),
        val_mul40 _ (hw _ _) (hwi _ _), val_inv19 _ (hw _ _) (hwi _ _), hmono]
    have hl : (ComplexPoint.val (P.w 2 (l (b γ) 2)) ∘ (T γ).ι) ζ * (ComplexPoint.val (P.w 3 (l (b γ) 3)) ∘ (T γ).ι) ζ ^ (-1 : ℤ) =
        ((T γ).ι ζ).val ((∏ i, A.z (b γ) i ^ a (b γ) i) / (P.w 3 (l (b γ) 3) / P.w 2 (l (b γ) 2))) *
          (∏ i, ζ i ^ a (b γ) i)⁻¹ := by
      rw [hValEq, zpow_neg_one]
      simp only [Function.comp_apply]
      field_simp
    refine ⟨inv_ne_zero hpz, ?_⟩
    rw [hl, norm_mul, mul_pow, Real.log_mul (pow_ne_zero 2 (norm_ne_zero_iff.2 hne'))
      (pow_ne_zero 2 (norm_ne_zero_iff.2 (inv_ne_zero hpz))), add_sub_cancel_right]
    exact hInvMem21
  have hα : Continuous U.α := by
    have he : (U.α : ComplexPoint R → ℝ) = fun φ => Real.log (1 + normSq2 (φ.evalFamily A.affineCoordinates3)) := by
      funext φ
      simp only [BranchedDomain.α, hNormProd.proj]
    rw [he]
    exact (continuous_const.add (continuous_sq_norm_eval _)).log fun φ =>
      (add_pos_of_pos_of_nonneg one_pos (normSq_nonneg7 _)).ne'
  have hContinuous : Continuous (weightedLogNorm A U c ω) := by
    have hs : ∃ β, A.σ β ^ c * ω β ∈ R ∧ (A.σ β ^ c * ω β)⁻¹ ∈ R ∧ A.σ β ^ c * ω β ≠ 0 :=
      ⟨b₀, mul_mem (pow_mem (hAdmissible.1 _) c) (hOmegaUnit b₀).1,
        by rw [mul_inv, ← inv_pow]; exact mul_mem (pow_mem (hAdmissible.2.2 b₀).1 c) (hOmegaUnit b₀).2,
        mul_ne_zero (pow_ne_zero _ (A.ne b₀)) (hlead b₀).1⟩
    exact (continuous_log_sq_norm_eval hs).sub (continuous_const.mul hα)
  have hContDiff : Continuous (P.logNormSq 0 - P.logNormSq 1 : ComplexPoint R → ℝ) :=
    (continuous_log_sq_norm_eval (hUnitCoeffs 0)).sub (continuous_log_sq_norm_eval (hUnitCoeffs 1))
  have hLeDiff : U.Le (weightedLogNorm A U c ω) (P.logNormSq 0 - P.logNormSq 1) :=
    (hPolyClosure n (ComplexPoint R) U _ _).2.2.1 N T hNormProd.regular8 hcov hContinuous.continuousOn hContDiff.continuousOn
      fun γ => ⟨_, hExpFactorOmega (b γ) (T γ) (hdisc γ) (hAdapted22 γ), hSeqIsoDiff γ⟩
  have hDiffLe : U.Le (P.logNormSq 0 - P.logNormSq 1) (weightedLogNorm A U c ω) :=
    (hPolyClosure n (ComplexPoint R) U _ _).2.2.1 N T hNormProd.regular8 hcov hContDiff.continuousOn hContinuous.continuousOn
      fun γ => ⟨_, hSeqIsoDiff γ, hExpFactorOmega (b γ) (T γ) (hdisc γ) (hAdapted22 γ)⟩
  have hSmulCancel : (P.m : ℝ) • ((P.m : ℝ)⁻¹ • weightedLogNorm A U c ω) = weightedLogNorm A U c ω := by
    rw [smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hm.ne'), one_smul]
  have hdom : ∀ j, Dominates2 k (P.w 2) (P.w 3 j) := fun j O hO => by
    obtain ⟨β, hβ⟩ := hGlue.1 O hO
    have F := hMemAll β
    have hx2 := (F.1 2).1
    have hx3 := (F.1 3).1
    have hp : ∏ i, A.z β i ^ a β i ∈ A.ring β := prod_mem fun i _ => pow_mem (chart_coord_mem_chart_ring A β i) _
    have hp0 : ∏ i, A.z β i ^ a β i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (chart_coord_ne_zero A β i)
    have hq : P.w 3 (l β 3) / P.w 2 (l β 2) ∈ A.ring β := by
      have h := mul_mem F.2.2.1 hp
      rwa [div_mul_cancel₀ _ hp0] at h
    have hj : P.w 3 j / P.w 2 (l β 2) ∈ O := by
      apply hβ
      have h := mul_mem ((F.1 3).2 j) hq
      have he : P.w 3 j / P.w 3 (l β 3) * (P.w 3 (l β 3) / P.w 2 (l β 2)) = P.w 3 j / P.w 2 (l β 2) := by
        field_simp
      rwa [he] at h
    refine ⟨l β 2, ?_⟩
    calc O.valuation (P.w 3 j) = O.valuation (P.w 3 j / P.w 2 (l β 2)) * O.valuation (P.w 2 (l β 2)) := by
          rw [← map_mul, div_mul_cancel₀ _ hx2]
      _ ≤ 1 * O.valuation (P.w 2 (l β 2)) := mul_le_mul_left ((O.valuation_le_one_iff _).2 hj) _
      _ = O.valuation (P.w 2 (l β 2)) := one_mul _
  have hThetaNonneg : U.Le 0 P.θ := by
    choose B hB using fun j => hNormProd.bounds2 (Fin P.len) (P.w 2) (P.w 3 j) (hw 2) (hw 3 j) (hdom j)
    refine ⟨|Real.log (∑ j, B j)|, fun φ _ => ?_⟩
    have h2 := sq_norm_eval_pos_of_unit_coord φ (hUnitCoeffs 2)
    have h3 := sq_norm_eval_pos_of_unit_coord φ (hUnitCoeffs 3)
    have hle : normSq2 (φ.evalFamily (P.w 3)) ≤ (∑ j, B j) * normSq2 (φ.evalFamily (P.w 2)) :=
      calc normSq2 (φ.evalFamily (P.w 3)) = ∑ j, ‖φ.val (P.w 3 j)‖ ^ 2 := rfl
        _ ≤ ∑ j, B j * normSq2 (φ.evalFamily (P.w 2)) := Finset.sum_le_sum fun j _ => hB j φ
        _ = (∑ j, B j) * normSq2 (φ.evalFamily (P.w 2)) := (Finset.sum_mul _ _ _).symm
    have hS : 0 < ∑ j, B j := by
      by_contra hS
      nlinarith [not_lt.1 hS]
    have hLogBound28 : Real.log (normSq2 (φ.evalFamily (P.w 3))) ≤ Real.log (∑ j, B j) + Real.log (normSq2 (φ.evalFamily (P.w 2))) := by
      rw [← Real.log_mul hS.ne' h2.ne']
      exact Real.log_le_log h3 hle
    simp only [Pi.zero_apply, RepresentsUpperLevels.θ, Pi.sub_apply, RepresentsUpperLevels.logNormSq]
    linarith [le_abs_self (Real.log (∑ j, B j))]
  have hPrincipal2 : ∀ γ, (T γ).ExistsRegularLift P.logOneAddNormSq := fun γ => by
    rw [hLogNormEq]
    have hx := (hMemAll (b γ)).1 4
    have hd := (hCoeffSpec (b γ) (T γ) (hdisc γ) (hAdapted22 γ)).2 (P.len + 1) (Fin.cons 1 (P.w 4))
    rcases (hMemAll (b γ)).2.1 with h | h
    · refine ⟨_, hdiff γ 1 (one_mem R), hd 1 one_ne_zero (one_mem R) (by simp) ?_ ⟨0, by simp, by simp⟩⟩
      intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp
      · simp only [Fin.cons_succ, div_one]
        have h' := mul_mem (hx.2 j) h
        rwa [div_mul_cancel₀ _ hx.1] at h'
    · refine ⟨_, hdiff γ _ (hw 4 (l (b γ) 4)), hd _ hx.1 (hw _ _) (hwi _ _) ?_
        ⟨(l (b γ) 4).succ, by simp [div_self hx.1], by simpa using hx.1⟩⟩
      intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · simpa [one_div] using h
      · simpa using hx.2 j
  refine ⟨hNotTorsion, hLogNormBounded, N, b, T, A.lossWeight U c, (P.m : ℝ)⁻¹ • weightedLogNorm A U c ω, fun γ => ComplexPoint.val (A.σ (b γ)),
    A.a ∘ b, commonForm, hat, smul_le_smul hLeDiff (by positivity), smul_le_smul hDiffLe (by positivity), hThetaNonneg, by rw [hSmulCancel]; exact hLeadBasis,
    hKappaBound, fun γ => ⟨hθ γ, hκ γ, ⟨_, hdiff γ _ (hAdmissible.1 _), hat.hTransport17 γ⟩, ?_,
      ⟨_, hdiff γ _ (hConeUnitMem _).1, hExpFactor (b γ) (T γ) (hdisc γ) (hAdapted22 γ)⟩, hPrincipal2 γ,
      fun i => ⟨_, hdiff γ _ (hw _ _), hSeqIso γ i⟩⟩⟩
  rw [hSmulCancel]
  exact ⟨_, hdiff γ _ (hOmegaUnit _).1, hExpFactorOmega (b γ) (T γ) (hdisc γ) (hAdapted22 γ)⟩

end ArithmeticCore.MilnorWood2.Cone
