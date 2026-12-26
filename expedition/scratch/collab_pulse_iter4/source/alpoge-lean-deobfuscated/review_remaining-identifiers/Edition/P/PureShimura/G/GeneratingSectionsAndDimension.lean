/- Reading edition
Places forms of level M into coefficient spaces for intersected congruence levels,
controls their decay off compact sets, identifies the chart dimension, and constructs
generating sections making all forms integral over them.
-/

import P.PureShimura.L.LocalAnalyticIdealNilpotence
import P.PureShimura.Z.ZilberPinkInputStatements
import P.PureShimura.F.FullRankThetaSelection
import P.PureShimura.B.BoundedAlgebraicCoefficientArithmetic

set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms.J
open Matrix Complex Filter Topology Metric HermitianTransfer.B PureShimura2.EntrywiseAnalyticAt PureShimura2.EntrywiseAnalyticAt.P PureShimura2.LinearGroup.Ab PureShimura2.heightSubmodule.P
open PureShimura2.W (directionalDeriv domainComplexDimension Int IsNondegenerate2 isIrreducibleDatum AdmissibleExtension boundedIntegralGeneratorData ExpansionTermIndex CoordinateRankEmbedding norm2 IsReduced2 approxClosure IsTrivialOn isLieEmbeddingWithBasepoint IsGenericPair reindexRat realSquareMatrix hasBoundedDenominator)
open PureShimura2.FunctionalTranscendence (ThetaCoordinateChange)
open PureShimura2.LinearGroup.FunctionalRelations (aevalTower_aeval_scaled eval_mvPolynomial_mem)
open PureShimura2.N.ComplexStructureProjections (analyticAtSubalgebra)
open MvPolynomial (eval aeval IsHomogeneous)
open Siegel2.FrobeniusProjectiveFiltration
variable {D : Datum2} {M k w j : ℕ} {f : Vec2 D.n ℝ → ℂ} {Γ : Subgroup (IntGL D.n)} {κ : Type}

theorem trivialOn_one_eq : IsTrivialOn D (realSquareMatrix 1) = D.X := Set.ext fun y => and_iff_left (by
  rw [realSquareMatrix, Matrix.map_one _ Rat.cast_zero Rat.cast_one, one_mulVec])
theorem mem_coefficientSpace_iff2 : coefficientSpace D Γ 1 k f ↔ f ∈ D.polynomialGrowthFunctions ∧ HasLocalProductExpansion.AutomorphyHypothesis D Γ k f := by
  simp only [coefficientSpace, SubdataAndModularForms.AsympMonotone, trivialOn_one_eq, mul_one, one_mul, forall_const]; rfl
theorem mem_coeff_space_inf_level (h : D.IsAutomorphicForm M k f) : coefficientSpace D (D.level2 M ⊓ D.level2 3) 1 k f := mem_coefficientSpace_iff2.2 ⟨h.1, fun γ i => h.2 γ i.1⟩
theorem grading_rep (lv : F.CanonicalHeights2) (p : 0 < M) : GradingRep D (D.level2 M ⊓ D.level2 3) (M ^ D.n ^ 2) := by
  haveI : NeZero M := ⟨p.ne'⟩
  have e : D.level2 M ⊓ D.level2 3 = (GeneralLinearGroup.map (Int.castRingHom (ZMod M))).ker ⊓ D.level2 3 := Subgroup.ext fun γ =>
    and_congr_left fun i => ((lv D M).1 γ).trans ((and_iff_right (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.isAut_of_mem_congruence i)).trans (LinearGroup.congr_iff_reduce_eq2.trans (by
      rw [Matrix.map_one _ (map_zero _) (map_one _)]; exact ⟨fun h => Units.ext h, fun h => congrArg Units.val h⟩)))
  rw [GradingRep, e, Subgroup.inf_relIndex_right, Subgroup.relIndex_ker]
  refine ⟨inf_le_right, Nat.card_pos, (Nat.card_le_card_of_injective (β := Fin D.n → Fin D.n → ZMod M) (fun g => g.1.1)
    fun _ _ h => Subtype.ext (Units.ext h)).trans_eq ?_⟩
  simp [← pow_mul, sq]
theorem hundred_le_lam {D₀ : Datum2} {ι N X} (h : HasNonscalarAdjointCommutant D₀) (b : AdmissibleExtension D₀ D ι N X) : HasNonscalarAdjointCommutant D := by
  by_contra H
  obtain ⟨ω, a, q⟩ := h
  obtain ⟨l, hl⟩ := ι.mulVecLin.exists_leftInverse_of_injective (Submodule.finrank_eq_zero.1 (by
    have := ι.mulVecLin.finrank_range_add_finrank_ker
    rw [show Module.finrank ℚ (LinearMap.range ι.mulVecLin) = D₀.n from b.2.1, Module.finrank_fin_fun] at this
    omega))
  have hSurj : ∀ v, ∃ x, ι *ᵥ x = v := fun v => (b.2.2.2.2.2.trans (Submodule.span_le (p := LinearMap.range ι.mulVecLin).2 (by
    rintro _ ⟨ω, x, a, rfl⟩
    by_contra n
    exact H ⟨ω, a, fun q e => n ⟨q • x, by simp [e, smul_mulVec]⟩⟩))) trivial
  have e1 : LinearMap.toMatrix' l * ι = 1 := ext_iff_mulVec.2 fun x => by
    rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, one_mulVec]; exact LinearMap.congr_fun hl x
  generalize LinearMap.toMatrix' l = ι' at e1
  refine H ⟨ι * ω * ι', fun z => ext_iff_mulVec.2 fun v => ?_, fun r e => q r ?_⟩
  · obtain ⟨z, rfl⟩ := hSurj z
    obtain ⟨v, rfl⟩ := hSurj v
    rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, ← b.2.2.1, Matrix.mul_assoc, ← Matrix.mul_assoc ι', e1, one_mul,
      Matrix.mul_assoc (ad _ _ _), Matrix.mul_assoc _ ι', e1, Matrix.mul_one, ← Matrix.mul_assoc, ← b.2.2.1, Matrix.mul_assoc,
      Matrix.mul_assoc, a z]
  · have := congrArg (ι' * · * ι) e
    simpa only [Matrix.mul_assoc, ← Matrix.mul_assoc ι' ι, e1, one_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      using this
theorem homogeneous_coefficients_eval {s : Vec2 D.n ℝ → κ → ℂ} (h : ∀ i, D.IsAutomorphicForm M w (s · i)) {Q : MvPolynomial κ ℂ} (q : Q.IsHomogeneous j) :
    D.IsAutomorphicForm M (w * j) fun y => eval (s y) Q :=
  ⟨eval_mvPolynomial_mem (𝓜 := relMatrix D) (fun i => (h i).1) Q, fun γ a y b => by
    beta_reduce
    rw [show s (act2 γ y) = D.idx5 (domainActionMatrix D γ) y ^ w • s y from funext fun i => (h i).2 γ a y b, TranscendenceData.toFiltration_smul2 q, pow_mul]; rfl⟩
theorem integrality_of_homogeneous_linear {A : Type} {X : Set A} {r : ℕ} {s : A → κ → ℂ} {z : A → Fin r → ℂ} {f : A → ℂ} (h : Int X Set.univ (j * k) f s)
    (b : ∀ Q : MvPolynomial κ ℂ, Q.IsHomogeneous j → ∃ b, ∀ y ∈ X, eval (s y) Q = b ⬝ᵥ z y) : Int X Set.univ k f z := by
  obtain ⟨P, p1, p2, hP⟩ := h
  have : ∀ m, ∃ Q : MvPolynomial (Fin r) ℂ, (m = P.natDegree → Q = 1) ∧ Q.IsHomogeneous ((P.natDegree - m) * k) ∧
      ∀ y ∈ X, eval (z y) Q = eval (s y) (P.coeff m) := fun m => by
    rcases eq_or_ne m P.natDegree with rfl | n
    · exact ⟨1, fun _ => rfl, by simpa using MvPolynomial.isHomogeneous_one _ _, by simp [p1.coeff_natDegree]⟩
    have := (FinitelyGeneratedOfDegree2.map_homogeneous_submodule_eq_span_pow (fun i (x : X) => s x i) _).le ⟨_, (p2 m).1, rfl⟩
    rw [mul_left_comm, pow_mul] at this
    obtain ⟨Q, hQDeg, hQSpec⟩ := (FinitelyGeneratedOfDegree2.map_homogeneous_submodule_eq_span_pow (fun i (x : X) => z x i) _).ge (pow_le_pow_left' ((FinitelyGeneratedOfDegree2.map_homogeneous_submodule_eq_span_pow _ j).ge.trans (by
      rintro _ ⟨Q, q, rfl⟩
      obtain ⟨b, hb⟩ := b Q q
      exact (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨b, funext fun x => (Finset.sum_apply _ _ _).trans
        ((hb x x.2).symm.trans (FinitelyGeneratedOfDegree2.aeval_pi_apply3 (fun i (x : X) => s x i) Q x).symm)⟩)) _ this)
    exact ⟨Q, fun e => (n e).elim, hQDeg, fun y m => (FinitelyGeneratedOfDegree2.aeval_pi_apply3 (fun i (x : X) => z x i) Q ⟨y, m⟩).symm.trans
      ((congrFun hQSpec ⟨y, m⟩).trans (FinitelyGeneratedOfDegree2.aeval_pi_apply3 (fun i (x : X) => s x i) _ ⟨y, m⟩))⟩
  choose Q hQDeg hQSpec theta_structure_properties using this
  have c : ∀ m, (∑ i ∈ Finset.range (P.natDegree + 1), Polynomial.monomial i (Q i)).coeff m =
      if m ≤ P.natDegree then Q m else 0 := fun m => by
    simp [Polynomial.coeff_monomial, Nat.lt_succ_iff]
  generalize ∑ i ∈ Finset.range (P.natDegree + 1), Polynomial.monomial i (Q i) = P' at c
  have d1 : P'.natDegree ≤ P.natDegree := Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun m q => (c m).trans (if_neg q.not_ge)
  have d2 : P'.coeff P.natDegree = 1 := (c _).trans ((if_pos le_rfl).trans (hQDeg _ rfl))
  have d := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero d1 (d2.trans_ne one_ne_zero)
  refine ⟨P', Polynomial.monic_of_natDegree_le_of_coeff_eq_one _ d1 d2, fun m => ⟨?_, fun _ => trivial⟩, fun y m => ?_⟩
  · rw [c, d]; split_ifs; exacts [hQSpec m, MvPolynomial.isHomogeneous_zero _ _ _]
  · rw [← hP y m, Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, d]
    exact Finset.sum_congr rfl fun i q => by rw [c, if_pos (Nat.lt_succ_iff.1 (Finset.mem_range.1 q)), theta_structure_properties i y m]
theorem norm_pow_small_off_compact (cn : ProjectiveThetaImageInvariance) {ζ : Vec2 D.n ℝ → ℝ} (b : Control D k f) {a e : ℕ} (q : k * a = w * e) (e0 : e ≠ 0) (h : ∀ C : ℝ, ∃ K ⊆ D.X, IsCompact K ∧
    ∀ y ∈ D.X \ orbitSet (D.level2 M) K, C ≤ ζ y * √(blockMinGram D y ^ w)) {ε : ℝ} (p : 0 < ε) : ∃ K ⊆ D.X, IsCompact K ∧
      ∀ y ∈ D.X \ orbitSet (D.level2 M) K, ‖f y‖ ^ a ≤ ε * ζ y ^ e := by
  obtain ⟨C, hC⟩ := b
  obtain ⟨_, _, c0, -⟩ := (cn D).2.2.2.2
  obtain ⟨K, hKNonneg, hKLe, hKBound⟩ := h (1 + (1 + |C| ^ a) / ε)
  refine ⟨K, hKNonneg, hKLe, fun y m => ?_⟩
  have g := (c0 y m.1).1
  have h1 : ‖f y‖ ^ a * √(blockMinGram D y ^ w) ^ e ≤ 1 + |C| ^ a := abs_le_of_sq_le_sq' (by
    rw [mul_pow, pow_right_comm, pow_right_comm _ e, Real.sq_sqrt (by positivity), ← pow_mul _ w, ← q, pow_mul, ← mul_pow]
    exact (pow_le_pow_left₀ (by positivity) ((hC y m.1).trans (le_abs_self C)) a).trans (by nlinarith [pow_nonneg (abs_nonneg C) a]))
      (by positivity) |>.2
  have h2 := (le_self_pow₀ (le_add_of_nonneg_right (by positivity)) e0).trans (pow_le_pow_left₀ (by positivity) (hKBound y m) e)
  refine le_of_mul_le_mul_right (h1.trans ?_) (by positivity)
  rw [mul_assoc, ← mul_pow, ← div_le_iff₀' p]
  linarith
theorem dim_eq_chart_dim (ch : N.BoundedFrobeniusPrime) (overflow_le_bucket_capacity : F.SpecialLieStructure) (c : ThetaCoordinateChange D) : domainComplexDimension D = c.N := by
  rw [← FinitelyGeneratedOfDegree2.periodModel_top_basepoint_eq ch overflow_le_bucket_capacity c, Datum2.hFinMod, FinitelyGeneratedOfDegree2.mem_realSpan_top, top_inf_eq]; rfl
theorem exists_integral_generating_sections (lv : F.CanonicalHeights2) (fs : ModularFunctionBounds.LinearProjectiveEmbedding) (p : 0 < M) (d : 3 ∣ M) (w0 : 0 < w) {r : ℕ} {z : Vec2 D.n ℝ → Fin r → ℂ} (a : ∀ i, D.IsAutomorphicForm M w (z · i))
    (b : ∀ k f, D.IsAutomorphicForm M (w * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖z y‖ ^ k) : ∃ s : Vec2 D.n ℝ → Fin (domainComplexDimension D + 1) → ℂ,
      (∀ i, D.IsAutomorphicForm M w (s · i)) ∧ IsNondegenerate2 D.X s ∧ (∀ Γ Y k f, GradingRep D Γ Y → coefficientSpace D Γ 1 (w * k) f → Int D.X Set.univ k f s) ∧
        ∀ M' k f, 0 < M' → D.IsAutomorphicForm M' (w * k) f → Int D.X Set.univ k f s := by
  obtain ⟨A, h1, h2⟩ := fs D M w r z p d w0 a b
  exact ⟨fun x => A *ᵥ z x, fun i => ⟨adjustedPlaceLogSum Finset.univ fun j => (relMatrix D).smul_mem (a j).1 (A i j), fun γ q y m => by
    beta_reduce
    rw [show z (act2 γ y) = D.idx5 (domainActionMatrix D γ) y ^ w • z y from funext fun j => (a j).2 γ q y m, mulVec_smul]; rfl⟩, h1, h2,
      fun M' k f p q => h2 _ _ k f (grading_rep lv p) (mem_coeff_space_inf_level q)⟩

theorem copyIndex (ch : N.BoundedFrobeniusPrime) (hc : Lie.Comparison2) (ce : Lie.PeriodDomainCompatibility) (lv : F.CanonicalHeights2) (overflow_le_bucket_capacity : F.SpecialLieStructure) (cn : ProjectiveThetaImageInvariance) (height_bound_of_offdiag : FunctionalTranscendence.PeriodCoordinateTopology) (hDistLe6 : ThetaBaseExistence) (bp : finiteCover)
    (fs : ModularFunctionBounds.LinearProjectiveEmbedding) (hSeparating3 : DerivationFromBoundedRelations) (hDivStep : holomorphicQuotientIsModular) (hDim10 : coordinateDependenceTransfer) (pr : QuotientGrowthBound) : boundedSectionSpan := by
  intro w₀ p₀ D₀ y₀ t₀ hInitialCondition n
  obtain ⟨c₁, H₁⟩ := bp n
  obtain ⟨c₂, H₂⟩ := hSeparating3 n
  obtain ⟨c₃, H₃⟩ := hDim10 D₀ hInitialCondition.chartData2.1 n
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_one_of_ne_zero (mul_pos p₀ c₂.succ_pos).ne'
  obtain ⟨e, he⟩ : encodedChartWitness fun W => W ^ c₁ * (j + 1) + W ^ c₃ * (W ^ n ^ 2 * (W ^ c₁ * (j + 1) + 1) ^ n) := by pb
  refine ⟨e, (), trivial, fun D ι X t stateLabels hn hDataConditions _ M p d => ?_⟩
  obtain ⟨c, -⟩ := height_bound_of_offdiag D
  obtain ⟨w, r₁, w0, hWidthBound, z₁, f₁, b₁⟩ := H₁ D X hn stateLabels hDataConditions.2.2.2.2.1 M p d
  obtain ⟨s, s1, -, -, s2⟩ := exists_integral_generating_sections lv fs p d w0 f₁ b₁
  replace H₂ := H₂ D X hn stateLabels hDataConditions.2.2.2.2.1 M w s p d w0 s1 (fun k f => s2 M k f p) (w * (j + 1)) (by
    rw [← hj, mul_comm]; exact Nat.mul_le_mul_left _ (c₂.le_succ.trans (Nat.le_mul_of_pos_left _ p₀)))
  replace H₃ := fun M' k n f p (a : ∀ i, D.IsAutomorphicForm M' k (f i)) => H₃ D ι X _ _ k n f stateLabels hn hDataConditions (grading_rep lv p) fun i => mem_coeff_space_inf_level (a i)
  replace he := he (X + M + 2) (by omega)
  have hShiftPowLe : (X + 2) ^ c₃ ≤ (X + M + 2) ^ c₃ := Nat.pow_le_pow_left (by omega) _
  refine ⟨w * (j + 1), hj ▸ ⟨w * c₂.succ, by ring⟩, fun r z li ⟨f₂, sp⟩ => ?_⟩
  have hWMulSuccPos : 0 < w * (j + 1) := by positivity
  have pr := fun β J b => pr D M _ r z β J p d f₂ b
  have hNormLeConstMulPow : ∀ k f, D.IsAutomorphicForm M (w * (j + 1) * k) f → ∃ C' : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C' * ‖z y‖ ^ k := fun k f a => by
    obtain ⟨C, hC⟩ := b₁ _ f (mul_assoc w _ k ▸ a)
    choose b hb using fun i => sp _ (mul_comm (j + 1) w ▸ automorphic_pow (f₁ i) (j + 1))
    refine ⟨|C| * (r * ‖b‖) ^ k, fun y m => (hC y m).trans ?_⟩
    rw [mul_assoc, ← mul_pow, pow_mul]
    refine mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) ?_ k) (by positivity) (abs_nonneg C)
    have e := Real.rpow_inv_natCast_pow (x := r * ‖b‖ * ‖z y‖) (by positivity) j.succ_ne_zero
    refine le_of_le_of_eq (pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
      le_of_pow_le_pow_left₀ j.succ_ne_zero (by positivity) ?_) _) e
    rw [e, ← norm_pow, show z₁ y i ^ j.succ = _ from hb i y m]
    exact (norm_sum_le_of_le _ fun l _ => norm_mul_le_of_le ((norm_le_pi_norm _ l).trans (norm_le_pi_norm b i))
      (norm_le_pi_norm _ l)).trans_eq (by simp [mul_assoc])
  have one : D.IsHolomorphicAtIdentity fun _ => 1 := ((relMatrix D).one_mem).1
  refine ⟨⟨stateLabels, p, d, hWMulSuccPos, le_trans (add_le_add (Nat.mul_le_mul_right _ hWidthBound) ((H₃ M _ r _ p f₂ li).trans ?_)) he⟩, f₂,
    fun y m y' m' ⟨u, u0, hu⟩ => ?_, fun β b y m => representativeOrZero (fun i => Fin.cons (z y i) fun p => directionalDeriv D (β p) (z · i) y) fun u q => ?_,
    fun M' k f p a => integrality_of_homogeneous_linear (s2 M' _ f p (mul_assoc w _ k ▸ a)) fun Q q => sp _ (homogeneous_coefficients_eval s1 q), fun M' k n f p a l =>
      (H₃ M' k n f p a l).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hShiftPowLe.trans (le_trans (le_add_left
        (Nat.le_mul_of_pos_right _ (by positivity))) he)))), fun β J ε q b => norm_pow_small_off_compact cn (pr β J b).2.1 (mul_comm _ _) (Nat.succ_ne_zero _)
          (fun C => (pr β J b).2.2 C hWMulSuccPos hNormLeConstMulPow) q, fun y m => ?_, fun k f g φ a b o q => or_iff_not_imp_left.2 fun n => ?_⟩
  · rw [mul_assoc]
    exact Nat.mul_le_mul hShiftPowLe (Nat.mul_le_mul ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega)
      (Nat.pow_le_pow_left hn 2))) ((Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.mul_le_mul_right _ hWidthBound)) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) ((Nat.div_le_self _ _).trans ((rank_le_height _).trans hn)))))
  · have t : ∀ f, D.IsAutomorphicForm M (w * (j + 1)) f → f y' = u * f y := fun f a => by
      obtain ⟨b, hb⟩ := sp f a
      rw [hb y m, hb y' m', hu, dotProduct_smul, smul_eq_mul]
    have n := s_ne_zero2 hDistLe6 p d (fun k f => s2 M k f p) m
    obtain ⟨i, hi⟩ := Function.ne_iff.1 n
    have e : s y = (s y' i ^ j / (u * s y i ^ j)) • s y' := funext fun l => by
      have := t _ (by rw [mul_add_one, mul_comm]; exact homogeneous_mul (automorphic_pow (s1 i) j) (s1 l))
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero u0 (pow_ne_zero _ hi))]
      linear_combination -this
    obtain ⟨f, a, -, b, -, q⟩ := H₂ y m _ one
    exact (q y' m' ⟨_, fun z => n (by rw [e, z, zero_smul]), e⟩).resolve_left ((t f a).trans_ne (by rwa [b, mul_one]))
  · choose v hWitness using fun p => FunctionalTranscendence.WronskianJacobian.span_bounded_elements_eq_top c hc ce (β p)
    replace hWitness := fun p => (hWitness p).trans (b.2 p)
    obtain ⟨m1, -⟩ := c.bij.2 y m
    have o := c.op.1.eventually_mem m1
    have k : ∀ g, D.IsHolomorphicAtIdentity g → g y * u 0 + ∑ p, fderiv ℂ (fun v => g (c.pt v)) (c.cd y) (v p) * u p.succ = 0 := fun g hGAdmissible => by
      obtain ⟨f, a, -, e1, e2, -⟩ := H₂ y m g hGAdmissible
      obtain ⟨l, hl⟩ := sp f a
      have hDirectionalDerivEqSum : ∀ p, fderiv ℂ (fun v => g (c.pt v)) (c.cd y) (v p) = ∑ i, l i * directionalDeriv D (β p) (z · i) y := fun p => by
        rw [← derivation_mulVec_eq_fderiv2 c hGAdmissible m, hWitness, ← e2 _ (b.2 p), ← hWitness, derivation_mulVec_eq_fderiv2 c a.1.1 m, ((HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
          (((holomorphic_iff_chart c).1 (f₂ i).1.1).differentiableAt (c.op.1.mem_nhds m1)).hasFDerivAt.const_mul (l i)).congr_of_eventuallyEq
            (f₁ := fun v => f (c.pt v)) (o.mono fun x h => hl _ (c.bij.1 x h).1)).fderiv, ContinuousLinearMap.sum_apply]
        exact Finset.sum_congr rfl fun i _ => congrArg (l i * ·) (derivation_mulVec_eq_fderiv2 c (f₂ i).1.1 m _).symm
      simp only [dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] at q
      simp only [← e1, hl y m, hDirectionalDerivEqSum, dotProduct, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun i _ => by rw [← Finset.mul_sum, ← mul_add, q, mul_zero]
    have u0 : u 0 = 0 := by simpa using k _ one
    refine funext (Fin.cases u0 (Fintype.linearIndependent_iff.1 b.1 _ ?_))
    have : ∑ p : Fin (domainComplexDimension D), u p.succ • v p = 0 := funext fun i => by
      have e : ∀ x ∈ c.Ω, c.cd (c.pt x) i = x i := fun x h => congrFun (c.bij.1 x h).2 i
      have := k (c.cd · i) ((holomorphic_iff_chart c).2 ((differentiable_apply i).differentiableOn.congr e))
      rw [((hasFDerivAt_apply i _).congr_of_eventuallyEq (f₁ := fun v => c.cd (c.pt v) i) (o.mono e)).fderiv] at this
      simpa [u0, mul_comm] using this
    simpa only [mulVec_sum, mulVec_smul, hWitness, mulVec_zero] using congrArg (c.B *ᵥ ·) this
  · obtain ⟨f, a, b, e, -⟩ := H₂ y m _ one
    obtain ⟨l, hl⟩ := sp f a
    have n := (hl y m).symm.trans_ne (e.trans_ne one_ne_zero)
    obtain ⟨i, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero n
    refine ⟨l, n, fun ε q => (norm_pow_small_off_compact cn b (a := 1) (e := 1) rfl one_ne_zero (fun C => (pr (c.B.col ∘ Fin.cast (dim_eq_chart_dim ch overflow_le_bucket_capacity c)) (fun _ => i)
      ⟨(mulVec_injective_iff.1 c.op.2.2.2.1).comp _ (Fin.cast_injective _), fun p => funext fun a =>
        congrFun₂ c.op.2.2.2.2 a _⟩).2.2 C hWMulSuccPos hNormLeConstMulPow) q).imp fun K h => ⟨h.1, h.2.1, fun x m => ?_⟩⟩
    simpa only [pow_one, hl x m.1] using h.2.2 x m
  · obtain ⟨r, θ, 𝒯, b'⟩ := hDistLe6 D M p d
    obtain ⟨k', -, hFullSpec⟩ := b'.full
    have := mem_coefficientSpace_iff2.1 (hDivStep D _ _ 0 k f g φ stateLabels (hundred_le_lam hInitialCondition.chartData2.2.1 hDataConditions) (grading_rep lv p) (mem_coeff_space_inf_level ((zero_add k).symm ▸ a)) (mem_coeff_space_inf_level b)
      (by simpa using n) o q)
    obtain ⟨P, p1, p2⟩ := (hFullSpec 0 φ).1 ⟨this.1, fun γ i => this.2 γ ⟨i, LinearGroup.roundedWeight_le_scaled d i⟩⟩
    have e : ∀ y ∈ D.X, φ y = eval 0 P := fun y m => by
      rw [p2 y m, ← zero_smul ℂ (θ y), TranscendenceData.toFiltration_smul2 p1, pow_zero, one_mul]
    exact fun y m => (e y m).trans (e _ base_point_mem_domain).symm

end PureShimura2.SubdataAndModularForms.J
