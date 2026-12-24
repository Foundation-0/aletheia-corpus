/- Reading edition
Constructs homogeneous polynomial relations among theta values and their derivatives at a
point. It then gives a uniform version where the number of variables, degrees and
coefficient heights are controlled by explicit constants.
-/

import P.SpecialPoints.H.HeightLevelArithmeticClosure
import P.PureShimura.S.SpecialPointDifferentialJetBounds
import P.PureShimura.W.WeightedPolynomialScalingAndAssembly

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.heightSubmodule.P
open Matrix Complex MvPolynomial HermitianTransfer.B PureShimura2.EntrywiseAnalyticAt PureShimura2.EntrywiseAnalyticAt.P PureShimura2.LinearGroup.Ab PureShimura2.H PureShimura2.N.PowerSeriesHeightBounds Siegel2.FrobeniusProjectiveFiltration
open PureShimura2.LinearGroup (chartJetDet SL WronskianGaloisEquivariance WronskianNonvanishing)
open PureShimura2.LinearGroup.FunctionalRelations (eval_mvPolynomial_mem)
open PureShimura2.FunctionalTranscendence (ThetaCoordinateChange)
open PureShimura2.FunctionalTranscendence.WronskianJacobian (matrixBlock det_matrixBlock)
open Siegel2.F (AlgNumbers embed2)
open PureShimuraBounds2.Setup6 (standardProductBasis up hundred_le_lam constantLift A_comp_eq_add ack_iterate_mono_index height_bound_mono6)
open PureShimuraBounds2.heightSubmodule (height_bound_iterate idealUnit mul_le_pow_add4 matchesActivity_rho weights_div IsPadicLimit height_bound_coord_div_coord height_bound_eval2 height_bound_det2 BoundedThetaWronskianData ValuedField HasBoundedDegreeAndSpanningSet IsPowerBounded2)
variable {D : Datum2} {C : D.ThetaFamilyData} {c : ThetaCoordinateChange D} {k : ℕ} {α : SquareMatrix D.n ℚ} {y : Vec2 D.n ℝ} {ζ z : ℂ} {A : Type} [CommRing A] [Algebra ℂ A]
  {R : PointedDifferentialAlgebra A c.N} {τ : relMatrix D →ₐ[ℂ] A} {e e' : A} {B : Matrix (Fin D.n) (Fin c.N) ℂ} {G : Matrix (Fin c.N) (Fin D.n) ℂ} {ν : ℂ}
  (X : ExponentVector c y R τ e B G ν)
  (a2 : Siegel2.F.GaloisTransitivity) (hc : Lie.Comparison2) (ce : Lie.PeriodDomainCompatibility) (cn : ProjectiveThetaImageInvariance) (lv : PureShimura2.F.CanonicalHeights2) (overflow_le_bucket_capacity : PureShimura2.F.SpecialLieStructure) (frameworkInput : PureShimura2.F.SpecialPointCountabilityAndDensity) (inertia_of_inputs : PureShimura2.F.InertiaFiniteness)
  (wo : FunctionalTranscendence.BoundedWronskianPowerExpansion) (wz : WronskianNonvanishing) (disjoint_center : WronskianGaloisEquivariance) (sl : SL) (pc : LinearGroup.hasSizeBound) (hk : LinearGroup.ProjectiveHeightLaws) (w : HasLocalProductExpansion.LaurentPoly D 3 (C.θ 3) k) (g : ConjugationCompatible C c k ζ z) (h : D.IsSpecialPoint y)
  {i₀ : Fin (C.r 3)} {I : Fin (c.N + 1) → Fin (C.r 3)} (h0 : exceptionRateNNReal C i₀ y ≠ 0) (hI : chartJetDet c (automorphyFactor4 C 3 ∘ I) y ≠ 0)
  (he : e' = (R.ev e ^ k * exceptionRateNNReal C i₀ y)⁻¹ • e ^ k)
include X a2 hc ce cn lv overflow_le_bucket_capacity frameworkInput inertia_of_inputs wo wz disjoint_center sl pc hk w g h h0 hI he
theorem local_linear_dependence_exists (a : D.EquivariantBasisChanges D α) {M k' : ℕ} (p : 0 < M) (d : 3 ∣ M) (f₁ : ∀ i, D.IsAutomorphicForm M k (exists_lattice_matrix_factorization α k (exceptionRateNNReal C i))) (w' : HasLocalProductExpansion.LaurentPoly D M (C.θ M) k')
    {t₀ : Fin (C.r M)} (n0 : automorphyFactor4 C M t₀ y ≠ 0) : ∃ (Γ : Fin (C.r M) × (Fin (C.r 3) ⊕ Fin (C.r 3)) → A) (P : MvPolynomial _ ℂ)
    (Q : _ → Fin (c.N + 1) → MvPolynomial _ ℂ), (P.IsHomogeneous ((c.N + 1) * (k' + k) + 1) ∧
      ∀ t r, (Q t r).IsHomogeneous ((c.N + 1) * (k' + k) + 1)) ∧
    (∀ q, R.ev (Γ q) = embed2 (C.θ M) t₀ y q.1 * (logHeight2 C k α q.2 y / exceptionRateNNReal C i₀ y)) ∧
    (∃ ω, ∀ q (f : relMatrix D), f.1 = twistedBlock C k M α q → Γ q = τ f * ω) ∧ R.ev (aeval Γ P) = 1 ∧
    (∀ j (f : relMatrix D), f.1 = logHeight2 C k α j → Γ (t₀, j) = e' * τ f) ∧
    ∀ t, aeval Γ P * Γ t = ∑ r, aeval Γ (Q t r) * Γ (t₀, .inl (I r)) ∧
      ∀ a, aeval Γ P * R.d a (Γ t) = ∑ r, aeval Γ (Q t r) * R.d a (Γ (t₀, .inl (I r))) := by
  haveI := X.dom
  have hBase := (C.base M p d).1
  have exists_point_coord : ∀ j, D.IsAutomorphicForm M k (logHeight2 C k α j) := Sum.rec (fun i => homogeneousCoeffs_of_level_dvd lv d (automorphic_of_tuple_coord w i)) f₁
  have hCompBound := fun J => automorphic_wronskian c wo (F := twistedBlock C k M α ∘ J) fun _ => homogeneous_mul (automorphic_of_tuple_coord w' _) (exists_point_coord _)
  have hProductNeZero := (wronskian_product_left_factor c (α := α) hc ce cn w w' t₀ I h.1).trans_ne (mul_ne_zero (pow_ne_zero _ n0) hI)
  have al := fun x m => isAlgebraic_special_wronskian_ratio c (x := x) a2 hc ce cn lv frameworkInput inertia_of_inputs wo wz disjoint_center sl pc hk w p d w' g m a t₀ I
  have ar := fun x m => isAlgebraic_projectiveEmbedding (C := C) (x := x) a2 frameworkInput inertia_of_inputs pc hk p d m a t₀
  let m : _ → relMatrix D := fun t => ⟨automorphyFactor4 C M t, hBase.holomorphic t⟩
  let η : _ → relMatrix D := fun j => ⟨logHeight2 C k α j, (exists_point_coord j).1⟩
  let H : _ × _ → A := fun q => e ^ (k' + k) * τ (m q.1 * η q.2)
  have hD : ∀ J, (R.cVar (H ∘ J)).det = ν • (e ^ ((c.N + 1) * (k' + k) + 1) * τ ⟨_, (hCompBound J).1⟩) := fun J =>
    (X.wr (k' + k) (fun i => m (J i).1 * η (J i).2) _ rfl).symm
  generalize hb : (fun r => (t₀, Sum.inl (I r))) = b at hProductNeZero al
  generalize (c.N + 1) * (k' + k) + 1 = j at hCompBound hD ⊢
  choose Q cartanForm_map_one complement_mul_add using fun J => (w'.2 j fun x => chartJetDet c (twistedBlock C k M α ∘ J) x * chartJetDet c (twistedBlock C k M α ∘ b) x ^ (k' - 1)).1
    (by rw [mul_eq_add_pred_mul w'.1]; exact homogeneous_mul (hCompBound J) (automorphic_pow (hCompBound b) _))
  have hs : ∀ x, automorphyFactor4 C M t₀ x ≠ 0 → ∀ Q : MvPolynomial _ ℂ, Q.IsHomogeneous j →
      eval (C.θ M x) Q = automorphyFactor4 C M t₀ x ^ j * eval (embed2 (C.θ M) t₀ x) Q := fun x n Q q =>
    (congrArg (eval · Q) (funext fun j => (mul_div_cancel₀ _ n).symm)).trans (TranscendenceData.toFiltration_smul2 q _ _)
  obtain ⟨l, Λ, l1, routing_lower_bound, hProjSpec⟩ := proj (Fin (C.r M)) (right_ne_zero_of_mul ((hs y n0 _ (cartanForm_map_one b)).symm.trans_ne
    ((complement_mul_add b y h.1).symm.trans_ne (mul_ne_zero hProductNeZero (pow_ne_zero _ hProductNeZero)))))
  have hEvalAux := fun J => (hProjSpec _).1 _ (cartanForm_map_one J)
  have vecMul2 : ∀ Q x, (aeval m Q).1 x = eval (C.θ M x) Q := fun Q x => map_aeval14 ((Pi.evalAlgHom ℂ _ x).comp (relMatrix D).val) m Q
  have rel : ∀ J, τ (aeval m (map AlgNumbers.subtype (Λ (Q b))) * ⟨_, (hCompBound J).1⟩ - aeval m (map AlgNumbers.subtype (Λ (Q J))) * ⟨_, (hCompBound b).1⟩) = 0 :=
    fun J => (X.ev _).2.2 (den c overflow_le_bucket_capacity frameworkInput (Subtype.prop _) (mul_mem (m t₀).2 (hCompBound b).1) h.1 (mul_ne_zero n0 hProductNeZero) fun x o n => by
      obtain ⟨n1, hFactorNe⟩ : automorphyFactor4 C M t₀ x ≠ 0 ∧ chartJetDet c (twistedBlock C k M α ∘ b) x ≠ 0 := mul_ne_zero_iff.1 n
      have e : eval (embed2 (C.θ M) t₀ x) (Q J) = eval (embed2 (C.θ M) t₀ x) (Q b) *
          (chartJetDet c (twistedBlock C k M α ∘ J) x / chartJetDet c (twistedBlock C k M α ∘ b) x) := mul_left_cancel₀ (pow_ne_zero j n1) (by
        rw [← mul_assoc, ← hs x n1 _ (cartanForm_map_one J), ← hs x n1 _ (cartanForm_map_one b), ← complement_mul_add J x o.1, ← complement_mul_add b x o.1]
        field_simp)
      change (aeval m _).1 x * chartJetDet c (twistedBlock C k M α ∘ J) x - (aeval m _).1 x * chartJetDet c (twistedBlock C k M α ∘ b) x = 0
      rw [vecMul2, vecMul2, hs x n1 _ (hEvalAux b), hs x n1 _ (hEvalAux J), (hProjSpec _).2 _ (ar x o), (hProjSpec _).2 _ (ar x o), e, routing_lower_bound _ _ (al x o J)]
      field_simp
      ring)
  have e0 := X.ne.1
  obtain ⟨locElem, hω⟩ := (X.loc (e ^ k' * τ (m t₀)) (by
    rw [map_mul, map_pow, (X.ev _).1]; exact mul_ne_zero (pow_ne_zero _ e0) n0)).exists_left_inv
  obtain ⟨ω, hOmegaDef⟩ : ∃ ω, ω = (R.ev e ^ k * exceptionRateNNReal C i₀ y)⁻¹ • locElem := ⟨_, rfl⟩
  have hEvalOmegaH : ∀ q, R.ev (ω * H q) = embed2 (C.θ M) t₀ y q.1 * (logHeight2 C k α q.2 y / exceptionRateNNReal C i₀ y) := fun q => by
    have := congrArg R.ev hω
    rw [map_mul, map_one] at this
    simp only [hOmegaDef, H, map_mul, map_pow, map_smul, eq_inv_of_mul_eq_one_left this, (X.ev _).1, smul_eq_mul]
    change _ * (_ * automorphyFactor4 C M t₀ y)⁻¹ * (_ * (automorphyFactor4 C M q.1 y * logHeight2 C k α q.2 y)) = automorphyFactor4 C M q.1 y / automorphyFactor4 C M t₀ y * _
    field_simp
    ring
  let Q' := fun J => rename (fun t => (t, Sum.inl (β := Fin (C.r 3)) i₀)) (map AlgNumbers.subtype (Λ (Q J)))
  have hAevalQ : ∀ J, aeval (fun q => ω * H q) (Q' J) =
      τ (aeval m (map AlgNumbers.subtype (Λ (Q J)))) * (ω * e ^ (k' + k) * τ (η (.inl i₀))) ^ j := fun J => by
    rw [aeval_rename, map_aeval14, ← EntrywiseAnalyticAt.FinitelyGeneratedOfDegree2.aeval_mul_const_of_isHomogeneous _ _ (hEvalAux J)]
    exact congrArg (aeval · _) (funext fun t => by simp only [Function.comp, H, map_mul]; ring)
  have hDetNe : (R.cVar (H ∘ b)).det ≠ 0 := fun q => by
    have := congrArg R.ev q
    rw [hD, map_smul, map_mul, map_pow, (X.ev _).1, map_zero] at this
    exact mul_ne_zero X.ne.2 (mul_ne_zero (pow_ne_zero _ e0) hProductNeZero) this
  have key : ∀ t (x : A) (y : _ → A), (R.cVar (H ∘ b)).det * x = ∑ r, (R.cVar (Function.update (H ∘ b) r (H t))).det * y r →
      aeval (fun q => ω * H q) (Q' b) * x = ∑ r, aeval (fun q => ω * H q) (Q' (Function.update b r t)) * y r :=
    fun t x y q => mul_left_cancel₀ hDetNe (by
      rw [mul_left_comm, q, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      have := rel (Function.update b r t)
      rw [map_sub, map_mul, map_mul] at this
      rw [← Function.comp_update, hD, hD, hAevalQ, hAevalQ, Algebra.smul_def, Algebra.smul_def]
      linear_combination (ω * e ^ (k' + k) * τ (η (.inl i₀))) ^ j * algebraMap ℂ A ν * e ^ j * y r * this)
  have ac : ∀ J ν, flagWeightsSatisfy ((Q' J).coeff ν) := fun J ν => by
    simp only [Q', ← map_rename, coeff_map]; exact mem_algebraicNumbers_iff3.1 (Subtype.prop _)
  refine ⟨fun q => ω * H q, Q' b, fun t r => Q' (Function.update b r t),
    ⟨(hEvalAux _).rename_isHomogeneous, fun _ _ => (hEvalAux _).rename_isHomogeneous⟩, hEvalOmegaH, ⟨ω * e ^ (k' + k), fun q f o => ?_⟩, ?_, fun j f q => ?_, fun t => ?_⟩
  · obtain rfl : f = m q.1 * η q.2 := Subtype.ext o
    exact (mul_assoc _ _ _).symm.trans (mul_comm _ _)
  · rw [map_aeval14, aeval_rename, ← l1, ← (hProjSpec _).2 _ (ar y h)]
    exact congrArg (eval · _) (funext fun t => (hEvalOmegaH _).trans ((congrArg _ (div_self h0)).trans (mul_one _)))
  · obtain rfl : f = η j := Subtype.ext q
    simp only [H, he, hOmegaDef, map_mul, smul_mul_assoc]
    exact congrArg _ (by linear_combination e ^ k * τ (η j) * hω)
  obtain ⟨c1, c2⟩ := exists_minor_basis R (H ∘ b) (H t)
  subst hb
  refine ⟨key t _ _ ?_, fun a => key t _ _ ?_⟩
  · rw [mul_left_comm, c1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => mul_left_comm _ _ _
  · simp only [Derivation.leibniz, smul_eq_mul]
    rw [mul_add, mul_left_comm, ← mul_assoc _ (H t), c1, c2, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => by simp only [Function.comp]; ring

variable {t : Fin (C.r 3) → relMatrix D} (ht : ∀ i, (t i).1 = exceptionRateNNReal C i) (a : D.EquivariantBasisChanges D α) (b : modularAction D α y = y) (ch : PureShimura2.N.BoundedFrobeniusPrime) (hAnalytic32 : EntrywiseAnalyticAt.automorphicFormsClosure)
  (complexDimension2 : F.IndependentFormCountBound) (pd : PureShimuraBounds2.heightSubmodule.boundedDerivationRelationStatement) {heightIndexData : ℕ} (J₀ : BoundedThetaWronskianData C c k heightIndexData ζ z y α)
include ht a b ch hAnalytic32 complexDimension2 pd J₀
set_option synthInstance.maxSize 9999 in
set_option synthInstance.maxHeartbeats 200000 in
theorem uniform_linear_dependence_bounded : ∃ (ι : Type) (_ : Fintype ι) (Γ : ι → A) (u : Fin (C.r 3) ⊕ Fin (C.r 3) → ι) (P : MvPolynomial ι ℂ)
    (Q : ι → Fin (c.N + 1) → MvPolynomial ι ℂ), (Fintype.card ι ≤ PureShimuraBounds2.A 2 heightIndexData ∧ PureShimuraBounds2.productCoeff (PureShimuraBounds2.A 70 heightIndexData) P ∧ ∀ t r, PureShimuraBounds2.productCoeff (PureShimuraBounds2.A 70 heightIndexData) (Q t r)) ∧
    (∀ t, PureShimuraBounds2.flagWeightsSatisfy (PureShimuraBounds2.A 9 heightIndexData) (R.ev (Γ t))) ∧ R.ev (aeval Γ P) = 1 ∧ (∀ j (f : relMatrix D), f.1 = logHeight2 C k α j → Γ (u j) = e' * τ f) ∧
    ∀ t, aeval Γ P * Γ t = ∑ r, aeval Γ (Q t r) * Γ (u (.inl (I r))) ∧
      ∀ a, aeval Γ P * R.d a (Γ t) = ∑ r, aeval Γ (Q t r) * R.d a (Γ (u (.inl (I r)))) := by
  classical
  haveI := X.dom
  obtain ⟨M, k', p, d, w', sz, f₁, hSectionSpec, ⟨n0, s, s0, hSSpec⟩, hDenominatorSpec, bounded_theta_product_expansions_of_setup⟩ := J₀.bounded_theta_product_expansions_of_setup
  obtain ⟨sd, cm, sα, n1⟩ := J₀.sd
  have hSize := sd.1
  obtain ⟨hKLeSections, hKPrimeLeSections, hRThreeLeSections, hRMLeSections, hNLeSections⟩ : k ≤ heightIndexData ∧ k' ≤ heightIndexData ∧ C.r 3 ≤ heightIndexData ∧ C.r M ≤ heightIndexData ∧ c.N ≤ heightIndexData := by omega
  obtain ⟨t₀, n0⟩ : ∃ t, automorphyFactor4 C M t y ≠ 0 := Function.ne_iff.1 n0
  obtain ⟨Γ, P, Q, p0, p1, ⟨ω, p2⟩, hGammaSpec, hPSpec, hQSpec⟩ := local_linear_dependence_exists X a2 hc ce cn lv overflow_le_bucket_capacity frameworkInput inertia_of_inputs wo wz disjoint_center sl pc hk w g h h0 hI he a p d f₁ w' n0
  obtain ⟨l, l1, routing_lower_bound⟩ : ∃ l, PureShimuraBounds2.flagWeightsSatisfy (PureShimuraBounds2.A 4 heightIndexData) l ∧ ∀ i, exists_lattice_matrix_factorization α k (exceptionRateNNReal C i) y = l * exceptionRateNNReal C i y := by
    obtain ⟨ψ, s1, s2⟩ := X.sub α a b
    refine ⟨(G * ratMatrixToComplex α * B).det ^ k, IsPadicLimit hSize ?_ (standardProductBasis hKLeSections), fun i => mul_left_cancel₀ (pow_ne_zero k X.ne.1) ?_⟩
    · rw [show G * ratMatrixToComplex α * B = 1 + G * ((ratMatrixToComplex α - 1) * B) by
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, X.gb.1, Matrix.mul_assoc, add_sub_cancel], det_one_add_mul_comm,
        Matrix.mul_assoc, X.gb.2]
      exact PureShimuraBounds2.heightSubmodule.bounded_det_one_add sd cm.2 sα
    have := congrArg R.ev (s2 k (t i) ⟨_, (f₁ i).1⟩ (by rw [ht]))
    rw [map_smul, (s1 _).1, map_mul, map_mul, map_pow, (X.ev _).1, (X.ev _).1, ht, smul_eq_mul] at this
    exact this.trans (mul_left_comm _ _ _)
  obtain ⟨t₁, P₀, t1, h1⟩ : ∃ (t₁ : ℂ) (P₀ : _ → MvPolynomial (Fin (C.r M)) ℂ), t₁ ≠ 0 ∧ ∀ j, (P₀ j).IsHomogeneous k ∧
      PureShimuraBounds2.productCoeff (PureShimuraBounds2.A 9 heightIndexData) (P₀ j) ∧ ∀ x ∈ D.X, exceptionRateNNReal C i₀ x ^ (k' - 1) * logHeight2 C k α j x = t₁ * eval (C.θ M x) (P₀ j) := by
    obtain ⟨⟨t₁, P₁, t1, h1⟩, t₂, P₂, t2, h2⟩ := bounded_theta_product_expansions_of_setup i₀
    have cartanForm_map_one : ∀ j, PureShimuraBounds2.productCoeff (PureShimuraBounds2.A 0 heightIndexData) (P₁ j) := fun j => ⟨(h1 j).1.totalDegree_le.trans hKLeSections, (h1 j).2.1⟩
    have complement_mul_add : ∀ j, PureShimuraBounds2.productCoeff (PureShimuraBounds2.A 0 heightIndexData) (P₂ j) := fun j => ⟨(h2 j).1.totalDegree_le.trans hKLeSections, (h2 j).2.1⟩
    have hCardFinLe : Fintype.card (Fin (C.r M)) ≤ PureShimuraBounds2.A 0 heightIndexData := (Fintype.card_fin _).trans_le hRMLeSections
    have e1 := (h1 i₀).2.2 y h.1
    have e2 := (h2 i₀).2.2 y h.1
    have hEvalPTwoNeZero : eval (C.θ M y) (P₂ i₀) ≠ 0 := right_ne_zero_of_mul (e2.symm.trans_ne (mul_ne_zero (pow_ne_zero _ h0)
      (div_ne_zero (b.symm ▸ h0) (pow_ne_zero _ (det_ne_zero_of_equivariant cn a h.1)))))
    have : PureShimuraBounds2.flagWeightsSatisfy (PureShimuraBounds2.A 6 heightIndexData) (t₂ / t₁) := by
      convert weights_div hSize (matchesActivity_rho hSize l1 (idealUnit (height_bound_eval2 hSize hCardFinLe (v := s • C.θ M y) (cartanForm_map_one i₀) hSSpec))) (idealUnit (height_bound_eval2 hSize hCardFinLe (v := s • C.θ M y) (complement_mul_add i₀) hSSpec)) using 1
      simp only [routing_lower_bound] at e1 e2
      rw [TranscendenceData.toFiltration_smul2 (h1 i₀).1, TranscendenceData.toFiltration_smul2 (h2 i₀).1, div_eq_div_iff t1 (mul_ne_zero (pow_ne_zero _ s0) hEvalPTwoNeZero)]
      linear_combination s ^ k * l * e1 - s ^ k * e2
    refine ⟨t₁, Sum.elim P₁ fun j => MvPolynomial.C (t₂ / t₁) * P₂ j, t1, Sum.rec (fun j => ⟨(h1 j).1, mul_le_pow_add4 (cartanForm_map_one j), (h1 j).2.2⟩)
      fun j => ⟨(h2 j).1.C_mul _, mul_le_pow_add4 (PureShimuraBounds2.heightSubmodule.polynomial_bound_const_mul hSize this (mul_le_pow_add4 (complement_mul_add j))), fun x m => ((h2 j).2.2 x m).trans ?_⟩⟩
    rw [Sum.elim_inr, map_mul, eval_C, ← mul_assoc, mul_div_cancel₀ _ t1]
  have v0 : ∀ q, PureShimuraBounds2.flagWeightsSatisfy (PureShimuraBounds2.A 9 heightIndexData) (R.ev (Γ q)) := fun q => by
    rw [p1]
    refine matchesActivity_rho hSize (idealUnit (height_bound_coord_div_coord hSize (x := C.θ M y) ⟨Function.ne_iff.2 ⟨t₀, n0⟩, s, s0, hSSpec⟩ q.1 t₀)) ?_
    obtain ⟨_, i | i⟩ := q
    · exact idealUnit (height_bound_coord_div_coord hSize hDenominatorSpec i i₀)
    · change PureShimuraBounds2.flagWeightsSatisfy _ (exists_lattice_matrix_factorization α k (exceptionRateNNReal C i) y / _)
      rw [routing_lower_bound, mul_div_assoc]
      exact idealUnit (matchesActivity_rho hSize l1 (idealUnit (height_bound_coord_div_coord hSize hDenominatorSpec i i₀)))
  have exists_point_coord : ∀ q, D.IsAutomorphicForm M (k' + k) (twistedBlock C k M α q) := fun q => homogeneous_mul (automorphic_of_tuple_coord w' _)
    (Sum.rec (motive := fun j => D.IsAutomorphicForm M k (logHeight2 C k α j)) (fun i => homogeneousCoeffs_of_level_dvd lv d (automorphic_of_tuple_coord w i)) f₁ q.2)
  let φ : _ → relMatrix D := fun q => ⟨_, (exists_point_coord q).1⟩
  have vecMul2 : ∀ {κ : Type} (u : κ → _) (f : MvPolynomial κ ℂ) x, (aeval (fun o => φ (u o)) f).1 x = eval (fun o => twistedBlock C k M α (u o) x) f :=
    fun u f x => map_aeval14 ((Pi.evalAlgHom ℂ _ x).comp (relMatrix D).val) _ f
  have hOmegaNeZero : ω ≠ 0 := fun o => by
    have := p1 (t₀, .inl i₀)
    rw [p2 _ (φ _) rfl, o, mul_zero, map_zero] at this
    exact mul_ne_zero (div_ne_zero n0 n0) (div_ne_zero h0 h0) this.symm
  have hHomogeneousEval : ∀ {κ : Type} (u : κ → _) e (f : MvPolynomial κ ℂ), f.IsHomogeneous e →
      (aeval (fun o => Γ (u o)) f = 0 ↔ ∀ x ∈ D.X, eval (fun o => twistedBlock C k M α (u o) x) f = 0) := fun u e f o => by
    rw [funext fun q => p2 (u q) (φ _) rfl, EntrywiseAnalyticAt.FinitelyGeneratedOfDegree2.aeval_mul_const_of_isHomogeneous _ _ o, ← map_aeval14, mul_eq_zero, or_iff_left (pow_ne_zero _ hOmegaNeZero), (X.ev _).2]
    simp only [vecMul2]
  have hCardProdSumLe : Fintype.card (Fin (C.r M) × (Fin (C.r 3) ⊕ Fin (C.r 3))) ≤ PureShimuraBounds2.A 2 heightIndexData := by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    exact by repeat' first | exact standardProductBasis ‹_› | exact up ‹_› | exact constantLift hSize (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad hSize | apply PureShimuraBounds2.Setup6.segmentProfile hSize | apply PureShimuraBounds2.Setup6.scale2 hSize | apply PureShimuraBounds2.Setup6.toPoint2 hSize
  have key := pd A _ R X.dom _ Γ (fun r => (t₀, .inl (I r))) (fun p => ∃ x, PureShimuraBounds2.heightSubmodule.offsetBound D (C.θ M) x ∧ ∃ s : ℂ, ∀ q,
    p q = s * (x q.1 * eval x (P₀ q.2))) (PureShimuraBounds2.A 30 heightIndexData) _ P Q (hundred_le_lam hSize) (Nat.lt_of_add_one_le (by repeat' first | exact standardProductBasis ‹_› | exact up ‹_› | exact constantLift hSize (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad hSize | apply PureShimuraBounds2.Setup6.segmentProfile hSize | apply PureShimuraBounds2.Setup6.scale2 hSize | apply PureShimuraBounds2.Setup6.toPoint2 hSize)) (by
      have B := hundred_le_lam hSize (j := 9)
      have : PureShimuraBounds2.K.levelPowerOperator (PureShimuraBounds2.K.hFrame7 B) (C.r M) 0 := ⟨standardProductBasis hRMLeSections⟩
      have : PureShimuraBounds2.K.levelPowerOperator (PureShimuraBounds2.K.hFrame7 B) (C.r 3) 0 := ⟨standardProductBasis hRThreeLeSections⟩
      have : PureShimuraBounds2.K.levelPowerOperator (PureShimuraBounds2.K.hFrame7 B) heightIndexData 0 := ⟨standardProductBasis le_rfl⟩
      have := (PureShimuraBounds2.K.IsBoundedDefinable.of_dist_le2 (s := PureShimuraBounds2.K.hFrame7 B) hSectionSpec).comp
      have := fun j => PureShimuraBounds2.K.Place2.eval_poly (s := PureShimuraBounds2.K.hFrame7 B) (h1 j).2.1
      exact PureShimuraBounds2.K.P.predicate_bound_mono (PureShimuraBounds2.K.predicate_bound_ack_six B) (A_comp_eq_add.trans_le (ack_iterate_mono_index (by decide))))
    (fun _ ⟨x, m, s, e⟩ s' _ => ⟨x, m, s' * s, fun q => by rw [Pi.smul_apply, e, smul_eq_mul, mul_assoc s']⟩)
    (fun e f o => (hHomogeneousEval id e f o).trans ⟨?g1, fun H => ?g2⟩) ?hComp10 (fun q => ?hComp11) (fun q => idealUnit (v0 q)) p0 ⟨hGammaSpec, hQSpec⟩
  case g1 =>
    rintro H p ⟨_, ⟨x, m, s', -, rfl⟩, s, e⟩
    rw [show p = (s * s' * s' ^ k * exceptionRateNNReal C i₀ x ^ (k' - 1) / t₁) • fun o => twistedBlock C k M α (id o) x from funext fun q => by
      rw [e, TranscendenceData.toFiltration_smul2 (h1 _).1, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff t1]
      change _ = _ * (C.θ M x q.1 * logHeight2 C k α q.2 x)
      linear_combination -(s * s' * s' ^ k * C.θ M x q.1) * (h1 q.2).2.2 x m, TranscendenceData.toFiltration_smul2 o, H x m, mul_zero]
  case g2 =>
    refine fun x m => (vecMul2 id f x).symm.trans ((eq_zero_or_eq_zero_of_mul_eq_zero_on_X overflow_le_bucket_capacity _ (automorphic_pow (automorphic_pow (automorphic_of_tuple_coord w i₀) (k' - 1)) e).1 _ (aeval (fun o => φ (id o)) f).2
      fun x m => ?_).resolve_left (fun q => pow_ne_zero _ (pow_ne_zero _ h0) (q y h.1)) x m)
    rw [vecMul2, ← TranscendenceData.toFiltration_smul2 o]
    refine H _ ⟨_, ⟨x, m, 1, one_ne_zero, (one_smul _ _).symm⟩, t₁, fun q => ?_⟩
    change exceptionRateNNReal C i₀ x ^ (k' - 1) * (C.θ M x q.1 * logHeight2 C k α q.2 x) = _
    linear_combination C.θ M x q.1 * (h1 q.2).2.2 x m
  case hComp10 =>
    rw [show (Γ ∘ fun r => (t₀, .inl (I r))) = (fun i => e' * τ (t i)) ∘ I from funext fun r => hPSpec _ _ (ht _)]
    exact fun q => eval_wronskian_det_ne_zero X wo w h0 hI he ht (by rw [← ev_wronskian_det_eq, q, map_zero])
  case hComp11 =>
    obtain ⟨f, hRelWitness, v⟩ := LinearGroup.FunctionalRelations.rel hAnalytic32 complexDimension2 p d (EntrywiseAnalyticAt.FinitelyGeneratedOfDegree2.periodModel_top_basepoint_eq ch overflow_le_bucket_capacity c)
      (G := fun o => twistedBlock C k M α (o.elim q fun r => (t₀, .inl (I r)))) fun o => exists_point_coord _
    obtain ⟨n, f', q0, o, u⟩ := E.top hRelWitness
    exact ⟨n, f', q0, o, (hHomogeneousEval _ n f' o).2 fun x m => u _ (v x m)⟩
  obtain ⟨P', Q', r1, r2, hPairCond⟩ := key
  rw [A_comp_eq_add] at r1
  exact ⟨_, _, Γ, fun j => (t₀, j), P', Q', ⟨hCardProdSumLe, r1⟩, v0, r2, hPSpec, hPairCond⟩
end PureShimura2.heightSubmodule.P
