/- Reading edition
Constructs algebraic differential systems and intertwining matrices for special-point
stabilizers in local differential models, diagonalizes the compressed action, and derives
number-field jet size bounds.
-/

import P.PureShimura.D.DifferentialBasisChangeAndAlgebraicity
import P.PureShimura.B.BoundedAlgebraicCoefficientArithmetic
import P.PureShimura.G.GramFactorContinuityAndBounds

set_option autoImplicit false
noncomputable section
namespace PureShimura2.heightSubmodule.P
open Matrix Complex MvPolynomial HermitianTransfer.B PureShimura2.EntrywiseAnalyticAt PureShimura2.EntrywiseAnalyticAt.P PureShimura2.LinearGroup.Ab PureShimura2.H PureShimura2.N.PowerSeriesHeightBounds Siegel2.FrobeniusProjectiveFiltration
open PureShimura2.LinearGroup (chartJetDet SL WronskianGaloisEquivariance WronskianNonvanishing)
open PureShimura2.LinearGroup.FunctionalRelations (eval_mvPolynomial_mem)
open PureShimura2.FunctionalTranscendence (ThetaCoordinateChange)
open PureShimura2.FunctionalTranscendence.WronskianJacobian (matrixBlock det_matrixBlock)
open Siegel2.F (AlgNumbers embed2)

theorem isAlgebraic_aeval_of_coeffs {σ : Type} {P : MvPolynomial σ ℂ} {v : σ → ℂ} (h : ∀ ν, flagWeightsSatisfy (P.coeff ν)) (h' : ∀ i, flagWeightsSatisfy (v i)) : flagWeightsSatisfy (aeval v P) := by
  rw [aeval_def, eval₂_eq]
  exact mem_algebraicNumbers_iff3.1 (sum_mem fun ν _ => mul_mem (mem_algebraicNumbers_iff3.2 (h ν)) (prod_mem fun i _ => _root_.pow_mem (mem_algebraicNumbers_iff3.2 (h' i)) _))
theorem algebraic_det_and_similar_entries {n : ℕ} {J W T : SquareMatrix n ℂ} (j : ∀ a b, flagWeightsSatisfy (J a b)) (w : ∀ a b, flagWeightsSatisfy (W a b)) (d : W.det ≠ 0) (e : J * W = W * T) :
    flagWeightsSatisfy W.det ∧ ∀ a b, flagWeightsSatisfy (T a b) := by
  obtain ⟨J, rfl⟩ : ∃ J₀, AlgNumbers.subtype.mapMatrix J₀ = J := ⟨of fun a b => ⟨_, mem_algebraicNumbers_iff3.2 (j a b)⟩, rfl⟩
  obtain ⟨W, rfl⟩ : ∃ W₀, AlgNumbers.subtype.mapMatrix W₀ = W := ⟨of fun a b => ⟨_, mem_algebraicNumbers_iff3.2 (w a b)⟩, rfl⟩
  have := congrArg (adjugate (AlgNumbers.subtype.mapMatrix W) * ·) e
  simp only [← mul_assoc, adjugate_mul, smul_mul_assoc, one_mul] at this
  rw [← RingHom.map_adjugate, ← map_mul, ← map_mul] at this
  rw [← RingHom.map_det] at this d ⊢
  exact ⟨mem_algebraicNumbers_iff3.1 W.det.2, fun a b => mem_algebraicNumbers_iff3.1 ((eq_div_of_mul_eq d ((mul_comm _ _).trans (congrFun₂ this a b).symm)).symm ▸
    div_mem (Subtype.prop _) W.det.2)⟩
theorem exists_algebraic_linear_projection : ∃ l : ℂ →+ ℂ, l 1 = 1 ∧ ∀ x, flagWeightsSatisfy (l x) ∧ ∀ a, flagWeightsSatisfy a → l (a * x) = a * l x := by
  obtain ⟨l, hl⟩ := (LinearMap.toSpanSingleton AlgNumbers ℂ 1).exists_leftInverse_of_injective (LinearMap.ker_toSpanSingleton AlgNumbers one_ne_zero)
  exact ⟨AlgNumbers.subtype.toAddMonoidHom.comp l.toAddMonoidHom, congrArg Subtype.val (by simpa using LinearMap.congr_fun hl 1 : l 1 = 1),
    fun x => ⟨mem_algebraicNumbers_iff3.1 (l x).2, fun a h => congrArg Subtype.val (l.map_smul ⟨a, mem_algebraicNumbers_iff3.2 h⟩ x)⟩⟩
theorem block_diagonal_eq_diagonal_cons {N : ℕ} (Λ : Fin N → ℂ) : matrixBlock 1 0 (diagonal Λ) = diagonal (Fin.cons 1 Λ) := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [matrixBlock, diagonal_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

variable {D : Datum2} {C : D.ThetaFamilyData} (c : ThetaCoordinateChange D) {k : ℕ} {α : SquareMatrix D.n ℚ} {y : Vec2 D.n ℝ} {ζ z : ℂ}
theorem diagonal_equalizer_stable (hy : y ∈ D.X) : ∃ m : ℕ, 0 < m ∧ ∀ (K : ComplexSubfield) q g, 0 < q → HasBoundedDenominator D q g → modularAction D g y = y → ∀ i j, isBoundedDatum K (q * m) (g i j) := by
  obtain ⟨s, s0, hs⟩ := FunctionalTranscendence.BoundedDomainChart.exists_pos_quadratic_lower (PrimeFiltrationFamily.twisted_killing_posDef hy)
  obtain ⟨m, hm⟩ := Finite.exists_le fun j => ⌈Pi.single j 1 ⬝ᵥ D.twistedKillingForm y *ᵥ Pi.single j 1 / s⌉₊
  refine ⟨m + 1, m.succ_pos, fun K q g p a e i j => ⟨SubfieldClass.ratCast_mem K _, ?_, fun τ => ?_⟩⟩
  · obtain ⟨r, rfl⟩ := a.2 i j
    convert (isIntegral_natCast4 (r * (m + 1))).mul (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := (g i j).num)) using 1
    rw [eq_intCast, ← Rat.cast_intCast, ← Rat.mul_den_eq_num]
    push_cast; ring
  have b := (hZero5 a.1).1
  have h1 := hs (realMatrix g *ᵥ Pi.single j 1)
  have h2 := twisted_killing_transpose_conj b y
  rw [show realMatrix g *ᵥ y = y from e] at h2
  rw [h2, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← mulVec_mulVec, mulVec_mulVec _ _ (realMatrix g), nonsing_inv_mul _ b.1,
    one_mulVec, ← le_div_iff₀' s0] at h1
  have h3 := norm_le_pi_norm (realMatrix g *ᵥ Pi.single j 1) i
  have h4 : (1 : ℝ) ≤ q := Nat.one_le_cast.2 p
  rw [show (realMatrix g *ᵥ Pi.single j 1) i = g i j from congrFun (mulVec_single_one _ j) i] at h3
  rw [map_ratCast, ← ofReal_ratCast, norm_real]
  push_cast
  nlinarith [Nat.ceil_le.1 (hm j), sq_nonneg (‖realMatrix g *ᵥ Pi.single j 1‖ - 1), norm_nonneg (realMatrix g *ᵥ Pi.single j 1), m.cast_nonneg (α := ℝ)]

variable {A : Type} [CommRing A] [Algebra ℂ A]
structure ExponentVector (y : Vec2 D.n ℝ) (R : PointedDifferentialAlgebra A c.N) (τ : relMatrix D →ₐ[ℂ] A) (e : A) (B : Matrix (Fin D.n) (Fin c.N) ℂ)
    (G : Matrix (Fin c.N) (Fin D.n) ℂ) (ν : ℂ) : Prop where
  dom : IsDomain A
  loc : R.Loc
  gb : G * B = 1 ∧ B * G = D.pm y
  ne : R.ev e ≠ 0 ∧ ν ≠ 0
  ev : ∀ f, R.ev (τ f) = f.1 y ∧ (τ f = 0 ↔ ∀ x ∈ D.X, f.1 x = 0)
  wr : ∀ k (f : Fin (c.N + 1) → relMatrix D) (w : relMatrix D), w.1 = chartJetDet c (fun i => (f i).1) →
    ν • (e ^ ((c.N + 1) * k + 1) * τ w) = (R.cVar fun i => e ^ k * τ (f i)).det
  sub : ∀ g, D.EquivariantBasisChanges D g → modularAction D g y = y → ∃ ψ, R.Sub ψ (G * ratMatrixToComplex g * B) ∧
    ∀ k (f f' : relMatrix D), f'.1 = exists_lattice_matrix_factorization g k f.1 → e ^ k * τ f' = (G * ratMatrixToComplex g * B).det ^ k • ψ (e ^ k * τ f)
variable {c} {R : PointedDifferentialAlgebra A c.N} {τ : relMatrix D →ₐ[ℂ] A} {e e' : A} {B : Matrix (Fin D.n) (Fin c.N) ℂ} {G : Matrix (Fin c.N) (Fin D.n) ℂ} {ν : ℂ}
  (X : ExponentVector c y R τ e B G ν)
include X
theorem ExponentVector.quarterMin {P : SquareMatrix c.N ℂ} (p : P.det ≠ 0) : ExponentVector c y (quarterMin R P) τ e (B * P) (P⁻¹ * G) (P.det * ν) :=
  ⟨X.dom, X.loc, ⟨by rw [Matrix.mul_assoc, ← Matrix.mul_assoc G, X.gb.1, one_mul, nonsing_inv_mul _ p.isUnit],
    by rw [Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ p.isUnit, X.gb.2]⟩, ⟨X.ne.1, mul_ne_zero p X.ne.2⟩, X.ev,
    fun k f w h => by rw [basis_change_wronskian_det, ← X.wr k f w h, mul_smul], fun g a b => by
      obtain ⟨ψ, s, t⟩ := X.sub g a b
      rw [show P⁻¹ * G * ratMatrixToComplex g * (B * P) = P⁻¹ * (G * ratMatrixToComplex g * B * P) by simp only [Matrix.mul_assoc], det_mul, det_mul,
        det_nonsing_inv, Ring.inverse_eq_inv, mul_comm _ P.det, inv_mul_cancel_left₀ p]
      exact ⟨ψ, sub_basis_change s (mul_nonsing_inv_cancel_left _ _ p.isUnit).symm, t⟩⟩
theorem ExponentVector.slotDegree (a : D.EquivariantBasisChanges D α) (b : modularAction D α y = y) : D.pm y * B = B ∧ ratMatrixToComplex α * B = B * (G * ratMatrixToComplex α * B) ∧ G * ratMatrixToComplex α * B * G = G * ratMatrixToComplex α := by
  have := automorphism_comm_projection (hZero5 a).1 y
  rw [show realMatrix α *ᵥ y = y from b, realMatrix_map_ofReal2] at this
  have e : D.pm y * B = B := by rw [← X.gb.2, Matrix.mul_assoc, X.gb.1, Matrix.mul_one]
  exact ⟨e, by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, X.gb.2, ← this, Matrix.mul_assoc, e], by
    rw [Matrix.mul_assoc, X.gb.2, Matrix.mul_assoc, this, ← Matrix.mul_assoc, ← X.gb.2, ← Matrix.mul_assoc, X.gb.1, Matrix.one_mul]⟩
theorem ExponentVector.dyadicScale {n : ℂ} (he : e' = n • e ^ k) (f : Fin (c.N + 1) → relMatrix D) (w : relMatrix D) (h : w.1 = LinearGroup.chartJetDet c fun i => (f i).1) :
    (R.cVar fun i => e' * τ (f i)).det = (n ^ (c.N + 1) * ν) • (e ^ ((c.N + 1) * k + 1) * τ w) := by
  simp only [he, smul_mul_assoc]
  rw [wronskian_smul2, det_smul_of_tower, ← X.wr k f w h, Fintype.card_fin, mul_smul]

variable (a2 : Siegel2.F.GaloisTransitivity) (hc : Lie.Comparison2) (ce : Lie.PeriodDomainCompatibility) (cn : ProjectiveThetaImageInvariance) (lv : PureShimura2.F.CanonicalHeights2) (overflow_le_bucket_capacity : PureShimura2.F.SpecialLieStructure) (frameworkInput : PureShimura2.F.SpecialPointCountabilityAndDensity) (inertia_of_inputs : PureShimura2.F.InertiaFiniteness)
  (wo : FunctionalTranscendence.BoundedWronskianPowerExpansion) (wz : WronskianNonvanishing) (disjoint_center : WronskianGaloisEquivariance) (sl : SL) (pc : LinearGroup.hasSizeBound) (hk : LinearGroup.ProjectiveHeightLaws) (w : HasLocalProductExpansion.LaurentPoly D 3 (C.θ 3) k) (g : ConjugationCompatible C c k ζ z) (h : D.IsSpecialPoint y)
  {i₀ : Fin (C.r 3)} {I : Fin (c.N + 1) → Fin (C.r 3)} (h0 : exceptionRateNNReal C i₀ y ≠ 0) (hI : chartJetDet c (automorphyFactor4 C 3 ∘ I) y ≠ 0)
  (he : e' = (R.ev e ^ k * exceptionRateNNReal C i₀ y)⁻¹ • e ^ k)
include a2 hc ce cn lv overflow_le_bucket_capacity frameworkInput inertia_of_inputs wo wz disjoint_center sl pc hk w g h h0 hI he
theorem exists_algebraic_differential_system (a : D.EquivariantBasisChanges D α) : ∃ (ι : Type) (_ : Fintype ι) (Γ : ι → A) (u : Fin (C.r 3) ⊕ Fin (C.r 3) → ι) (P : MvPolynomial ι ℂ)
    (Q : ι → Fin (c.N + 1) → MvPolynomial ι ℂ), (∀ ν, flagWeightsSatisfy (P.coeff ν) ∧ ∀ t r, flagWeightsSatisfy ((Q t r).coeff ν)) ∧ (∀ t, flagWeightsSatisfy (R.ev (Γ t))) ∧
    R.ev (aeval Γ P) = 1 ∧ (∀ j (f : relMatrix D), f.1 = logHeight2 C k α j → Γ (u j) = e' * τ f) ∧
    ∀ t, aeval Γ P * Γ t = ∑ r, aeval Γ (Q t r) * Γ (u (.inl (I r))) ∧
      ∀ a, aeval Γ P * R.d a (Γ t) = ∑ r, aeval Γ (Q t r) * R.d a (Γ (u (.inl (I r)))) := by
  haveI := X.dom
  obtain ⟨M, p, d, f₁, -⟩ := exists_level_wronskian_automorphic c lv wo sl w a
  have exists_injective_family_of_distinct_fibers := (C.base M p d).1
  obtain ⟨k', w'⟩ : ∃ k', HasLocalProductExpansion.LaurentPoly D M (C.θ M) k' := exists_injective_family_of_distinct_fibers.full
  obtain ⟨t₀, n0⟩ : ∃ t, automorphyFactor4 C M t y ≠ 0 := Function.ne_iff.1 (exists_injective_family_of_distinct_fibers.model.ne y h.1)
  have hWeightAll : ∀ j, D.IsAutomorphicForm M k (logHeight2 C k α j) := Sum.rec (fun i => homogeneousCoeffs_of_level_dvd lv d (automorphic_of_tuple_coord w i)) f₁
  have hCompBound := fun J => automorphic_wronskian c wo (F := twistedBlock C k M α ∘ J) fun _ => homogeneous_mul (automorphic_of_tuple_coord w' _) (hWeightAll _)
  have hNeZero38 := (wronskian_product_left_factor c (α := α) hc ce cn w w' t₀ I h.1).trans_ne (mul_ne_zero (pow_ne_zero _ n0) hI)
  have al := fun x m => isAlgebraic_special_wronskian_ratio c (x := x) a2 hc ce cn lv frameworkInput inertia_of_inputs wo wz disjoint_center sl pc hk w p d w' g m a t₀ I
  have ar := fun x m => isAlgebraic_projectiveEmbedding (C := C) (x := x) a2 frameworkInput inertia_of_inputs pc hk p d m a t₀
  let m : _ → relMatrix D := fun t => ⟨automorphyFactor4 C M t, exists_injective_family_of_distinct_fibers.holomorphic t⟩
  let η : _ → relMatrix D := fun j => ⟨logHeight2 C k α j, (hWeightAll j).1⟩
  let H : _ × _ → A := fun q => e ^ (k' + k) * τ (m q.1 * η q.2)
  have hD : ∀ J, (R.cVar (H ∘ J)).det = ν • (e ^ ((c.N + 1) * (k' + k) + 1) * τ ⟨_, (hCompBound J).1⟩) := fun J =>
    (X.wr (k' + k) (fun i => m (J i).1 * η (J i).2) _ rfl).symm
  generalize hb : (fun r => (t₀, Sum.inl (I r))) = b at hNeZero38 al
  generalize (c.N + 1) * (k' + k) + 1 = j at hCompBound hD
  choose Q cartanForm_map_one complement_mul_add using fun J => (w'.2 j fun x => chartJetDet c (twistedBlock C k M α ∘ J) x * chartJetDet c (twistedBlock C k M α ∘ b) x ^ (k' - 1)).1
    (by rw [mul_eq_add_pred_mul w'.1]; exact homogeneous_mul (hCompBound J) (automorphic_pow (hCompBound b) _))
  have hs : ∀ x, automorphyFactor4 C M t₀ x ≠ 0 → ∀ Q : MvPolynomial _ ℂ, Q.IsHomogeneous j →
      eval (C.θ M x) Q = automorphyFactor4 C M t₀ x ^ j * eval (embed2 (C.θ M) t₀ x) Q := fun x n Q q =>
    (congrArg (eval · Q) (funext fun j => (mul_div_cancel₀ _ n).symm)).trans (TranscendenceData.toFiltration_smul2 q _ _)
  obtain ⟨l, Λ, l1, routing_lower_bound, hProjSpec⟩ := proj (Fin (C.r M)) (right_ne_zero_of_mul ((hs y n0 _ (cartanForm_map_one b)).symm.trans_ne
    ((complement_mul_add b y h.1).symm.trans_ne (mul_ne_zero hNeZero38 (pow_ne_zero _ hNeZero38)))))
  have theta_structure_properties := fun J => (hProjSpec _).1 _ (cartanForm_map_one J)
  have hAevalEval : ∀ Q x, (aeval m Q).1 x = eval (C.θ M x) Q := fun Q x => map_aeval14 ((Pi.evalAlgHom ℂ _ x).comp (relMatrix D).val) m Q
  have rel : ∀ J, τ (aeval m (map AlgNumbers.subtype (Λ (Q b))) * ⟨_, (hCompBound J).1⟩ - aeval m (map AlgNumbers.subtype (Λ (Q J))) * ⟨_, (hCompBound b).1⟩) = 0 :=
    fun J => (X.ev _).2.2 (den c overflow_le_bucket_capacity frameworkInput (Subtype.prop _) (mul_mem (m t₀).2 (hCompBound b).1) h.1 (mul_ne_zero n0 hNeZero38) fun x o n => by
      obtain ⟨n1, hFactorNe⟩ : automorphyFactor4 C M t₀ x ≠ 0 ∧ chartJetDet c (twistedBlock C k M α ∘ b) x ≠ 0 := mul_ne_zero_iff.1 n
      have e : eval (embed2 (C.θ M) t₀ x) (Q J) = eval (embed2 (C.θ M) t₀ x) (Q b) *
          (chartJetDet c (twistedBlock C k M α ∘ J) x / chartJetDet c (twistedBlock C k M α ∘ b) x) := mul_left_cancel₀ (pow_ne_zero j n1) (by
        rw [← mul_assoc, ← hs x n1 _ (cartanForm_map_one J), ← hs x n1 _ (cartanForm_map_one b), ← complement_mul_add J x o.1, ← complement_mul_add b x o.1]
        field_simp)
      change (aeval m _).1 x * chartJetDet c (twistedBlock C k M α ∘ J) x - (aeval m _).1 x * chartJetDet c (twistedBlock C k M α ∘ b) x = 0
      rw [hAevalEval, hAevalEval, hs x n1 _ (theta_structure_properties b), hs x n1 _ (theta_structure_properties J), (hProjSpec _).2 _ (ar x o), (hProjSpec _).2 _ (ar x o), e, routing_lower_bound _ _ (al x o J)]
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
    rw [aeval_rename, map_aeval14, ← EntrywiseAnalyticAt.FinitelyGeneratedOfDegree2.aeval_mul_const_of_isHomogeneous _ _ (theta_structure_properties J)]
    exact congrArg (aeval · _) (funext fun t => by simp only [Function.comp, H, map_mul]; ring)
  have hDetNe : (R.cVar (H ∘ b)).det ≠ 0 := fun q => by
    have := congrArg R.ev q
    rw [hD, map_smul, map_mul, map_pow, (X.ev _).1, map_zero] at this
    exact mul_ne_zero X.ne.2 (mul_ne_zero (pow_ne_zero _ e0) hNeZero38) this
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
  refine ⟨_, inferInstance, fun q => ω * H q, fun j => (t₀, j), Q' b, fun t r => Q' (Function.update b r t),
    fun ν => ⟨ac _ _, fun _ _ => ac _ _⟩, fun q => ?_, ?_, fun j f q => ?_, fun t => ?_⟩
  · exact (hEvalOmegaH q).symm ▸ (ar y h _).mul ((isAlgebraic_special_section_ratios c a2 frameworkInput inertia_of_inputs pc hk g h a i₀).1 _)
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

variable {t : Fin (C.r 3) → relMatrix D} (ht : ∀ i, (t i).1 = exceptionRateNNReal C i) (a : D.EquivariantBasisChanges D α) (b : modularAction D α y = y)
include ht
omit a2 hc ce cn lv overflow_le_bucket_capacity frameworkInput inertia_of_inputs wz disjoint_center sl pc hk g h hI h0 in
theorem inverseScale3 : (evalWronskianMatrix R ((fun i => e' * τ (t i)) ∘ I)).det = (R.ev e ^ k * exceptionRateNNReal C i₀ y)⁻¹ ^ (c.N + 1) * ν *
    (R.ev e ^ ((c.N + 1) * k + 1) * chartJetDet c (automorphyFactor4 C 3 ∘ I) y) := by
  rw [← ev_wronskian_det_eq, show (R.cVar ((fun i => e' * τ (t i)) ∘ I)).det = _ from X.dyadicScale he (t ∘ I) ⟨_, (automorphic_wronskian c wo (F := automorphyFactor4 C 3 ∘ I)
    fun _ => automorphic_of_tuple_coord w _).1⟩ (congrArg (chartJetDet c) (funext fun i => (ht (I i)).symm)), map_smul, map_mul, map_pow, (X.ev _).1]
  rfl
omit a2 hc ce cn lv overflow_le_bucket_capacity frameworkInput inertia_of_inputs wz disjoint_center sl pc hk g h in
theorem eval_wronskian_det_ne_zero : (evalWronskianMatrix R ((fun i => e' * τ (t i)) ∘ I)).det ≠ 0 := (inverseScale3 X wo w he ht).trans_ne (mul_ne_zero (mul_ne_zero (pow_ne_zero _
  (inv_ne_zero (mul_ne_zero (pow_ne_zero _ X.ne.1) h0))) X.ne.2) (mul_ne_zero (pow_ne_zero _ X.ne.1) hI))
include a b
theorem exists_stabilizer_differential_system : ∃ ψ, R.Sub ψ (G * ratMatrixToComplex α * B) ∧ ∃ l, l = (G * ratMatrixToComplex α * B).det ^ k ∧ (∀ i (f : relMatrix D), f.1 = exists_lattice_matrix_factorization α k (exceptionRateNNReal C i) →
    e' * τ f = l • ψ (e' * τ (t i))) ∧ flagWeightsSatisfy l ∧ l ≠ 0 ∧ ∃ (ι : Type) (_ : Fintype ι) (Γ : ι → A) (u u' : Fin (C.r 3) → ι)
    (P : MvPolynomial ι ℂ) (Q : ι → Fin (c.N + 1) → MvPolynomial ι ℂ), (∀ ν, flagWeightsSatisfy (P.coeff ν) ∧ ∀ t r, flagWeightsSatisfy ((Q t r).coeff ν)) ∧
    (∀ t, flagWeightsSatisfy (R.ev (Γ t))) ∧ R.ev (aeval Γ P) = 1 ∧ (∀ i, Γ (u i) = e' * τ (t i) ∧ Γ (u' i) = l • ψ (e' * τ (t i))) ∧
    (∀ a t, aeval Γ P * R.d a (Γ t) = ∑ r, aeval Γ (Q t r) * R.d a (Γ (u (I r)))) ∧
    ∃ J, (∀ r s, flagWeightsSatisfy (J r s)) ∧ (of fun r s => R.ev (aeval Γ (Q (u' (I r)) s))) = l • J ∧
      J * evalWronskianMatrix R ((fun i => e' * τ (t i)) ∘ I) = evalWronskianMatrix R ((fun i => e' * τ (t i)) ∘ I) * matrixBlock 1 0 (G * ratMatrixToComplex α * B) := by
  obtain ⟨ψ, s1, s2⟩ := X.sub α a b
  obtain ⟨M, -, -, f₁, -⟩ := exists_level_wronskian_automorphic c lv wo sl w a
  obtain ⟨ι, _, Γ, u, P, Q, p1, p2, hStep16, transpose_mul_killingForm_comm, hAux12⟩ := exists_algebraic_differential_system X a2 hc ce cn lv overflow_le_bucket_capacity frameworkInput inertia_of_inputs wo wz disjoint_center sl pc hk w g h h0 hI he a
  generalize G * ratMatrixToComplex α * B = T at s1 s2 ⊢
  have e1 : ∀ i (f : relMatrix D), f.1 = exists_lattice_matrix_factorization α k (exceptionRateNNReal C i) → e' * τ f = T.det ^ k • ψ (e' * τ (t i)) := fun i f q => by
    rw [he, smul_mul_assoc, smul_mul_assoc, s2 k (t i) f (by rw [q, ht]), map_smul, smul_comm]
  have e2 := fun i => transpose_mul_killingForm_comm (.inl i) _ (ht i)
  have hComponentSpec := fun i => transpose_mul_killingForm_comm (.inr i) ⟨_, (f₁ i).1⟩ rfl
  have hChainBound := fun i => (hComponentSpec i).trans (e1 i _ rfl)
  have hEvalMulOne : R.ev e' * exceptionRateNNReal C i₀ y = 1 := by
    rw [he, map_smul, map_pow, smul_eq_mul, mul_assoc, inv_mul_cancel₀ (mul_ne_zero (pow_ne_zero _ X.ne.1) h0)]
  have hEvalGammaDet : R.ev (Γ (u (.inr i₀))) = T.det ^ k := by rw [hChainBound, map_smul, (s1 _).1, map_mul, (X.ev _).1, ht, hEvalMulOne, smul_eq_mul, mul_one]
  have relativeMass : T.det ^ k ≠ 0 := by
    rw [← hEvalGammaDet, hComponentSpec, map_mul, (X.ev _).1]
    exact mul_ne_zero (left_ne_zero_of_mul_eq_one hEvalMulOne) (div_ne_zero (b.symm ▸ h0) (pow_ne_zero _ (det_ne_zero_of_equivariant cn a h.1)))
  refine ⟨ψ, s1, _, rfl, e1, hEvalGammaDet ▸ p2 _, relativeMass, ι, inferInstance, Γ, u ∘ .inl, u ∘ .inr, P, Q, p1, p2, hStep16, fun i => ⟨e2 i, hChainBound i⟩,
    fun a t => (hAux12 t).2 a, _, fun r s => ?_, (smul_inv_smul₀ relativeMass _).symm, ?_⟩
  · exact (hEvalGammaDet ▸ p2 _ : flagWeightsSatisfy _).inv.mul (by rw [of_apply, map_aeval14]; exact isAlgebraic_aeval_of_coeffs (fun ν => (p1 ν).2 _ _) p2)
  rw [smul_mul_assoc, inv_smul_eq_iff₀ relativeMass, ← eval_wronskian_comp_sub s1]
  ext r j
  refine Fin.cases ?_ (fun j => ?_) j
  · have := congrArg R.ev (hAux12 (u (.inr (I r)))).1
    simp only [map_mul R.ev (aeval _ _), hStep16, one_mul, map_sum, e2, hChainBound, map_smul] at this
    exact this.symm
  · have := congrArg R.ev ((hAux12 (u (.inr (I r)))).2 j)
    simp only [map_mul R.ev (aeval _ _), hStep16, one_mul, map_sum, e2, hChainBound, Derivation.map_smul, map_smul] at this
    exact this.symm

variable {O : ValuationSubring ℂ} {γ : O.ValueGroup} (gammaMatrix : 1 < γ)
  (hγ : ∀ v μ, v ≠ 0 → D.pm y *ᵥ v = v → ratMatrixToComplex α *ᵥ v = μ • v → O.valuation μ = γ)
include hγ
omit a2 hc ce cn lv overflow_le_bucket_capacity frameworkInput inertia_of_inputs wo wz disjoint_center sl pc hk w g h h0 hI he ht in
theorem valuation_eigenvalue_compressed_eq {ξ : Fin c.N → ℂ} {μ : ℂ} (n : ξ ≠ 0) (q : (G * ratMatrixToComplex α * B) *ᵥ ξ = μ • ξ) : O.valuation μ = γ :=
  hγ (B *ᵥ ξ) μ (fun z => n (by rw [← one_mulVec ξ, ← X.gb.1, ← mulVec_mulVec, z, mulVec_zero]))
    (by rw [mulVec_mulVec, (X.slotDegree a b).1]) (by rw [mulVec_mulVec, (X.slotDegree a b).2.1, ← mulVec_mulVec, q, mulVec_smul])
include gammaMatrix
theorem integral_homogeneous_descent_of_fin (hEightBlockHom : SimultaneousDiagonalization) (sp : ⨆ μ, Module.End.eigenspace (ratMatrixToComplex α).mulVecLin μ = ⊤) : ∃ (P : SquareMatrix c.N ℂ) (Λ : Fin c.N → ℂ), P.det ≠ 0 ∧
    P⁻¹ * G * ratMatrixToComplex α * (B * P) = diagonal Λ ∧ (∀ a, flagWeightsSatisfy (Λ a)) ∧ ∀ i j, flagWeightsSatisfy (evalWronskianMatrix (quarterMin R P) ((fun i => e' * τ (t i)) ∘ I) i j) := by
  obtain ⟨ψ, -, l, -, -, -, -, ι, _, Γ, u, u', P, Q, -, p2, -, transpose_mul_killingForm_comm, -, J, hFirstCond, -, hSum8⟩ :=
    exists_stabilizer_differential_system X a2 hc ce cn lv overflow_le_bucket_capacity frameworkInput inertia_of_inputs wo wz disjoint_center sl pc hk w g h h0 hI he ht a b
  obtain ⟨P, Λ, p, cartanForm_map_one, complement_mul_add, theta_structure_properties⟩ := hEightBlockHom _ J _ _ hFirstCond (fun i => by have := p2 (u (I i)); rwa [(transpose_mul_killingForm_comm _).1] at this) (eval_wronskian_det_ne_zero X wo w h0 hI he ht) hSum8
    (eq_top_iff.2 fun ξ _ => by
      rw [← one_mulVec ξ, ← X.gb.1, ← mulVec_mulVec]
      refine (sp.ge.trans (iSup_le fun μ v q => ?_ : _ ≤ Submodule.comap G.mulVecLin
        (⨆ μ, Module.End.eigenspace (G * ratMatrixToComplex α * B).mulVecLin μ))) (Submodule.mem_top (x := B *ᵥ ξ))
      refine Submodule.mem_iSup_of_mem μ (Module.End.mem_eigenspace_iff.2 ?_)
      rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, (X.slotDegree a b).2.2, ← mulVec_mulVec,
        show ratMatrixToComplex α *ᵥ v = μ • v from Module.End.mem_eigenspace_iff.1 q, mulVec_smul]) fun q => by
      obtain ⟨ξ, n, q⟩ := exists_mulVec_eq_zero_iff.2 q
      rw [sub_mulVec, sub_eq_zero, one_mulVec] at q
      exact gammaMatrix.ne ((map_one _).symm.trans (valuation_eigenvalue_compressed_eq X a b hγ n (q.trans (one_smul _ _).symm)))
  exact ⟨P, Λ, p, by rw [← nonsing_inv_mul_cancel_left _ (diagonal Λ) p.isUnit, ← cartanForm_map_one]; simp only [Matrix.mul_assoc], complement_mul_add,
    (basis_change_eval_wronskian R P _).symm ▸ theta_structure_properties⟩
theorem jet_size_bound_of_diagonalized (li : DifferentialJetSizeBound) {Λ : Fin c.N → ℂ} (d : G * ratMatrixToComplex α * B = diagonal Λ) (complement_mul_add : ∀ a, flagWeightsSatisfy (Λ a))
    (theta_structure_properties : ∀ i j, flagWeightsSatisfy (evalWronskianMatrix R ((fun i => e' * τ (t i)) ∘ I) i j)) :
    ∃ (K : ComplexSubfield) (c : ℕ), FiniteDimensional ℚ K ∧ ∀ M, N.SizeAtMost2 K (R.towerCombinationSystem (fun i => e' * τ (t i)) M) (2 ^ (M + 2) ^ c) := by
  obtain ⟨ψ, s, l, -, -, l1, relativeMass, ι, _, Γ, u, u', P, Q, p1, p2, hStep16, transpose_mul_killingForm_comm, hAux12, J, -, hFirstCond, hSum8⟩ :=
    exists_stabilizer_differential_system X a2 hc ce cn lv overflow_le_bucket_capacity frameworkInput inertia_of_inputs wo wz disjoint_center sl pc hk w g h h0 hI he ht a b
  have v : ∀ i, O.valuation (Λ i) = γ := fun i => valuation_eigenvalue_compressed_eq X a b hγ (ξ := Pi.single i 1) (by simp) (by
    rw [d, diagonal_mulVec_single, ← Pi.single_smul]; rfl)
  rw [d] at s hSum8
  obtain ⟨K, m, f, H⟩ := li A _ R ι _ Γ (u ∘ I) (u' ∘ I) P Q l Λ p1 l1 (fun i => ⟨complement_mul_add i, fun r => by
    rw [Function.comp_apply, (transpose_mul_killingForm_comm _).1]; exact theta_structure_properties r i.succ⟩) p2 hStep16 hAux12 (fun w r => by
      rw [Function.comp_apply, Function.comp_apply, (transpose_mul_killingForm_comm _).1, (transpose_mul_killingForm_comm _).2, jets_smul, jet_comp_sub_diagonal s, mul_assoc]) fun w' n => by
    have hValuationProd : O.valuation (w'.map Λ).prod = γ ^ w'.length := by
      clear n
      induction w' with
      | nil => simp
      | cons i w ih => rw [List.map_cons, List.prod_cons, map_mul, ih, v, List.length_cons, pow_succ']
    refine left_ne_zero_of_mul (b := (evalWronskianMatrix R ((fun i => e' * τ (t i)) ∘ I)).det) ?_
    rw [← det_mul, show (of fun r s => R.ev (aeval Γ (Q ((u' ∘ I) r) s))) = l • J from hFirstCond, mul_smul, ← smul_sub, smul_mul_assoc,
      sub_mul, hSum8, smul_mul_assoc, one_mul, ← mul_one (_ • evalWronskianMatrix R _), smul_mul_assoc, ← mul_smul_comm, ← mul_sub, block_diagonal_eq_diagonal_cons,
      smul_one_eq_diagonal, diagonal_sub, det_smul, det_mul, det_diagonal]
    refine mul_ne_zero (pow_ne_zero _ relativeMass) (mul_ne_zero (eval_wronskian_det_ne_zero X wo w h0 hI he ht) (Finset.prod_ne_zero_iff.2 fun i _ q => ?_))
    have q := hValuationProd.symm.trans (congrArg O.valuation (sub_eq_zero.1 q))
    have := pow_lt_pow_right₀ gammaMatrix (show 1 < w'.length from n)
    rw [pow_one, q] at this
    revert this
    exact Fin.cases (fun q => gammaMatrix.not_gt (q.trans_eq (map_one _))) (fun i q => q.ne (v i).symm) i
  exact ⟨K, m, f, fun M => (H M).imp fun _ q => ⟨q.1, q.2.1, fun x ⟨i, w, n, e⟩ => q.2.2 x ⟨u i, w, n, (transpose_mul_killingForm_comm i).1.symm ▸ e⟩⟩⟩

omit X w g h h0 hI he ht a b gammaMatrix hγ in
theorem matrix_point_norm_two_sided (ex : ExistsLocalDifferentialModel) (hProd5 : SpecialPointExpandingStabilizer) (hEightBlockHom : SimultaneousDiagonalization) (li : DifferentialJetSizeBound) (sz : WronskianJetSizeBound) : auxiliaryConstruction := fun D C c k w ζ z y g h => by
  classical
  obtain ⟨A, _, _, R₀, τ, e, B₀, G₀, x1, hCZeroAddBetaLe, hCubicConstLe, hDeltaLeBound, hNPos, hNLeT, hScaledHLe, hScaledCSqLe⟩ := ex D c y h.1
  have X₀ : ExponentVector c y R₀ τ e B₀ G₀ 1 :=
    ⟨x1, hCZeroAddBetaLe, ⟨hCubicConstLe, hDeltaLeBound⟩, ⟨hNPos, one_ne_zero⟩, hNLeT, fun k f w q => (one_smul _ _).trans (hScaledHLe k f w q), hScaledCSqLe⟩
  have exists_injective_family_of_distinct_fibers := (C.base 3 three_pos dvd_rfl).1
  obtain ⟨i₀, h0⟩ : ∃ i, exceptionRateNNReal C i y ≠ 0 := Function.ne_iff.1 (exists_injective_family_of_distinct_fibers.model.ne y h.1)
  obtain ⟨I, hI⟩ : ∃ I, chartJetDet c (automorphyFactor4 C 3 ∘ I) y ≠ 0 := (wz D 3 _ _ _ three_pos dvd_rfl exists_injective_family_of_distinct_fibers c y h.1).2
  obtain ⟨t, ht⟩ : ∃ t : _ → relMatrix D, ∀ i, (t i).1 = exceptionRateNNReal C i := ⟨fun i => ⟨exceptionRateNNReal C i, exists_injective_family_of_distinct_fibers.holomorphic i⟩, fun _ => rfl⟩
  obtain ⟨e', he⟩ : ∃ e', e' = (R₀.ev e ^ k * exceptionRateNNReal C i₀ y)⁻¹ • e ^ k := ⟨_, rfl⟩
  obtain ⟨g₀, a₀, b₀, sp, O, γ, gammaMatrix, hγ⟩ := hProd5 D y h
  obtain ⟨P, Λ, p, cartanForm_map_one, complement_mul_add, theta_structure_properties⟩ := integral_homogeneous_descent_of_fin X₀ a2 hc ce cn lv overflow_le_bucket_capacity frameworkInput inertia_of_inputs wo wz disjoint_center sl pc hk w g h h0 hI he ht a₀ b₀ gammaMatrix hγ hEightBlockHom sp
  have X := X₀.quarterMin p
  replace he : e' = ((quarterMin R₀ P).ev e ^ k * exceptionRateNNReal C i₀ y)⁻¹ • e ^ k := he
  generalize quarterMin R₀ P = R, B₀ * P = B, P⁻¹ * G₀ = G, P.det * 1 = ν at X he cartanForm_map_one theta_structure_properties
  obtain ⟨K₁, c₁, f₁, H₁⟩ := jet_size_bound_of_diagonalized X a2 hc ce cn lv overflow_le_bucket_capacity frameworkInput inertia_of_inputs wo wz disjoint_center sl pc hk w g h h0 hI he ht a₀ b₀ gammaMatrix hγ li cartanForm_map_one complement_mul_add theta_structure_properties
  have hNeZero38 := eval_wronskian_det_ne_zero X wo w h0 hI he ht
  have e0 := X.ne.1
  have hNeSecond := X.ne.2
  have PD : ∀ α, D.EquivariantBasisChanges D α → modularAction D α y = y → ∃ ψ, R.Sub ψ (G * ratMatrixToComplex α * B) ∧ (∀ i (f : relMatrix D), f.1 = exists_lattice_matrix_factorization α k (exceptionRateNNReal C i) →
      e' * τ f = (G * ratMatrixToComplex α * B).det ^ k • ψ (e' * τ (t i))) ∧ ∀ r s, flagWeightsSatisfy ((G * ratMatrixToComplex α * B) r s) := fun α a b => by
    obtain ⟨ψ, s, l, rfl, q, -, -, ι, _, Γ, u, u', P, Q, -, -, -, -, -, J, hFirstCond, -, hSum8⟩ :=
      exists_stabilizer_differential_system X a2 hc ce cn lv overflow_le_bucket_capacity frameworkInput inertia_of_inputs wo wz disjoint_center sl pc hk w g h h0 hI he ht a b
    exact ⟨ψ, s, q, fun r s => (algebraic_det_and_similar_entries hFirstCond theta_structure_properties hNeZero38 hSum8).2 r.succ s.succ⟩
  choose ψ s1 s2 mulVec_eq_zero_of_det_ne_zero using PD
  obtain ⟨n, hn⟩ : ∃ n, n = (R.ev e ^ k * exceptionRateNNReal C i₀ y)⁻¹ := ⟨_, rfl⟩
  have n0 : n ≠ 0 := hn ▸ inv_ne_zero (mul_ne_zero (pow_ne_zero _ e0) h0)
  obtain ⟨z', hz⟩ : ∃ z', z' = z * n ^ ((c.N + 1) * k + 1) / (n ^ (c.N + 1) * ν) ^ k := ⟨_, rfl⟩
  have az : flagWeightsSatisfy z' := by
    have o := (D.level2 3).one_mem
    have := ((isAlgebraic_special_section_ratios c a2 frameworkInput inertia_of_inputs pc hk g h ((lv D 3).2 1 (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.isAut_of_mem_congruence o)) i₀).2 (I, 0, I 0)).mul
      ((algebraic_det_and_similar_entries theta_structure_properties theta_structure_properties hNeZero38 rfl).1.pow k).inv
    rw [wronskianProductTerm, wronskian_congr_on_domain c (F' := exceptionRateNNReal C ∘ I) (fun j x m => by
      rcases eq_or_ne j 0 with rfl | n
      · rw [Function.update_self, slash_of_integral_eq]; exact slash_eq_of_invariant cn (automorphic_of_tuple_coord w _) o m
      · rw [Function.update_of_ne n]) h.1, ← pow_succ', Nat.sub_add_cancel w.1, inverseScale3 X wo w he ht, ← hn] at this
    convert this using 1
    replace hI : chartJetDet c (exceptionRateNNReal C ∘ I) y ≠ 0 := hI
    change _ = _ * ((_ * (_ * chartJetDet c (exceptionRateNNReal C ∘ I) y)) ^ k)⁻¹
    have hProdNe := mul_ne_zero (pow_ne_zero (c.N + 1) n0) hNeSecond
    generalize n ^ (c.N + 1) * ν = μ, (c.N + 1) * k + 1 = j at hz hProdNe ⊢
    rw [hz, hn, inv_pow]
    simp only [mul_pow, ← pow_mul, mul_comm j k]
    field_simp
  rw [← hn] at he
  obtain ⟨l, l1, routing_lower_bound⟩ := exists_algebraic_linear_projection
  let E : Option (Fin c.N × Fin c.N × Fin D.n × Fin D.n) → ℂ := fun o => o.elim z' fun q => l (G q.1 q.2.2.1 * B q.2.2.2 q.2.1)
  haveI := IntermediateField.finiteDimensional_adjoin (S := Set.range E) (K := ℚ) (Set.forall_mem_range.2 fun o =>
    IsAlgebraic.isIntegral (Option.rec az (fun _ => (routing_lower_bound _).1) o))
  let K := K₁ ⊔ IntermediateField.adjoin ℚ (Set.range E)
  obtain ⟨d₀, d1, d2⟩ := exists_isBoundedDatum_of_mem (k := K) (Finset.univ.image E) fun a m => (le_sup_right : _ ≤ K)
    (IntermediateField.subset_adjoin _ _ (by simpa using m))
  replace d2 := fun o => d2 _ (Finset.mem_image_of_mem E (Finset.mem_univ o))
  obtain ⟨m, m0, hm⟩ := diagonal_equalizer_stable h.1
  obtain ⟨c₂, H₂⟩ := sz K c.N k
  obtain ⟨c₀, H₀⟩ : encodedChartWitness fun W => (W + (2 * W ^ c₁ + m * d₀ * (D.n * D.n + 1))) ^ c₂ := by pb
  refine ⟨A, inferInstance, inferInstance, R, τ, e', K, c₀, t, X.dom, X.loc, fun q => ?_, inferInstance, fun f => (X.ev f).2, ht,
    ⟨I, (ev_wronskian_det_eq R _).trans_ne hNeZero38⟩, fun q M p => ?_⟩
  · have := congrArg R.ev (he.symm.trans q)
    rw [map_smul, map_pow, map_zero] at this
    exact mul_ne_zero n0 (pow_ne_zero _ e0) this
  obtain ⟨d₁, p₁, b₁, j₁⟩ := exists_bounded_denominator_of_sizeAtMost (H₁ (M + 1))
  have pp : 0 < d₁ * (q * (m * d₀ * (D.n * D.n + 1))) := by positivity
  obtain ⟨d, u1, hLeMul, hCompat⟩ := H₂ A R _ {α // HasBoundedDenominator D q α ∧ modularAction D α y = y} (fun i => e' * τ (t i)) (fun α => ψ α α.2.1.1 α.2.2)
    (fun α => G * ratMatrixToComplex α.1 * B) z' M (2 * (M + q + 2) ^ c₁ + (q + m * d₀ * (D.n * D.n + 1))) (fun α => s1 _ _ _) (sizeAtMost_of_isBoundedDatum pp (by
      rw [pow_add, pow_add]
      exact Nat.mul_le_mul (b₁.trans (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))))
        (Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le)) (by
      rintro x (o | rfl | ⟨α, r, s, rfl⟩)
      · exact isBoundedDatum.up ⟨(le_sup_left : _ ≤ K) (j₁ x o).1, (j₁ x o).2⟩ (dvd_mul_right _ _) pp
      · exact (d2 none).up ⟨d₁ * q * m * (D.n * D.n + 1), by ring⟩ pp
      have := (routing_lower_bound 1).2 _ (mulVec_eq_zero_of_det_ne_zero _ α.2.1.1 α.2.2 r s)
      rw [l1, mul_one] at this
      rw [← this, show (G * ratMatrixToComplex α.1 * B) r s = ∑ o : Fin D.n × Fin D.n, α.1 o.2 o.1 * (G r o.2 * B o.1 s) by
        simp only [mul_apply, Fintype.sum_prod_type, Finset.sum_mul, map_apply, mul_comm (G _ _), mul_assoc], map_sum]
      refine (isBoundedDatum_finset_sum (D := q * m * d₀) (m := D.n * D.n + 1) (fun o _ => ?_) (by simp)).up ⟨d₁, by ring⟩ pp
      rw [(routing_lower_bound _).2 _ (isAlgebraic_rat ℚ _)]
      exact (hm K q _ p α.2.1 α.2.2 _ _).mul (d2 (some (r, s, o.2, o.1)))))
  have le : (2 : ℝ) ^ (M + (2 * (M + q + 2) ^ c₁ + (q + m * d₀ * (D.n * D.n + 1))) + 2) ^ c₂ ≤ 2 ^ (M + q + 2) ^ c₀ :=
    pow_le_pow_right₀ one_le_two (le_of_eq_of_le (congrArg (· ^ c₂) (by ring)) (H₀ _ (by omega)))
  refine ⟨d, u1, hLeMul.trans le, fun x o => (hCompat x (o.imp_right ?_)).imp_right (And.imp_right fun q τ => (q τ).trans le)⟩
  rintro ⟨⟨f, α, a, hOneLeIOne, hThreeLePowI, hOneLeCo⟩, w', n', rfl⟩
  refine ⟨(⟨α, hOneLeIOne, hThreeLePowI⟩, a), w', n', congrArg _ ?_⟩
  obtain ⟨M', -, d', f₂, -⟩ := exists_level_wronskian_automorphic c lv wo sl w hOneLeIOne.1
  have f₀ : ∀ i, D.IsAutomorphicForm M' k ((exceptionRateNNReal C ∘ a.1) i) := fun i => homogeneousCoeffs_of_level_dvd lv d' (automorphic_of_tuple_coord w (a.1 i))
  have tt : Subtype.val ∘ t = exceptionRateNNReal C := funext ht
  let w₁ : relMatrix D := ⟨_, (automorphic_wronskian c wo (hRowEq _ f₀ (f₂ a.2.2) a.2.1)).1⟩
  let w₂ : relMatrix D := ⟨_, (automorphic_wronskian c wo f₀).1⟩
  have e1 := X.dyadicScale he (Function.update (t ∘ a.1) a.2.1 ⟨_, (f₂ a.2.2).1⟩) w₁ (congrArg (chartJetDet c)
    ((Function.comp_update Subtype.val _ _ _).trans (by rw [← Function.comp_assoc, tt])).symm)
  have e2 := X.dyadicScale he (t ∘ a.1) w₂ (congrArg (chartJetDet c) (congrArg (· ∘ a.1) tt).symm)
  obtain rfl : f = z • (w₁ * w₂ ^ (k - 1)) := Subtype.ext hOneLeCo
  refine Eq.trans ?_ (congrArg₂ (fun u v => z' • (u * v ^ (k - 1))) ((congrArg (fun F => (R.cVar F).det)
    ((congrArg (Function.update _ _) (s2 α hOneLeIOne.1 hThreeLePowI a.2.2 ⟨_, (f₂ a.2.2).1⟩ rfl).symm).trans
      (Function.comp_update (fun f => e' * τ f) (t ∘ a.1) _ _).symm)).trans e1) e2).symm
  change e' ^ ((c.N + 1) * k + 1) * τ (z • (w₁ * w₂ ^ (k - 1))) = _
  generalize (c.N + 1) * k + 1 = j at hz ⊢
  rw [he, smul_pow, ← pow_mul, mul_eq_add_pred_mul w.1, smul_pow, smul_mul_smul_comm, ← pow_succ', Nat.sub_add_cancel w.1, smul_smul, hz,
    div_mul_cancel₀ _ (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ n0) hNeSecond)), map_smul, smul_mul_smul_comm, mul_comm z, map_mul, map_pow]
  exact congrArg _ (by ring)

end PureShimura2.heightSubmodule.P
