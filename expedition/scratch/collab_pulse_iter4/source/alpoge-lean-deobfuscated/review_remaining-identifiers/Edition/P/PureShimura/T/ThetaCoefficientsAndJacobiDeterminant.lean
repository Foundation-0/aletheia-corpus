/- Reading edition
Proves Jacobi's identity that summing determinants with one row replaced by A·Z gives det
A · tr Z, and closure of level-homogeneous theta coefficients under divisibility, products
and linear changes.
-/

import P.PureShimura.G.GaloisCorrespondenceAxiomsAndReductions
import P.PureShimura.P.PolynomialGrowthHolomorphicAlgebra
import P.PureShimura.W.WronskianJacobianDeterminants

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LinearGroup.Ab
open Matrix Complex Filter Topology PureShimura2.EntrywiseAnalyticAt PureShimura2.EntrywiseAnalyticAt.P
open PureShimura2.FunctionalTranscendence (ThetaCoordinateChange)
open Siegel2 (NonzeroScalarProportional)
variable {D : Datum2} {κ : Type}

theorem sum_det_updateRow_eq_det_mul_trace {n : Type} [Fintype n] [DecidableEq n] (A Z : Matrix n n ℂ) :
    ∑ i, (A.updateRow i ((A * Z) i)).det = A.det * Z.trace := by
  simp only [← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose, mulVec_transpose]
  refine Eq.trans (b := (A * Z * adjugate A).trace) rfl ?_
  rw [trace_mul_comm, ← mul_assoc, adjugate_mul, Matrix.smul_mul, one_mul, trace_smul, smul_eq_mul]
theorem homogeneousCoeffs_of_level_dvd (lv : F.CanonicalHeights2) {M M' k : ℕ} (d : M ∣ M') {f : Vec2 D.n ℝ → ℂ} (h : D.IsAutomorphicForm M k f) : D.IsAutomorphicForm M' k f :=
  ⟨h.1, fun γ i => h.2 γ (((lv D M).1 γ).2 ((((lv D M').1 γ).1 i).imp_right fun a p q =>
    (Int.natCast_dvd_natCast.2 d).trans (a p q)))⟩
theorem homogeneous_mul {M k k' : ℕ} {f f' : Vec2 D.n ℝ → ℂ} (h : D.IsAutomorphicForm M k f) (h' : D.IsAutomorphicForm M k' f') : D.IsAutomorphicForm M (k + k') fun x => f x * f' x :=
  ⟨(relMatrix D).mul_mem h.1 h'.1, fun γ i y hy => by simp only [h.2 γ i y hy, h'.2 γ i y hy]; ring⟩
theorem homogeneousCoeffs_matrix_mulVec [Fintype κ] {M k : ℕ} {θ : Vec2 D.n ℝ → κ → ℂ} (h : ∀ i, D.IsAutomorphicForm M k fun x => θ x i) (A : Matrix κ κ ℂ) (i : κ) :
    D.IsAutomorphicForm M k fun x => (A *ᵥ θ x) i :=
  ⟨adjustedPlaceLogSum Finset.univ fun j => (relMatrix D).smul_mem (h j).1 (A i j), fun γ a y hy => by
    beta_reduce
    rw [show θ (act2 γ y) = D.idx5 (domainActionMatrix D γ) y ^ k • θ y from funext fun j => (h j).2 γ a y hy, mulVec_smul]; rfl⟩

def slotDegree (α : SquareMatrix D.n ℚ) (k : ℕ) (ϑ : κ → Vec2 D.n ℝ → ℂ) (p : κ × κ) (x : Vec2 D.n ℝ) : ℂ :=
  ϑ p.1 x * (ϑ p.2 (realMatrix α *ᵥ x) / D.idx5 (α.map (Rat.cast : ℚ → ℂ)) x ^ k)

theorem update_swap_eq_mul_trace (cn : ProjectiveThetaImageInvariance) (sl : SL) (c : ThetaCoordinateChange D) {α : SquareMatrix D.n ℚ} (h : D.EquivariantBasisChanges D α) {y : Vec2 D.n ℝ} (hy : y ∈ D.X)
    (e : realMatrix α *ᵥ y = y) (k : ℕ) {ϑ : κ → Vec2 D.n ℝ → ℂ} (o : ∀ i, D.IsHolomorphicAtIdentity (ϑ i)) {j : κ} (z : ϑ j y ≠ 0) (I : Fin (c.N + 1) → κ) :
    (chartJetDet c (ϑ ∘ I) y ≠ 0 → chartJetDet c (slotDegree α k ϑ ∘ fun i => (I i, j)) y ≠ 0) ∧
      ∑ i, chartJetDet c (slotDegree α k ϑ ∘ Function.update (fun i => (I i, j)) i (j, I i)) y =
        chartJetDet c (slotDegree α k ϑ ∘ fun i => (I i, j)) y * (1 + (α.map (Rat.cast : ℚ → ℂ) * D.pm y).trace) := by
  obtain ⟨m1, hPreimage, -⟩ := c.bij.2 y hy
  obtain ⟨hSlice, hAnalytic, tr⟩ := (sl D α h).2 c y hy
  have d := fun f (a : D.IsHolomorphicAtIdentity f) => (((holomorphic_iff_chart c).1 a).differentiableAt (c.op.1.mem_nhds m1)).hasFDerivAt
  obtain ⟨μ, hHasDeriv⟩ : ∃ μ : (Fin c.N → ℂ) →L[ℂ] ℂ, HasFDerivAt (fun v => 1 / D.idx5 (α.map (Rat.cast : ℚ → ℂ)) (c.pt v) ^ k) μ (c.cd y) :=
    ⟨_, d _ (holomorphic_div_pow (f := fun _ => 1) ((relMatrix D).one_mem).1 (matrixPointMap_mem_polyGrowth cn _).1 (fun x hx => ((sl D α h).2 c x hx).1) k)⟩
  have hFDeriv := hAnalytic.differentiableAt.hasFDerivAt
  rw [← tr e]
  generalize fderiv ℂ (fun v => c.cd (realMatrix α *ᵥ c.pt v)) (c.cd y) = T at hFDeriv ⊢
  obtain ⟨s, hs⟩ : ∃ s, s = 1 / D.idx5 (α.map (Rat.cast : ℚ → ℂ)) y ^ k := ⟨_, rfl⟩
  have s0 : s ≠ 0 := hs ▸ one_div_ne_zero (pow_ne_zero k hSlice)
  obtain ⟨l, hl⟩ : ∃ l : κ → _, l = fun i => fderiv ℂ (fun v => ϑ i (c.pt v)) (c.cd y) := ⟨_, rfl⟩
  have v0 : ∀ p, slotDegree α k ϑ p y = ϑ p.2 y * s * ϑ p.1 y := fun p => by rw [slotDegree, e, hs]; ring
  have v1 : ∀ p w, fderiv ℂ (fun v => slotDegree α k ϑ p (c.pt v)) (c.cd y) w =
      ϑ p.2 y * s * l p.1 w + ϑ p.1 y * (ϑ p.2 y * μ w + s * l p.2 (T w)) := fun p w => by
    have a := (d _ (o p.1)).mul ((HasFDerivAt.comp (g := fun v => ϑ p.2 (c.pt v)) (g' := l p.2) (c.cd y)
      (by simp only [hPreimage, e, hl]; exact d _ (o p.2)) hFDeriv).mul hHasDeriv)
    rw [(a.congr_of_eventuallyEq (f₁ := fun v => slotDegree α k ϑ p (c.pt v)) ((c.op.1.eventually_mem m1).mono fun v hVMem => by
      simp only [slotDegree, Pi.mul_apply, Function.comp, (c.bij.2 (realMatrix α *ᵥ c.pt v) (h.2.2.2 _ (c.bij.1 v hVMem).1)).2.1,
        mul_one_div])).fderiv, hl, hs]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
      Pi.mul_apply, Function.comp, hPreimage, e]
    ring
  constructor
  · have := FunctionalTranscendence.WronskianJacobian.det_localMatrix_scale (x := fun i => ϑ (I i) y) (x' := fun i => slotDegree α k ϑ (I i, j) y) (l := fun i => l (I i))
      (l' := fun i => fderiv ℂ (fun v => slotDegree α k ϑ (I i, j) (c.pt v)) (c.cd y)) (M := 1) (s := ϑ j y * s)
      (μ := fun w => ϑ j y * μ w + s * l j (T w)) (fun i => v0 _) fun i w => by rw [one_mulVec]; exact v1 _ w
    rw [det_one, mul_one, hl] at this
    exact fun a => this.trans_ne (mul_ne_zero (pow_ne_zero _ (mul_ne_zero z s0)) a)
  · have := sum_det_updateRow_eq_det_mul_trace (FunctionalTranscendence.WronskianJacobian.augmentedFunctionalMatrix (fun i => slotDegree α k ϑ (I i, j) y)
      fun i => fderiv ℂ (fun v => slotDegree α k ϑ (I i, j) (c.pt v)) (c.cd y)) (FunctionalTranscendence.WronskianJacobian.matrixBlock 1 (fun q => (s * l j (Pi.single q 1) +
        ϑ j y * μ (Pi.single q 1) - (ϑ j y * μ (T (Pi.single q 1)) + s * l j (T (T (Pi.single q 1))))) / (ϑ j y * s))
          (LinearMap.toMatrix' T.toLinearMap))
    rw [FunctionalTranscendence.WronskianJacobian.localMatrix_mul_matrixBlock] at this
    refine Eq.trans (Finset.sum_congr rfl fun i _ => congrArg det (Matrix.ext fun p q => ?_)) (this.trans ?_)
    · rcases eq_or_ne p i with rfl | a
      · rw [updateRow_self, of_apply, of_apply, Function.comp_apply, Function.update_self]
        refine Fin.cases ?_ (fun q => ?_) q
        · simp only [Fin.cons_zero, v0]; ring
        · simp only [Fin.cons_succ, v0, v1, LinearMap.toMatrix'_mulVec, ContinuousLinearMap.coe_coe]
          field_simp
          ring
      · rw [updateRow_ne a, of_apply, Function.comp_apply, Function.update_of_ne a]; rfl
    · exact congrArg₂ (· * ·) rfl ((Fin.sum_univ_succ _).trans (congrArg (1 + ·) (Finset.sum_congr rfl fun p _ =>
        (congrFun (mulVec_single_one (LinearMap.toMatrix' T.toLinearMap) p) p).symm.trans
          (congrFun (LinearMap.toMatrix'_mulVec _ _) p))))

theorem jacobian_det_ne_zero_of_relations (cn : ProjectiveThetaImageInvariance) (height_bound_of_offdiag : FunctionalTranscendence.PeriodCoordinateTopology) (lv : F.CanonicalHeights2) (m0 : FrobeniusNorm) (wz : WronskianNonvanishing) (disjoint_center : WronskianGaloisEquivariance) (sl : SL) : GaloisEquivarianceOfCharpoly :=
    fun D C σ α β y y' u a b hFactorEq hIdentity m un => by
  obtain ⟨c, -⟩ := height_bound_of_offdiag D
  obtain ⟨hy, hy', -⟩ := C.wf _ _ _ _ m
  have B := (C.base 3 three_pos dvd_rfl).1
  obtain ⟨k, -, hFull⟩ := B.full
  have f1 : ∀ i, D.IsAutomorphicForm 3 (k * 1) fun x => C.θ 3 x i := fun i =>
    (hFull 1 _).2 ⟨.X i, MvPolynomial.isHomogeneous_X ℂ i, fun _ _ => (MvPolynomial.eval_X _).symm⟩
  obtain ⟨A, hASpec, li⟩ := C.lin 3 σ y y' u three_pos dvd_rfl m
  obtain ⟨I, hI⟩ := (wz D 3 _ _ _ three_pos dvd_rfl B c y hy).2
  obtain ⟨I', hI'⟩ := (wz D 3 _ _ _ three_pos dvd_rfl B c y' hy').2
  obtain ⟨j, z⟩ := Function.ne_iff.1 (B.model.ne y hy)
  obtain ⟨M₁, p₁, s₁⟩ := (sl D α a).1 3 three_pos
  obtain ⟨M₂, p₂, s₂⟩ := (sl D β b).1 3 three_pos
  obtain ⟨M₃, p₃, s₃⟩ := un 3 three_pos
  let ϑ : _ ⊕ _ → Vec2 D.n ℝ → ℂ := Sum.elim (fun i x => C.θ 3 x i) fun i x => (A⁻¹.map σ.symm *ᵥ C.θ 3 x) i
  let coordFuns : _ ⊕ _ → Vec2 D.n ℝ → ℂ := Sum.elim (fun i x => (A *ᵥ C.θ 3 x) i) fun i x => C.θ 3 x i
  have f2 : ∀ i, D.IsAutomorphicForm 3 (k * 1) (ϑ i) ∧ D.IsAutomorphicForm 3 (k * 1) (coordFuns i) := Sum.rec (fun i => ⟨f1 i, homogeneousCoeffs_matrix_mulVec f1 _ i⟩) fun i => ⟨homogeneousCoeffs_matrix_mulVec f1 _ i, f1 i⟩
  have pa : ∀ x x', C.IsConjugateAtLevel σ u 3 x x' → ∃ s : ℂ, s ≠ 0 ∧ ∀ i, coordFuns i x' = s * σ (ϑ i x) := fun x x' ⟨v, h1, h2⟩ => by
    obtain ⟨s, s0, e⟩ := (li x (C.wf _ _ _ _ h1).1).2 x' v h1 h2
    refine ⟨s, s0, Sum.rec (congrFun e) fun i => ?_⟩
    have := congrFun (congrArg (A⁻¹ *ᵥ ·) e) i
    simp only [mulVec_mulVec, nonsing_inv_mul A hASpec.isUnit, one_mulVec, mulVec_smul] at this
    refine this.trans (congrArg (s * ·) ?_)
    simp [ϑ, mulVec, dotProduct]
  obtain ⟨s, s0, e⟩ := pa y y' ⟨u, m, fun _ _ => by simp⟩
  have z' : coordFuns (.inl j) y' ≠ 0 := (e _).trans_ne (mul_ne_zero s0 ((map_ne_zero σ).2 z))
  have p : 0 < 3 * M₁ * M₂ * M₃ := by positivity
  have d3 : 3 ∣ 3 * M₁ * M₂ * M₃ := ⟨M₁ * M₂ * M₃, by ring⟩
  have J := disjoint_center D C c σ y y' u _ _ _ (slotDegree α (k * 1) ϑ) (slotDegree β (k * 1) coordFuns) p d3 m
    (fun i => ⟨homogeneous_mul (homogeneousCoeffs_of_level_dvd lv d3 (f2 i.1).1) (homogeneousCoeffs_of_level_dvd lv ⟨3 * M₂ * M₃, by ring⟩ (s₁ _ _ (f2 i.2).1)),
      homogeneous_mul (homogeneousCoeffs_of_level_dvd lv d3 (f2 i.1).2) (homogeneousCoeffs_of_level_dvd lv ⟨3 * M₁ * M₃, by ring⟩ (s₂ _ _ (f2 i.2).2))⟩) fun x x' r => by
      have hMap := ((m0 D (correspondenceOfDatum C) σ y y' u m).2.2.2 _ x x' p d3 r).1
      obtain ⟨s, s0, e⟩ := pa x x' (hMap 3 d3)
      obtain ⟨t, t0, e'⟩ := pa _ _ (s₃ x x' (hMap _ (dvd_mul_left _ _)))
      obtain ⟨hx, hx', -⟩ := C.wf _ _ _ _ r.choose_spec.1
      have a1 := pow_ne_zero (k * 1) ((map_ne_zero σ).2 ((sl D α a).2 c x hx).1)
      refine ⟨s * t * (_ / _), mul_ne_zero (mul_ne_zero s0 t0) (div_ne_zero a1 (pow_ne_zero (k * 1) ((sl D β b).2 c x' hx').1)),
        funext fun i => ?_⟩
      rw [Pi.smul_apply, smul_eq_mul, slotDegree, slotDegree, e, e', map_mul, map_div₀, map_pow]
      field_simp
  obtain ⟨a1, a2⟩ := update_swap_eq_mul_trace cn sl c a hy hFactorEq (k * 1) (fun i => (f2 i).1.1.1) (j := .inl j) z fun i => .inl (I i)
  have hDiffEq := (update_swap_eq_mul_trace cn sl c b hy' hIdentity (k * 1) (fun i => (f2 i).2.1.1) z' fun i => .inl (I i)).2
  have a3 := (map_ne_zero σ).2 (a1 hI)
  have hRightNeZero := right_ne_zero_of_mul ((J _ _).symm.trans_ne (mul_ne_zero a3
    ((update_swap_eq_mul_trace cn sl c b hy' hIdentity (k * 1) (fun i => (f2 i).2.1.1) z' fun i => .inr (I' i)).1 hI')))
  have := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ =>
    J (Function.update (fun i => (.inl (I i), .inl j)) i (.inl j, .inl (I i))) fun i => (.inl (I i), .inl j)
  rw [← Finset.sum_mul, ← map_sum, ← Finset.mul_sum, a2, hDiffEq, map_mul, map_add, map_one, mul_assoc, mul_comm (1 + _)] at this
  exact add_left_cancel (mul_left_cancel₀ hRightNeZero (mul_left_cancel₀ a3 this))

end PureShimura2.LinearGroup.Ab
