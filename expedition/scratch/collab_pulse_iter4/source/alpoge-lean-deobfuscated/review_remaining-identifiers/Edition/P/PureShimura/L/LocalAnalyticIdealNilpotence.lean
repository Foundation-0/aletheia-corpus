/- Reading edition
Works in the quotient of germs of analytic functions at the origin by an ideal, proving
unit and nilpotence criteria and deducing that coordinate powers lie in the ideal of cross
differences of sections.
-/

import P.PureShimura.P.PolynomialGrowthAndChartPullbacks

set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms.J
open Matrix Complex Filter Topology Metric HermitianTransfer.B PureShimura2.EntrywiseAnalyticAt PureShimura2.EntrywiseAnalyticAt.P PureShimura2.LinearGroup.Ab PureShimura2.heightSubmodule.P
open PureShimura2.W (directionalDeriv domainComplexDimension Int IsNondegenerate2 isIrreducibleDatum AdmissibleExtension boundedIntegralGeneratorData ExpansionTermIndex CoordinateRankEmbedding norm2 IsReduced2 approxClosure IsTrivialOn isLieEmbeddingWithBasepoint IsGenericPair reindexRat realSquareMatrix hasBoundedDenominator)
open PureShimura2.FunctionalTranscendence (ThetaCoordinateChange)
open PureShimura2.LinearGroup.FunctionalRelations (aevalTower_aeval_scaled eval_mvPolynomial_mem)
open PureShimura2.N.ComplexStructureProjections (analyticAtSubalgebra)
open MvPolynomial (eval aeval IsHomogeneous)

theorem eval_homogeneous_scaling {κ : Type} {P : Polynomial (MvPolynomial κ ℂ)} {k : ℕ} (h : ∀ m, (P.coeff m).IsHomogeneous ((P.natDegree - m) * k))
    (t a : ℂ) (x : κ → ℂ) : P.eval₂ (eval (t • x)) (t ^ k * a) = t ^ (P.natDegree * k) * P.eval₂ (eval x) a := by
  rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m q => ?_
  obtain ⟨d, e⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 q))
  rw [TranscendenceData.toFiltration_smul2 (h m), e, Nat.add_sub_cancel_left]
  ring

section
variable {N m : ℕ} (l : Fin m → (Fin N → ℂ) → ℂ)
def IsAdStable : Ideal (analyticAtSubalgebra (0 : Fin N → ℂ)) where
  carrier := {h | ∃ b : Fin m → (Fin N → ℂ) → ℂ, (∀ i, AnalyticAt ℂ (b i) 0) ∧ ∀ᶠ z in 𝓝 0, h.1 z = ∑ i, b i z * l i z}
  zero_mem' := ⟨0, fun _ => analyticAt_const, .of_forall fun _ => by simp⟩
  add_mem' := fun ⟨b, p, q⟩ ⟨b', p', q'⟩ => ⟨b + b', fun i => (p i).add (p' i), (q.and q').mono fun z e =>
    (congrArg₂ (· + ·) e.1 e.2).trans (by simp [add_mul, Finset.sum_add_distrib])⟩
  smul_mem' := fun a _ ⟨b, p, q⟩ => ⟨fun i => a.1 * b i, fun i => AnalyticAt.mul a.2 (p i), q.mono fun z e =>
    (congrArg (a.1 z * ·) e).trans (by simp [Finset.mul_sum, mul_assoc])⟩
theorem quotient_mk_eq_of_eventuallyEq {f g : analyticAtSubalgebra (0 : Fin N → ℂ)} (h : ∀ᶠ z in 𝓝 0, f.1 z = g.1 z) :
    Ideal.Quotient.mkₐ ℂ (IsAdStable l) f = Ideal.Quotient.mkₐ ℂ (IsAdStable l) g :=
  Ideal.Quotient.eq.2 ⟨0, fun _ => analyticAt_const, h.mono fun z e => (sub_eq_zero.2 e).trans (by simp)⟩
theorem unit_invariant {f : analyticAtSubalgebra (0 : Fin N → ℂ)} (h : f.1 0 ≠ 0) : IsUnit (Ideal.Quotient.mkₐ ℂ (IsAdStable l) f) :=
  .of_mul_eq_one (Ideal.Quotient.mkₐ ℂ (IsAdStable l) ⟨f.1⁻¹, AnalyticAt.inv f.2 h⟩) ((map_mul _ _ _).symm.trans ((quotient_mk_eq_of_eventuallyEq l (g := 1)
    (((AnalyticAt.continuousAt f.2).eventually_ne h).mono fun _ => mul_inv_cancel₀)).trans (map_one _)))
def germEvalAlgHom (z : Fin N → ℂ) : analyticAtSubalgebra (0 : Fin N → ℂ) →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ _ z).comp (analyticAtSubalgebra 0).val
theorem isNilpotent_of_monic_root {κ : Type} {P : Polynomial (MvPolynomial κ ℂ)} (p : P.Monic) {u : κ → analyticAtSubalgebra (0 : Fin N → ℂ)} {T : analyticAtSubalgebra (0 : Fin N → ℂ)}
    {s : κ → ℂ} (hu : ∀ i, u i - algebraMap ℂ _ (s i) ∈ IsAdStable l) (t : T.1 0 = 0)
    (h : ∀ᶠ z in 𝓝 0, P.eval₂ (eval fun i => (u i).1 z) (T.1 z) = 0) : IsNilpotent (Ideal.Quotient.mkₐ ℂ (IsAdStable l) T) := by
  obtain ⟨r, r1, r2⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ (p.map (eval s)).ne_zero 0
  rw [Polynomial.C_0, sub_zero] at r1 r2
  have e := quotient_mk_eq_of_eventuallyEq l (f := P.eval₂ (aeval u).toRingHom T) (g := 0) (h.mono fun z q => (Polynomial.hom_eval₂ _ _ (germEvalAlgHom z).toRingHom _).trans
    ((congrArg (P.eval₂ · _) (RingHom.ext (map_aeval14 (germEvalAlgHom z) u))).trans q))
  have e' := (Polynomial.hom_eval₂ P _ (Ideal.Quotient.mkₐ ℂ (IsAdStable l)).toRingHom T).symm.trans (e.trans (map_zero _))
  rw [show (Ideal.Quotient.mkₐ ℂ (IsAdStable l)).toRingHom.comp (aeval u).toRingHom = (algebraMap ℂ _).comp (eval s) from
    RingHom.ext fun Q => (map_aeval14 (Ideal.Quotient.mkₐ ℂ (IsAdStable l)) u Q).trans ((congrArg (aeval · Q) (funext fun i =>
      Ideal.Quotient.eq.2 (hu i))).trans (map_aeval14 (Algebra.ofId ℂ _) s Q).symm), ← Polynomial.eval₂_map, ← Polynomial.aeval_def, r1,
    map_mul, Polynomial.aeval_X_pow] at e'
  refine ⟨_, (IsUnit.mul_left_eq_zero ?_).1 e'⟩
  refine (Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ ℂ (IsAdStable l)) T r).symm ▸ unit_invariant l fun q => r2 (Polynomial.X_dvd_iff.2 ?_)
  rw [Polynomial.coeff_zero_eq_aeval_zero]
  exact (congrArg (Polynomial.aeval · r) t.symm).trans ((Polynomial.aeval_algHom_apply (germEvalAlgHom 0) T r).trans q)
theorem exists_pow_mem_ideal_of_nilpotent {F : Fin N → analyticAtSubalgebra (0 : Fin N → ℂ)} {g : Matrix (Fin N) (Fin N) (analyticAtSubalgebra (0 : Fin N → ℂ))}
    (n : ∀ j, IsNilpotent (Ideal.Quotient.mkₐ ℂ (IsAdStable l) (F j))) (h : ∀ j, ∀ᶠ z in 𝓝 0, (F j).1 z = ∑ i, z i * (g j i).1 z)
    (d : ∀ j i, fderiv ℂ (F j).1 0 (Pi.single i 1) = (1 : SquareMatrix N ℂ) j i) : ∃ μ, ∀ j, ∃ b : Fin m → (Fin N → ℂ) → ℂ,
      (∀ i, AnalyticAt ℂ (b i) 0) ∧ ∀ᶠ z in 𝓝 0, z j ^ μ = ∑ i, b i z * l i z := by
  let x : Fin N → analyticAtSubalgebra (0 : Fin N → ℂ) := fun j => ⟨fun z => z j, (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) j).analyticAt 0⟩
  have hMapOne : (germEvalAlgHom 0).mapMatrix g = 1 := Matrix.ext fun j i => by
    rw [← d, (EventuallyEq.fderiv_eq (h j)).trans (HasFDerivAt.fun_sum fun i _ => (hasFDerivAt_apply i 0).fun_mul
      (AnalyticAt.differentiableAt (g j i).2).hasFDerivAt).fderiv]
    simp [Pi.single_apply, germEvalAlgHom]
  have u := unit_invariant l (f := g.det) (((germEvalAlgHom 0).map_det g).trans_ne (by rw [hMapOne, det_one]; exact one_ne_zero))
  have : ∀ j, IsNilpotent (Ideal.Quotient.mkₐ ℂ (IsAdStable l) (x j)) := fun j => by
    refine (u.isNilpotent_unit_mul_of_commute_iff (.all _ _)).1 ?_
    rw [← map_mul, show g.det * x j = ∑ i, g.adjugate j i * (g *ᵥ x) i from
      congrFun ((smul_mulVec _ _ _).trans (congrArg _ (one_mulVec x))).symm j |>.trans
        (congrFun ((congrArg (· *ᵥ x) (adjugate_mul g).symm).trans (mulVec_mulVec _ _ _).symm) j), map_sum]
    refine isNilpotent_sum fun i _ => ?_
    rw [map_mul, ← quotient_mk_eq_of_eventuallyEq l (f := F i) (g := (g *ᵥ x) i) ((h i).mono fun z e => e.trans
      ((Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans (map_sum (germEvalAlgHom z) (fun p => g i p * x p) _).symm))]
    exact (Commute.all _ _).isNilpotent_mul_left (n i)
  choose μ hμ using this
  obtain ⟨ν, hν⟩ := Finite.exists_le μ
  exact ⟨ν, fun j => Ideal.Quotient.eq_zero_iff_mem.1 ((map_pow (Ideal.Quotient.mkₐ ℂ (IsAdStable l)) (x j) ν).trans
    (pow_eq_zero_of_le (hν j) (hμ j)))⟩
end

variable {D : Datum2} {M w : ℕ} {y : Vec2 D.n ℝ} (c : ThetaCoordinateChange D)
theorem s_ne_zero2 (hDistLe6 : ThetaBaseExistence) {κ : Type} {s : Vec2 D.n ℝ → κ → ℂ} (p : 0 < M) (d : 3 ∣ M) (h : ∀ k f, D.IsAutomorphicForm M (w * k) f → Int D.X Set.univ k f s)
    (hy : y ∈ D.X) : s y ≠ 0 := fun z => by
  obtain ⟨r, θ, 𝒯, b⟩ := hDistLe6 D M p d
  obtain ⟨k, wt⟩ : ∃ k, HasLocalProductExpansion.LaurentPoly D M θ k := b.full
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (b.model.ne y hy)
  obtain ⟨P, p1, p2, hStep16⟩ := h k _ (automorphic_pow (automorphic_of_tuple_coord wt i) w)
  refine (p1.map (eval 0)).ne_zero (Polynomial.funext fun a => ?_)
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (a / θ y i ^ w) wt.1
  have := eval_homogeneous_scaling (fun m => (p2 m).1) t (θ y i ^ w) (s y)
  rw [show P.eval₂ (eval (s y)) (θ y i ^ w) = 0 from hStep16 y hy, mul_zero, ht, z, smul_zero,
    div_mul_cancel₀ _ (pow_ne_zero w (show θ y i ≠ 0 from hi))] at this
  rw [Polynomial.eval_zero, Polynomial.eval_map]
  exact this
theorem coord_pow_mem_cross_ideal (hc : Lie.Comparison2) (ce : Lie.PeriodDomainCompatibility) (normExponent : FunctionalTranscendence.DefiningMatrixHeightBound) (hDistLe6 : ThetaBaseExistence) (wz : LinearGroup.WronskianNonvanishing) (he : hadamardDivisionGrowth) {m : ℕ} {s : Vec2 D.n ℝ → Fin m → ℂ}
    (p : 0 < M) (d : 3 ∣ M) (w0 : 0 < w) (o : ∀ i, D.IsHolomorphicAtIdentity (s · i)) (h : ∀ k f, D.IsAutomorphicForm M (w * k) f → Int D.X Set.univ k f s) (hy : y ∈ D.X)
    {i₀ : Fin m} (n : s y i₀ ≠ 0) : ∃ μ, ∀ j, ∃ b : Fin m → (Fin c.N → ℂ) → ℂ, (∀ i, AnalyticAt ℂ (b i) 0) ∧
      ∀ᶠ z in 𝓝 0, z j ^ μ = ∑ i, b i z * ignoreExtra y c (fun x => s y i₀ * s x i - s y i * s x i₀) z := by
  obtain ⟨r, θ, 𝒯, b⟩ := hDistLe6 D M p d
  obtain ⟨k, wt⟩ : ∃ k, HasLocalProductExpansion.LaurentPoly D M θ k := b.full
  obtain ⟨I, hI⟩ := (wz D M _ θ 𝒯 p d b c y hy).2
  obtain ⟨hBoundA4, hBoundB3, one_le_Co, hBoundD7⟩ := shifted_domain_open_convex_bounded c hy
  have hTwistedBound := fun f (a : D.IsHolomorphicAtIdentity f) => analyticAt_of_differentiableOn c normExponent hy (differentiableOn_pullback c a)
  have relativeMass : ∀ f, ignoreExtra y c f 0 = f y := fun f => sub_self (c.cd y) ▸ (mem_shifted_domain_and_eval c hy).2
  obtain ⟨A, hA⟩ : ∃ A, A * (of fun i => aevalTower_aeval_scaled c (fun x => θ x (I i)) y) = 1 := ⟨_, nonsing_inv_mul _ hI.isUnit⟩
  have hRowEval := fun j => homogeneousCoeffs_matrix_mulVec (θ := fun x i => θ x (I i)) (fun i => automorphic_of_tuple_coord wt (I i)) A j
  have hSuccZero : ∀ j : Fin c.N, (A *ᵥ fun i => θ y (I i)) j.succ = 0 := fun j =>
    (congrFun₂ hA j.succ 0).trans (one_apply_ne j.succ_ne_zero)
  have : ∀ j : Fin c.N, ∃ g : Fin c.N → analyticAtSubalgebra (0 : Fin c.N → ℂ), ∀ᶠ z in 𝓝 0,
      ignoreExtra y c (fun x => (A *ᵥ fun i => θ x (I i)) j.succ) z = ∑ i, z i * (g i).1 z := fun j => by
    obtain ⟨a, C, e, q⟩ := (hRowEval j.succ).1
    obtain ⟨g, g1, g2⟩ := he _ _ (e + 1) _ hBoundA4 hBoundB3 one_le_Co hBoundD7 e.succ_pos (growth_relation_of_poly_bound c hc ce hy a (C := |C|) fun x m => (q x m).trans
      (mul_le_mul (le_abs_self C) (pow_le_pow_right₀ (one_le_one_add_norm3 x) e.le_succ) (by positivity) (abs_nonneg C)))
    exact ⟨fun i => ⟨g i, analyticAt_of_differentiableOn c normExponent hy (g1 i).1⟩, (hBoundA4.eventually_mem hBoundD7).mono fun z m => by rw [g2 z m, relativeMass, hSuccZero, zero_add]⟩
  choose g hg using this
  have s0 : ∀ᶠ z in 𝓝 0, ignoreExtra y c (s · i₀) z ≠ 0 := (hTwistedBound _ (o i₀)).continuousAt.eventually_ne ((relativeMass _).trans_ne n)
  have hInvAt := (hTwistedBound _ (o i₀)).inv ((relativeMass _).trans_ne n)
  let t : analyticAtSubalgebra (0 : Fin c.N → ℂ) := s y i₀ • ⟨_, hInvAt⟩
  refine exists_pow_mem_ideal_of_nilpotent _ (F := fun j => ⟨_, hTwistedBound _ (hRowEval j.succ).1.1⟩) (g := of g) (fun j => ?_) hg fun j i => ?_
  · obtain ⟨P, p1, p2, hStep16⟩ := h k _ (automorphic_pow (hRowEval j.succ) w)
    have := isNilpotent_of_monic_root (fun i => ignoreExtra y c fun x => s y i₀ * s x i - s y i * s x i₀) p1 (u := fun i => t * ⟨_, hTwistedBound _ (o i)⟩)
      (T := t ^ k * ⟨_, hTwistedBound _ (hRowEval j.succ).1.1⟩ ^ w) (s := s y) (fun i => ⟨Pi.single i (ignoreExtra y c (s · i₀))⁻¹, fun i' => by
        rcases eq_or_ne i' i with rfl | q
        · rwa [Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne q]; exact analyticAt_const, s0.mono fun z q => by
        rw [Finset.sum_eq_single i (fun _ _ q => by rw [Pi.single_eq_of_ne q]; exact zero_mul _) (by simp), Pi.single_eq_same]
        change s y i₀ * (ignoreExtra y c (s · i₀) z)⁻¹ * ignoreExtra y c (s · i) z - s y i =
          (ignoreExtra y c (s · i₀) z)⁻¹ * (s y i₀ * ignoreExtra y c (s · i) z - s y i * ignoreExtra y c (s · i₀) z)
        field_simp⟩) (mul_eq_zero_of_right _ ((pow_eq_zero_iff w0.ne').2
          ((relativeMass fun x => (A *ᵥ fun i => θ x (I i)) j.succ).trans (hSuccZero j))))
      ((hBoundA4.eventually_mem hBoundD7).mono fun z m => (eval_homogeneous_scaling (fun m => (p2 m).1) (t.1 z)
        (ignoreExtra y c (fun x => (A *ᵥ fun i => θ x (I i)) j.succ) z ^ w) (s (c.pt (c.cd y + z)))).trans
        (mul_eq_zero_of_right _ (hStep16 _ (c.bij.1 _ m).1)))
    rw [map_mul, map_pow, map_pow] at this
    exact ((((unit_invariant _ (f := t) (mul_ne_zero n (inv_ne_zero ((relativeMass (s · i₀)).trans_ne n)))).pow k).isNilpotent_unit_mul_of_commute_iff
      (.all _ _)).1 this).of_pow
  · refine Eq.trans ?_ ((congrFun₂ hA j.succ i.succ).trans (by simp [one_apply]))
    have hSumFDeriv := HasFDerivAt.fun_sum (u := Finset.univ) fun p _ =>
      (hTwistedBound _ (b.holomorphic (I p)).1).differentiableAt.hasFDerivAt.const_mul (A j.succ p)
    refine (congrArg (fun l : _ →L[ℂ] ℂ => l (Pi.single i 1)) hSumFDeriv.fderiv).trans ((ContinuousLinearMap.sum_apply _ _ _).trans ?_)
    exact Finset.sum_congr rfl fun p _ => congrArg (fun l : _ →L[ℂ] ℂ => A j.succ p * l (Pi.single i 1)) (finite_dim c fun x => θ x (I p))

omit c in
theorem jets (ch : N.BoundedFrobeniusPrime) (idealUnit : N.domainAutomorphismProperties) (hc : Lie.Comparison2) (ce : Lie.PeriodDomainCompatibility) (fr : Lie.AnalyticFrameCoordinates) (lv : F.CanonicalHeights2) (cn : ProjectiveThetaImageInvariance) (height_bound_of_offdiag : FunctionalTranscendence.PeriodCoordinateTopology) (normExponent : FunctionalTranscendence.DefiningMatrixHeightBound)
    (guardedPhi : SideFactorFamily) (intCast_mulVec_eq : FinitelyGeneratedOfDegree2.FiniteMonomialChartCover) (hyPolar : AdaptedProfileScheme) (wz : LinearGroup.WronskianNonvanishing) (he : hadamardDivisionGrowth) (hDistLe6 : ThetaBaseExistence) (dg : growthFunctionVanishingOnZeros) (isFormula_set_eq : poincareSeriesConverges) : DerivationFromBoundedRelations := fun n => by
  obtain ⟨c₁, -, H⟩ := isFormula_set_eq n
  refine ⟨c₁ * (2 * ((n + 1) * (4 * n + 1)) + 1), fun D _ hn _ _ M w s p d w0 fs h k hk y hy g hgSpec => ?_⟩
  obtain ⟨c, -⟩ := height_bound_of_offdiag D
  obtain ⟨i₀, n0⟩ := Function.ne_iff.1 (s_ne_zero2 hDistLe6 p d h hy)
  obtain ⟨μ, hμ⟩ := coord_pow_mem_cross_ideal c hc ce normExponent hDistLe6 wz he p d w0 (fun i => (fs i).1.1) h hy n0
  obtain ⟨hBoundA4, hBoundB3, one_le_Co, hBoundD7⟩ := shifted_domain_open_convex_bounded c hy
  obtain ⟨G, g1, g2, hGBound⟩ := dg _ _ ((4 * n + 1) * w) _ μ _ hBoundA4 hBoundB3 one_le_Co hBoundD7 (by positivity) (fun i => by
    have f : D.IsAutomorphicForm M w fun x => s y i₀ * s x i - s y i * s x i₀ := ⟨(relMatrix D).sub_mem ((relMatrix D).smul_mem (fs i).1 _)
      ((relMatrix D).smul_mem (fs i₀).1 _), fun γ a x b => by simp only [(fs _).2 γ a x b]; ring⟩
    obtain ⟨C, q⟩ := tagCoordMap ch idealUnit cn guardedPhi intCast_mulVec_eq hyPolar p d f
    exact growth_relation_of_poly_bound c hc ce hy f.1.1 (C := |C|) fun x m => (q x m).trans (mul_le_mul (le_abs_self C)
      (pow_le_pow_right₀ (one_le_one_add_norm3 x) (Nat.mul_le_mul_right _ (by omega))) (by positivity) (abs_nonneg C))) hμ
  obtain ⟨C, hC⟩ := poly_bound_of_growth_relation c hy (FunctionalTranscendence.BoundedDomainChart.radius2 c hc ce fr) g1
  have mG : shiftedCoordEval y c G ∈ relMatrix D := ⟨holomorphic_pushforward c g1.1, C, _, hC⟩
  have hGDiff := (analyticAt_of_differentiableOn c normExponent hy g1.1).differentiableAt
  have hProdFDeriv := ((analyticAt_of_differentiableOn c normExponent hy (differentiableOn_pullback c hgSpec)).differentiableAt.fun_mul ((hGDiff.fun_pow 2).fun_inv (pow_ne_zero 2 g2))).hasFDerivAt
  generalize fderiv ℂ (fun z => ignoreExtra y c g z * (G z ^ 2)⁻¹) 0 = a at hProdFDeriv
  have dA : Differentiable ℂ fun z => ignoreExtra y c g 0 * (G 0 ^ 2)⁻¹ + a z := by fun_prop
  obtain ⟨C', hC'⟩ := one_le_Co.isCompact_closure.exists_bound_of_continuousOn dA.continuous.continuousOn
  replace hC' := fun x m => hC' _ (subset_closure (mem_shifted_domain_and_eval c (x := x) (f := 0) m).1)
  have hMemD : shiftedCoordEval y c (fun z => ignoreExtra y c g 0 * (G 0 ^ 2)⁻¹ + a z) ∈ relMatrix D :=
    ⟨holomorphic_pushforward c dA.differentiableOn, C', 0, fun x m => (hC' x m).trans_eq (by simp)⟩
  have hA := fun z m => pullback_pushforward_eq c (y := y) (G := fun z => ignoreExtra y c g 0 * (G 0 ^ 2)⁻¹ + a z) (z := z) m
  change ∀ x ∈ D.X, ‖shiftedCoordEval y c (fun z => ignoreExtra y c g 0 * (G 0 ^ 2)⁻¹ + a z) x‖ ≤ C' at hC'
  generalize shiftedCoordEval y c (fun z => ignoreExtra y c g 0 * (G 0 ^ 2)⁻¹ + a z) = A at hMemD hA hC'
  have hPowMem := mul_mem (_root_.pow_mem mG 2) hMemD
  obtain ⟨f1, f2, hFSpec⟩ := H D hn M ((domainComplexDimension D + 1) * ((4 * n + 1) * w) * 2) k _ (C ^ 2 * C') p d hPowMem.1 (fun x m => by
    rw [Pi.mul_apply, Pi.pow_apply, norm_mul, norm_pow, pow_mul, mul_right_comm, ← mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hC x m) 2) (hC' x m) (norm_nonneg _) (sq_nonneg _)) (le_trans (by
      have : domainComplexDimension D ≤ n := (Nat.div_le_self _ _).trans ((rank_le_height _).trans hn)
      rw [mul_assoc c₁]
      exact Nat.mul_le_mul_left _ (by nlinarith [Nat.mul_le_mul_right ((4 * n + 1) * w) this])) hk)
  have z0 : ∀ x ∈ D.X, Siegel2.NonzeroScalarProportional (s x) (s y) → ∀ γ ∈ D.level2 M, act2 γ x ≠ y → shiftedCoordEval y c G (act2 γ x) = 0 := fun x m ⟨t, _, e⟩ γ i q => by
    have m' := arithmeticAction_mem_of_terms (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.isAut_of_mem_congruence i) m
    refine hGBound _ (mem_shifted_domain_and_eval c (f := 0) m').1 (fun z => q ?_) fun j => ?_
    · rw [← (c.bij.2 _ m').2.1, sub_eq_zero.1 z, (c.bij.2 y hy).2.1]
    · rw [(mem_shifted_domain_and_eval c m').2, show s (act2 γ x) j = _ from (fs j).2 γ i x m, show s (act2 γ x) i₀ = _ from (fs i₀).2 γ i x m, e]
      simp only [Pi.smul_apply, smul_eq_mul]; ring
  have hNonIdentZero : ∀ γ : D.level2 M, γ ≠ 1 → shiftedCoordEval y c G (act2 γ y) = 0 := fun γ q =>
    z0 y hy ⟨1, one_ne_zero, (one_smul _ _).symm⟩ γ γ.2 fun e => q (linear_combination_not_torsion lv d hy γ e)
  have s1 : ∀ f, ∀ x ∈ D.X, EntrywiseAnalyticAt.certificateBoxes D 1 k f x = f x := fun f x m => by
    rw [EntrywiseAnalyticAt.certificateBoxes, arithmeticAction_one_apply, show domainActionMatrix D 1 = 1 from cast_integral_matrix_one, matrixPointMap_one cn m, one_pow, div_one]
  have relativeMass : ∀ f, ignoreExtra y c f 0 = f y := fun f => sub_self (c.cd y) ▸ (mem_shifted_domain_and_eval c hy).2
  refine ⟨_, f1, f2, ?_, fun v e => ?_, fun x m q => or_iff_not_imp_right.2 fun r => ?_⟩
  · refine ((tsum_eq_single 1 fun γ q => by simp [hNonIdentZero γ q]).trans (s1 _ y hy)).trans ?_
    rw [Pi.mul_apply, Pi.pow_apply, ← relativeMass A, hA _ hBoundD7, shiftedCoordEval, sub_self, map_zero, add_zero, relativeMass]
    field_simp
  · obtain ⟨u, rfl⟩ : ∃ u, c.B *ᵥ u = v := e ▸ FunctionalTranscendence.WronskianJacobian.span_bounded_elements_eq_top c hc ce v
    have hGammaAct := fun γ : D.level2 M => fun f m => ((automorphic_forms_closure_holds cn height_bound_of_offdiag lv D).2.2 γ k f (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.isAut_of_mem_congruence γ.2)).1 m
    have fd : ∀ f, D.IsHolomorphicAtIdentity f → directionalDeriv D (c.B *ᵥ u) f y = fderiv ℂ (ignoreExtra y c f) 0 u := fun f o => by rw [derivation_mulVec_eq_fderiv2 c o hy, finite_dim]
    have hFDeriv := fun f (o : D.IsHolomorphicAtIdentity f) => (analyticAt_of_differentiableOn c normExponent hy (differentiableOn_pullback c o)).differentiableAt.hasFDerivAt
    refine ((hFSpec y hy _ e).unique (hasSum_single 1 fun γ q => ?_)).trans ?_
    · rw [fd _ (hGammaAct γ _ hPowMem).1, (((hFDeriv _ (polyGrowth_comp_arithmeticAction c (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.isAut_of_mem_congruence γ.2) mG).1).pow 2).fun_mul (hFDeriv _ (hGammaAct γ _ hMemD).1)
        |>.congr_of_eventuallyEq (.of_forall fun z => mul_div_assoc _ _ _) : HasFDerivAt (ignoreExtra y c (EntrywiseAnalyticAt.certificateBoxes D γ k (shiftedCoordEval y c G ^ 2 * A))) _ 0).fderiv,
        relativeMass, hNonIdentZero γ q]
      simp
    rw [fd _ (hGammaAct 1 _ hPowMem).1, fd _ hgSpec, ((hGDiff.hasFDerivAt.pow 2).fun_mul hProdFDeriv |>.congr_of_eventuallyEq
      ((hGDiff.continuousAt.eventually_ne g2).mono fun z q => by field_simp) : HasFDerivAt (ignoreExtra y c g) _ 0).fderiv,
      ((hGDiff.hasFDerivAt.pow 2).fun_mul (a.hasFDerivAt.const_add (ignoreExtra y c g 0 * (G 0 ^ 2)⁻¹)) |>.congr_of_eventuallyEq
        ((hBoundA4.eventually_mem hBoundD7).mono fun z m => (s1 _ _ (c.bij.1 _ m).1).trans (congrArg₂ (· ^ 2 * ·) (pullback_pushforward_eq c m) (hA z m))) :
          HasFDerivAt (ignoreExtra y c (EntrywiseAnalyticAt.certificateBoxes D (1 : D.level2 M) k (shiftedCoordEval y c G ^ 2 * A))) _ 0).fderiv, map_zero, add_zero]
  · refine (tsum_congr fun γ => ?_).trans tsum_zero
    simp [z0 x m q γ γ.2 fun e => r ⟨γ⁻¹, inv_mem γ.2, by rw [← e, ← arithmeticAction_mul_apply, inv_mul_cancel, arithmeticAction_one_apply]⟩]

end PureShimura2.SubdataAndModularForms.J
