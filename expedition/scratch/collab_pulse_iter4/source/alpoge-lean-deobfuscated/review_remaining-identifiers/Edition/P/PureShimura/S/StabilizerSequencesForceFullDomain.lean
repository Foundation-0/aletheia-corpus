/- Reading edition
Studies flows exp(tY) on a domain and proves that a closed invariant analytic subset
preserved by nontrivial rational automorphisms converging to the identity must be the
whole domain, using tangent derivation arguments.
-/

import P.PureShimura.G.GeometricStabilizerLieReduction
import P.PureShimura.M.ModularSectionsAndOrbitDescent
import P.PureShimura.E.ExponentialOrbitDescriptions
import P.PureShimura.S.SpanProjectionOfDomain
import P.PureShimura.A.ArithmeticAutomorphismsOfDomain

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.GeometricPointStabilizers.OrbitClosuresAndStabilizers
open Matrix Filter Topology Metric Asymptotics PureShimura2.L
open NormedSpace (exp)
open PureShimura2.EntrywiseAnalyticAt (ProjectiveThetaImageInvariance hasFamilySizeWithAdvice)
open PureShimura2.W (isIrreducibleDatum)
variable {n M : ℕ} {D : Datum2} {𝒲 : Set (Vec2 D.n ℝ)} {x y Y : Vec2 D.n ℝ}

theorem exists_pow_tendsto_one_of_compact {G : Type} [Monoid G] [TopologicalSpace G] [ContinuousMul G] [FirstCountableTopology G] [T2Space G] {K : Set G}
    (c : IsCompact K) {k k' : G} (e : k * k' = 1) (h : ∀ m, k ^ m ∈ K ∧ k' ^ m ∈ K) :
    ∃ ν : ℕ → ℕ, (∀ i, 0 < ν i) ∧ Tendsto (fun i => k ^ ν i) atTop (𝓝 1) := by
  obtain ⟨a, -, φ, m, t⟩ := (c.prod c).tendsto_subseq (x := fun m => (k ^ m, k' ^ m)) h
  have o : a.1 * a.2 = 1 := tendsto_nhds_unique (t.fst_nhds.mul t.snd_nhds)
    (tendsto_const_nhds.congr fun i => (pow_mul_pow_eq_one _ e).symm)
  refine ⟨fun i => φ (i + 1) - φ i, fun i => Nat.sub_pos_of_lt (m i.lt_succ_self), ?_⟩
  rw [← o]
  refine ((t.fst_nhds.comp (tendsto_add_atTop_nat 1)).mul t.snd_nhds).congr fun i => ?_
  change k ^ φ (i + 1) * k' ^ φ i = _
  rw [← pow_sub_mul_pow k (m i.lt_succ_self).le, mul_assoc, pow_mul_pow_eq_one _ e, mul_one]
theorem analyticAt_hasDerivAt_map_exp_smul {𝔸 E : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (Φ : 𝔸 →ₗ[ℝ] E) (δ : 𝔸) (t : ℝ) : AnalyticAt ℝ (fun t : ℝ => Φ (exp (t • δ))) t ∧
      HasDerivAt (fun t : ℝ => Φ (exp (t • δ))) (Φ (δ * exp (t • δ))) t :=
  ⟨(Φ.toContinuousLinearMap.analyticAt _).comp (AnalyticAt.comp (g := exp) (f := fun t : ℝ => t • δ)
    (NormedSpace.exp_analytic _) (analyticAt_id.smul analyticAt_const)),
    Φ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' δ t)⟩
open scoped Matrix.Norms.Operator in
theorem analyticAt_and_hasDerivAt_exp_mulVec (A : SquareMatrix n ℝ) (y : Vec2 n ℝ) (t : ℝ) : AnalyticAt ℝ (fun t : ℝ => exp (t • A) *ᵥ y) t ∧
    HasDerivAt (fun t : ℝ => exp (t • A) *ᵥ y) ((A * exp (t • A)) *ᵥ y) t := analyticAt_hasDerivAt_map_exp_smul (toLin'.toLinearMap.flip y) A t
theorem fderiv_eq_zero_of_constant_along_seq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → ℂ} {y v : E} (h : DifferentiableAt ℝ F y)
    {c : ℕ → ℝ} {d : ℕ → E} (d0 : Tendsto d atTop (𝓝 0)) (z : ∀ k, F (y + d k) = F y)
    (t : Tendsto (fun k => c k • d k) atTop (𝓝 v)) : fderiv ℝ F y v = 0 := by
  have := (isLittleO_one_iff ℝ).1 (((isBigO_refl c atTop).smul_isLittleO ((hasFDerivAt_iff_isLittleO_nhds_zero.1
    h.hasFDerivAt).comp_tendsto d0)).trans_isBigO (t.isBigO_one ℝ))
  exact neg_eq_zero.1 (tendsto_nhds_unique (((fderiv ℝ F y).continuous.tendsto v).comp t).neg (this.congr fun k => by simp [z]))
theorem invariant_subspace_top_or_no_rational (h : isIrreducibleDatum D) {V : Submodule ℝ (Vec2 D.n ℝ)} (i : ∀ b, ∀ a ∈ V, ad D.L ℝ b *ᵥ a ∈ V) :
    V = ⊤ ∨ ∀ a, countable_algebraicClosure_rat a ∈ V → a = 0 :=
  (h.2 ((V.restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℝ).compLeft (Fin D.n))) fun x a (m : countable_algebraicClosure_rat a ∈ V) =>
    show countable_algebraicClosure_rat _ ∈ V by rw [← ad_cast_mulVec_cast]; exact i _ _ m).symm.imp (fun e => top_unique fun v _ => (realSpan_le_iff (U := ⊤)).2
      (fun a m => e.ge m) mem_realSpan_top) fun e a m => e.le m
theorem sourceSlot_of_hyp (h : isIrreducibleDatum D) : E.SourceSlot D := fun a p => by
  refine ((invariant_subspace_top_or_no_rational h (V := ⨅ y ∈ D.X, LinearMap.ker (ad D.L ℝ y).mulVecLin) fun b v m => ?_).resolve_left fun e =>
    h.1 (eq_zero_of_ad_eq_zero D.mem (mulVec_injective (funext fun v => ?_)))) a (by simpa using p)
  · simp only [Submodule.mem_iInf, LinearMap.mem_ker, mulVecLin_apply] at m ⊢
    exact fun y c => by rw [base_scale_input, m y c, mulVec_zero, add_zero, ad_mul_vec_antisymm,
      scaleFactor5.SpanProjection.ConsistentWithZero.fourPermutations m (scaleFactor5.SpanProjection.ad_mulVec_mem_span b (Submodule.subset_span c)), neg_zero]
  · exact (((Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 (e.ge (Submodule.mem_top (x := v))) _) EntrywiseAnalyticAt.P.base_point_mem_domain :
      ad D.L ℝ D.y₀ *ᵥ v = 0)).trans (zero_mulVec v).symm
theorem proj {V : Submodule ℝ (Vec2 D.n ℝ)} (i : ∀ b, ∀ a ∈ V, ad D.L ℝ b *ᵥ a ∈ V) : ∃ p : SquareMatrix D.n ℝ, scaleFactor5.SpanProjection.IsAdCompatible D p ∧
    (∀ v ∈ V, p *ᵥ v = 0) ∧ ∀ v, v - p *ᵥ v ∈ V := by
  have c := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint (B := toBilin' (killingMatrix2 D.L ℝ)) (W := V) fun a b h => by
    rwa [toBilin'_apply', killing_symm, ← toBilin'_apply']).2 (Submodule.disjoint_def.2 fun v a b => by_contra fun z =>
      ((PrimeFiltrationFamily.twisted_killing_posDef EntrywiseAnalyticAt.P.base_point_mem_domain).dotProduct_mulVec_pos z).ne' (by
        rw [star_trivial, PrimeFiltrationFamily.twisted_killing_pairing_eq, neg_eq_zero, killing_symm, ← toBilin'_apply']
        refine b _ ?_
        rw [twistMatrix, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
        exact add_mem a (V.smul_mem _ (i _ _ (i _ _ a)))))
  have i' : ∀ b, ∀ a ∈ (toBilin' (killingMatrix2 D.L ℝ)).orthogonal V, ad D.L ℝ b *ᵥ a ∈ (toBilin' (killingMatrix2 D.L ℝ)).orthogonal V :=
    fun b a m v u => show toBilin' (killingMatrix2 D.L ℝ) v _ = 0 by
      rw [toBilin'_apply', ← neg_eq_zero, ← killing_ad_mulVec_left, ← toBilin'_apply']; exact m _ (i b v u)
  generalize (toBilin' (killingMatrix2 D.L ℝ)).orthogonal V = V' at c i'
  obtain ⟨p, p1, p2⟩ : ∃ p : SquareMatrix D.n ℝ, (∀ v ∈ V, p *ᵥ v = 0) ∧ ∀ v ∈ V', p *ᵥ v = v :=
    ⟨LinearMap.toMatrix' (LinearMap.ofIsCompl c 0 V'.subtype), fun v m => (LinearMap.toMatrix'_mulVec _ _).trans
      (LinearMap.ofIsCompl_apply_left c ⟨v, m⟩), fun v m => (LinearMap.toMatrix'_mulVec _ _).trans
        (LinearMap.ofIsCompl_apply_right c ⟨v, m⟩)⟩
  refine ⟨p, fun z => mulVec_injective (funext fun v => ?_), p1, fun v => ?_⟩ <;>
    obtain ⟨a, s, b, q, rfl⟩ := Submodule.mem_sup.1 (c.codisjoint.eq_top.ge (Submodule.mem_top (x := v)))
  · simp only [← mulVec_mulVec, mulVec_add, p1 a s, p2 b q, p1 _ (i z a s), p2 _ (i' z b q), mulVec_zero]
  · rwa [mulVec_add, p1 a s, p2 b q, zero_add, add_sub_cancel_right]

variable (𝒲) in
def analyticTangentSpace : Submodule ℝ (Vec2 D.n ℝ) := ⨅ (F : Vec2 D.n ℝ → ℂ) (_ : AnalyticOnNhd ℝ F D.X ∧ ∀ y ∈ 𝒲, F y = 0) (y ∈ 𝒲),
  LinearMap.ker ((fderiv ℝ F y).toLinearMap ∘ₗ toLin'.toLinearMap.flip y ∘ₗ adLinear D.L ℝ)
theorem mem_tangentAlgebra_iff : Y ∈ analyticTangentSpace 𝒲 ↔ ∀ F : Vec2 D.n ℝ → ℂ, (AnalyticOnNhd ℝ F D.X ∧ ∀ y ∈ 𝒲, F y = 0) → ∀ y ∈ 𝒲,
    fderiv ℝ F y (ad D.L ℝ Y *ᵥ y) = 0 := by
  simp only [analyticTangentSpace, Submodule.mem_iInf, LinearMap.mem_ker, ad_eq_ad_linear]
  rfl
theorem exp_ad_mem_of_mem_tangentAlgebra (hx : HasLocalProductExpansion.HolomorphicFunctionAxioms) (c : Siegel2.F.Closed2 D.X D.polynomialGrowthFunctions 𝒲) (h : Y ∈ analyticTangentSpace 𝒲) (m : y ∈ 𝒲) : exp (ad D.L ℝ Y) *ᵥ y ∈ 𝒲 := by
  obtain ⟨c1, c2⟩ := closed_iff.1 c
  have hExpMem : ∀ t : ℝ, exp (t • ad D.L ℝ Y) *ᵥ y ∈ D.X := fun t => by rw [← ad_smul]; exact exp_ad_mem_hermitianDomain _ (c1 m)
  have k : ∀ (i : ℕ) (F : Vec2 D.n ℝ → ℂ), (AnalyticOnNhd ℝ F D.X ∧ ∀ y ∈ 𝒲, F y = 0) →
      iteratedDeriv i (fun t : ℝ => F (exp (t • ad D.L ℝ Y) *ᵥ y)) 0 = 0 := fun i => by
    induction i with
    | zero => exact fun F a => by simpa using a.2 y m
    | succ i ih =>
      intro F a
      rw [iteratedDeriv_succ', ← ih (fun x => fderiv ℝ F x (ad D.L ℝ Y *ᵥ x)) ⟨fun x u => AnalyticAt.comp₂
        ((ContinuousLinearMap.id ℝ (Vec2 D.n ℝ →L[ℝ] ℂ)).analyticAt_bilinear _) (a.1 x u).fderiv
        (FunctionalTranscendence.MatrixAnalyticity.ratio_scalar_descends (ad D.L ℝ Y).mulVecLin x), mem_tangentAlgebra_iff.1 h F a⟩]
      exact congrArg (iteratedDeriv i · 0) (funext fun t => ((a.1 _ (hExpMem t)).differentiableAt.hasFDerivAt.comp_hasDerivAt t
        (analyticAt_and_hasDerivAt_exp_mulVec _ y t).2).deriv.trans (congrArg _ (mulVec_mulVec _ _ _).symm))
  by_contra z
  obtain ⟨f, a, b, d⟩ := c2 _ (exp_ad_mem_hermitianDomain Y (c1 m)) z
  obtain ⟨φ, p, q⟩ := ((hx D).2.1 f a.1).2.1
  have hAnalytic : AnalyticOnNhd ℝ (fun x => φ (D.co D.y₀ x)) D.X := fun x u =>
    (p _ ⟨x, u, rfl⟩).restrictScalars.comp (FunctionalTranscendence.MatrixAnalyticity.analyticAt_coord cayley_param_bijection lie_domain_chart_structure EntrywiseAnalyticAt.P.base_point_mem_domain u)
  have a0 : AnalyticOnNhd ℝ (fun t : ℝ => φ (D.co D.y₀ (exp (t • ad D.L ℝ Y) *ᵥ y))) Set.univ := fun t _ =>
    AnalyticAt.comp (g := fun x => φ (D.co D.y₀ x)) (hAnalytic _ (hExpMem t)) (analyticAt_and_hasDerivAt_exp_mulVec _ y t).1
  have := a0.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ 0) (analyticOrderAt_eq_top.1
    (ENat.eq_top_iff_forall_ge.2 fun m => (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (a0 0 trivial)).2 fun i _ =>
      k i _ ⟨hAnalytic, fun x u => (q x (c1 u)).symm.trans (b x u)⟩)) (Set.mem_univ 1)
  beta_reduce at this
  rw [one_smul] at this
  exact d ((q _ (exp_ad_mem_hermitianDomain Y (c1 m))).trans this)

theorem eq_domain_of_stabilizers_tendsto_one (hInvClosed2 : FiniteGrowthAlgebra.invariantSubspaceClosed) (hx : HasLocalProductExpansion.HolomorphicFunctionAxioms) (s : isIrreducibleDatum D) (M0 : 0 < M) (c : LinearGroup.approxClosure D M 𝒲) (ne : 𝒲.Nonempty) {g : ℕ → SquareMatrix D.n ℚ}
    (h : ∀ k, D.Hom D (g k) ∧ g k ≠ 1 ∧ ∀ y ∈ 𝒲, realMatrix (g k) *ᵥ y ∈ 𝒲) (t : Tendsto (fun k => realMatrix (g k)) atTop (𝓝 1)) : 𝒲 = D.X := by
  have c1 := (closed_iff.1 c.1).1
  have i := hInvClosed2 D M ℝ M0 (sourceSlot_of_hyp s) (analyticTangentSpace 𝒲) fun γ u a m => mem_tangentAlgebra_iff.2 fun F b y v => by
    obtain ⟨y, v', rfl⟩ : ∃ y' ∈ 𝒲, y = hgZero2 ℝ γ *ᵥ y' := ⟨_, c.2.le ⟨γ⁻¹, inv_mem u, y, v, rfl⟩, (LinearGroup.arithmetic_action_inv_apply2 γ⁻¹ y).symm⟩
    have := mem_tangentAlgebra_iff.1 m (fun x => F (hgZero2 ℝ γ *ᵥ x)) ⟨fun x w => AnalyticAt.comp (g := F) (b.1 _ (Z.logT.action_mem_domain2 u w))
      (FunctionalTranscendence.MatrixAnalyticity.ratio_scalar_descends (hgZero2 ℝ γ).mulVecLin x), fun x w => b.2 _ (c.2.le ⟨γ, u, x, w, rfl⟩)⟩ y v'
    have e : HasFDerivAt (fun x => F (hgZero2 ℝ γ *ᵥ x)) ((fderiv ℝ F (hgZero2 ℝ γ *ᵥ y)).comp
        (hgZero2 ℝ γ).mulVecLin.toContinuousLinearMap) y := HasFDerivAt.comp (g := F) (f := fun x => hgZero2 ℝ γ *ᵥ x) y
      (b.1 _ (c1 v)).differentiableAt.hasFDerivAt (hgZero2 ℝ γ).mulVecLin.toContinuousLinearMap.hasFDerivAt
    rw [e.fderiv] at this
    exact (congrArg _ (harm.monoElt (cast_matrix_intertwines_ad (((canonical_heights_holds3 D M).1 γ).1 u).1) a y).symm).trans this
  have A : ∀ y ∈ 𝒲, ∀ x ∈ D.X, x - y ∈ analyticTangentSpace 𝒲 → x ∈ 𝒲 := fun y m x u v => by
    obtain ⟨Y, a, -, rfl⟩ := LinearGroup.DomainOrbitGeometry.exists_exp_orbit_rep (c1 m) (fun a _ b w => i a b w) (i y) u v
    exact exp_ad_mem_of_mem_tangentAlgebra hx c.1 a m
  refine (invariant_subspace_top_or_no_rational s i).elim (fun e => c1.antisymm fun x u => A _ ne.some_mem x u (e.ge trivial)) fun z => ?_
  exfalso
  obtain ⟨p, p0, p1, p2⟩ := proj i
  have pp : p * p = p := mulVec_injective (funext fun v => by
    have := p1 _ (p2 v)
    rw [mulVec_sub, sub_eq_zero, mulVec_mulVec] at this
    exact this.symm)
  have B : ∀ y ∈ 𝒲, ∀ x ∈ 𝒲, y + p *ᵥ (x - y) ∈ 𝒲 := fun y m x u => A x u _ (by
    obtain ⟨Z, -, -, rfl⟩ := LinearGroup.DomainOrbitGeometry.exists_exp_orbit_rep (V := ⊤) (c1 m) (fun _ _ _ _ => trivial) (fun _ _ => trivial) (c1 u) trivial
    rw [LinearGroup.DomainOrbitGeometry.intertwine_exp_sub (V := ⊤) (fun _ _ => trivial) trivial (A' := ad D.L ℝ (p *ᵥ Z)) (y' := y) (fun v _ => by
      rw [p0.ad, mulVec_mulVec, mulVec_mulVec, mul_assoc, p0, ← mul_assoc, pp]) (by rw [p0.ad, mulVec_mulVec]), add_sub_cancel]
    exact exp_ad_mem_hermitianDomain _ (c1 m)) (by convert neg_mem (p2 (x - y)) using 1; abel)
  obtain ⟨δ, hδ⟩ : ∃ δ : ℕ → Fin D.n → Fin D.n → ℝ, ∀ k, of (δ k) = p * (realMatrix (g k) - 1) := ⟨_, fun _ => rfl⟩
  have d0 : ∀ k, δ k ≠ 0 := fun k e => (h k).2.1 (sub_eq_zero.1 (mulVec_injective (funext fun v => (z _ (by
    have := p2 ((realMatrix (g k) - 1) *ᵥ countable_algebraicClosure_rat v)
    rw [mulVec_mulVec, ← hδ, e, of_zero, zero_mulVec, sub_zero] at this
    rwa [← realMatrix_mulVec_cast, show realMatrix (g k - 1) = realMatrix (g k) - realMatrix 1 from Matrix.ext fun _ _ => Rat.cast_sub _ _, realMatrix_one])).trans
      (zero_mulVec v).symm)))
  obtain ⟨d, d1, φ, hPhiMono, hTendsto⟩ := (isCompact_sphere (0 : Fin D.n → Fin D.n → ℝ) 1).tendsto_subseq (x := fun k => ‖δ k‖⁻¹ • δ k)
    fun k => mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) (d0 k))
  replace t := t.comp hPhiMono.tendsto_atTop
  replace hTendsto : Tendsto (fun k => ‖δ (φ k)‖⁻¹ • (p * (realMatrix (g (φ k)) - 1))) atTop (𝓝 (of d)) :=
    Tendsto.congr (fun k => congrArg (‖δ (φ k)‖⁻¹ • ·) (hδ _)) hTendsto
  have hLimit := fun v : Vec2 D.n ℝ => ((continuous_id.matrix_mulVec (continuous_const (y := v))).tendsto (of d)).comp hTendsto
  obtain ⟨Y, hY⟩ := exists_ad_of_derivation D.mem (δ := of d) fun x => eq_sub_of_add_eq (by
    have := ((((adLinear D.L ℝ).continuous_of_finiteDimensional.tendsto _).comp (hLimit x)).mul t).add (hTendsto.const_mul (ad D.L ℝ x))
    rw [mul_one] at this
    refine tendsto_nhds_unique this ((hTendsto.mul_const _).congr fun k => ?_)
    simp only [Function.comp_apply, id, ← ad_eq_ad_linear, smul_mulVec, ad_smul, ← mulVec_mulVec, p0.ad, sub_mulVec, one_mulVec, ad_sub,
      smul_mul_assoc, mul_smul_comm, ← smul_add]
    rw [← mul_assoc (ad D.L ℝ x), p0, mul_assoc, mul_assoc, mul_assoc, ← mul_add, sub_mul, sub_mul, mul_sub (ad D.L ℝ x),
      realMatrix_mul_ad_eq_ad_mul (h _).1, one_mul, mul_one, sub_add_sub_cancel])
  have m : Y ∈ analyticTangentSpace 𝒲 := mem_tangentAlgebra_iff.2 fun F b y v => by
    rw [← hY]
    refine fderiv_eq_zero_of_constant_along_seq (b.1 y (c1 v)).differentiableAt (c := fun k => ‖δ (φ k)‖⁻¹) (d := fun k => (p * (realMatrix (g (φ k)) - 1)) *ᵥ y) ?_
      (fun k => ?_) ((hLimit y).congr fun k => smul_mulVec _ _ _)
    · simpa [Function.comp_def] using ((continuous_id.matrix_mulVec (continuous_const (y := y))).tendsto _).comp
        ((t.sub_const 1).const_mul p)
    · rw [← mulVec_mulVec, sub_mulVec, one_mulVec, b.2 _ (B y v _ ((h _).2.2 y v)), b.2 y v]
  have e : p * of d = of d := tendsto_nhds_unique (hTendsto.const_mul p) (hTendsto.congr fun k => by rw [mul_smul_comm, ← mul_assoc, pp])
  rw [hY, ← p0.ad, p1 Y m, ad_zero, ← hY] at e
  rw [show d = 0 from e.symm, mem_sphere_zero_iff_norm, norm_zero] at d1
  exact zero_ne_one d1

theorem defectIdeal (cn : ProjectiveThetaImageInvariance) (hInvClosed2 : FiniteGrowthAlgebra.invariantSubspaceClosed) (hx : HasLocalProductExpansion.HolomorphicFunctionAxioms) : LatticeIndexBound := by
  rintro D M 𝒲 τ s M0 - c ne i ⟨x, m, e⟩ o h
  obtain ⟨a, a', r, r', u, rfl⟩ := Z.Lattice5.exists_inverse_pair_moving_base m
  obtain ⟨C, -, -, b⟩ := (cn D).2.2.2.2
  have k : ∀ j : ℕ, D.EquivariantBasisChanges D (τ ^ j) ∧ realMatrix (τ ^ j) *ᵥ a *ᵥ D.y₀ = a *ᵥ D.y₀ ∧ ∀ y ∈ 𝒲, realMatrix (τ ^ j) *ᵥ y ∈ 𝒲 := fun j => by
    induction j with
    | zero => rw [pow_zero, realMatrix_one]; exact ⟨Z.logT.basisChange_one, one_mulVec _, fun y v => by rwa [one_mulVec]⟩
    | succ j ih =>
      rw [pow_succ', ratMatrixToReal_mul]
      exact ⟨Z.logT.basisChange_mul i ih.1, by rw [← mulVec_mulVec, ih.2.1]; exact e, fun y v => by
        rw [← mulVec_mulVec]; exact h ⟨_, ih.2.2 y v, rfl⟩⟩
  have u' := mul_eq_one_comm.1 u
  have hConjPow : ∀ j, (a' * realMatrix τ * a) ^ j = a' * realMatrix (τ ^ j) * a := fun j => by
    induction j with
    | zero => rw [pow_zero, pow_zero, realMatrix_one, mul_one, u']
    | succ j ih => rw [pow_succ, pow_succ, ih, ratMatrixToReal_mul, mul_assoc _ a, ← mul_assoc a, ← mul_assoc a, u, one_mul]; simp only [mul_assoc]
  have hInvMul := fun j => Z.Lattice5.familySize_mul (Z.Lattice5.familySize_mul r' (scaleFactor5.K.isGood_realMatrix_of_rational (k j).1)) r
  haveI : FirstCountableTopology (SquareMatrix D.n ℝ) := inferInstanceAs (FirstCountableTopology (Fin D.n → Fin D.n → ℝ))
  have hCompactBox : @IsCompact (SquareMatrix D.n ℝ) _ (Set.univ.pi fun _ => Set.univ.pi fun _ => closedBall (0 : ℝ) (C * (1 + ‖D.y₀‖))) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  obtain ⟨ν, hNuSpec, t⟩ := exists_pow_tendsto_one_of_compact hCompactBox (mul_nonsing_inv _ (Z.Lattice5.familySize_mul (Z.Lattice5.familySize_mul r' (scaleFactor5.K.isGood_realMatrix_of_rational i)) r).1.1) fun j => by
      have := b _ (hInvMul j)
      rw [← mulVec_mulVec, ← mulVec_mulVec, (k j).2.1, mulVec_mulVec, u', one_mulVec] at this
      rw [inv_pow', hConjPow]
      exact ⟨fun p _ q _ => mem_closedBall_zero_iff.2 (this p q).1, fun p _ q _ => mem_closedBall_zero_iff.2 (this p q).2⟩
  refine eq_domain_of_stabilizers_tendsto_one hInvClosed2 hx s M0 c ne (g := fun j => τ ^ ν j) (fun j => ⟨(k _).1.2.2, fun z => o (isOfFinOrder_iff_pow_eq_one.2
    ⟨_, hNuSpec j, z⟩), (k _).2.2⟩) ?_
  have := (t.const_mul a).mul_const a'
  rw [mul_one, u] at this
  exact this.congr fun j => by rw [hConjPow, ← mul_assoc, ← mul_assoc, u, one_mul, mul_assoc, u, mul_one]

end PureShimura2.GeometricPointStabilizers.OrbitClosuresAndStabilizers
