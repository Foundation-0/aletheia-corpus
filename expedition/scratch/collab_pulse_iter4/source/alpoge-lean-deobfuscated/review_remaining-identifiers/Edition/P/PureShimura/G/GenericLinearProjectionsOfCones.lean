/- Reading edition
Studies linear projections of a homogeneous cone, relating vanishing ideals to the cone,
proving generic projections are finite and integral, locally injective, algebraically
independent, and admit low-degree defining polynomials.
-/

import P.PureShimura.P.PolynomialFunctionsHomogeneousBases

set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms.FieldPredicate2
open MvPolynomial Matrix W W.Closure4 ModelValuationsAndHeights.A Filter Topology

variable {A κ : Type} [Fintype κ] {Y : Set A} {z : A → κ → ℂ} {σ τ : Type} {d : ℕ}
def blockProjectionMatrix (a : σ × κ → ℂ) (x : κ → ℂ) (o : σ) : ℂ := ∑ i, a (o, i) * x i
def L (a : σ × κ → ℂ) (o : σ) : MvPolynomial κ ℂ := ∑ i, C (a (o, i)) * X i
theorem linearForm_isHomogeneous_one3 (a : σ × κ → ℂ) (o : σ) : (L a o).IsHomogeneous 1 := by
  exact IsHomogeneous.sum _ _ _ fun i _ => (isHomogeneous_X _ _).C_mul _
theorem eval_linearForm2 (a : σ × κ → ℂ) (x : κ → ℂ) (o : σ) : eval x (L a o) = blockProjectionMatrix a x o := by
  simp [L, blockProjectionMatrix]
theorem eval_aeval_linearForm (a : σ × κ → ℂ) (x : κ → ℂ) (F : MvPolynomial σ ℂ) : eval x (aeval (L a) F) = eval (blockProjectionMatrix a x) F := by
  simp only [eval_aeval13, eval_linearForm2]
theorem aeval_linearForm_isHomogeneous (a : σ × κ → ℂ) {F : MvPolynomial σ ℂ} (h : F.IsHomogeneous d) : (aeval (L a) F).IsHomogeneous d := by
  exact estimates6.weightedHomogeneous_aeval (w := 1) (w' := 1) (linearForm_isHomogeneous_one3 a) h
theorem eval_projection_isWindowWeight {F : MvPolynomial σ ℂ} (h : F.IsHomogeneous d) (x : κ → ℂ) : IsPolynomialFunctionDegLe d fun a => eval (blockProjectionMatrix a x) F := by
  refine ⟨aeval (fun o => ∑ i, C (x i) * X (o, i)) F, IsHomogeneous.totalDegree_le (estimates6.weightedHomogeneous_aeval (w := 1) (w' := 1)
    (fun o => IsHomogeneous.sum _ _ _ fun i _ => (isHomogeneous_X _ _).C_mul _) h), fun a => ?_⟩
  rw [eval_aeval13]
  exact congrArg (eval · F) (funext fun o => by simp [blockProjectionMatrix, mul_comm])
theorem eval_smul_of_isHomogeneous11 {F : MvPolynomial σ ℂ} (h : F.IsHomogeneous d) (t : ℂ) (x : σ → ℂ) : eval (t • x) F = t ^ d * eval x F := by
  exact estimates6.eval_scale_homogeneous (RingHom.id ℂ) h t x
theorem blockProjection_smul (a : σ × κ → ℂ) (t : ℂ) (x : κ → ℂ) : blockProjectionMatrix a (t • x) = t • blockProjectionMatrix a x := by
  funext o
  simp [blockProjectionMatrix, Finset.mul_sum, mul_left_comm]
theorem continuous_blockProjection (a : σ × κ → ℂ) : Continuous (blockProjectionMatrix a) := by
  unfold blockProjectionMatrix; fun_prop

section
omit [Fintype κ]
theorem composeLeft {P : MvPolynomial κ ℂ} (h : toCoordinateRing4 Y 1 z P = 0) (j : ℕ) (y : A) (hy : y ∈ Y) : eval (z y) (homogeneousComponent j P) = 0 := by
  refine (cone_coeff2 Y 1 z P ⟨y, hy⟩ j).symm.trans ?_
  rw [toCoordinateRing_eq_zero_iff.1 h]; rfl
theorem closure_eq_homogeneous_vanishing : transport2 Y 1 z = {x | ∀ j (P : MvPolynomial κ ℂ), P.IsHomogeneous j → (∀ y ∈ Y, eval (z y) P = 0) → eval x P = 0} := by
  refine Set.ext fun x => ⟨fun h j P hP h0 => eval_eq_zero_on_cone_closure hP h0 h, fun h P hP => ?_⟩
  rw [← sum_homogeneousComponent P, map_sum]
  exact Finset.sum_eq_zero fun j _ => h j _ (homogeneousComponent_isHomogeneous j P) (composeLeft (cayley_eq_iff.2 hP) j)
theorem vanishes_iff_zero_on_closure {P : MvPolynomial κ ℂ} : toCoordinateRing4 Y 1 z P = 0 ↔ ∀ x ∈ transport2 Y 1 z, eval x P = 0 := by
  exact cayley_eq_iff.trans ⟨fun h x hx => hx P h, fun h x hx => h x fun P hP => hP x hx⟩
theorem smul_mem_polynomialClosure (x : κ → ℂ) (hx : x ∈ transport2 Y 1 z) (t : ℂ) : t • x ∈ transport2 Y 1 z := by
  rw [closure_eq_homogeneous_vanishing] at hx ⊢
  exact fun j P hP h0 => (estimates6.eval_scale_homogeneous (RingHom.id ℂ) hP t x).trans (mul_eq_zero_of_right _ (hx j P hP h0))
theorem isClosed_polynomialClosure : IsClosed (transport2 Y 1 z) := by
  simp only [transport2, Set.ofPred_forall]
  exact isClosed_iInter fun P => isClosed_iInter fun _ => isClosed_eq P.continuous_eval continuous_const
theorem point2 {x : κ → ℂ} (hx : x ∈ transport2 Y 1 z) : ∃ χ : CoordinateRing5 Y 1 z →+* ℂ, ∀ P, χ (toCoordinateRing4 Y 1 z P) = eval x P := by
  exact ⟨(toCoordinateRing4 Y 1 z).toRingHom.liftOfSurjective cone_hom_surjective ⟨eval x, fun P hP => vanishes_iff_zero_on_closure.1 hP x hx⟩, fun P =>
    RingHom.liftOfRightInverse_comp_apply _ _ _ _ P⟩
end

variable (Y z) in
def VanishesOnClosure (a : σ × κ → ℂ) (F : MvPolynomial σ ℂ) : Prop := ∀ x ∈ transport2 Y 1 z, eval (blockProjectionMatrix a x) F = 0
theorem image_aeval_eq_zero_iff_vanishes {a : σ × κ → ℂ} {F : MvPolynomial σ ℂ} : toCoordinateRing4 Y 1 z (aeval (L a) F) = 0 ↔ VanishesOnClosure Y z a F := by
  simp only [vanishes_iff_zero_on_closure, eval_aeval_linearForm, VanishesOnClosure]
variable (Y z) in
def someCoordinateClass (a : Option τ × κ → ℂ) (j : τ) : CoordinateRing5 Y 1 z := toCoordinateRing4 Y 1 z (L a (some j))
variable (Y z) in
def hNLeMul3 (a : Option τ × κ → ℂ) : Prop := ∀ T, approxClosure T → (∀ j, someCoordinateClass Y z a j ∈ T) → ∀ x, x ∈ T
theorem hom_aeval_firstCost_eq {x : κ → ℂ} {χ : CoordinateRing5 Y 1 z →+* ℂ} (h : ∀ P, χ (toCoordinateRing4 Y 1 z P) = eval x P) (a : Option τ × κ → ℂ) (F : MvPolynomial τ ℂ) :
    χ (aeval (someCoordinateClass Y z a) F) = eval (blockProjectionMatrix a x ∘ some) F := by
  rw [show aeval (someCoordinateClass Y z a) F = _ from (comp_aeval_apply _ (toCoordinateRing4 Y 1 z) F).symm, h, eval_aeval13]
  simp only [eval_linearForm2]
  rfl
theorem hNLeMul3.int {a : Option τ × κ → ℂ} (h : hNLeMul3 Y z a) : (aeval (someCoordinateClass Y z a) : MvPolynomial τ ℂ →ₐ[ℂ] _).toRingHom.IsIntegral := by
  let _ := (aeval (someCoordinateClass Y z a) : MvPolynomial τ ℂ →ₐ[ℂ] _).toRingHom.toAlgebra
  have : IsScalarTower ℂ (MvPolynomial τ ℂ) (CoordinateRing5 Y 1 z) := IsScalarTower.of_algebraMap_eq fun r => ((aeval _).commutes r).symm
  exact isIntegral_of_generates_closure _ h (MvPolynomial τ ℂ) fun j => ⟨X j, aeval_X _ j⟩
theorem hNLeMul3.eval2 {a : Option τ × κ → ℂ} (h : hNLeMul3 Y z a) (c : τ → ℂ) : {x ∈ transport2 Y 1 z | blockProjectionMatrix a x ∘ some = c}.Finite := by
  choose p p1 p2 using fun i => h.int (toCoordinateRing4 Y 1 z (X i))
  refine (Set.Finite.pi' fun i => Polynomial.finite_setOfPred_isRoot ((p1 i).map (eval c)).ne_zero).subset ?_
  rintro x ⟨hx, rfl⟩ i
  obtain ⟨χ, hχ⟩ := point2 hx
  have := congrArg χ (p2 i)
  rw [Polynomial.hom_eval₂, map_zero, hχ, eval_X, show χ.comp _ = eval (blockProjectionMatrix a x ∘ some) from RingHom.ext (hom_aeval_firstCost_eq hχ a)] at this
  exact (Polynomial.eval_map _ _).trans this
theorem hNLeMul3.topPath {a : Option τ × κ → ℂ} (h : hNLeMul3 Y z a) (x : κ → ℂ) (hx : x ∈ transport2 Y 1 z) (h0 : blockProjectionMatrix a x = 0) : x = 0 := by
  by_contra hn
  exact (h.eval2 0).not_infinite (Set.infinite_of_injective_forall_mem (smul_left_injective ℂ hn)
    fun t => ⟨smul_mem_polynomialClosure x hx t, by rw [blockProjection_smul, h0, smul_zero]; rfl⟩)

def replaceNoneCoord (a : Option τ × κ → ℂ) (b : κ → ℂ) : Option τ × κ → ℂ := fun p => p.1.elim (b p.2) fun j => a (some j, p.2)
omit [Fintype κ] in
theorem expandLinked_none_self (a : Option τ × κ → ℂ) : replaceNoneCoord a (fun i => a (none, i)) = a := by
  funext ⟨o, i⟩; cases o <;> rfl
theorem differentiable_expandLinked [Fintype τ] (a : Option τ × κ → ℂ) : Differentiable ℂ (replaceNoneCoord a) := by
  refine differentiable_pi.2 fun ⟨o, i⟩ => ?_
  cases o
  exacts [differentiable_apply i, differentiable_const _]
theorem noether_of_nonzero_functional [Fintype τ] [DecidableEq τ] [Nontrivial (CoordinateRing5 Y 1 z)] (ℓ : (Option τ × κ → ℂ) → ℂ) (c : Continuous ℓ) (h : ∀ a, ℓ a ≠ 0 →
    ∃ F : MvPolynomial _ ℂ, F.IsHomogeneous d ∧ eval (Pi.single none 1) F ≠ 0 ∧ VanishesOnClosure Y z a F) (a) (ha : ℓ a ≠ 0) : hNLeMul3 Y z a := by
  classical
  intro T hT hs
  have h1 : ∀ b, ℓ (replaceNoneCoord a b) ≠ 0 → toCoordinateRing4 Y 1 z (L (replaceNoneCoord a b) none) ∈ T := fun b hb => by
    obtain ⟨F, f1, f2, hFSpec⟩ := h _ hb
    refine one2 f1 _ f2 T hT (fun o => o.elim 0 (someCoordinateClass Y z a)) (fun o => by cases o; exacts [T.zero_mem, hs _]) _ ?_
    refine Eq.trans ?_ ((comp_aeval_apply _ _ F).symm.trans (image_aeval_eq_zero_iff_vanishes.2 hFSpec))
    refine congrArg (aeval · F) (funext fun o => ?_)
    cases o
    · simp
    · simp; rfl
  refine gen T fun i => ?_
  let b : κ → ℂ := fun i => a (none, i)
  have hb : ℓ (replaceNoneCoord a b) ≠ 0 := by rwa [expandLinked_none_self]
  have h2 : Continuous fun t : ℂ => ℓ (replaceNoneCoord a (b + t • Pi.single i 1)) := c.comp ((differentiable_expandLinked a).continuous.comp (by fun_prop))
  obtain ⟨t, t1, t0⟩ := (((h2.continuousAt (x := 0)).eventually_ne (y := 0) (by simpa using hb)).filter_mono
    (nhdsWithin_le_nhds (s := {0}ᶜ))).and self_mem_nhdsWithin |>.exists
  refine mem_of_smul_mem2 T t0 ?_
  convert T.sub_mem (h1 _ t1) (h1 _ hb) using 1
  rw [← map_sub, ← map_smul]
  congr 1
  simp [L, replaceNoneCoord, add_mul, Finset.sum_add_distrib, Pi.single_apply, apply_ite C, smul_eq_C_mul]

variable (Y z) in
def Loc (x₀ : κ → ℂ) (a : Option τ × κ → ℂ) : Prop := map (blockProjectionMatrix a · ∘ some) (𝓝[transport2 Y 1 z] x₀) = 𝓝 (blockProjectionMatrix a x₀ ∘ some) ∧
  ∃ Ψ : (τ → ℂ) → κ → ℂ, ∀ᶠ x in 𝓝[transport2 Y 1 z] x₀, Ψ (blockProjectionMatrix a x ∘ some) = x
theorem exists_poly_ne_zero_and_loc [Fintype τ] {Φ : (τ → ℂ) → κ → ℂ} (h1 : AnalyticAt ℂ Φ 0) (h2 : Function.Injective (fderiv ℂ Φ 0))
    (h3 : map Φ (𝓝 0) = 𝓝[transport2 Y 1 z] (Φ 0)) {p : (Option τ × κ → ℂ) → ℂ} (hp : IsPolynomialFunctionDegLe d p) {a} (ha : p a ≠ 0) :
    ∃ a, p a ≠ 0 ∧ Loc Y z (Φ 0) a := by
  classical
  have hs := h1.hasStrictFDerivAt
  generalize fderiv ℂ Φ 0 = D at h2 hs
  obtain ⟨g, hg⟩ := D.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h2)
  let M : (Option τ × κ → ℂ) → Matrix τ κ ℂ := fun a => of fun j i => a (some j, i)
  have hMContinuous : Continuous M := continuous_matrix fun j i => continuous_apply _
  obtain ⟨a, a1, a2⟩ := hp.both (y := fun q => q.1.elim 0 fun j => LinearMap.toMatrix' g j q.2) ha
    (hMContinuous.matrix_mul (continuous_const (y := LinearMap.toMatrix' D.toLinearMap))).matrix_det (by
      show (LinearMap.toMatrix' g * LinearMap.toMatrix' D.toLinearMap).det ≠ 0
      rw [← LinearMap.toMatrix'_comp, hg]
      simp)
  let S := LinearMap.toContinuousLinearMap (M a).mulVecLin
  let e := (LinearEquiv.ofInjectiveEndo (S.comp D).toLinearMap ((injective_iff_map_eq_zero _).2 fun t ht =>
    Matrix.eq_zero_of_mulVec_eq_zero a2 (by rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec]; exact ht))).toContinuousLinearEquiv
  have h4 : HasStrictFDerivAt (fun t => S (Φ t)) (e : (τ → ℂ) →L[ℂ] τ → ℂ) 0 := S.hasStrictFDerivAt.comp 0 hs
  refine ⟨a, a1, ?_, Φ ∘ h4.localInverse _ _ _, ?_⟩
  · rw [← h3]
    exact h4.map_nhds_eq_of_equiv
  · rw [← h3, eventually_map]
    exact h4.eventually_left_inverse.mono fun t ht => congrArg Φ ht
theorem Loc.frequently_eval_ne_zero3 [Fintype τ] {x₀ : κ → ℂ} {a : Option τ × κ → ℂ} (h : Loc Y z x₀ a) (F : MvPolynomial τ ℂ) (hFirstFamily : F ≠ 0) :
    ∃ᶠ x in 𝓝[transport2 Y 1 z] x₀, eval (blockProjectionMatrix a x ∘ some) F ≠ 0 := by
  obtain ⟨h1, c, hc⟩ := eval_poly_degree_and_nonvanishing F hFirstFamily
  have := h1.frequently_ne_zero_of_ne_zero hc (blockProjectionMatrix a x₀ ∘ some)
  rw [← h.1] at this
  exact this
theorem Loc.indicator2 [Fintype τ] {x₀ : κ → ℂ} {a : Option τ × κ → ℂ} (h : Loc Y z x₀ a) : AlgebraicIndependent ℂ (someCoordinateClass Y z a) := by
  refine algebraicIndependent_iff.2 fun F hF => by_contra fun hFirstFamily => ?_
  obtain ⟨x, x1, hx⟩ := ((h.frequently_eval_ne_zero3 F hFirstFamily).and_eventually self_mem_nhdsWithin).exists
  obtain ⟨χ, hχ⟩ := point2 hx
  exact x1 (by rw [← hom_aeval_firstCost_eq hχ, hF, map_zero])

theorem weights_one_eq_one : (optionWeights 1 : Option τ → ℕ) = 1 := by
  funext o; cases o <;> rfl
theorem exists_homogeneous_relation_pderiv_ne_zero {e Δ : ℕ} [IsDomain (CoordinateRing5 Y 1 z)] (hd : DegreeBound4 Y 1 z e Δ) {x₀ : κ → ℂ} {a : Option (Fin (e + 1)) × κ → ℂ}
    (nn : hNLeMul3 Y z a) (h : Loc Y z x₀ a) (hu : ∀ x ∈ transport2 Y 1 z, blockProjectionMatrix a x = blockProjectionMatrix a x₀ → x = x₀) : ∃ n ≤ Δ * (e + 1) ^ e,
      ∃ H : MvPolynomial _ ℂ, H.IsHomogeneous n ∧ VanishesOnClosure Y z a H ∧ eval (blockProjectionMatrix a x₀) (pderiv none H) ≠ 0 := by
  obtain ⟨-, n, n1, H, hHProperties, hHDivisibility⟩ := squareZeroMap hd _ h.indicator2 1 (L a) (fun o => by rw [weights_one_eq_one]; exact linearForm_isHomogeneous_one3 a o) nn
  have hHEvalZero := image_aeval_eq_zero_iff_vanishes.1 ((hHDivisibility H).2 dvd_rfl)
  refine ⟨n, n1, H, by simpa only [weights_one_eq_one, mul_one, IsHomogeneous] using hHProperties.hom, hHEvalZero, fun h0 => ?_⟩
  have hPartialEvalNeZero : toCoordinateRing4 Y 1 z (aeval (L a) (pderiv none H)) ≠ 0 := fun e0 => by
    have h1 := map_dvd (optionEquivLeft ℂ _) ((hHDivisibility _).1 e0)
    have h2 := (hHProperties.deg ▸ hHProperties.pos).ne'
    rw [optionEquivLeft_pderiv_none5] at h1
    exact h2 (Polynomial.derivative_eq_zero.1
      (Polynomial.eq_zero_of_dvd_of_natDegree_lt h1 (Polynomial.natDegree_derivative_lt h2)))
  obtain ⟨F, hFirstFamily, b, hb⟩ : ∃ F ≠ 0, toCoordinateRing4 Y 1 z (aeval (L a) (pderiv none H)) ∣ aeval (someCoordinateClass Y z a) F := by
    let _ := (aeval (someCoordinateClass Y z a) : MvPolynomial _ ℂ →ₐ[ℂ] _).toRingHom.toAlgebra
    exact (IsIntegral.isAlgebraic (nn.int _)).exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero hPartialEvalNeZero)
  obtain ⟨Ψ, hΨ⟩ := h.2
  obtain ⟨η, n0, hη⟩ := sector_and_auxiliary_inputs isClosed_polynomialClosure smul_mem_polynomialClosure (blockProjectionMatrix a) (continuous_blockProjection a) (blockProjection_smul a) nn.topPath hu hΨ
  have c1 : ∀ᶠ x in 𝓝 x₀, dist (blockProjectionMatrix a x) (blockProjectionMatrix a x₀) < η / 2 := Metric.tendsto_nhds.1 (continuous_blockProjection a).continuousAt _ (half_pos n0)
  have c2 : ∀ᶠ x in 𝓝 x₀, dist (eval (blockProjectionMatrix a x) (pderiv none H)) (eval (blockProjectionMatrix a x₀) (pderiv none H)) < (η / 2) ^ (n - 1) :=
    Metric.tendsto_nhds.1 ((continuous_eval _).comp (continuous_blockProjection a)).continuousAt _ (by positivity)
  obtain ⟨x, x1, hx, hXLocal, hDegreeLt⟩ := ((h.frequently_eval_ne_zero3 F hFirstFamily).and_eventually (Eventually.and self_mem_nhdsWithin
    ((c1.and c2).filter_mono nhdsWithin_le_nhds))).exists
  obtain ⟨χ, hχ⟩ := point2 hx
  rw [← hom_aeval_firstCost_eq hχ, hb, map_mul, hχ, eval_aeval_linearForm, ← exists_coordinate_polynomial, toFamily_pderiv_none] at x1
  rw [h0, dist_zero_right, ← exists_coordinate_polynomial, toFamily_pderiv_none] at hDegreeLt
  refine absurd (pow_le_norm_derivative_eval_of_sep _ (hHProperties.mon.map _) _ ((exists_coordinate_polynomial H _).trans (hHEvalZero x hx)) (left_ne_zero_of_mul x1) (η / 2) (half_pos n0).le
    fun r r1 r2 => not_lt.1 fun hStrictLt => r2 ?_) (by rw [hHProperties.mon.natDegree_map, hHProperties.deg]; exact hDegreeLt.not_ge)
  obtain ⟨v, hVSpec, v1⟩ := up (L a) (fun T hT hs => nn T hT fun j => hs _) (fun o => o.elim r (blockProjectionMatrix a x ∘ some)) fun F hF => by
    obtain ⟨c, rfl⟩ := (hHDivisibility F).1 hF
    rw [map_mul, ← exists_coordinate_polynomial]
    exact mul_eq_zero_of_left r1 _
  simp only [eval_linearForm2] at v1
  have v2 : dist (blockProjectionMatrix a v) (blockProjectionMatrix a x) < η / 2 := (dist_pi_lt_iff (half_pos n0)).2 fun o => by
    rw [v1]
    cases o
    · rw [dist_comm, dist_eq_norm]; exact hStrictLt
    · simpa using n0
  have v3 : Ψ (blockProjectionMatrix a v ∘ some) = v := hη v hVSpec (by linarith [dist_triangle (blockProjectionMatrix a v) (blockProjectionMatrix a x) (blockProjectionMatrix a x₀)])
  have hPsiEqX : Ψ (blockProjectionMatrix a x ∘ some) = x := hη x hx (by linarith)
  rw [show blockProjectionMatrix a v ∘ some = blockProjectionMatrix a x ∘ some from funext fun j => v1 (some j), hPsiEqX] at v3
  rw [v3]
  exact (v1 none).symm

end PureShimura2.SubdataAndModularForms.FieldPredicate2
