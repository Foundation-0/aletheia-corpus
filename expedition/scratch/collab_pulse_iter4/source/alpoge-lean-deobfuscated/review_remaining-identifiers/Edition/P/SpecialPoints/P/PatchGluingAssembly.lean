/- Reading edition
Collects iterated exponential numerics and combines translation, chart and approximation
hypotheses to prove the patch gluing property at an arbitrary point by reducing it to the
base point.
-/

import P.SpecialPoints.I.InvolutionFixedSplittingBounds

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.TorusRealizesGoodSet
open Matrix Complex Metric MeasureTheory PureShimura2 PureShimura2.HolomorphicDomainCharts Filter
open W (FrameworkConditions IsTrivialOn approxClosure norm2)
open SubdataAndModularForms (hPolar domainSeparation realScaledPeriod HasPairedFlagTransfer ModelDimensionFormula QuadraticFieldExtensionBound step2 liftStatement hasGraphSizeBound isInvariantGroupMeasure)
open EntrywiseAnalyticAt (blockMinGram ProjectiveThetaImageInvariance hasFamilySizeWithAdvice domainActionMatrix)
open EntrywiseAnalyticAt.P (channelSide rebased_domain_eq)
open ModularFunctionBounds.Std (domainPairMatrix_automorphism_invariant StdModularFamily archimedeanSum isHolomorphic_mul_pow)
open Real (exp_pos exp_le_exp)

theorem le_exp (x : ℝ) : x ≤ x.exp := by linarith [Real.add_one_le_exp x]
theorem pow_sixteen_le_exp {x : ℝ} (h : 2 ^ 49 ≤ x) : x ^ 16 ≤ x.exp := le_trans (by
  rw [le_div_iff₀ (by positivity), pow_succ x 16]
  exact mul_le_mul_of_nonneg_left (le_trans (by norm_num [Nat.factorial]) h) (by positivity))
    (Real.pow_div_factorial_le_exp x (by linarith) 17)
theorem lower_bounds_for_second_tower {R : ℕ} (h : 8192 ≤ R) : (2 + 2 * R : ℝ) ^ (R + 5) ≤ X 2 R ∧ 2 ^ 49 ≤ X 2 R ∧ R ≤ X 2 R := by
  have r : (8192 : ℝ) ≤ R := by exact_mod_cast h
  have a := Real.pow_div_factorial_le_exp (R : ℝ) (by linarith) 3
  rw [show ((Nat.factorial 3 : ℕ) : ℝ) = 6 by norm_num [Nat.factorial]] at a
  have b : (R + 5 : ℝ) * R ≤ Real.exp R := by nlinarith [mul_le_mul_of_nonneg_right r (sq_nonneg (R : ℝ))]
  have c : (2 + 2 * R : ℝ) ^ (R + 5) ≤ X 2 R := (pow_le_pow_left₀ (by positivity) (le_trans (by nlinarith) b) _).trans (by
    rw [← Real.exp_nat_mul]; exact exp_le_exp.2 (by exact_mod_cast b))
  exact ⟨c, le_trans ((pow_le_pow_left₀ two_pos.le (by linarith) _).trans (pow_le_pow_right₀ (by linarith) (by omega))) c,
    (le_exp _).trans (le_exp _)⟩
theorem exists_parameters_of_exp_bound {C B : ℝ} {e n k : ℕ} (h : 2 ^ 49 ≤ C) (he : e ≤ C) (hn : n ≤ C) (hk : C.exp.exp.exp ≤ k)
    (hB : B = C * (3 * C * C.exp) * (C ^ 4 * 2)) : ∃ σ δ τ V : ℝ, 0 < σ ∧ δ = C ^ 8 * σ * B ∧ C ^ 9 * δ < 1 ∧ 0 < τ ∧ B * τ ≤ σ ^ 2 ∧
      (C * (C * (B + 2 * C)) ^ 2).exp ≤ V ∧ k * τ ^ 2 = 1 ∧ C.exp * (2 * V * C * δ) + (1 + 3 ^ (e * 2 + 1)) *
        ((8 + 8 * (4 * (n + 1) * C ^ 9) ^ (n ^ 2 + 1)) * (2 * (C ^ 9 * δ))) * V ≤ 1 / 12 := by
  have C1 : 64 ≤ C := by linarith
  have C0 : 0 < C := by linarith
  have a : ∀ i ≤ 15, 64 * C ^ i ≤ C.exp := fun i l => (mul_le_mul_of_nonneg_right C1 (by positivity)).trans
    (((pow_succ' C i).ge.trans (pow_le_pow_right₀ (by linarith) (by omega))).trans (pow_sixteen_le_exp h))
  have a0 := a 0 (by omega)
  have a1 := a 1 (by omega)
  have b := pow_sixteen_le_exp (h.trans (le_exp C))
  have hExpPowLeDoubleExp : C.exp ^ (n ^ 2 + 1) ≤ C.exp.exp := by
    rw [← Real.exp_nat_mul]
    refine exp_le_exp.2 ?_
    push_cast
    linarith [a 3 (by omega), mul_le_mul_of_nonneg_right (pow_le_pow_left₀ n.cast_nonneg hn 2) C0.le]
  have hThreePowLeDoubleExp : 3 ^ (e * 2 + 1) ≤ C.exp.exp := (pow_le_pow_left₀ three_pos.le (show 3 ≤ Real.exp 2 by
    linarith [Real.add_one_le_exp 2]) _).trans (by rw [← Real.exp_nat_mul]; exact exp_le_exp.2 (by push_cast; linarith))
  generalize C.exp = E at *
  have hKPow : 64 ≤ E := by linarith
  have hPos44 : 0 < E := by linarith
  have hExpLeExpCube := exp_le_exp.2 (le_self_pow₀ (show 1 ≤ E by linarith) three_ne_zero)
  have hN := ((pow_le_pow_left₀ (by positivity) (show 4 * (n + 1) * C ^ 9 ≤ E by
    linarith [a 9 (by omega), a 10 (by omega), mul_le_mul_of_nonneg_right hn (pow_pos C0 9).le]) _).trans hExpPowLeDoubleExp).trans hExpLeExpCube
  have hScaledPowerNonneg : 0 ≤ (4 * (n + 1) * C ^ 9) ^ (n ^ 2 + 1) := by positivity
  have hV : (C * (C * (B + 2 * C)) ^ 2).exp ≤ (E ^ 3).exp := exp_le_exp.2 (le_trans (b := C * (C * (8 * (C ^ 6 * E))) ^ 2) (by
    gcongr
    · rw [hB]; positivity
    · linarith [mul_le_mul (le_self_pow₀ (show 1 ≤ C by linarith) (show 6 ≠ 0 by omega)) (show 1 ≤ E by linarith) zero_le_one (by positivity)])
      (by linarith [mul_le_mul_of_nonneg_right (a 15 le_rfl) (sq_nonneg E)]))
  have hExpCubePowLeK : (E ^ 3).exp ^ 34 ≤ k := le_trans (by
    rw [← Real.exp_nat_mul]
    exact exp_le_exp.2 (le_trans ((mul_le_mul_of_nonneg_right (by push_cast; linarith) (by positivity)).trans ((pow_succ' E 3).ge.trans
      (pow_le_pow_right₀ (by linarith) (by omega)))) b)) hk
  have hBPos : 0 < B := by rw [hB]; positivity
  have hBLeExpCube : B ≤ (E ^ 3).exp := le_trans (b := E ^ 2) (by linarith [mul_le_mul_of_nonneg_right (a 6 (by omega)) hPos44.le])
    (((pow_le_pow_right₀ (by linarith) (by omega)).trans b).trans hExpLeExpCube)
  have hExpBound := (le_exp E).trans hExpLeExpCube
  replace hThreePowLeDoubleExp := hThreePowLeDoubleExp.trans hExpLeExpCube
  replace a : ∀ i ≤ 15, C ^ i ≤ (E ^ 3).exp := fun i l => by linarith [a i l, pow_pos C0 i]
  clear hExpPowLeDoubleExp hExpLeExpCube hk b hB
  generalize (E ^ 3).exp = V, (4 * (n + 1) * C ^ 9) ^ (n ^ 2 + 1) = N at *
  have hFourLeV : 4 ≤ V := by linarith
  have hVPos : 0 < V := by linarith
  have hKCastPos : (0 : ℝ) < k := (pow_pos hVPos _).trans_le hExpCubePowLeK
  obtain ⟨σ, s0, s1⟩ : ∃ σ > 0, V ^ 10 * σ = 1 * V ^ 2 := ⟨(V ^ 8)⁻¹, by positivity, by field_simp⟩
  replace s1 : V ^ 8 * σ = 1 := mul_right_cancel₀ (pow_pos hVPos 2).ne' (by linarith)
  obtain ⟨τ, t0, t1⟩ : ∃ τ > 0, (k : ℝ) * τ ^ 2 = 1 :=
    ⟨(√k)⁻¹, by positivity, by rw [inv_pow, Real.sq_sqrt hKCastPos.le, mul_inv_cancel₀ hKCastPos.ne']⟩
  have t2 : V ^ 17 * τ ≤ 1 := (abs_le_of_sq_le_sq' (by linarith [mul_le_mul_of_nonneg_right hExpCubePowLeK (sq_nonneg τ)]) zero_le_one).2
  have d1 : C ^ 8 * σ * B ≤ V * σ * V := by gcongr; exact a 8 (by omega)
  have d0 : 0 < C ^ 8 * σ * B := by positivity
  refine ⟨σ, _, τ, V, s0, rfl, ?_, t0, le_of_mul_le_mul_left (a := V ^ 16) ?_ (by positivity), hV, t1, ?_⟩
  · linarith [mul_le_mul (a 9 (by omega)) d1 d0.le hVPos.le, scale2 hFourLeV s0.le (show 3 < 8 by omega)]
  · linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hBLeExpCube t0.le) (pow_pos hVPos 16).le, congrArg (· ^ 2) s1]
  refine le_trans (b := V * (2 * V * V * (V * σ * V)) + (V + V) * ((8 * V + 8 * V) * (2 * (V * (V * σ * V)))) * V) (by
    have := a 9 (by omega)
    gcongr <;> linarith) ?_
  linarith [scale2 hFourLeV s0.le (show 5 < 6 by omega), mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (hKPow.trans hExpBound) 2)
    (show 0 ≤ V ^ 6 * σ by positivity)]

variable {D : Datum2} {gp : QuadraticFieldExtensionBound} {c k R : ℕ} {η : ℝ} {t : Fin 2 → SquareMatrix D.n ℝ}
theorem patchGluing_of_basepoint (cn : ProjectiveThetaImageInvariance) (tr : HasPairedFlagTransfer) (gp : QuadraticFieldExtensionBound) {y : Vec2 D.n ℝ} (hy : y ∈ D.X) (H : archimedeanSum c η (channelSide hy) y t) : archimedeanSum c η D y t :=
    fun k hWeight15 Γ Ω ι _ s l f w => by
  have hChannelDataEq := rebased_domain_eq hy
  have hFrameworkEq : FrameworkConditions (channelSide hy) = FrameworkConditions D := by unfold FrameworkConditions hasFamilySizeWithAdvice; rw [hChannelDataEq]; rfl
  have hTrivialOnEq : IsTrivialOn (channelSide hy) = IsTrivialOn D := by unfold IsTrivialOn; rw [hChannelDataEq]
  have hApproxClosureEq : approxClosure (channelSide hy) = approxClosure D := by unfold approxClosure; rw [hChannelDataEq]; rfl
  obtain ⟨-, -, -, hTransferData, j, hJCondition, hJRelation, hJTransform, hTransferBounds⟩ := tr (channelSide hy) D (1 : SquareMatrix D.n ℝ)
    ⟨rank_one.trans (Fintype.card_fin _), rfl, fun x => by simp, (one_mulVec y).symm ▸ hy⟩
  simp only [one_mulVec, hChannelDataEq] at hTransferData hJTransform hTransferBounds
  have hJNeZero : ∀ x ∈ D.X, j x ≠ 0 := fun x m z => by
    obtain ⟨_, _, b, -⟩ := (cn (channelSide hy)).2.2.2.2
    exact (b x (hChannelDataEq.ge m)).1.ne (by rw [← (hJTransform x m).1, z]; simp)
  have hNormFromZeroEq : ∀ (F F₁ : Vec2 D.n ℝ → ℂ), ∀ x ∈ D.X, F x = F₁ x * j x ^ k → norm2 D k F x = norm2 (channelSide hy) k F₁ x := fun F F₁ x m e => by
    rw [norm2, norm2, e, ← (hJTransform x m).1, mul_pow, pow_right_comm, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), norm_mul,
      norm_pow, mul_assoc]
  have hCancelJPow : ∀ a, ∀ x ∈ D.X, f a x = f a x * (j x)⁻¹ ^ k * j x ^ k := fun a x m => by
    rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ (hJNeZero x m), one_pow, mul_one]
  have hGroupAction := fun γ m => ((gp D).2.2.1 _ (w.grp γ m).1).1
  have hJCocycle : ∀ γ ∈ Γ, ∀ x ∈ D.X, D.idx5 (domainActionMatrix D γ) x * j x = j (act2 γ x) * (channelSide hy).idx5 (domainActionMatrix D γ) x := fun γ m =>
    (hTransferBounds (L.hgZero2 ℝ γ) (L.hgZero2 ℝ γ) ((mul_one _).trans (one_mul _).symm)).2.2 (hGroupAction γ m)
  obtain ⟨u, u1, hLeMul3, hUProperty⟩ := H k hWeight15 Γ Ω ι s l (fun a x => f a x * (j x)⁻¹ ^ k) ⟨by rw [hTrivialOnEq, hFrameworkEq]; exact w.cls, by rw [hFrameworkEq]; exact w.den,
    by rw [hTrivialOnEq, hFrameworkEq, hApproxClosureEq]; exact fun h m o a p x q r => (w.rational_point_approximation_holds h m o a p x q r).imp fun _ b => ⟨b.1, congrArg (· * _) b.2.1, b.2.2⟩,
    by rw [hFrameworkEq, hChannelDataEq]; exact w.grp, by rw [hApproxClosureEq]; exact w.fin, by
      rw [hTrivialOnEq]
      refine fun γ a => ⟨(w.eqv γ a).1, (w.eqv γ a).2.1, fun x m => mul_right_cancel₀ (pow_ne_zero k (hJNeZero (act2 γ.1 x)
        ((hGroupAction _ γ.2).2 x m.1))) ((hCancelJPow _ _ ((hGroupAction _ γ.2).2 x m.1)).symm.trans (((w.eqv γ a).2.2 x m).trans ?_))⟩
      rw [mul_right_comm, ← mul_pow, mul_comm _ (j _), show domainActionMatrix (channelSide hy) γ.1 = domainActionMatrix D γ.1 from rfl, ← hJCocycle _ γ.2 x m.1, mul_pow, mul_assoc,
        mul_comm (j x ^ k), ← hCancelJPow a x m.1],
    by rw [hTrivialOnEq]; exact fun a => ⟨isHolomorphic_mul_pow ((hTransferData _).1 (w.rowSchedule a).1) hJRelation.1 k, fun x m => (hNormFromZeroEq _ _ x m.1 (hCancelJPow a x m.1)).ge.trans ((w.rowSchedule a).2 x m)⟩⟩
  rw [hChannelDataEq] at hLeMul3
  rw [hTrivialOnEq, hApproxClosureEq] at hUProperty
  refine ⟨fun x => u x * j x ^ k, (hTransferData _).2 (isHolomorphic_mul_pow u1 hJCondition.1 k), fun x m => ⟨(hNormFromZeroEq _ _ x m rfl).trans_le (hLeMul3 x m).1, fun γ n => ?_⟩,
    fun a x m o => (hNormFromZeroEq _ _ x m.1 ?_).trans_le (hUProperty a x m o)⟩
  · beta_reduce
    rw [(hLeMul3 x m).2 γ n, mul_right_comm, ← mul_pow, mul_comm _ (j _), show domainActionMatrix (channelSide hy) γ = domainActionMatrix D γ from rfl, ← hJCocycle γ n x m]
    ring
  · simp only [Pi.sub_apply, sub_mul, ← hCancelJPow a x m.1]

variable {e : ℕ} {d : Fin 2 → ℕ} {S : SubFamily (integralSubmonoid gp D) D.X e d} {μ : Vec2 D.n ℂ →L[ℂ] (Fin e → ℂ)} {τ : ℝ} (hy : S.y = hyPos D)
  (hq : ∀ x z, S.q x z = √(domainSeparation D x z)) (t2 : k * τ ^ 2 = 1)
include hy hq t2
theorem transfer_to_seminorm_framework {ν : Seminorm ℝ (Vec2 D.n ℝ)} (hν : ∀ v, ν v ^ 2 = hPolar D D.y₀ v) (h : step2 D t)
    (hN : ∀ r u, u ∈ S.N r ↔ ∀ v, ν ((u.1 - 1) *ᵥ v) ≤ r * ν v) (hΛ : ∀ i x, x ∈ S.Λ i ↔ x.1 ∈ IsTrivialOn D (t i))
    (hl : ∀ f, D.IsHolomorphicAtIdentity f → S.IsHolomorphicOnCharts fun x => f x) {r : ℝ} (hrNonneg2 : 0 ≤ r) (r1 : 2 * r ≤ 1) (r2 : (4 * r) ^ 2 ≤ η) (c1 : (1 : ℝ) ≤ c)
    {Γ : Subgroup (IntGL D.n)} {Ω} {ι : Type} [MulAction Γ ι] {s l} {f : ι → _} (w : StdModularFamily c η D D.y₀ t k Γ Ω s l f) :
    S.CompatibleFamily {x | x.1 ∈ Ω} r (τ ^ 2) s (fun a => {x | x.1 ∈ IsTrivialOn D (l a)}) (fun a g => l a * g.1 = g.1 * t (s a)) fun a x => f a x := by
  have hSmulY : ∀ g : integralSubmonoid gp D, (g • S.y).1 = g.1 *ᵥ D.y₀ := fun g => by rw [hy]; rfl
  have n0 := apply_nonneg ν
  refine ⟨fun a g hg x => (smul_up_eq_self g hg x).trans (hΛ _ _).symm,
    fun a x hx => let ⟨h, m, e, c⟩ := w.cls a x hx; ⟨⟨h, m⟩, Subtype.ext ((hSmulY _).trans e), c⟩, fun g hh i => ?_,
    fun g hh a b hAMem hbStep u hu v hWitness fa fb x hx q => ?_, fun a => hl _ (w.rowSchedule a).1⟩
  · obtain ⟨a, rfl, α, m, hAlphaCondition, hQProp3⟩ := w.den g.1 g.2 (hSmulY g ▸ hh) i
    obtain ⟨u, rfl⟩ : ∃ u : integralSubmonoid gp D, α = g.1 * u.1 := ⟨g⁻¹ * ⟨α, m⟩, congrArg Subtype.val (mul_inv_cancel_left g ⟨α, m⟩).symm⟩
    refine ⟨a, rfl, u, (hN _ _).2 fun v => (abs_le_of_sq_le_sq' ?_ (mul_nonneg (sq_nonneg τ) (n0 v))).2, hAlphaCondition⟩
    have := mul_le_mul_of_nonneg_left (hQProp3 v) (sq_nonneg (τ ^ 2))
    rw [← mul_sub_one, ← mulVec_mulVec, domainPairMatrix_automorphism_invariant (hZero5 g).1, ← hν, ← hν] at this
    linarith [le_mul_of_one_le_left (sq_nonneg (ν ((u.1 - 1) *ᵥ v))) c1, congrArg (· ^ 2 * (c * ν ((u.1 - 1) *ᵥ v) ^ 2)) t2]
  have n : ∀ i a, s a = i → ∀ u ∈ S.N r, l a * (g * u).1 = (g * u).1 * t (s a) → ∀ v,
      hPolar D (g.1 *ᵥ D.y₀) ((l a * g.1 - g.1 * t i) *ᵥ v) ≤ η * hPolar D D.y₀ v := fun i a e u hu fa v => by
    subst e
    obtain ⟨z, rfl⟩ : ∃ z, v = u.1 *ᵥ z := ⟨u.1⁻¹ *ᵥ v, by rw [mulVec_mulVec, mul_nonsing_inv _ (hZero5 u).1.1, one_mulVec]⟩
    have is : ∀ v, ν (t (s a) *ᵥ v) = ν v := fun v => (sq_eq_sq₀ (n0 _) (n0 _)).1 (by
      rw [hν, hν, ← domainPairMatrix_automorphism_invariant (h.1 (s a)).1.1 D.y₀ v, (h.1 _).2.2.1])
    have k1_2 := (hN _ _).1 hu z
    have k2 := (hN _ _).1 hu (t (s a) *ᵥ z)
    have hLower8 := map_sub_le_add ν ((u.1 - 1) *ᵥ t (s a) *ᵥ z) (t (s a) *ᵥ (u.1 - 1) *ᵥ z)
    have hPowEq19 := map_sub_le_add ν (u.1 *ᵥ z) ((u.1 - 1) *ᵥ z)
    rw [is] at k2 hLower8
    rw [← sub_mulVec, sub_sub_cancel, one_mulVec] at hPowEq19
    rw [mulVec_mulVec, show (l a * g.1 - g.1 * t (s a)) * u.1 = g.1 * ((u.1 - 1) * t (s a) - t (s a) * (u.1 - 1)) by
      rw [Submonoid.coe_mul] at fa; rw [sub_mul, mul_assoc, fa]; noncomm_ring, ← mulVec_mulVec, domainPairMatrix_automorphism_invariant (hZero5 g).1, sub_mulVec,
      ← mulVec_mulVec, ← mulVec_mulVec, ← hν, ← hν]
    have hNuLeTwice : ν z ≤ 2 * ν (u.1 *ᵥ z) := by linarith [mul_le_mul_of_nonneg_right r1 (n0 z)]
    exact (pow_le_pow_left₀ (n0 _) (show _ ≤ 4 * r * ν (u.1 *ᵥ z) by linarith [mul_le_mul_of_nonneg_left hNuLeTwice hrNonneg2]) 2).trans
      ((mul_pow _ _ _).trans_le (mul_le_mul_of_nonneg_right r2 (sq_nonneg _)))
  rw [hq, hSmulY] at q
  obtain ⟨z, hZMem, hZCondition, hZEstimate, hZRelation⟩ := w.rational_point_approximation_holds g.1 g.2 (hSmulY g ▸ hh) ![a, b] (Fin.forall_fin_two.2 ⟨⟨hAMem, n 0 a hAMem u hu fa⟩, hbStep, n 1 b hbStep v hWitness fb⟩)
    x.1 (Fin.forall_fin_two.2 hx) ⟨x.2, (Real.sqrt_le_iff.1 (q.trans (by linarith))).2⟩
  rw [one_div, inv_eq_of_mul_eq_one_right t2] at hZRelation
  exact ⟨⟨z, hZEstimate⟩, ⟨hZMem 0, hZMem 1⟩, by rw [hq]; exact Real.sqrt_le_iff.2 ⟨sq_nonneg τ, hZRelation⟩, hZCondition⟩
theorem consequence_of_common_and_shared (cn : ProjectiveThetaImageInvariance) (height_bound_of_offdiag : FunctionalTranscendence.PeriodCoordinateTopology) (hkLe3 : ModelDimensionFormula) (ha : liftStatement) (ke : TwistedTorsionFiberOfHeightBounds) (hNormHeight2 : SourceSlot R D.n) (hk : X 2 R ≤ k)
    (hA : ∀ x, S.A x = μ (D.co D.y₀ x)) (J : S.FiniteCoords (fun g x => realScaledPeriod D g x) fun x => blockMinGram D x) (t0 : 0 < τ) {B : ℝ} (hBOne : 1 ≤ B)
    (t1 : S.c * (B * τ) ≤ 1) {Φ : hasGraphSizeBound D.n → ℂ} (m : Measurable Φ) (b : ∀ g, ‖Φ g‖ ≤ 1) : ∃ U, D.IsHolomorphicAtIdentity U ∧ ∀ h : integralSubmonoid gp D,
      ‖U (h • S.y).1 / realScaledPeriod D h S.y ^ k‖ ≤ X 2 R ∧ ((∀ g, Φ (h * g).1 = Φ g.1) → ∀ x : D.X, U (h • x).1 = realScaledPeriod D h x ^ k * U x) ∧
      ∀ ψ δ, DifferentiableOn ℂ ψ (ball 0 (3 * (S.c * (B * τ)))) → (∀ g : integralSubmonoid gp D, S.q S.y (g • S.y) < B * τ →
        ‖Φ (h * g).1 * realScaledPeriod D g S.y ^ k - ψ (S.A (g • S.y))‖ ≤ δ) →
        ‖U (h • S.y).1 / realScaledPeriod D h S.y ^ k - ψ 0‖ ≤ δ + X 2 R / B ^ 2 * (1 + ‖ψ 0‖) := by
  obtain ⟨ch, -⟩ := height_bound_of_offdiag D
  obtain ⟨ν, hν⟩ := ha gp D
  obtain ⟨k1_2, k2, hLower8, hPowEq19⟩ := ke D ν R hν hNormHeight2 k hk
  replace hPowEq19 := hPowEq19 _ (one_le_pow₀ hBOne (n := 2))
  let _ : MeasurableSpace (integralSubmonoid gp D) := borel _
  have : BorelSpace (integralSubmonoid gp D) := ⟨rfl⟩
  obtain ⟨ν, _, em, rfl⟩ := exists_haar (gp := gp) hν
  have c0 := S.coe_coeff_ne_zero
  have hBPos := one_pos.trans_le hBOne
  have hYVal : S.y.1 = D.y₀ := congrArg _ hy
  clear hν
  rw [em.integrable_map_iff] at k1_2
  simp only [em.setIntegral_map, em.integral_map] at k2 hLower8 hPowEq19
  rw [← hYVal] at k1_2 k2 hLower8 hPowEq19
  obtain ⟨u, u1, hLeMul3⟩ := J.proj (intStep cn hkLe3 J hYVal) (measurable_action em) (continuous_smul_coord hA) (hBij cn hq) (liftArgumentPerm hkLe3 hA hYVal) (k := k) (μ := ν)
    (Φ := fun g => Φ g.1) (measurableSet_Iio (a := B * τ)) (by positivity) t1
    (fun s h _ => mul_lt_mul_of_pos_left h c0) (mul_pos hBPos t0) k1_2 k2 hLower8 (le_trans (setIntegral_mono_set k1_2.integrableOn
      (Eventually.of_forall fun _ => Real.sqrt_nonneg _) (HasSubset.Subset.eventuallyLE fun g hg => le_of_not_gt fun o =>
        hg ((hq _ _).trans_lt ((sq_le_mul_self t2 t0 hBPos).2 o)))) hPowEq19) (m.comp em.measurable) fun _ => b _
  have ex := Subtype.val_injective.extend_apply u 0
  generalize Function.extend Subtype.val u 0 = U at ex
  refine ⟨U, (EntrywiseAnalyticAt.P.holomorphic_iff_chart ch).2 fun v hWitness => ?_, by simp only [ex]; exact hLeMul3⟩
  obtain ⟨r, hrNonneg2, r1, K, K1, K2, hKProperty⟩ := EntrywiseAnalyticAt.P.controlled_approx_of_same_point ch hWitness
  obtain ⟨T, hT⟩ := K2.bddAbove_image (f := fun x => √(domainSeparation D S.y x)) ((continuous_sub_right _).dotProduct
    (continuous_const.matrix_mulVec (continuous_sub_right _))).sqrt.continuousOn
  have : ∀ a, ∃ x : D.X, a ∈ ball v r → x.1 = ch.pt a := fun a => by
    by_cases ha : a ∈ ball v r
    exacts [⟨⟨_, K1 (hKProperty ha)⟩, fun _ => rfl⟩, ⟨hyPos D, fun n => (ha n).elim⟩]
  choose p hp using this
  exact ((u1 _ p v r T hrNonneg2 (fun g => (((EntrywiseAnalyticAt.P.holomorphic_iff_chart ch).1 (EntrywiseAnalyticAt.P.matrixPointMap_mem_polyGrowth cn (g.1.map ofReal)).1).mono r1).congr fun a ha =>
    congrArg (realScaledPeriod D g) (hp a ha)) fun a ha => by rw [hq, hp a ha]; exact hT ⟨_, hKProperty ha, rfl⟩).congr_of_eventuallyEq
    (mem_of_superset (ball_mem_nhds v hrNonneg2) fun a ha => (congrArg U (hp a ha).symm).trans (ex _))).differentiableWithinAt

omit hy hq t2
theorem basepoint_bound_of_transfer_hypotheses (cn : ProjectiveThetaImageInvariance) (height_bound_of_offdiag : FunctionalTranscendence.PeriodCoordinateTopology) (tr : HasPairedFlagTransfer) (hkLe3 : ModelDimensionFormula) (gp : QuadraticFieldExtensionBound) (ha : liftStatement) (ap : LocalIntegrality2) (hn : EffectiveBoundStatement) (ke : TwistedTorsionFiberOfHeightBounds) (h : step2 D t)
    (hNormHeight2 : SourceSlot R D.n) (am : HasBoundedAnnihilator R (1 + t 0 + (1 + t 1))) (hη : 1 ≤ R * η) (hc : X 6 R ≤ c) : archimedeanSum c η D D.y₀ t :=
    fun k hWeight15 Γ Ω ι _ s l f w => by
  obtain ⟨ν, hν, -⟩ := GrowthHypothesis.exists_seminorm_of_posDef (EntrywiseAnalyticAt.P.point2 (hyPos D).2).2
  obtain ⟨n1, hIndexCondition, hIndexBound⟩ := lower_bounds_for_second_tower hNormHeight2.1
  obtain ⟨e, d, S, μ, hy, hC, hq, hN, hΛ, hA, hl, J, Q⟩ := exists_framework_with_reduced_data tr hkLe3 gp cn hn h hNormHeight2 am n1 hν
  replace hc : (X 2 R).exp.exp.exp ≤ c := (le_exp _).trans hc
  have hk := hc.trans (Nat.cast_le.2 hWeight15)
  have P := fun τ t2 => consequence_of_common_and_shared (τ := τ) hy hq t2 cn height_bound_of_offdiag hkLe3 ha ke hNormHeight2 ((((le_exp _).trans (le_exp _)).trans (le_exp _)).trans hk) hA J
  rw [← hC] at hIndexCondition hIndexBound hc hk Q P
  have c0 := S.coe_coeff_ne_zero
  have c1 := S.c1
  have hPos44 := exp_pos S.c
  have hKPow : 16 * S.c ≤ S.c.exp := le_trans (by nlinarith) ((pow_le_pow_right₀ c1 (show 2 ≤ 16 by omega)).trans (pow_sixteen_le_exp hIndexCondition))
  have E2 : S.c * (2 * S.c.exp) ≤ c := le_trans (by nlinarith) ((((pow_le_pow_right₀ (by linarith) (show 2 ≤ 16 by omega)).trans
    (pow_sixteen_le_exp (hIndexCondition.trans (le_exp _)))).trans (le_exp _)).trans hc)
  obtain ⟨σ, δ, τ, V, s0, hδ, s1, t0, t1, hV, k1_2, hε⟩ := exists_parameters_of_exp_bound hIndexCondition Q.map_ofReal_mul_inv_eq_one ((Nat.cast_le.2 hNormHeight2.2.1).trans hIndexBound) hk rfl
  have hExpLeScaledExp : S.c.exp ≤ 3 * S.c * S.c.exp := le_mul_of_one_le_left hPos44.le (by linarith)
  obtain ⟨-, -, a2, a3, hDeltaEstimate, hTauEstimate, -⟩ := Q.admissible_of_index (le_trans (by linarith) hExpLeScaledExp) rfl s0 hδ s1 t0 t1
  have δ0 : 0 < δ := lt_of_lt_of_le (by positivity) a3
  have hScaledTauLeOne : 3 * S.c * S.c.exp * τ ≤ 1 := by
    linarith [mul_le_mul_of_nonneg_right a2 t0.le, scale2 Q.hQProp3 s0.le (show 0 < 17 by omega)]
  have hEtaPos : 0 < η := lt_of_not_ge fun o => by linarith [mul_nonneg (R.cast_nonneg (α := ℝ)) (neg_nonneg.2 o)]
  have H := Q.fin ap (le_trans (by linarith) hExpLeScaledExp) rfl s0 hδ s1 t0 t1 (transfer_to_seminorm_framework hy hq k1_2 hν h hN hΛ hl (inv_pos.2 c0).le
    ((div_le_one c0).2 (by linarith)) (by
      rw [← div_eq_mul_inv, div_pow, div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hIndexBound hEtaPos.le, mul_pos c0 hEtaPos]) (by nlinarith) w) J hV hε k1_2 fun a x hx => by
      have := pow_le_one₀ (n := 2) (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) ((w.rowSchedule a).2 x hx)
      rwa [mul_pow, Real.sq_sqrt (pow_nonneg (J.w0 x).1.le k)] at this
  clear hε hV a2 a3 hDeltaEstimate hTauEstimate s1 t1 hδ hk hc n1 Q
  obtain ⟨B, hB⟩ : ∃ B : ℂ, ‖B‖ = 2 * Real.exp S.c := ⟨(2 * Real.exp S.c : ℝ), Complex.norm_of_nonneg (by positivity)⟩
  have hNormBPos : 0 < ‖B‖ := by linarith
  have hBOne := norm_pos_iff.1 hNormBPos
  obtain ⟨Φ, m1, hPhiBound, hPhiProperty⟩ := squareInterp hy hq J l f k (δ * τ) B
  obtain ⟨u, ⟨u0, u1, hUCondition⟩, hLeMul3⟩ := P τ k1_2 t0 (B := S.c.exp) (by linarith) (by linarith [mul_pos c0 (mul_pos hPos44 t0)]) m1 hPhiBound
  refine ⟨fun y => u y * B, ⟨_, u1.mul_const B, fun y m => congrArg (· * B) (hUCondition y m)⟩, fun y m => ⟨?_, fun γ n => ?_⟩,
    fun a y m hYCondition => ?_⟩
  · obtain ⟨g, e⟩ := S.tr ⟨y, m⟩
    obtain rfl : (g • S.y).1 = y := congrArg Subtype.val e
    refine (J.norm2 g _ k).trans_le (le_trans ?_ E2)
    rw [mul_div_right_comm, norm_mul, hB]
    exact mul_le_mul_of_nonneg_right (hLeMul3 g).1 (by positivity)
  · let γ' : integralSubmonoid gp D := ⟨L.hgZero2 ℝ γ, (w.grp γ n).1⟩
    have key : ∀ a (g : integralSubmonoid gp D) (x : D.X), (((γ' * g) • x).1 ∈ IsTrivialOn D (l ((⟨γ, n⟩ : Γ) • a)) ↔ (g • x).1 ∈ IsTrivialOn D (l a)) ∧
        ((g • x).1 ∈ IsTrivialOn D (l a) → f ((⟨γ, n⟩ : Γ) • a) ((γ' * g) • x).1 / realScaledPeriod D (γ' * g).1 x ^ k =
          f a (g • x).1 / realScaledPeriod D g x ^ k) := fun a g x => by
      obtain ⟨-, p, q⟩ := w.eqv ⟨γ, n⟩ a
      rw [mul_smul, show realScaledPeriod D (γ' * g).1 x = _ from J.mul γ' g x, mul_pow]
      exact ⟨smul_up_eq_self γ' p _, fun h => (congrArg (· / _) (q _ h)).trans (mul_div_mul_left _ _ (pow_ne_zero k (J.discriminant_ne_zero_of_adjoint γ' (g • x))))⟩
    have := (hLeMul3 γ').2.1 (fun g => (hPhiProperty (γ' * g)).trans ((hPhiProperty g).trans (congrArg selectionMatrix ?_)).symm) ⟨y, m⟩
    · exact (congrArg (· * B) this).trans (mul_assoc _ _ _)
    · refine Set.ext fun b => ⟨fun ⟨a, x, p, q, r⟩ => ⟨_, x, (key a _ x).1.2 p, q, by rw [(key a _ x).2 p, r]⟩,
        fun ⟨a, x, p, q, r⟩ => ?_⟩
      obtain ⟨a, rfl⟩ : ∃ a', a = (⟨γ, n⟩ : Γ) • a' := ⟨(⟨γ, n⟩ : Γ)⁻¹ • a, by simp⟩
      have p' := (key a _ x).1.1 p
      exact ⟨a, x, p', q, by rw [← (key a _ x).2 p', r]⟩
  obtain ⟨g, e⟩ := S.tr ⟨y, m.1⟩
  obtain rfl : (g • S.y).1 = y := congrArg Subtype.val e
  obtain ⟨φ, p1, p2⟩ := H g fun x hx => hYCondition x ⟨x.2, (Real.sqrt_le_iff.1 (hq _ _ ▸ hx)).2⟩
  have hbStep : ball 0 (3 * (S.c * (S.c.exp * τ))) ⊆ S.A '' {z | S.q S.y z < 3 * S.c * S.c.exp * τ} := fun a o =>
    have o' : a ∈ ball 0 1 := ball_subset_ball (by linarith) o
    ⟨_, (S.dist_base_chartInv_le_norm o').trans_lt ((mem_ball_zero_iff.1 o).trans_eq (by ring)), (S.evalHom9 a o').1⟩
  have hScaledPhiEstimate := (hLeMul3 g).2.2 (fun a => φ a / B) (2 * (1 / 12 / ‖B‖)) (((p1.mono hbStep).mul_const B⁻¹).congr fun _ _ =>
      div_eq_mul_inv _ _) fun g' h' => by
    obtain ⟨⟨a, x, cartanForm_map_one, complement_mul_add⟩, hPointwiseEstimate⟩ := p2 g' (h'.trans_le (mul_le_mul_of_nonneg_right hExpLeScaledExp t0.le))
    rw [hPhiProperty (g * g')]
    refine average_bound ⟨_, a, x, cartanForm_map_one, complement_mul_add, rfl⟩ (pow_ne_zero k (J.discriminant_ne_zero_of_adjoint g' S.y)) ?_
    rintro _ ⟨a, x, cartanForm_map_one, complement_mul_add, rfl⟩
    obtain ⟨hNormBound, hApproxBound⟩ := hPointwiseEstimate a x cartanForm_map_one complement_mul_add
    refine ⟨by rw [norm_div, div_le_iff₀ hNormBPos]; linarith, ?_⟩
    rw [div_mul_eq_mul_div, ← sub_div, norm_div]
    exact div_le_div_of_nonneg_right hApproxBound hNormBPos.le
  have hBasePointEstimate := ((p2 1 (by rw [one_smul, S.q_self]; positivity)).2 a S.y (by rwa [mul_one]) (by rw [S.q_self]; positivity)).2
  have hTranslatedNormBound := (J.norm2 g (f a (g • S.y).1) k).symm.trans_le ((w.rowSchedule a).2 _ m)
  refine (J.norm2 g _ k).trans_le ?_
  rw [show realScaledPeriod D (1 : integralSubmonoid gp D).1 S.y = 1 from J.one2 _, one_pow, mul_one, mul_one, one_smul, S.chart_base_eq_zero] at hBasePointEstimate
  simp only [Pi.sub_apply]
  beta_reduce at hScaledPhiEstimate
  generalize φ 0 = P, realScaledPeriod D g.1 S.y.1 ^ k = m, f a _ = F, u _ = U at hScaledPhiEstimate hBasePointEstimate hTranslatedNormBound ⊢
  have hNormPDivBLeOne : ‖P / B‖ ≤ 1 := by
    rw [norm_div, div_le_one hNormBPos]
    linarith [norm_sub_norm_le P (F / m), norm_sub_rev P (F / m)]
  have hCDivExpSqLe : S.c / S.c.exp ^ 2 ≤ 1 / 8 / ‖B‖ := by
    rw [hB, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_right hKPow hPos44.le]
  have hNormQuotientDiffLe : ‖U / m - P / B‖ ≤ 5 / 12 / ‖B‖ := hScaledPhiEstimate.trans ((add_le_add le_rfl (mul_le_mul hCDivExpSqLe
    (add_le_add le_rfl hNormPDivBLeOne) (by positivity) (by positivity))).trans (le_of_eq (by ring)))
  rw [le_div_iff₀ hNormBPos, ← norm_mul, sub_mul, div_mul_cancel₀ _ hBOne, div_mul_eq_mul_div] at hNormQuotientDiffLe
  rw [sub_div]
  linarith [norm_sub_le_norm_sub_add_norm_sub (U * B / m) P (F / m), norm_sub_rev P (F / m)]
theorem exponent_arith_bound : ConditionalTransferStatement := fun cn height_bound_of_offdiag tr hkLe3 gp ha ap hn ke D y t η R c hNormHeight2 i h am hη hc =>
  have e := rebased_domain_eq (i 0).2.2.2
  patchGluing_of_basepoint cn tr gp (i 0).2.2.2 (basepoint_bound_of_transfer_hypotheses (D := channelSide (i 0).2.2.2) cn height_bound_of_offdiag tr hkLe3 gp ha ap hn ke ⟨fun j => ⟨⟨(i j).1.1, fun x m =>
    e.ge ((i j).1.2 x (e.le m))⟩, (i j).2.1, (i j).2.2.1, e.ge (i j).2.2.2⟩, h⟩ hNormHeight2 am hη hc)
end PureShimuraBounds2.TorusRealizesGoodSet
