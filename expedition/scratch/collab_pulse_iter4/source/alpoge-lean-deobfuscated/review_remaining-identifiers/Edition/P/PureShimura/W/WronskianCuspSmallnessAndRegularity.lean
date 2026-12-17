/- Reading edition
Characterizes nonvanishing of a bordered determinant by a trivial kernel, defines
smallness at the cusp relative to ‖z‖ powers, and proves Wronskian holomorphy, cusp
smallness, and closure density of regular points.
-/

import P.PureShimura.A.AutomorphicFormsAndChartDerivations
import P.PureShimura.W.WeightedConeRingAndIntegralClosure

set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModelValuationsAndHeights.K
open Matrix MvPolynomial W W.Closure4 A Filter Topology
open Siegel2 (NonzeroScalarProportional)

theorem det_ne_zero_iff_trivial_kernel {e : ℕ} (x : Fin (e + 1) → ℂ) (l : Fin (e + 1) → Fin e → ℂ) :
    dyadicScale x l ≠ 0 ↔ ∀ (a : ℂ) (ξ : Fin e → ℂ), (∀ j, x j * a + ∑ i, l j i * ξ i = 0) → a = 0 ∧ ξ = 0 := by
  rw [dyadicScale, Ne, ← exists_mulVec_eq_zero_iff]
  refine ⟨fun h a ξ h0 => by_contra fun hn => h ⟨Fin.cons a ξ, fun e => hn ⟨congrFun e 0, funext fun i => congrFun e i.succ⟩,
    funext fun j => (Fin.sum_univ_succ _).trans (h0 j)⟩, fun h ⟨v, v0, hWitness⟩ => v0 (funext fun i => ?_)⟩
  have := h (v 0) (Fin.tail v) fun j => (Fin.sum_univ_succ _).symm.trans (congrFun hWitness j)
  cases i using Fin.cases
  exacts [this.1, congrFun this.2 _]

variable {D : Datum2} {M w r Δ : ℕ} {z : Vec2 D.n ℝ → Fin r → ℂ} {y : Vec2 D.n ℝ} {β : Fin (domainComplexDimension D) → Vec2 D.n ℂ}
  {cd : Vec2 D.n ℝ → Fin (domainComplexDimension D) → ℂ} {σ : Type} {wt : σ → ℕ} {u : Vec2 D.n ℝ → σ → ℂ} {ι : Fin r → σ}
theorem coord_ne_zero_of_mem (E : CoordinateRankEmbedding D M w z Δ) (hy : y ∈ D.X) : z y ≠ 0 := by
  obtain ⟨a, h, -⟩ := E.exists_uniform_bound8 y hy
  exact fun e => h (by rw [e, dotProduct_zero])
theorem indexWeight (E : CoordinateRankEmbedding D M w z Δ) {M' k : ℕ} (M0 : 0 < M') (hK6 : 0 < k) (h : ∀ o, D.IsAutomorphicForm M' (k * wt o) (u · o)) {Δ' : ℕ}
    (hΔ : Δ * M' ^ D.n ^ 2 * k ^ domainComplexDimension D ≤ Δ') : DegreeBound4 D.X wt u (domainComplexDimension D) Δ' := by
  refine fun j n P a b => (E.dim M' _ n _ M0 (fun i => homogeneous_eval_weighted h (a i)) b).trans (le_trans ?_ (Nat.mul_le_mul_right _ hΔ))
  rw [mul_assoc _ (k ^ _), ← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by rw [mul_add]; omega) _)
variable (M z) in
def IsSmallAtCusp (j : ℕ) (f : Vec2 D.n ℝ → ℂ) : Prop :=
  ∀ ε > 0, ∃ K ⊆ D.X, IsCompact K ∧ ∀ y ∈ D.X \ orbitSet (D.level2 M) K, ‖f y‖ ≤ ε * ‖z y‖ ^ j
variable (M w z wt u ι) in
structure depth4 : Prop where
  coordForm : ∀ o, D.IsAutomorphicForm M (w * wt o) (u · o)
  one : ∀ i, wt (ι i) = 1
  eq : ∀ y i, u y (ι i) = z y i
variable (c : complementDigitSum D β cd)
include c
theorem complementDigitSum.hermitianDomain2 {k : ℕ} (h : ∀ o, D.IsAutomorphicForm M (k * wt o) (u · o)) : IsDomain (CoordinateRing5 D.X wt u) := by
  exact cone_ring_isDomain (fun j j' P P' a b e => c.eq_zero_of_eventually_zero_convex (homogeneous_eval_weighted h a).1.1 (homogeneous_eval_weighted h b).1.1 fun y hy => (map_mul _ _ _).symm.trans (e y hy))
    ⟨_, EntrywiseAnalyticAt.P.base_point_mem_domain⟩
theorem complementDigitSum.wronskian_holomorphic {s : Vec2 D.n ℝ → Fin (domainComplexDimension D + 1) → ℂ} (h : ∀ j, D.IsHolomorphicAtIdentity (s · j)) : D.IsHolomorphicAtIdentity (directionalJetDet D β s) := by
  have : directionalJetDet D β s = ∑ τ : Equiv.Perm (Fin (domainComplexDimension D + 1)), ((Equiv.Perm.sign τ : ℤ) : _ → ℂ) *
      ∏ i, (Fin.cons (s · (τ i)) fun a => directionalDeriv D (β a) (s · (τ i)) : Fin (domainComplexDimension D + 1) → _ → ℂ) i := funext fun y => by
    rw [directionalJetDet, det_apply', Finset.sum_apply]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Pi.mul_apply, Finset.prod_apply]
    refine congrArg₂ _ rfl (Finset.prod_congr rfl fun i _ => ?_)
    cases i using Fin.cases <;> rfl
  rw [this]
  refine (holomorphicAtIdentitySubalgebra D).sum_mem fun τ _ => (holomorphicAtIdentitySubalgebra D).mul_mem (intCast_mem _ _) ((holomorphicAtIdentitySubalgebra D).prod_mem fun i _ => ?_)
  cases i using Fin.cases
  exacts [h _, c.holomorphic_derivation (h _) _]
theorem complementDigitSum.indicator2 {s : Vec2 D.n ℝ → Fin (domainComplexDimension D + 1) → ℂ} (h : ∀ j, D.IsHolomorphicAtIdentity (s · j)) (hy : y ∈ D.X) (h0 : directionalJetDet D β s y ≠ 0) : IsNondegenerate2 D.X s := by
  intro n
  induction n with
  | zero =>
    intro P hP e
    rw [totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 hP.totalDegree_le)] at e ⊢
    rw [← eval_C (f := s y) (P.coeff 0), e y hy, map_zero]
  | succ n ih =>
    intro P hP e
    have h1 : ∀ j, pderiv j P = 0 := fun j => ih _ hP.pderiv ((c.eq_zero_of_eventually_zero_convex (c.wronskian_holomorphic h) (analytic_eval (RingHom.id ℂ) h _) fun x hx => by
      refine mul_eq_zero.2 (or_iff_not_imp_left.2 fun hw => congrFun (Matrix.eq_zero_of_vecMul_eq_zero hw
        (v := fun j => eval (s x) (pderiv j P)) (funext fun a => ?_)) j)
      cases a using Fin.cases with
      | zero => simpa [vecMul, dotProduct, e x hx, mul_comm] using congrArg (eval (s x)) hP.sum_X_mul_pderiv
      | succ a => exact (c.derivation_eval_poly h P hx a).symm.trans ((c.derivation_congr e hx a).trans (deriv_const _ _))).resolve_left
        fun e => h0 (e y hy))
    have h2 := hP.sum_X_mul_pderiv
    simp only [h1, mul_zero, Finset.sum_const_zero] at h2
    exact (smul_eq_zero.1 h2.symm).resolve_left n.succ_ne_zero
theorem complementDigitSum.fderiv_chart_eq_sum_derivations {κ : Type} [Fintype κ] {s : Vec2 D.n ℝ → κ → ℂ} (h : ∀ j, D.IsHolomorphicAtIdentity (s · j)) (hy : y ∈ D.X) (ξ : Fin (domainComplexDimension D) → ℂ) (j : κ) :
    fderiv ℂ (fun v => s (point2 D β v)) (cd y) ξ j = ∑ i, directionalDeriv D (β i) (s · j) y * ξ i := by
  rw [show fderiv ℂ (fun v => s (point2 D β v)) (cd y) = _ from
    fderiv_pi fun j => (c.hAnalytic2 (h j) _ (c.inv y hy).1).differentiableAt, ContinuousLinearMap.pi_apply]
  conv_lhs => rw [pi_eq_sum_univ' ξ, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, c.coordinateTransformDerivatives (h j) hy, smul_eq_mul, mul_comm]
theorem complementDigitSum.low (E : CoordinateRankEmbedding D M w z Δ) {K : Set _} (hK : K ⊆ D.X) (hCompact7 : IsCompact K) : ∃ δ > 0, ∀ k ∈ K, δ ≤ ‖z k‖ := by
  exact hCompact7.exists_forall_le' (((continuousOn_pi.2 fun i => c.continuous_level_four_map (E.coordForm i).1.1).mono hK).norm) fun k hk =>
    norm_pos_iff.2 (coord_ne_zero_of_mem E (hK hk))
theorem complementDigitSum.wronskian_power_small_at_cusp (E : CoordinateRankEmbedding D M w z Δ) (A : Fin (domainComplexDimension D + 1) → Fin r → ℂ) (lam : ℂ) :
    IsSmallAtCusp M z (w * (domainComplexDimension D + 1) + 1) fun y => lam * directionalJetDet D β (fun x j => ∑ i, A j i * z x i) y ^ w := by
  intro ε ε0
  let C := ∑ J : Fin (domainComplexDimension D + 1) → Fin r, ‖∏ j, A j (J j)‖
  have C0 : 0 < ‖lam‖ * C ^ w + 1 := by positivity
  choose K k1_2 k2 hLower8 using fun J => E.boundedCoannihilator β J _ (div_pos ε0 C0) c.bs
  refine ⟨⋃ J, K J, Set.iUnion_subset k1_2, isCompact_iUnion k2, fun y hy => ?_⟩
  obtain ⟨J₀, -⟩ := E.theta_tangent_eq_zero_of_proportional β c.bs y hy.1
  obtain ⟨J, -, hJMax⟩ := Finset.exists_max_image Finset.univ (fun J => ‖directionalJetDet D β (fun x => z x ∘ J) y‖) ⟨J₀, Finset.mem_univ _⟩
  have h1 := hLower8 J y ⟨hy.1, fun ⟨γ, a, x, b, e⟩ => hy.2 ⟨γ, a, x, Set.mem_iUnion.2 ⟨J, b⟩, e⟩⟩
  have h2 : ‖directionalJetDet D β (fun x j => ∑ i, A j i * z x i) y‖ ≤ C * ‖directionalJetDet D β (fun x => z x ∘ J) y‖ := by
    rw [c.wronskian_linear_combination (fun i => (E.coordForm i).1.1) A hy.1, Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun I hI => (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left (hJMax I hI) (norm_nonneg _)))
  rw [norm_mul, norm_pow]
  calc _ ≤ ‖lam‖ * (C ^ w * (ε / (‖lam‖ * C ^ w + 1) * ‖z y‖ ^ (w * (domainComplexDimension D + 1) + 1))) := by
        gcongr
        exact (pow_le_pow_left₀ (norm_nonneg _) h2 w).trans (by rw [mul_pow]; gcongr)
    _ ≤ (‖lam‖ * C ^ w + 1) * (ε / (‖lam‖ * C ^ w + 1) * ‖z y‖ ^ (w * (domainComplexDimension D + 1) + 1)) := by
        rw [← mul_assoc]; gcongr; linarith
    _ = _ := by field_simp

omit c in
theorem inl_mem_of_theta_nonvanishing (S : depth4 M w z wt u ι) {κ : Type} [Fintype κ] {θ : Vec2 D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)} (b : Siegel2.F.ImportedModel D.X θ 𝒯)
    {k : ℕ} (hk : ∀ j f, D.IsAutomorphicForm M ((k + 1) * j) f → ∃ P : MvPolynomial κ ℂ, P.IsHomogeneous j ∧ ∀ y ∈ D.X, f y = eval (θ y) P)
    {x : σ ⊕ κ → ℂ} (hx : x ∈ transport2 D.X (Sum.elim (fun o => w * wt o) fun _ => k + 1) fun y => Sum.elim (u y) (θ y)) {i : Fin r}
    (h1 : x (.inl (ι i)) ≠ 0) (h2 : x ∘ .inr ≠ 0) (h3 : ∃ T ∈ 𝒯, ∏ i ∈ T, x (.inr i) ≠ 0) : x ∘ .inl ∈ natSmulCancels D.X wt u := by
  obtain ⟨τ, hτ, a, -, ha⟩ := b.image (x ∘ .inr) h2 h3 fun j P hP h0 => by
    rw [← eval_rename]
    refine hx _ ?_
    rintro _ ⟨y, hy, l, rfl⟩
    rw [eval_rename]
    exact (estimates6.eval_scale_homogeneous (RingHom.id ℂ) hP (l ^ (k + 1)) (θ y)).trans (mul_eq_zero_of_right _ (h0 y hy))
  have h4 : ∀ o, x (.inl o) * x (.inl (ι i)) ^ (wt o * k) = a ^ (w * wt o) * (u τ o * z τ i ^ (wt o * k)) := fun o => by
    obtain ⟨P, hP, h0⟩ := hk (w * wt o) _ (by
      convert homogeneous_mul (S.coordForm o) (homogeneous_pow3 (S.coordForm (ι i)) (wt o * k)) using 1
      rw [S.one]; ring)
    have := hx (X (.inl o) * X (.inl (ι i)) ^ (wt o * k) - rename .inr P) (by
      rintro _ ⟨y, hy, l, rfl⟩
      rw [map_sub, eval_rename]
      refine sub_eq_zero.2 (Eq.trans ?_ ((estimates6.eval_scale_homogeneous (RingHom.id ℂ) hP (l ^ (k + 1)) (θ y)).trans (congrArg _ (h0 y hy).symm)).symm)
      simp only [map_mul, map_pow, eval_X, Sum.elim_inl, S.one]
      ring)
    rw [map_sub, eval_rename, ha, show eval (a • θ τ) P = _ * eval _ P from estimates6.eval_scale_homogeneous (RingHom.id ℂ) hP a (θ τ), ← h0 τ hτ,
      sub_eq_zero, S.eq] at this
    simpa using this
  have h5 := h4 (ι i)
  rw [S.one, S.eq, one_mul, mul_one, ← pow_succ', ← pow_succ'] at h5
  have z0 : z τ i ≠ 0 := fun e => pow_ne_zero _ h1 (by rw [h5, e]; simp)
  refine ⟨τ, hτ, x (.inl (ι i)) / z τ i, funext fun o => mul_right_cancel₀ (pow_ne_zero (wt o * k) h1) ((h4 o).trans ?_)⟩
  rw [pow_mul a, (eq_div_iff (pow_ne_zero _ z0)).2 h5.symm]
  simp only [div_pow]
  field_simp
  ring
omit c in
theorem exists_extended_closure_point (E : CoordinateRankEmbedding D M w z Δ) (S : depth4 M w z wt u ι) {κ : Type} {θ : Vec2 D.n ℝ → κ → ℂ} {k : ℕ} (hCoordSpec12 : ∀ i, D.IsAutomorphicForm M (k * 1) (θ · i))
    {v : σ → ℂ} (hWitness : v ∈ transport2 D.X wt u) : ∃ v' ∈ transport2 D.X (Sum.elim (fun o => w * wt o) fun _ => k) fun y => Sum.elim (u y) (θ y),
      ∀ o, eval v' (X (.inl o)) = v o := by
  have w0 := E.pos.2.2.2.1
  have := up (Y := D.X) (w := Sum.elim (fun o => w * wt o) fun _ : κ => k) (u := fun y => Sum.elim (u y) (θ y))
    fun o : σ => (X (Sum.inl o) : MvPolynomial (σ ⊕ κ) ℂ)
  refine this (fun T hT hs => gen T fun o => ?_) v fun F hF => hWitness F ?_
  · cases o with
    | inl o => exact hs o
    | inr i =>
      refine mem_of_pow_mem4 hT w0 ?_
      rw [← map_pow (toCoordinateRing4 D.X _ _)]
      refine mem_of_integral_homogeneous (a := w) (k := k) (g := fun i : Fin r => (X (Sum.inl (ι i)) : MvPolynomial (σ ⊕ κ) ℂ)) (fun i => ?_) ?_ ?_ hT
        fun i => hs (ι i)
      · have := isWeightedHomogeneous_X ℂ (Sum.elim (fun o => w * wt o) fun _ : κ => k) (.inl (ι i))
        rwa [Sum.elim_inl, S.one, mul_one] at this
      · have := (isWeightedHomogeneous_X ℂ (Sum.elim (fun o => w * wt o) fun _ : κ => k) (.inr i)).pow w
        rwa [Sum.elim_inr, smul_eq_mul] at this
      · have := homogeneous_pow3 (hCoordSpec12 i) w
        rw [mul_one] at this
        simp only [map_pow, eval_X, Sum.elim_inl, Sum.elim_inr, S.eq]
        exact E.int M k _ E.pos.2.1 this
  · rintro _ ⟨y, hy, l, rfl⟩
    obtain ⟨l, rfl⟩ := IsAlgClosed.exists_pow_nat_eq l w0
    have := cayley_eq_iff.1 hF _ ⟨y, hy, l, rfl⟩
    rw [eval_aeval13] at this
    simpa only [eval_X, Sum.elim_inl, pow_mul] using this
theorem complementDigitSum.commutant_bound_of_pow_sub [Fintype σ] (bs : ThetaBaseExistence) (down2 : PrimeZeroLocusOpenDense) (E : CoordinateRankEmbedding D M w z Δ) (S : depth4 M w z wt u ι) :
    transport2 D.X wt u ⊆ closure (natSmulCancels D.X wt u) := by
  classical
  intro v hWitness
  obtain ⟨r', θ, 𝒯, b⟩ := bs D M E.pos.2.1 E.pos.2.2.1
  obtain ⟨k, hK6, hk⟩ := b.full
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hK6.ne'
  have w0 := E.pos.2.2.2.1
  have hCoordSpec12 : ∀ i, D.IsAutomorphicForm M ((k + 1) * 1) (θ · i) := fun i => (hk 1 _).2 ⟨X i, isHomogeneous_X _ i, fun _ _ => (eval_X _).symm⟩
  set w' : σ ⊕ Fin r' → ℕ := Sum.elim (fun o => w * wt o) fun _ => k + 1 with hw'
  set u' : Vec2 D.n ℝ → σ ⊕ Fin r' → ℂ := fun y => Sum.elim (u y) (θ y) with hu'
  have := c.hermitianDomain2 (M := M) (k := 1) (wt := w') (u := u') fun o => by
    cases o
    · rw [one_mul]; exact S.coordForm _
    · rw [mul_comm]; exact hCoordSpec12 _
  obtain ⟨v', v1, v2⟩ := exists_extended_closure_point E S hCoordSpec12 hWitness
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (coord_ne_zero_of_mem E EntrywiseAnalyticAt.P.base_point_mem_domain)
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (b.model.ne _ EntrywiseAnalyticAt.P.base_point_mem_domain)
  obtain ⟨T, t1, t2⟩ := b.model.ratIndicator _ EntrywiseAnalyticAt.P.base_point_mem_domain
  have h1 := down2 _ _ (RingHom.ker_isPrime (toCoordinateRing4 D.X w' u')) (X (.inl (ι i)) * X (.inr j) * ∏ i ∈ T, X (.inr i)) (fun h => by
    have := cayley_eq_iff.1 h _ ⟨_, EntrywiseAnalyticAt.P.base_point_mem_domain, 1, rfl⟩
    simp only [map_mul, map_prod, eval_X, one_pow, one_mul, hu', Sum.elim_inl, Sum.elim_inr, S.eq] at this
    exact mul_ne_zero (mul_ne_zero hi hj) t2 this) (show v' ∈ _ from fun P hP => v1 P (cayley_eq_iff.1 hP))
  rw [show v = v' ∘ .inl from funext fun o => (v2 o).symm.trans (eval_X _)]
  refine map_mem_closure (f := fun x : σ ⊕ Fin r' → ℂ => x ∘ .inl) (by fun_prop) h1 fun x hx => ?_
  have h2 := hx.2
  simp only [map_mul, map_prod, eval_X] at h2
  exact inl_mem_of_theta_nonvanishing S b.model (fun j f => (hk j f).1) (fun P hP => hx.1 P (cayley_eq_iff.2 hP)) (left_ne_zero_of_mul (left_ne_zero_of_mul h2))
    (fun e => right_ne_zero_of_mul (left_ne_zero_of_mul h2) (congrFun e j)) ⟨T, t1, right_ne_zero_of_mul h2⟩
theorem complementDigitSum.controlledTensor [Fintype σ] (bs : ThetaBaseExistence) (down2 : PrimeZeroLocusOpenDense) (E : CoordinateRankEmbedding D M w z Δ) (S : depth4 M w z wt u ι) {P : MvPolynomial σ ℂ} {j : ℕ}
    (hP : IsWeightedHomogeneous wt P j) (h : IsSmallAtCusp M z j fun y => eval (u y) P) {v : σ → ℂ} (hWitness : v ∈ transport2 D.X wt u)
    (h0 : eval v P ≠ 0) : v ∈ natSmulCancels D.X wt u := by
  have p0 := norm_pos_iff.2 h0
  obtain ⟨K, k1_2, k2, hLower8⟩ := h (‖eval v P‖ / (‖v ∘ ι‖ ^ j + 1)) (by positivity)
  have e0 : ‖eval v P‖ / (‖v ∘ ι‖ ^ j + 1) * ‖v ∘ ι‖ ^ j < ‖eval v P‖ := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left (lt_add_one _) p0
  generalize ‖eval v P‖ / (‖v ∘ ι‖ ^ j + 1) = ε at hLower8 e0
  obtain ⟨δ, δ0, hδ⟩ := c.low E k1_2 k2
  have nz : ∀ (l : ℂ) y, ‖(fun o => l ^ wt o * u y o) ∘ ι‖ = ‖l‖ * ‖z y‖ := fun l y => by
    rw [← norm_smul]
    exact congrArg _ (funext fun i => by simp [S.one, S.eq])
  have hO : IsOpen {x : σ → ℂ | ε * ‖x ∘ ι‖ ^ j < ‖eval x P‖ ∧ ‖x ∘ ι‖ < ‖v ∘ ι‖ + 1} :=
    (isOpen_lt (f := fun x : σ → ℂ => ε * ‖x ∘ ι‖ ^ j) (by fun_prop) P.continuous_eval.norm).inter
      (isOpen_lt (f := fun x : σ → ℂ => ‖x ∘ ι‖) (by fun_prop) continuous_const)
  have hC := (k2.prod (isCompact_closedBall (0 : ℂ) ((‖v ∘ ι‖ + 1) / δ))).image_of_continuousOn
    (f := fun p o => p.2 ^ wt o * u p.1 o) (continuousOn_pi.2 fun o => (continuousOn_snd.pow _).mul
      ((c.continuous_level_four_map (S.coordForm o).1.1).comp continuousOn_fst fun p hp => k1_2 hp.1))
  obtain ⟨p, hp, e⟩ := hC.isClosed.closure_subset_iff.2 (by
    rintro _ ⟨⟨a1, a2⟩, y, hy, l, rfl⟩
    obtain ⟨γ, hγ, x, hx, rfl⟩ : y ∈ orbitSet (D.level2 M) K := by
      by_contra hn
      rw [nz, show eval _ P = _ * eval _ P from estimates6.eval2_pow_mul_of_isWeightedHomogeneous (RingHom.id ℂ) hP l (u y), norm_mul, norm_pow, mul_pow,
        mul_left_comm] at a1
      exact absurd (mul_le_mul_of_nonneg_left (hLower8 y ⟨hy, hn⟩) (by positivity)) (not_le.2 a1)
    have e : (fun o => l ^ wt o * u (act2 γ x) o) = fun o => (l * D.idx5 (γ.1.map Int.cast) x ^ w) ^ wt o * u x o :=
      funext fun o => by rw [show u (act2 γ x) o = _ from (S.coordForm o).2 γ hγ x (k1_2 hx)]; ring
    rw [e] at a2 ⊢
    rw [nz] at a2
    exact ⟨(x, _), ⟨hx, mem_closedBall_zero_iff.2 ((le_div_iff₀ δ0).2 ((mul_le_mul_of_nonneg_left (hδ x hx)
      (norm_nonneg _)).trans a2.le))⟩, rfl⟩) (hO.inter_closure ⟨⟨e0, lt_add_one _⟩, c.commutant_bound_of_pow_sub bs down2 E S hWitness⟩)
  exact ⟨p.1, k1_2 hp.1, p.2, e.symm⟩

end PureShimura2.ModelValuationsAndHeights.K
