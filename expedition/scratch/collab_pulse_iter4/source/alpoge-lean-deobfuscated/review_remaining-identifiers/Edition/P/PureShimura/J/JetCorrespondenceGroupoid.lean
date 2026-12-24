/- Reading edition
Characterizes jet correspondences via iterated derivatives at chart points, proves scaling
and uniqueness properties, and constructs inverse and composed correspondences,
establishing the conjugation data laws.
-/

import P.PureShimura.C.ChartVectorFieldCalculus

set_option autoImplicit false
noncomputable section
namespace PureShimura2.scaleFactor5.ChartVectorFieldCalculus
open Matrix Complex Filter Topology JetCorrespondenceAlgebra
open PureShimura2.N (isAutomorphismMatrix movesTo domainAutomorphismProperties BoundedFrobeniusPrime)
open PureShimura2.N.ComplexStructureProjections (mul_mem12 isAutomorphismMatrix_inv)
open PureShimura2.EntrywiseAnalyticAt.P (base_point_mem_domain chart2 E SingleStepContraction chart_single_step_contraction digitCombo_idempotent)
variable {D : Datum2} {y y' : Vec2 D.n ℝ} {f f' f'' g g' : ComplexFunction2 D} {k l : ℕ} (K : LocalAlgebraicChart D) (c : HasBoundedDuplicationModel D)

theorem trace_eq_natCast_of_idempotent {κ : Type} [Fintype κ] [DecidableEq κ] {A : Matrix κ κ ℂ} (h : A * A = A) :
    ∃ m : ℕ, A.trace = m ∧ (m = 0 → A = 0) := by
  have p : LinearMap.IsProj (LinearMap.range (toLin' A)) (toLin' A) := ⟨fun x => LinearMap.mem_range_self _ x, by
    rintro _ ⟨x, rfl⟩
    rw [toLin'_apply, toLin'_apply, mulVec_mulVec, h]⟩
  exact ⟨_, (trace_toLin'_eq A).symm.trans p.trace, fun z =>
    toLin'.map_eq_zero_iff.1 (LinearMap.range_eq_bot.1 (Submodule.finrank_eq_zero.1 z))⟩
theorem hom {κ : Type} {P : MvPolynomial κ ℂ} {j : ℕ} (h : P.IsHomogeneous j) (t : ℂ) (v : κ → ℂ) :
    t ^ j * MvPolynomial.eval v P = MvPolynomial.eval (fun i => t * v i) P := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have : ∑ i ∈ d.support, d i = j := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using h (MvPolynomial.mem_support_iff.1 hd)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, this]
  ring
theorem map_mul5 {a b d : Type} [Fintype b] (σ : ℂ ≃+* ℂ) (A : Matrix a b ℂ) (B : Matrix b d ℂ) :
    (A * B).map σ = A.map σ * B.map σ := Matrix.map_mul
theorem map_one_ringEquiv {a : Type} [DecidableEq a] (σ : ℂ ≃+* ℂ) : (1 : Matrix a a ℂ).map σ = 1 := Matrix.map_one _ (map_zero _) (map_one _)
theorem map_symm_map3 {a b : Type} (σ : ℂ ≃+* ℂ) (A : Matrix a b ℂ) : (A.map σ.symm).map σ = A :=
  Matrix.ext fun _ _ => σ.apply_symm_apply _
theorem galois_comp_mulVec (σ : ℂ ≃+* ℂ) (G : SquareMatrix D.n ℂ) (v : Vec2 D.n ℂ) : σ ∘ (G *ᵥ v) = G.map σ *ᵥ (σ ∘ v) :=
  (map_mulVec_comp (σ : ℂ →+* ℂ) G v).symm

def rankIndex (w : List (ℂ × Vec2 D.n ℂ)) (k : ℕ) (f : ComplexFunction2 D) (y : Vec2 D.n ℝ) : ℂ := aevalTower_aeval_scaled K.V w (K.hat k f) (1, K.cd y)
theorem iterDeriv_smul_eventually {F : ℂ × (Fin K.N → ℂ) → ℂ} {p} (h : AnalyticAt ℂ F p) (a : ℂ) (w) : aevalTower_aeval_scaled K.V w (a • F) =ᶠ[𝓝 p] a • aevalTower_aeval_scaled K.V w F := by
  induction w with
  | nil => rfl
  | cons x w ih => exact (derivAlong_congr ih).trans ((iterDeriv_analyticAt (vectorField_analyticAt K) h w).eventually_analyticAt.mono fun q b =>
      DFunLike.congr_fun (fderiv_const_smul b.differentiableAt a) _)
theorem hat_smul (a : ℂ) : K.hat k (a • f) = a • K.hat k f := funext fun _ => mul_left_comm _ _ _
theorem jetCoeff_smul (hy : y ∈ D.X) (h : isChartAnalyticAt D f y) (a : ℂ) (w) : rankIndex K w k (a • f) y = a * rankIndex K w k f y := by
  rw [rankIndex, hat_smul]; exact (iterDeriv_smul_eventually K (analyticAt_hat K hy h 1) a w).eq_of_nhds
theorem chartAnalytic_smul (h : isChartAnalyticAt D f y) (a : ℂ) : isChartAnalyticAt D (a • f) y :=
  let ⟨_, p, q⟩ := h
  ⟨_, (analyticAt_const (v := a)).mul p, q.mono fun _ e => congrArg (a * ·) e⟩
theorem aevalTower_aeval_scaled_hat_eq_pow_mul_rankIndex (hy : y ∈ D.X) (h : isChartAnalyticAt D f y) (s : ℂ) (w) : aevalTower_aeval_scaled K.V w (K.hat k f) (s, K.cd y) = s ^ k * rankIndex K w k f y := by
  let Φ := (s • ContinuousLinearMap.fst ℂ ℂ (Fin K.N → ℂ)).prod (ContinuousLinearMap.snd ℂ ℂ (Fin K.N → ℂ))
  have := (pull (τ := id) (p := (1, K.cd y)) (p' := (s, K.cd y)) (vectorField_analyticAt K) (Φ.analyticAt _) (Prod.ext (mul_one s) rfl) (fun x => .of_forall fun q =>
    (DFunLike.congr_fun Φ.fderiv _).trans (Prod.ext (mul_assoc _ _ _).symm rfl)) (analyticAt_hat K (k := k) hy h s)).2.2 w
  rw [List.map_id, show K.hat k f ∘ Φ = K.hat k (s ^ k • f) from funext fun q =>
    (congrArg (· * _) ((mul_pow s q.1 k).trans (mul_comm _ _))).trans (mul_assoc _ _ _)] at this
  exact this.symm.trans (jetCoeff_smul K hy h _ w)
theorem jetCorrespondence_iff : K.J c k f f' ↔ isChartAnalyticAt D f c.y ∧ isChartAnalyticAt D f' c.y' ∧
    ∀ w, c.σ (rankIndex K w k f c.y) = c.s ^ k * rankIndex K (w.map c.τ) k f' c.y' :=
  ⟨fun h => have b := chartAnalytic_of_hat_analytic K c.ok.2.1 c.ok.2.2.2.1 h.2.1
    ⟨chartAnalytic_of_hat_analytic K c.ok.1 one_ne_zero h.1, b, fun w => (h.2.2 w).trans (aevalTower_aeval_scaled_hat_eq_pow_mul_rankIndex K c.ok.2.1 b _ _)⟩,
  fun ⟨a, b, h⟩ => ⟨analyticAt_hat K c.ok.1 a _, analyticAt_hat K c.ok.2.1 b _, fun w => (h w).trans (aevalTower_aeval_scaled_hat_eq_pow_mul_rankIndex K c.ok.2.1 b _ _).symm⟩⟩
theorem hat_eventuallyEq (hy : y ∈ D.X) (e : f =ᶠ[𝓝[D.X] y] g) (s : ℂ) : K.hat k f =ᶠ[𝓝 (s, K.cd y)] K.hat k g :=
  (((tendsto_pt_nhdsWithin2 K hy).comp (continuousAt_snd (p := (s, K.cd y))).tendsto).eventually e).mono fun q a => congrArg (q.1 ^ k * ·) a
theorem ring : ∃ S : Subring _, (∀ F F', (F, F') ∈ S ↔ K.G c F F') ∧ ∀ a, ((fun _ => a), fun _ => c.σ a) ∈ S :=
  ⟨_, fun F F' => ⟨const (vectorField_analyticAt K) 0 (F, F'), fun h => Subring.subset_closure (Or.inr h)⟩, fun a =>
    Subring.subset_closure (Or.inr (const (vectorField_analyticAt K) a _ (Subring.subset_closure (Or.inl rfl))))⟩
theorem jetCorrespondence_unique_target (s : Function.Surjective c.τ) (h : K.J c k f f') : K.J c k f f'' ↔ f' =ᶠ[𝓝[D.X] c.y'] f'' := by
  refine ⟨fun h' => ?_, fun e => IsGaloisJetCorrespondence.congr h .rfl (hat_eventuallyEq K c.ok.2.1 e _)⟩
  obtain ⟨S, m, -⟩ := ring K c
  have z := IsGaloisJetCorrespondence.eventually_zero_of_transfer (vectorField_analyticAt K) ((m _ _).1 (sub_mem ((m _ _).2 h) ((m _ _).2 h'))) (fun q => (s (q.1 / c.s, K.B *ᵥ q.2)).imp
    fun x e => (congrArg (K.V · _) e).trans ((vectorField_on_B_image K _ _ _).trans (Prod.ext (mul_div_cancel₀ _ c.ok.2.2.2.1) rfl)))
    (.of_eq (sub_self _))
  filter_upwards [(tendsto_const_nhds.prodMk_nhds (K.hAnalytic2.2 _ c.ok.2.1)).eventually z, self_mem_nhdsWithin] with x e hx
  have e : c.s ^ k * f' (K.pt (K.cd x)) - c.s ^ k * f'' (K.pt (K.cd x)) = 0 := e
  rw [(K.bij.2 x hx).2.1] at e
  exact mul_left_cancel₀ (pow_ne_zero k c.ok.2.2.2.1) (sub_eq_zero.1 e)
theorem jetCorrespondence_homogeneous_eval {κ : Type} {j : ℕ} {θ θ' : Vec2 D.n ℝ → κ → ℂ} {P : MvPolynomial κ ℂ} (h : K.IsComponentwiseRelated c k θ θ') (p : P.IsHomogeneous j) :
    K.J c (k * j) (fun y => MvPolynomial.eval (θ y) P) fun y => MvPolynomial.eval (θ' y) (P.map (c.σ : ℂ →+* ℂ)) := by
  obtain ⟨S, m, o⟩ := ring K c
  have e : ∀ (θ : Vec2 D.n ℝ → κ → ℂ) (P : MvPolynomial κ ℂ), P.IsHomogeneous j → (K.hat (k * j) fun y => MvPolynomial.eval (θ y) P) =
      fun q => MvPolynomial.eval (fun i => K.hat k (θ · i) q) P := fun θ P p => funext fun q =>
    (congrArg (· * _) (pow_mul _ _ _)).trans (hom p _ _)
  rw [LocalAlgebraicChart.J, e θ P p, e θ' _ (p.map _), ← m]
  clear p
  induction P using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.map_C, MvPolynomial.eval_C]; exact o a
  | add P Q a b => simp only [map_add]; exact add_mem a b
  | mul_X P i a => simp only [map_mul, MvPolynomial.map_X, MvPolynomial.eval_X]; exact mul_mem a ((m _ _).2 (h i))

variable (idealUnit : domainAutomorphismProperties) (ch : BoundedFrobeniusPrime)
include idealUnit ch
omit K in
theorem contraction_of_conjugate : SingleStepContraction ((D.bracket2 c.y).map c.σ) (D.bracket2 c.y') c.h := by
  obtain ⟨hy, hy', a, -, e⟩ := c.ok
  have p : (D.bracket2 c.y).map c.σ * (D.bracket2 c.y).map c.σ = (D.bracket2 c.y).map c.σ := by rw [← map_mul5, digitCombo_idempotent hy]
  have q := digitCombo_idempotent hy'
  rw [mul_assoc] at e
  have t : ∀ y ∈ D.X, (D.bracket2 y).trace = (D.bracket2 D.y₀).trace := fun y h => by
    have := trace_conj_of_contraction (M := 1) (chart_single_step_contraction ch idealUnit h) (by rw [one_mul, digitCombo_idempotent base_point_mem_domain])
    rwa [mul_one, mul_nonsing_inv _ (chart_single_step_contraction ch idealUnit h).u, mul_one, mul_one] at this
  have t' : ((D.bracket2 c.y).map c.σ).trace = (D.bracket2 c.y').trace := by
    obtain ⟨m, hm, -⟩ := trace_eq_natCast_of_idempotent (digitCombo_idempotent hy)
    rw [t _ hy', ← t _ hy, hm, ← map_natCast c.σ, ← hm]
    exact (map_sum c.σ _ _).symm
  generalize (D.bracket2 c.y).map c.σ = P at *
  generalize D.bracket2 c.y' = Q at *
  obtain ⟨m, h1, h2⟩ := trace_eq_natCast_of_idempotent (A := Q - c.h * (P * (c.h⁻¹ * Q))) (by
    have e' : ∀ X, Q * (c.h * (P * X)) = c.h * (P * X) := fun X => by rw [← mul_assoc c.h, ← mul_assoc, e]
    simp only [mul_sub, sub_mul, mul_assoc, q, e', nonsing_inv_mul_cancel_left _ _ a.1, EntrywiseAnalyticAt.P.mul_mul_of_mul_eq p, sub_self, sub_zero])
  rw [trace_sub, ← mul_assoc, ← mul_assoc, trace_mul_comm, ← mul_assoc, e, trace_mul_comm,
    nonsing_inv_mul_cancel_left _ _ a.1, t', sub_self] at h1
  exact ⟨a.1, p, q, e, (nonsing_inv_mul_cancel_left _ _ a.1).symm.trans
    (congrArg (c.h⁻¹ * ·) (sub_eq_zero.1 (h2 (Nat.cast_eq_zero.1 h1.symm))).symm)⟩
omit c in
theorem parameterFiber (hy : y ∈ D.X) : D.bracket2 y * (E D y * K.B.map star) = E D y * K.B.map star ∧
    E D y * K.B.map star * (K.A.map star * D.bracket2 y) = D.bracket2 y ∧ K.A.map star * (E D y * K.B.map star) = 1 := by
  obtain ⟨p, q⟩ := base_matrix_eq_and_mul_eq_one K
  have b : D.bracket2 D.y₀ * K.B.map star = K.B.map star := by rw [p, Matrix.mul_assoc, q, Matrix.mul_one]
  have a : K.A.map star * D.bracket2 D.y₀ = K.A.map star := by rw [p, ← Matrix.mul_assoc, q, Matrix.one_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [← b, ← Matrix.mul_assoc (E D y), ← Matrix.mul_assoc, (chart_single_step_contraction ch idealUnit hy).a]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (K.B.map star), ← p, EntrywiseAnalyticAt.P.projection_mul_identity ch idealUnit hy,
      mul_nonsing_inv_cancel_left _ _ (chart_single_step_contraction ch idealUnit hy).u]
  · rw [← a, Matrix.mul_assoc, ← Matrix.mul_assoc (D.bracket2 _), (chart2 ch idealUnit hy).2.2, b, q]
theorem scaled_matrix_map_factorization : c.h * (E D c.y * K.B.map star).map c.σ =
    E D c.y' * K.B.map star * (K.A.map star * c.h * (E D c.y * K.B.map star).map c.σ) := by
  rw [← (parameterFiber K idealUnit ch c.ok.1).1, map_mul5 _ (D.bracket2 _), Matrix.mul_assoc _ c.h, ← Matrix.mul_assoc c.h, ← (contraction_of_conjugate c idealUnit ch).a,
    Matrix.mul_assoc (D.bracket2 _), ← Matrix.mul_assoc (K.A.map star), ← Matrix.mul_assoc (_ * K.B.map star),
    (parameterFiber K idealUnit ch c.ok.2.1).2.1]
theorem exists_inverse_correspondence : ∃ d : HasBoundedDuplicationModel D, d.σ = c.σ.symm ∧ d.y = c.y' ∧ d.y' = c.y ∧ d.h = c.h⁻¹.map c.σ.symm ∧
    c.σ (K.lam d) * K.lam c = 1 ∧ (∀ k f f', K.J c k f f' ↔ K.J d k f' f) ∧ (∀ x, d.τ (c.τ x) = x) ∧ ∀ x, c.τ (d.τ x) = x := by
  obtain ⟨hy, hy', a, s, -⟩ := c.ok
  let d : HasBoundedDuplicationModel D := ⟨c.σ.symm, c.y', c.y, c.h⁻¹.map c.σ.symm, c.σ.symm c.s⁻¹, hy', hy,
    map_mem7 (c.σ.symm : ℂ →+* ℂ) (isAutomorphismMatrix_inv a (mul_nonsing_inv _ a.1)), (map_ne_zero _).2 (inv_ne_zero s), by
      have := congrArg (·.map c.σ.symm) (contraction_of_conjugate c idealUnit ch).b
      simp only [map_mul5] at this
      rwa [show ((D.bracket2 c.y).map c.σ).map c.σ.symm = D.bracket2 c.y from map_symm_map3 c.σ.symm _, ← mul_assoc] at this⟩
  have t1 : ∀ x, d.τ (c.τ x) = x := fun x => Prod.ext (c.σ.symm_apply_apply _) ((galois_comp_mulVec _ _ _).symm.trans (by
    show _ ∘ (c.h⁻¹ *ᵥ c.h *ᵥ _) = _
    rw [mulVec_mulVec, nonsing_inv_mul _ a.1, one_mulVec]
    exact funext fun i => c.σ.symm_apply_apply _))
  have t2 : ∀ x, c.τ (d.τ x) = x := fun x => Prod.ext (c.σ.apply_symm_apply _) (by
    show c.h *ᵥ (c.σ ∘ (c.h⁻¹.map c.σ.symm *ᵥ _)) = _
    rw [galois_comp_mulVec, map_symm_map3, mulVec_mulVec, mul_nonsing_inv _ a.1, one_mulVec]
    exact funext fun i => c.σ.apply_symm_apply _)
  refine ⟨d, rfl, rfl, rfl, rfl, ?_, fun k f f' => ?_, t1, t2⟩
  · show c.σ (c.σ.symm c.s⁻¹ * (K.A.map star * c.h⁻¹.map c.σ.symm * (E D c.y' * K.B.map star).map c.σ.symm).det) *
      (c.s * (K.A.map star * c.h * (E D c.y * K.B.map star).map c.σ).det) = 1
    rw [map_mul, c.σ.apply_symm_apply, mul_mul_mul_comm, inv_mul_cancel₀ s, one_mul, c.σ.map_det, ← det_mul,
      RingEquiv.mapMatrix_apply, map_mul5, map_mul5, map_symm_map3, map_symm_map3, Matrix.mul_assoc, ← scaled_matrix_map_factorization K c idealUnit ch, Matrix.mul_assoc,
      ← Matrix.mul_assoc c.h⁻¹, nonsing_inv_mul _ a.1, Matrix.one_mul, ← map_mul5, (parameterFiber K idealUnit ch hy).2.2, map_one_ringEquiv, det_one]
  rw [jetCorrespondence_iff, jetCorrespondence_iff]
  refine ⟨fun ⟨p, q, h⟩ => ⟨q, p, fun w => c.σ.injective ?_⟩, fun ⟨q, p, h⟩ => ⟨p, q, fun w => ?_⟩⟩
  · show c.σ (c.σ.symm _) = c.σ (c.σ.symm c.s⁻¹ ^ k * rankIndex K _ k f c.y)
    rw [map_mul, map_pow, h, c.σ.apply_symm_apply, c.σ.apply_symm_apply, List.map_map, List.map_id'' (f := c.τ ∘ d.τ) t2, ← mul_assoc, ← mul_pow,
      inv_mul_cancel₀ s, one_pow, one_mul]
  · have : c.σ (c.σ.symm (rankIndex K _ k f' c.y')) = c.σ (c.σ.symm c.s⁻¹ ^ k * rankIndex K _ k f c.y) := congrArg c.σ (h (w.map c.τ))
    rw [map_mul, map_pow, c.σ.apply_symm_apply, c.σ.apply_symm_apply, List.map_map, List.map_id'' (f := d.τ ∘ c.τ) t1] at this
    rw [this, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ s, one_pow, one_mul]
theorem exists_composed_correspondence (d : HasBoundedDuplicationModel D) (e : d.y = c.y') : ∃ e : HasBoundedDuplicationModel D, e.σ = c.σ.trans d.σ ∧ e.y = c.y ∧ e.y' = d.y' ∧
    e.h = d.h * c.h.map d.σ ∧ e.s = d.σ c.s * d.s ∧ K.lam e = d.σ (K.lam c) * K.lam d ∧
    ∀ k f f' f'', K.J c k f f' → K.J d k f' f'' → K.J e k f f'' := by
  refine ⟨⟨c.σ.trans d.σ, c.y, d.y', d.h * c.h.map d.σ, d.σ c.s * d.s, c.ok.1, d.ok.2.1,
    mul_mem12 d.ok.2.2.1 (map_mem7 (d.σ : ℂ →+* ℂ) c.ok.2.2.1), mul_ne_zero ((map_ne_zero _).2 c.ok.2.2.2.1) d.ok.2.2.2.1, ?_⟩,
    rfl, rfl, rfl, rfl, rfl, ?_, fun k f f' f'' => ?_⟩
  · show _ * ((D.bracket2 c.y).map c.σ).map d.σ = _ * ((D.bracket2 c.y).map c.σ).map d.σ
    rw [mul_assoc, mul_assoc, ← map_mul5, ← (contraction_of_conjugate c idealUnit ch).a, map_mul5 _ (D.bracket2 _), ← e, ← mul_assoc d.h, ← mul_assoc, (contraction_of_conjugate d idealUnit ch).a]
  · show d.σ c.s * d.s * (K.A.map star * (d.h * c.h.map d.σ) * ((E D c.y * K.B.map star).map c.σ).map d.σ).det =
      d.σ (c.s * (K.A.map star * c.h * (E D c.y * K.B.map star).map c.σ).det) *
        (d.s * (K.A.map star * d.h * (E D d.y * K.B.map star).map d.σ).det)
    rw [map_mul, mul_mul_mul_comm, d.σ.map_det, mul_comm (det _), ← det_mul, RingEquiv.mapMatrix_apply,
      Matrix.mul_assoc (_ * d.h), ← map_mul5, e, ← scaled_matrix_map_factorization K c idealUnit ch, map_mul5 _ c.h]
    simp only [Matrix.mul_assoc]
  · rw [jetCorrespondence_iff, jetCorrespondence_iff, jetCorrespondence_iff]
    refine fun ⟨p, _, h⟩ ⟨_, q, h'⟩ => ⟨p, q, fun w => ?_⟩
    rw [e] at h'
    show d.σ (c.σ (rankIndex K w k f c.y)) = (d.σ c.s * d.s) ^ k * rankIndex K _ k f'' d.y'
    rw [h, map_mul, map_pow, h', List.map_map, mul_pow, mul_assoc]
    congr 4
    exact funext fun x => Prod.ext rfl ((congrArg (d.h *ᵥ ·) (galois_comp_mulVec _ _ _)).trans (mulVec_mulVec _ _ _))
theorem trivial_galois_correspondence (hbMem : N.AdaptedValuationEstimates) (e : c.σ = .refl ℂ) : movesTo D c.h c.y c.y' ∧
    ∀ k f', isChartAnalyticAt D f' c.y' → K.J c k (K.lam c ^ k • weightedPullback D c.h k f') f' := by
  have m := contraction_of_conjugate c idealUnit ch
  obtain ⟨σ, y, y', G, s, hy, hy', a, s0, o⟩ := c
  obtain rfl : σ = .refl ℂ := e
  obtain ⟨d1, d2⟩ : D.pm y * G⁻¹ * D.pm y' = D.pm y * G⁻¹ ∧ D.pm y' * G * D.pm y = D.pm y' * G := hDualDerivations (RingHom.id ℂ) a m
  have q : N.ComplexStructureProjections.negIEigenproj (ad D.L ℂ (G *ᵥ permutationTags y)) = G * D.pm y * G⁻¹ :=
    (mul_nonsing_inv_cancel_right G _ a.1).symm.trans (congrArg (· * G⁻¹) (N.ComplexStructureProjections.minusProj_intertwine (a.2 _).symm))
  have t : movesTo D G y y' := ⟨hy', N.ComplexStructureProjections.plusProj_mulVec_of_eigen_I (N.ComplexStructureProjections.projection_relation (N.ComplexStructureProjections.ResidueVector hy') (by
    rw [q, mul_assoc G, mul_assoc G]
    exact congrArg _ d1) (by
      rw [q, ← mul_assoc, ← mul_assoc]
      exact (congrArg (· * G⁻¹) d2).trans (mul_nonsing_inv_cancel_right G _ a.1)))⟩
  refine ⟨t, fun k f' h => ?_⟩
  have C := hcLe2 idealUnit ch hbMem D K G a
  rw [jetCorrespondence_iff]
  refine ⟨chartAnalytic_smul ((C y hy y' t).2.2.2 k f' h).1 _, h, fun w => (jetCoeff_smul K hy ((C y hy y' t).2.2.2 k f' h).1 _ w).trans ?_⟩
  have n := automorphyFactor_ne_zero2 ch idealUnit hy a t
  have := (jetCorrespondence_closure (V := K.V) (σ := .refl ℂ) (τ := fun x => (x.1, G *ᵥ x.2)) (p := (1, K.cd y)) (p' := ((D.idx5 G y)⁻¹, K.cd y'))
    {b | ∃ u, isChartAnalyticAt D u y' ∧ b = (K.hat k (weightedPullback D G k u), K.hat k u)} (by
      rintro _ ⟨u, hu, rfl⟩
      have h1 := ((C y hy y' t).2.2.2 k u hu).1
      have h2 := derivative_hat_eventually K (k := k) hy' hu (D.idx5 G y)⁻¹
      refine ⟨analyticAt_hat K hy h1 _, analyticAt_hat K hy' hu _, ?_, fun x => ⟨_, Subring.subset_closure ⟨_, chartAnalytic_of_hat_analytic K hy' (inv_ne_zero n)
        ((derivAlong_analyticAt (vectorField_analyticAt K) (analyticAt_hat K hy' hu _)).congr (h2 (x.1, G *ᵥ x.2))), rfl⟩,
          (derivative_hat_eventually K hy h1 _ x).trans (hat_eventuallyEq K hy ?_ _), h2 _⟩⟩
      · show 1 ^ k * weightedPullback D G k u (K.pt (K.cd y)) = _ ^ k * u (K.pt (K.cd y'))
        rw [(K.bij.2 y hy).2.1, (K.bij.2 y' hy').2.1, weightedPullback, (C y hy y' t).1, one_pow, one_mul, inv_pow, div_eq_inv_mul]
      · obtain ⟨φ, hu⟩ := hu
        filter_upwards [(tendsto_const_nhds.prodMk tendsto_id).eventually ((C y hy y' t).2.1 _ (DegreeCompatible.controlled_approx_of_same_point ch hu hy')),
          self_mem_nhdsWithin] with z r hz
        rw [Pi.add_apply, ((C z hz _ (r a).1).2.2.2 k u ⟨φ, (r a).2.2⟩).2]
        simp only [weightedPullback, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_div, mul_div_assoc])
    _ (Subring.subset_closure ⟨f', h, rfl⟩)).2.2 w
  refine (congrArg₂ (· ^ k * ·) (congrArg (s * ·) ((congrArg det (Matrix.mul_assoc _ _ _).symm).trans (matrixPointMap_eq_det K G y).symm))
    (this.trans (aevalTower_aeval_scaled_hat_eq_pow_mul_rankIndex K hy' h _ _))).trans ?_
  rw [← mul_assoc, ← mul_pow, mul_inv_cancel_right₀ n]
  rfl

omit K c in
theorem conjugation_data_laws_hold (hbMem : N.AdaptedValuationEstimates) : ConjugationDataLaws := fun D K c => by
  obtain ⟨d, d1, d2, d3, hdBound, hdCoprime, hdHeight, t1, t2⟩ := exists_inverse_correspondence K c idealUnit ch
  have sc : Function.Surjective c.τ := fun x => ⟨_, t2 x⟩
  refine ⟨right_ne_zero_of_mul_eq_one hdCoprime, ⟨Function.LeftInverse.injective t1, sc⟩,
    pm_mulVec_eq_zero_iff_and_trace_eq (c.σ : ℂ →+* ℂ) c.ok.1 c.ok.2.2.1 (contraction_of_conjugate c idealUnit ch), fun k f f' h => ?_, fun _ _ _ _ _ _ => jetCorrespondence_homogeneous_eval K c, fun t n => ?_,
    ⟨d, d1, d2, d3, hdBound, hdCoprime, hdHeight⟩, exists_composed_correspondence K c idealUnit ch, fun e => ?_, fun G a y hy y' t => ?_⟩
  · obtain ⟨S, m, o⟩ := ring K c
    refine ⟨((jetCorrespondence_iff K c).1 h).1, ((jetCorrespondence_iff K c).1 h).2.1, ?_, fun _ => jetCorrespondence_unique_target K c sc h, fun l g g' a h' => ⟨?_, ?_⟩⟩
    · have : c.σ (1 ^ k * f (K.pt (K.cd c.y))) = c.s ^ k * f' (K.pt (K.cd c.y')) := h.2.2 []
      rwa [(K.bij.2 _ c.ok.1).2.1, (K.bij.2 _ c.ok.2.1).2.1, one_pow, one_mul] at this
    · have e : ∀ f g : ComplexFunction2 D, K.hat (k + l) (f * g) = K.hat k f * K.hat l g := fun f g => funext fun q =>
        (congrArg (· * _) (pow_add _ _ _)).trans (mul_mul_mul_comm _ _ _ _)
      rw [LocalAlgebraicChart.J, e, e]
      exact (m _ _).1 (mul_mem ((m _ _).2 h) ((m _ _).2 h'))
    · rintro rfl
      have e : ∀ (a : ℂ) (f g : ComplexFunction2 D), K.hat k (a • f + g) = (fun _ => a) * K.hat k f + K.hat k g := fun a f g =>
        funext fun q => (mul_add _ _ _).trans (congrArg (· + _) (mul_left_comm _ _ _))
      rw [LocalAlgebraicChart.J, e, e]
      exact (m _ _).1 (add_mem (mul_mem (o a) ((m _ _).2 h)) ((m _ _).2 h'))
  · refine ⟨⟨c.σ, c.y, c.y', c.h, c.s * t, c.ok.1, c.ok.2.1, c.ok.2.2.1, mul_ne_zero c.ok.2.2.2.1 n, c.ok.2.2.2.2⟩,
      rfl, rfl, rfl, rfl, rfl, fun k f f' => ?_⟩
    have e : ∀ (h : isChartAnalyticAt D f' c.y') w, (c.s * t) ^ k * rankIndex K w k f' c.y' = c.s ^ k * rankIndex K w k (t ^ k • f') c.y' :=
      fun h w => by rw [jetCoeff_smul K c.ok.2.1 h, mul_pow, mul_assoc]
    rw [jetCorrespondence_iff, jetCorrespondence_iff]
    refine ⟨fun ⟨p, q, h⟩ => ⟨p, chartAnalytic_smul q _, fun w => (h w).trans (e q _)⟩, fun ⟨p, q, h⟩ => ?_⟩
    have q' := chartAnalytic_smul q (t ^ k)⁻¹
    rw [inv_smul_smul₀ (pow_ne_zero k n)] at q'
    exact ⟨p, q', fun w => (h w).trans (e q' _).symm⟩
  · obtain ⟨t, h⟩ := trivial_galois_correspondence K c idealUnit ch hbMem e
    refine ⟨t, fun k f f' => ⟨fun j => ?_, fun ⟨p, q⟩ => IsGaloisJetCorrespondence.congr (h k f' p) (hat_eventuallyEq K c.ok.1 q.symm _) .rfl⟩⟩
    have p := ((jetCorrespondence_iff K c).1 j).2.1
    exact ⟨p, d3 ▸ (jetCorrespondence_unique_target K d (fun x => ⟨_, t1 x⟩) ((hdHeight _ _ _).1 j)).1 ((hdHeight _ _ _).1 (h k f' p))⟩
  · have n := automorphyFactor_ne_zero2 ch idealUnit hy a t
    exact ⟨⟨.refl ℂ, y, y', G, (D.idx5 G y)⁻¹, hy, t.1, a, inv_ne_zero n, (mul_assoc _ _ _).trans (EntrywiseAnalyticAt.P.modularAction hy a t).a⟩,
      rfl, rfl, rfl, rfl, (congrArg (_ * ·) ((congrArg det (Matrix.mul_assoc _ _ _).symm).trans (matrixPointMap_eq_det K G y).symm)).trans
        (inv_mul_cancel₀ n)⟩

end PureShimura2.scaleFactor5.ChartVectorFieldCalculus
