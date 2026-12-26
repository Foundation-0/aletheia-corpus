/- Reading edition
Establishes algebraic closure properties of homogeneous automorphic-type function spaces,
multilinear identities for a bordered determinant, and chart-based derivation rules
including product, chain, and linearity laws for a Wronskian.
-/

import P.PureShimura.M.ModelValuationInterfaceStatements
import P.PureShimura.W.WeightedConeIntegralRelation
import P.PureShimura.P.PolynomialGrowthHolomorphicAlgebra
import P.PureShimura.C.ComplexStructureProjectorAlgebra

set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModelValuationsAndHeights.K
open Matrix MvPolynomial W Filter Topology

section
variable {e : ℕ} {R : Type} [CommRing R]
def dyadicScale (x : Fin (e + 1) → R) (l : Fin (e + 1) → Fin e → R) : R := (of fun j => (Fin.cons (x j) (l j) : Fin (e + 1) → R)).det
theorem eq_head_mul_det_of_first_row_zero (x : Fin (e + 1) → R) (l : Fin (e + 1) → Fin e → R) (h : ∀ a, l 0 a = 0) :
    dyadicScale x l = x 0 * (of fun j => l j.succ).det := by
  rw [dyadicScale, det_succ_row_zero, Fin.sum_univ_succ, Finset.sum_eq_zero fun a _ => by simp [h], add_zero, Fin.val_zero, pow_zero, one_mul]
  rfl
theorem det_cons_scale_shear (g : R) (μ : Fin e → R) (x : Fin (e + 1) → R) (l : Fin (e + 1) → Fin e → R) :
    dyadicScale (fun j => g * x j) (fun j a => g * l j a + x j * μ a) = g ^ (e + 1) * dyadicScale x l := by
  have h : dyadicScale (Fin.cons g μ) (Fin.cons 0 (g • (1 : Matrix (Fin e) (Fin e) R))) = g * (g • (1 : Matrix (Fin e) (Fin e) R)).det :=
    eq_head_mul_det_of_first_row_zero _ _ fun _ => rfl
  rw [det_smul, det_one, mul_one, Fintype.card_fin, ← pow_succ'] at h
  rw [← h, mul_comm]
  refine Eq.trans (congrArg det (Matrix.ext fun j a => ?_)) ((det_mul _ _).trans (congrArg _ (det_transpose _)))
  rw [mul_apply, Fin.sum_univ_succ]
  cases a using Fin.cases with
  | zero => exact ((add_eq_left.2 (Finset.sum_eq_zero fun i _ => mul_zero _)).trans (mul_comm _ _)).symm
  | succ a =>
    show g * l j a + x j * μ a = x j * μ a + ∑ i, l j i * (g * (1 : Matrix (Fin e) (Fin e) R) a i)
    simp only [one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    ring
theorem det_cons_linear_combination {κ : Type} [Fintype κ] (A : Fin (e + 1) → κ → R) (x : κ → R) (l : κ → Fin e → R) :
    dyadicScale (fun j => ∑ i, A j i * x i) (fun j a => ∑ i, A j i * l i a) = ∑ J : Fin (e + 1) → κ, (∏ j, A j (J j)) * dyadicScale (x ∘ J) (l ∘ J) := by
  classical
  have h := (detRowAlternating (n := Fin (e + 1)) (R := R)).toMultilinearMap.map_sum
    fun j i => A j i • (Fin.cons (x i) (l i) : Fin (e + 1) → R)
  simp only [MultilinearMap.map_smul_univ, smul_eq_mul] at h
  refine Eq.trans (congrArg det (Matrix.ext fun j a => ?_)) h
  cases a using Fin.cases <;> simp
theorem hasDerivAt_mvPolynomial_eval {σ : Type} [Fintype σ] {z : ℂ → σ → ℂ} {s : ℂ} {z' : σ → ℂ} (h : ∀ o, HasDerivAt (z · o) (z' o) s)
    (F : MvPolynomial σ ℂ) : HasDerivAt (fun s => eval (z s) F) (∑ o, eval (z s) (pderiv o F) * z' o) s := by
  classical
  induction F using MvPolynomial.induction_on with
  | C r => simpa using hasDerivAt_const s r
  | add p q hp hq => simpa only [map_add, add_mul, Finset.sum_add_distrib] using hp.fun_add hq
  | mul_X p o hp =>
    simp only [map_mul, eval_X]
    refine (hp.fun_mul (h o)).congr_deriv ?_
    simp only [pderiv_mul, map_add, map_mul, eval_X, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    refine congrArg₂ _ (Finset.sum_congr rfl fun _ _ => by ring) ?_
    rw [Finset.sum_eq_single o (fun i _ h => by rw [pderiv_X_of_ne h.symm]; simp) (by simp)]
    simp
end

variable {D : Datum2} {M M' k k' : ℕ} {f g : Vec2 D.n ℝ → ℂ} {y : Vec2 D.n ℝ}
theorem homogeneous_congr (h : D.IsAutomorphicForm M k f) (e : ∀ y ∈ D.X, g y = f y) : D.IsAutomorphicForm M k g := by
  refine ⟨EntrywiseAnalyticAt.P.mem_polynomialGrowth_of_eqOn h.1 e, fun γ hγ y hy => ?_⟩
  rw [e y hy, e _ (EntrywiseAnalyticAt.P.arithmeticAction_mem_of_terms (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.isAut_of_mem_congruence hγ) hy), h.2 γ hγ y hy]
theorem homogeneousCoefficients_const (c : ℂ) : D.IsAutomorphicForm M 0 fun _ => c := by
  exact ⟨(EntrywiseAnalyticAt.P.relMatrix D).algebraMap_mem c, fun _ _ _ _ => by simp⟩
theorem homogeneous_mul (h : D.IsAutomorphicForm M k f) (h' : D.IsAutomorphicForm M k' g) : D.IsAutomorphicForm M (k + k') fun y => f y * g y := by
  exact ⟨(EntrywiseAnalyticAt.P.relMatrix D).mul_mem h.1 h'.1, fun γ hγ y hy => by simp only [h.2 γ hγ y hy, h'.2 γ hγ y hy]; ring⟩
theorem homogeneous_const_mul (c : ℂ) (h : D.IsAutomorphicForm M k f) : D.IsAutomorphicForm M k fun y => c * f y := by
  simpa using homogeneous_mul (homogeneousCoefficients_const c) h
theorem homogeneous_sum2 {ι : Type} (s : Finset ι) {F : ι → Vec2 D.n ℝ → ℂ} (h : ∀ i ∈ s, D.IsAutomorphicForm M k (F i)) : D.IsAutomorphicForm M k fun y => ∑ i ∈ s, F i y := by
  refine ⟨Finset.sum_fn s F ▸ (EntrywiseAnalyticAt.P.relMatrix D).sum_mem fun i hi => (h i hi).1, fun γ hγ y hy => ?_⟩
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => (h i hi).2 γ hγ y hy
theorem homogeneous_prod2 {ι : Type} (s : Finset ι) {F : ι → Vec2 D.n ℝ → ℂ} {a : ι → ℕ} (h : ∀ i ∈ s, D.IsAutomorphicForm M (a i) (F i)) :
    D.IsAutomorphicForm M (∑ i ∈ s, a i) fun y => ∏ i ∈ s, F i y := by
  refine ⟨Finset.prod_fn s F ▸ (EntrywiseAnalyticAt.P.relMatrix D).prod_mem fun i hi => (h i hi).1, fun γ hγ y hy => ?_⟩
  simp only [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i hi => (h i hi).2 γ hγ y hy
theorem homogeneous_pow3 (h : D.IsAutomorphicForm M k f) (n : ℕ) : D.IsAutomorphicForm M (n * k) fun y => f y ^ n := by
  simpa using homogeneous_prod2 (Finset.range n) fun _ _ => h
theorem homogeneous_eval_weighted {σ : Type} {wt : σ → ℕ} {u : Vec2 D.n ℝ → σ → ℂ} (h : ∀ o, D.IsAutomorphicForm M (k * wt o) (u · o)) {P : MvPolynomial σ ℂ} {j : ℕ}
    (hP : IsWeightedHomogeneous wt P j) : D.IsAutomorphicForm M (k * j) fun y => eval (u y) P := by
  simp only [eval_eq]
  refine homogeneous_sum2 _ fun μ hμ => homogeneous_const_mul _ ?_
  rw [← hP (mem_support_iff.1 hμ), Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
  exact homogeneous_prod2 _ fun o _ => by rw [smul_eq_mul, mul_left_comm]; exact homogeneous_pow3 (h o) _
theorem homogeneous_of_dvd_level (h : D.IsAutomorphicForm M k f) (d : M ∣ M') : D.IsAutomorphicForm M' k f := by
  refine ⟨h.1, fun γ hγ => h.2 γ (Subgroup.closure_mono ?_ hγ)⟩
  rintro _ ⟨a, b⟩
  exact ⟨a, fun i j => (Int.natCast_dvd_natCast.2 d).trans (b i j)⟩

variable (D) in
def holomorphicAtIdentitySubalgebra : Subalgebra ℂ (Vec2 D.n ℝ → ℂ) where
  carrier := {f | D.IsHolomorphicAtIdentity f}
  mul_mem' := fun ⟨φ, a, b⟩ ⟨φ', a', b'⟩ => ⟨φ * φ', a.mul a', fun y hy => congrArg₂ (· * ·) (b y hy) (b' y hy)⟩
  add_mem' := fun ⟨φ, a, b⟩ ⟨φ', a', b'⟩ => ⟨φ + φ', a.add a', fun y hy => congrArg₂ (· + ·) (b y hy) (b' y hy)⟩
  algebraMap_mem' := fun r => ⟨fun _ => r, differentiableOn_const r, fun _ _ => rfl⟩
theorem analytic_eval {σ K : Type} [CommRing K] (φ : K →+* ℂ) {u : Vec2 D.n ℝ → σ → ℂ} (h : ∀ o, D.IsHolomorphicAtIdentity (u · o)) (P : MvPolynomial σ K) :
    D.IsHolomorphicAtIdentity fun y => eval₂ φ (u y) P := by
  induction P using MvPolynomial.induction_on with
  | C r => simpa using (show D.IsHolomorphicAtIdentity fun _ => φ r from (holomorphicAtIdentitySubalgebra D).algebraMap_mem _)
  | add p q hp hq => simp only [eval₂_add]; exact (holomorphicAtIdentitySubalgebra D).add_mem hp hq
  | mul_X p o hp => simp only [eval₂_mul, eval₂_X]; exact (holomorphicAtIdentitySubalgebra D).mul_mem hp (h o)

variable (D) in
structure complementDigitSum (β : Fin (domainComplexDimension D) → Vec2 D.n ℂ) (cd : Vec2 D.n ℝ → Fin (domainComplexDimension D) → ℂ) : Prop where
  bs : ExpansionTermIndex D β
  op : IsOpen (SampleDomain D β)
  intCast_mulVec_eq : Convex ℝ (SampleDomain D β)
  cp : ContinuousOn (point2 D β) (SampleDomain D β)
  cc : ContinuousOn cd D.X
  co : ∀ y ∈ D.X, ∑ i, cd y i • β i = D.co D.y₀ y
  mem : ∀ v ∈ SampleDomain D β, point2 D β v ∈ D.X ∧ cd (point2 D β v) = v
  inv : ∀ y ∈ D.X, cd y ∈ SampleDomain D β ∧ point2 D β (cd y) = y
variable {β : Fin (domainComplexDimension D) → Vec2 D.n ℂ} {cd : Vec2 D.n ℝ → Fin (domainComplexDimension D) → ℂ}
theorem ex (h : ModelChartReductionBridge) (hβ : ExpansionTermIndex D β) : ∃ cd, complementDigitSum D β cd := by
  obtain ⟨-, inj, h1⟩ := h D
  obtain ⟨a, b, -, c, cd, d, e⟩ := h1 β hβ
  refine ⟨cd, hβ, a, b, c, d, e, fun v hWitness => ?_, fun y hy => ⟨⟨y, hy, (e y hy).symm⟩, ?_⟩⟩
  · obtain ⟨h2, h3⟩ := Function.invFunOn_pos (f := D.co D.y₀) (s := D.X) hWitness
    exact ⟨h2, hβ.1.fintypeLinearCombination_injective ((e _ h2).trans h3)⟩
  · rw [point2, e y hy]
    exact inj.leftInvOn_invFunOn hy
variable (c : complementDigitSum D β cd)
include c
theorem complementDigitSum.holomorphic : D.IsHolomorphicAtIdentity f ↔ DifferentiableOn ℂ (fun v => f (point2 D β v)) (SampleDomain D β) := by
  refine ⟨fun ⟨φ, a, b⟩ => ?_, fun h => ?_⟩
  · refine (a.comp (f := fun v : Fin (domainComplexDimension D) → ℂ => ∑ i, v i • β i) (by fun_prop) fun v hWitness => hWitness).congr fun v hWitness => ?_
    rw [b _ (c.mem v hWitness).1, ← c.co _ (c.mem v hWitness).1, (c.mem v hWitness).2]
    rfl
  · obtain ⟨l, e⟩ := (Fintype.linearCombination ℂ β).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 c.bs.1.fintypeLinearCombination_injective)
    have e' : ∀ y ∈ D.X, l (D.co D.y₀ y) = cd y := fun y hy => by
      rw [← c.co y hy]; exact LinearMap.congr_fun e _
    exact ⟨fun ξ => f (point2 D β (l ξ)), h.comp l.toContinuousLinearMap.differentiableOn (by
      rintro _ ⟨y, hy, rfl⟩; exact (e' y hy).symm ▸ (c.inv y hy).1), fun y hy => by simp only [e' y hy, (c.inv y hy).2]⟩
theorem complementDigitSum.hAnalytic2 (h : D.IsHolomorphicAtIdentity f) : AnalyticOnNhd ℂ (fun v => f (point2 D β v)) (SampleDomain D β) := by
  exact fun v hWitness => HermitianTransfer.DomainAnalyticity.hAnalytic2 (c.holomorphic.1 h) (c.op.mem_nhds hWitness)
theorem complementDigitSum.continuous_level_four_map (h : D.IsHolomorphicAtIdentity f) : ContinuousOn f D.X := by
  exact ((c.holomorphic.1 h).continuousOn.comp c.cc fun y hy => (c.inv y hy).1).congr fun y hy => congrArg f (c.inv y hy).2.symm
theorem complementDigitSum.derivation_eq_deriv_line (hy : y ∈ D.X) (i : Fin (domainComplexDimension D)) (f : Vec2 D.n ℝ → ℂ) :
    directionalDeriv D (β i) f y = deriv (fun s : ℂ => f (point2 D β (cd y + s • Pi.single i 1))) 0 := by
  simp [directionalDeriv, point2, add_smul, Finset.sum_add_distrib, c.co y hy, Pi.single_apply, ite_smul]
theorem complementDigitSum.hasDerivAt_coord (hy : y ∈ D.X) (i : Fin (domainComplexDimension D)) (h : DifferentiableAt ℂ (fun v => f (point2 D β v)) (cd y)) :
    HasDerivAt (fun s : ℂ => f (point2 D β (cd y + s • Pi.single i 1)))
      (fderiv ℂ (fun v => f (point2 D β v)) (cd y) (Pi.single i 1)) 0 := by
  exact h.hasFDerivAt.hasLineDerivAt (Pi.single i 1)
theorem complementDigitSum.coordinateTransformDerivatives (h : D.IsHolomorphicAtIdentity f) (hy : y ∈ D.X) (i : Fin (domainComplexDimension D)) :
    directionalDeriv D (β i) f y = fderiv ℂ (fun v => f (point2 D β v)) (cd y) (Pi.single i 1) := by
  rw [c.derivation_eq_deriv_line hy, (c.hasDerivAt_coord hy i (c.hAnalytic2 h _ (c.inv y hy).1).differentiableAt).deriv]
theorem complementDigitSum.hasDerivAt_coordinate_shift (h : D.IsHolomorphicAtIdentity f) (hy : y ∈ D.X) (i : Fin (domainComplexDimension D)) :
    HasDerivAt (fun s : ℂ => f (point2 D β (cd y + s • Pi.single i 1))) (directionalDeriv D (β i) f y) 0 := by
  exact c.coordinateTransformDerivatives h hy i ▸ c.hasDerivAt_coord hy i (c.hAnalytic2 h _ (c.inv y hy).1).differentiableAt
theorem complementDigitSum.derivation_congr (e : ∀ y ∈ D.X, f y = g y) (hy : y ∈ D.X) (i : Fin (domainComplexDimension D)) : directionalDeriv D (β i) f y = directionalDeriv D (β i) g y := by
  rw [c.derivation_eq_deriv_line hy, c.derivation_eq_deriv_line hy]
  refine EventuallyEq.deriv_eq ?_
  have : Tendsto (fun s : ℂ => cd y + s • (Pi.single i 1 : Fin (domainComplexDimension D) → ℂ)) (𝓝 0) (𝓝 (cd y)) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  filter_upwards [this.eventually (c.op.mem_nhds (c.inv y hy).1)] with s hs
  exact e _ (c.mem _ hs).1
theorem complementDigitSum.derivation_eval_poly {σ : Type} [Fintype σ] {u : Vec2 D.n ℝ → σ → ℂ} (h : ∀ o, D.IsHolomorphicAtIdentity (u · o)) (P : MvPolynomial σ ℂ) (hy : y ∈ D.X)
    (i : Fin (domainComplexDimension D)) : directionalDeriv D (β i) (fun x => eval (u x) P) y = ∑ o, eval (u y) (pderiv o P) * directionalDeriv D (β i) (u · o) y := by
  rw [c.derivation_eq_deriv_line hy, (hasDerivAt_mvPolynomial_eval (z := fun s => u (point2 D β (cd y + s • Pi.single i 1))) (fun o => c.hasDerivAt_coordinate_shift (h o) hy i) P).deriv,
    zero_smul, add_zero, (c.inv y hy).2]
theorem complementDigitSum.posDef_map_mul (h : D.IsHolomorphicAtIdentity f) (h' : D.IsHolomorphicAtIdentity g) (hy : y ∈ D.X) (i : Fin (domainComplexDimension D)) :
    directionalDeriv D (β i) (fun x => f x * g x) y = f y * directionalDeriv D (β i) g y + g y * directionalDeriv D (β i) f y := by
  rw [c.derivation_eq_deriv_line hy, ((c.hasDerivAt_coordinate_shift h hy i).fun_mul (c.hasDerivAt_coordinate_shift h' hy i)).deriv, zero_smul, add_zero, (c.inv y hy).2]
  ring
theorem complementDigitSum.derivation_linear_combination {σ : Type} [Fintype σ] {u : Vec2 D.n ℝ → σ → ℂ} (h : ∀ o, D.IsHolomorphicAtIdentity (u · o)) (a : σ → ℂ) (hy : y ∈ D.X)
    (i : Fin (domainComplexDimension D)) : directionalDeriv D (β i) (fun x => ∑ o, a o * u x o) y = ∑ o, a o * directionalDeriv D (β i) (u · o) y := by
  rw [c.derivation_eq_deriv_line hy, (HasDerivAt.fun_sum fun o _ => (c.hasDerivAt_coordinate_shift (h o) hy i).const_mul (a o)).deriv]
theorem complementDigitSum.holomorphic_derivation (h : D.IsHolomorphicAtIdentity f) (i : Fin (domainComplexDimension D)) : D.IsHolomorphicAtIdentity (directionalDeriv D (β i) f) := by
  refine c.holomorphic.2 ((((c.hAnalytic2 h).fderiv.differentiableOn).clm_apply (differentiableOn_const (Pi.single i 1))).congr fun v hWitness => ?_)
  rw [c.coordinateTransformDerivatives h (c.mem v hWitness).1, (c.mem v hWitness).2]
theorem complementDigitSum.wronskian_linear_combination {κ : Type} [Fintype κ] {z : Vec2 D.n ℝ → κ → ℂ} (h : ∀ i, D.IsHolomorphicAtIdentity (z · i)) (A : Fin (domainComplexDimension D + 1) → κ → ℂ)
    (hy : y ∈ D.X) : directionalJetDet D β (fun x j => ∑ i, A j i * z x i) y =
      ∑ J : Fin (domainComplexDimension D + 1) → κ, (∏ j, A j (J j)) * directionalJetDet D β (fun x => z x ∘ J) y := by
  refine Eq.trans ?_ (det_cons_linear_combination A (z y) fun i a => directionalDeriv D (β a) (z · i) y)
  simp only [directionalJetDet, dyadicScale, c.derivation_linear_combination h _ hy]
theorem complementDigitSum.wronskian_mul {s : Vec2 D.n ℝ → Fin (domainComplexDimension D + 1) → ℂ} (h : ∀ j, D.IsHolomorphicAtIdentity (s · j)) (hg : D.IsHolomorphicAtIdentity g) (hy : y ∈ D.X) :
    directionalJetDet D β (fun x j => g x * s x j) y = g y ^ (domainComplexDimension D + 1) * directionalJetDet D β s y := by
  refine Eq.trans ?_ (det_cons_scale_shear (g y) (fun a => directionalDeriv D (β a) g y) (s y) fun j a => directionalDeriv D (β a) (s · j) y)
  simp only [directionalJetDet, dyadicScale, c.posDef_map_mul hg (h _) hy]
theorem complementDigitSum.modelPoint {ι : Type} [Countable ι] (F : ι → Vec2 D.n ℝ → ℂ) (h : ∀ i, D.IsHolomorphicAtIdentity (F i)) :
    ∃ y ∈ D.X, ∀ i, F i y = 0 → ∀ x ∈ D.X, F i x = 0 := by
  have := c.op.locallyCompactSpace
  have : Nonempty (SampleDomain D β) := ⟨⟨_, (c.inv _ EntrywiseAnalyticAt.P.base_point_mem_domain).1⟩⟩
  obtain ⟨v, hWitness⟩ := (dense_iInter_of_isOpen (f := fun i : {i // ¬∀ x ∈ D.X, F i x = 0} => {v : SampleDomain D β | F i (point2 D β v) ≠ 0})
    (fun i => isOpen_ne_fun (c.holomorphic.1 (h i)).continuousOn.restrict continuous_const) fun i v => by_contra fun hn => i.2 fun x hx => by
      rw [mem_closure_iff_frequently, not_frequently] at hn
      have h1 : ∀ᶠ w in 𝓝 v.1, F i (point2 D β w) = 0 := by
        rw [← c.op.isOpenEmbedding_subtypeVal.map_nhds_eq]
        exact hn.mono fun w hw => not_not.1 hw
      rw [← (c.inv x hx).2]
      exact (c.hAnalytic2 (h i)).eqOn_zero_of_preconnected_of_eventuallyEq_zero c.intCast_mulVec_eq.isPreconnected v.2 h1 (c.inv x hx).1).nonempty
  exact ⟨_, (c.mem _ v.2).1, fun i h0 => by_contra fun hn => Set.mem_iInter.1 hWitness ⟨i, hn⟩ h0⟩
theorem complementDigitSum.eq_zero_of_eventually_zero_convex (h : D.IsHolomorphicAtIdentity f) (h' : D.IsHolomorphicAtIdentity g) (e : ∀ y ∈ D.X, f y * g y = 0) : (∀ y ∈ D.X, f y = 0) ∨ ∀ y ∈ D.X, g y = 0 := by
  obtain ⟨y, hy, h1⟩ := c.modelPoint (fun b : Bool => cond b f g) fun b => by cases b <;> assumption
  exact (mul_eq_zero.1 (e y hy)).imp (h1 true) (h1 false)
theorem complementDigitSum.scaleChain {r w Δ : ℕ} {z : Vec2 D.n ℝ → Fin r → ℂ} (E : CoordinateRankEmbedding D M w z Δ) (M0 : 0 < M') (hK6 : 0 < k) {σ : Type} {wt : σ → ℕ}
    {u : Vec2 D.n ℝ → σ → ℂ} (h : ∀ o, D.IsAutomorphicForm M' (k * wt o) (u · o)) {Q Q' : ℕ} {S : Set _} (hS : HolomorphicGrowth D M' Q' S) (hQ : k * Q ≤ Q')
    {B : ℝ} (hB : ∀ y ∈ S, ∃ l : ℂ, l ≠ 0 ∧ ∀ i, IsBoundedAlgebraic B (l ^ wt i * u y i)) {Δ' : ℕ} (hΔ : Δ * M' ^ D.n ^ 2 * k ^ domainComplexDimension D ≤ Δ') :
    Condition D.X wt u (domainComplexDimension D) Δ' Q B := by
  refine ⟨fun j j' P P' a b e => c.eq_zero_of_eventually_zero_convex (homogeneous_eval_weighted h a).1.1 (homogeneous_eval_weighted h b).1.1 fun y hy => (map_mul _ _ _).symm.trans (e y hy),
    fun j n P a b => (E.dim M' _ n _ M0 (fun i => homogeneous_eval_weighted h (a i)) b).trans (le_trans ?_ (Nat.mul_le_mul_right _ hΔ)),
    S, hS.1, hB, fun j hj P a => hS.2 _ ((Nat.mul_le_mul_left k hj).trans hQ) _ (homogeneous_eval_weighted h a)⟩
  rw [mul_assoc _ (k ^ _), ← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by rw [mul_add]; omega) _)

end PureShimura2.ModelValuationsAndHeights.K
