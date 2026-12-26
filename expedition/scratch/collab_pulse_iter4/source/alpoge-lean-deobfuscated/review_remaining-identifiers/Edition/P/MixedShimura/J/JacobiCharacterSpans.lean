/- Reading edition
Defines exponential trace characters and the transport predicate for holomorphic functions
on mixed spaces, proving closure under sums, products and powers, and spans of such
functions with finite decompositions.
-/

import P.MixedShimura.M.MixedActionStructuralFacts

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.ProjectiveTransfer
open Matrix Complex Siegel2 MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def isHolomorphicOnMixed (f : CoordinateFamily (g + r) → ℂ) : Prop :=
  DifferentiableOn ℂ (fun T : Fin (g + r) → Fin (g + r) → ℂ => f (Matrix.of T)) {T | Matrix.of T ∈ siegelBlockMatrices g r}
def traceCharacter (μ : ReducedFourVertexData r ℚ) (S : CoordinateFamily r) : ℂ := hIdem4 (μ.map (Rat.cast : ℚ → ℂ) * S).trace
theorem tailWitt_add_right (μ : ReducedFourVertexData r ℚ) (S S' : CoordinateFamily r) : traceCharacter μ (S + S') = traceCharacter μ S * traceCharacter μ S' := by
  rw [traceCharacter, Matrix.mul_add, trace_add]; exact CongruenceAndGaloisLifting.ex_add _ _
theorem tailWitt_add_left (μ μ' : ReducedFourVertexData r ℚ) (S : CoordinateFamily r) : traceCharacter (μ + μ') S = traceCharacter μ S * traceCharacter μ' S := by
  rw [traceCharacter, Matrix.map_add _ Rat.cast_add, Matrix.add_mul, trace_add]; exact CongruenceAndGaloisLifting.ex_add _ _
theorem tailWitt_zero_left (S : CoordinateFamily r) : traceCharacter 0 S = 1 := by simp [traceCharacter, hIdem4]
theorem tailWitt_zero_right (μ : ReducedFourVertexData r ℚ) : traceCharacter μ 0 = 1 := by simp [traceCharacter, hIdem4]
theorem norm_tailWitt (μ : ReducedFourVertexData r ℚ) (S : CoordinateFamily r) : ‖traceCharacter μ S‖ = Real.exp (-(2 * Real.pi * (realMatrix μ * S.map im).trace)) := by
  rw [traceCharacter, hIdem4, Complex.norm_exp]; congr 1
  simp [Matrix.trace, Matrix.mul_apply, realMatrix, im_sum, re_sum]
theorem norm_tailWitt_le (μ : ReducedFourVertexData r ℚ) (S : CoordinateFamily r) {b : ℝ} (h : ∀ i j, |(S i j).im| ≤ b) :
    ‖traceCharacter μ S‖ ≤ Real.exp (2 * Real.pi * (∑ i, ∑ j, |(μ i j : ℝ)|) * b) := by
  rw [norm_tailWitt, mul_assoc _ _ b, ← mul_neg]
  refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ((neg_le_abs _).trans ?_) (by positivity))
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_))
  rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h j i) (abs_nonneg _)

structure IsBoundedFourierJacobiFunction (M k : ℕ) (μ : ReducedFourVertexData r ℚ) (f : CoordinateFamily (g + r) → ℂ) : Prop where
  holomorphic : isHolomorphicOnMixed f
  idx : ∀ T ∈ siegelBlockMatrices g r, ∀ S : CoordinateFamily r, S.IsSymm → f (T + idempotent_combination_mul g S) = traceCharacter μ S * f T
  rowSchedule : ∃ C : ℝ, 0 ≤ C ∧ ∀ T ∈ siegelBlockMatrices g r, ‖f T‖ ≤ C * ‖thetaConstantAtLevel M (tau2 T)‖ ^ k * ‖traceCharacter μ (hSignSq T)‖
variable {M k k' : ℕ} {μ μ' : ReducedFourVertexData r ℚ} {f f' : CoordinateFamily (g + r) → ℂ} {Q Q' Q'' : Set (ReducedFourVertexData r ℚ)}
theorem IsBoundedFourierJacobiFunction.add (h : IsBoundedFourierJacobiFunction M k μ f) (h' : IsBoundedFourierJacobiFunction M k μ f') : IsBoundedFourierJacobiFunction M k μ (f + f') := by
  obtain ⟨C, p, b⟩ := h.rowSchedule
  obtain ⟨C', p', b'⟩ := h'.rowSchedule
  refine ⟨h.holomorphic.add h'.holomorphic, fun T a S s => by simp only [Pi.add_apply, h.idx T a S s, h'.idx T a S s, mul_add],
    C + C', add_nonneg p p', fun T a => (norm_add_le _ _).trans ?_⟩
  rw [add_mul, add_mul]; exact add_le_add (b T a) (b' T a)
theorem IsBoundedFourierJacobiFunction.mul (h : IsBoundedFourierJacobiFunction M k μ f) (h' : IsBoundedFourierJacobiFunction M k' μ' f') : IsBoundedFourierJacobiFunction M (k + k') (μ + μ') (f * f') := by
  obtain ⟨C, p, b⟩ := h.rowSchedule
  obtain ⟨C', p', b'⟩ := h'.rowSchedule
  refine ⟨h.holomorphic.mul h'.holomorphic, fun T a S s => by simp only [Pi.mul_apply, h.idx T a S s, h'.idx T a S s, tailWitt_add_left]; ring,
    C * C', mul_nonneg p p', fun T a => ?_⟩
  rw [Pi.mul_apply, norm_mul, tailWitt_add_left, norm_mul, pow_add]
  exact (mul_le_mul (b T a) (b' T a) (norm_nonneg _) (by positivity)).trans_eq (by ring)
theorem IsBoundedFourierJacobiFunction.const (c : ℂ) : IsBoundedFourierJacobiFunction M 0 0 (fun _ : CoordinateFamily (g + r) => c) :=
  ⟨differentiableOn_const _, by simp [tailWitt_zero_left], ‖c‖, norm_nonneg _, by simp [tailWitt_zero_left]⟩
theorem IsBoundedFourierJacobiFunction.one2 : IsBoundedFourierJacobiFunction M 0 0 (1 : CoordinateFamily (g + r) → ℂ) := IsBoundedFourierJacobiFunction.const 1
theorem IsBoundedFourierJacobiFunction.zero8 : IsBoundedFourierJacobiFunction M k μ (0 : CoordinateFamily (g + r) → ℂ) := ⟨differentiableOn_const _, by simp, 0, le_rfl, by simp⟩
theorem IsBoundedFourierJacobiFunction.smul (c : ℂ) (h : IsBoundedFourierJacobiFunction M k μ f) : IsBoundedFourierJacobiFunction M k μ (c • f) := by
  have := (IsBoundedFourierJacobiFunction.const c).mul h
  rwa [zero_add, zero_add] at this
theorem IsBoundedFourierJacobiFunction.pow (h : IsBoundedFourierJacobiFunction M k μ f) (n : ℕ) : IsBoundedFourierJacobiFunction M (n * k) (n • μ) (f ^ n) := by
  induction n with
  | zero => simpa using IsBoundedFourierJacobiFunction.one2
  | succ n ih => rw [pow_succ, succ_nsmul, Nat.succ_mul]; exact ih.mul h
theorem IsBoundedFourierJacobiFunction.abelianProd {ι : Type} (s : Finset ι) {k : ι → ℕ} {μ : ι → ReducedFourVertexData r ℚ} {f : ι → CoordinateFamily (g + r) → ℂ}
    (h : ∀ i, IsBoundedFourierJacobiFunction M (k i) (μ i) (f i)) : IsBoundedFourierJacobiFunction M (∑ i ∈ s, k i) (∑ i ∈ s, μ i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsBoundedFourierJacobiFunction.one2
  | insert a s ha ih => simp only [Finset.sum_insert ha, Finset.prod_insert ha]; exact (h a).mul ih

def uniformAuxiliaryCoordinateData (g M k : ℕ) (Q : Set (ReducedFourVertexData r ℚ)) : Submodule ℂ (CoordinateFamily (g + r) → ℂ) := Submodule.span ℂ {f | ∃ μ ∈ Q, IsBoundedFourierJacobiFunction M k μ f}
theorem IsBoundedFourierJacobiFunction.scheme_bound_of_auxiliary_inputs (h : IsBoundedFourierJacobiFunction M k μ f) (m : μ ∈ Q) : f ∈ uniformAuxiliaryCoordinateData g M k Q := Submodule.subset_span ⟨μ, m, h⟩
theorem linearMap_mem_span_of_generators (φ : (CoordinateFamily (g + r) → ℂ) →ₗ[ℂ] CoordinateFamily (g + r) → ℂ) (h : ∀ μ ∈ Q, ∀ f, IsBoundedFourierJacobiFunction M k μ f → φ f ∈ uniformAuxiliaryCoordinateData g M k' Q')
    (m : f ∈ uniformAuxiliaryCoordinateData g M k Q) : φ f ∈ uniformAuxiliaryCoordinateData g M k' Q' :=
  (Submodule.span_le (p := (uniformAuxiliaryCoordinateData g M k' Q').comap φ)).2 (by rintro f ⟨μ, a, b⟩; exact h μ a f b) m
theorem mul_mem_jacobiSpan (h : f ∈ uniformAuxiliaryCoordinateData g M k Q) (h' : f' ∈ uniformAuxiliaryCoordinateData g M k' Q') (q : ∀ a ∈ Q, ∀ b ∈ Q', a + b ∈ Q'') :
    f * f' ∈ uniformAuxiliaryCoordinateData g M (k + k') Q'' :=
  linearMap_mem_span_of_generators (LinearMap.mulRight ℂ f') (fun μ a f b => linearMap_mem_span_of_generators (LinearMap.mulLeft ℂ f)
    (fun μ' a' _ b' => (b.mul b').scheme_bound_of_auxiliary_inputs (q μ a μ' a')) h') h
def respectsWeights (𝒬 : ℕ → Set (ReducedFourVertexData r ℚ)) : Prop := 0 ∈ 𝒬 0 ∧ ∀ i j, ∀ a ∈ 𝒬 i, ∀ b ∈ 𝒬 j, a + b ∈ 𝒬 (i + j)
theorem prod_mem_jacobiSpan {𝒬 : ℕ → Set (ReducedFourVertexData r ℚ)} (q : respectsWeights 𝒬) {ι : Type} (s : Finset ι) {k d : ι → ℕ} {f : ι → CoordinateFamily (g + r) → ℂ}
    (h : ∀ i ∈ s, f i ∈ uniformAuxiliaryCoordinateData g M (k i) (𝒬 (d i))) : ∏ i ∈ s, f i ∈ uniformAuxiliaryCoordinateData g M (∑ i ∈ s, k i) (𝒬 (∑ i ∈ s, d i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsBoundedFourierJacobiFunction.one2.scheme_bound_of_auxiliary_inputs q.1
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha, Finset.prod_insert ha]
    exact mul_mem_jacobiSpan (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)) (q.2 _ _)
theorem pow_mem_jacobiSpan {𝒬 : ℕ → Set (ReducedFourVertexData r ℚ)} (q : respectsWeights 𝒬) {d : ℕ} (h : f ∈ uniformAuxiliaryCoordinateData g M k (𝒬 d)) (n : ℕ) :
    f ^ n ∈ uniformAuxiliaryCoordinateData g M (n * k) (𝒬 (n * d)) := by
  simpa using prod_mem_jacobiSpan q (Finset.range n) (k := fun _ => k) (d := fun _ => d) (f := fun _ => f) fun _ _ => h
theorem homogeneous_eval_mem_jacobiSpan {𝒬 : ℕ → Set (ReducedFourVertexData r ℚ)} (q : respectsWeights 𝒬) {κ : Type} [Fintype κ] {d n : ℕ} {x : CoordinateFamily (g + r) → κ → ℂ}
    (h : ∀ i, (fun T => x T i) ∈ uniformAuxiliaryCoordinateData g M k (𝒬 d)) {P : MvPolynomial κ ℂ} (hP : P.IsHomogeneous n) :
    (fun T => eval (x T) P) ∈ uniformAuxiliaryCoordinateData g M (n * k) (𝒬 (n * d)) := by
  have : (fun T => eval (x T) P) = ∑ m ∈ P.support, P.coeff m • ∏ i, (fun T => x T i) ^ m i := by
    funext T; simp [eval_eq']
  rw [this]
  refine Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ ?_
  have e : ∑ i, m i = n := by
    have := hP (mem_support_iff.1 hm)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at this
    simpa using this
  rw [← e, Finset.sum_mul, Finset.sum_mul]
  exact prod_mem_jacobiSpan q _ fun i _ => pow_mem_jacobiSpan q (h i) _
theorem exists_finsupp_decomposition (h : f ∈ uniformAuxiliaryCoordinateData g M k Q) : ∃ c : ReducedFourVertexData r ℚ →₀ (CoordinateFamily (g + r) → ℂ), (∀ μ, IsBoundedFourierJacobiFunction M k μ (c μ)) ∧
    (∀ μ ∈ c.support, μ ∈ Q) ∧ f = ∑ μ ∈ c.support, c μ := by
  classical
  change ∃ c : ReducedFourVertexData r ℚ →₀ (CoordinateFamily (g + r) → ℂ), _ ∧ _ ∧ f = c.sum fun _ u => u
  induction h using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨μ, a, b⟩ := hf
    refine ⟨Finsupp.single μ f, fun ν => ?_, fun ν h => ?_, by simp⟩
    · rw [Finsupp.single_apply]; split_ifs with e
      exacts [e ▸ b, IsBoundedFourierJacobiFunction.zero8]
    · exact Finset.mem_singleton.1 (Finsupp.support_single_subset h) ▸ a
  | zero => exact ⟨0, fun _ => IsBoundedFourierJacobiFunction.zero8, by simp, by simp⟩
  | add _ _ _ _ a b =>
    obtain ⟨c, x, y, rfl⟩ := a
    obtain ⟨c', x', y', rfl⟩ := b
    exact ⟨c + c', fun μ => (x μ).add (x' μ), fun μ h => (Finset.mem_union.1 (Finsupp.support_add h)).elim (y μ) (y' μ),
      (Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl).symm⟩
  | smul t _ _ a =>
    obtain ⟨c, x, y, rfl⟩ := a
    exact ⟨t • c, fun μ => (x μ).smul t, fun μ h => y μ (Finsupp.support_smul h), by
      rw [Finsupp.sum_smul_index' fun _ => rfl, Finsupp.smul_sum]⟩

def ratIndicator (μ : ReducedFourVertexData r ℚ) : Multiplicative (CoordinateFamily r) →* ℂ where
  toFun S := traceCharacter μ (S.toAdd + S.toAddᵀ)
  map_one' := by simp [tailWitt_zero_right]
  map_mul' S S' := by rw [← tailWitt_add_right, toAdd_mul, transpose_add]; congr 1; abel
theorem symm_eq_of_ratIndicator_eq (h : μ.IsSymm) (h' : μ'.IsSymm) (e : ratIndicator μ = ratIndicator μ') : μ = μ' := by
  ext i j
  have := congrArg norm (DFunLike.congr_fun e (Multiplicative.ofAdd (Matrix.single j i I)))
  have k : ∀ ν : ReducedFourVertexData r ℚ, ν.IsSymm → (realMatrix ν * (Matrix.single j i I + (Matrix.single j i I)ᵀ).map im).trace =
      2 * (ν i j : ℝ) := fun ν s => by
    have : (Matrix.single j i I + (Matrix.single j i I)ᵀ).map im = Matrix.single j i 1 + Matrix.single i j 1 := by
      ext a b; simp [Matrix.single_apply, apply_ite im, and_comm]
    rw [this, Matrix.mul_add, trace_add, trace_mul_single, trace_mul_single]
    simp [realMatrix, s.apply i j, two_mul]
  change ‖traceCharacter μ _‖ = ‖traceCharacter μ' _‖ at this
  rw [norm_tailWitt, norm_tailWitt, Real.exp_eq_exp, toAdd_ofAdd, k μ h, k μ' h'] at this
  have p := Real.pi_pos
  exact_mod_cast (by nlinarith : (μ i j : ℝ) = μ' i j)

def HasModularTransformationLaw (Γ : Subgroup (SubFamily (g + r))) (k : ℕ) (f : CoordinateFamily (g + r) → ℂ) : Prop :=
  ∀ γ ∈ Γ, ∀ T ∈ siegelBlockMatrices g r, f (act2 γ.1 T) = (den γ.1 T).det ^ k * f T
theorem split (H : FiniteCoords) {Γ : Subgroup (SubFamily (g + r))} (hΓ : ∀ γ ∈ Γ, FixesLowVectors γ) (h : f ∈ uniformAuxiliaryCoordinateData g M k' Q) (q : ∀ μ ∈ Q, μ.IsSymm)
    (i : HasModularTransformationLaw Γ k f) : ∃ (s : Finset (ReducedFourVertexData r ℚ)) (c : ReducedFourVertexData r ℚ → CoordinateFamily (g + r) → ℂ),
      (∀ μ ∈ s, μ ∈ Q ∧ IsBoundedFourierJacobiFunction M k' μ (c μ) ∧ HasModularTransformationLaw Γ k (c μ)) ∧ f = ∑ μ ∈ s, c μ := by
  obtain ⟨c, w, m, rfl⟩ := exists_finsupp_decomposition h
  refine ⟨_, c, fun μ hμ => ⟨m μ hμ, w μ, fun γ hγ T hT => sub_eq_zero.1 ?_⟩, rfl⟩
  have li := (linearIndependent_monoidHom (Multiplicative (CoordinateFamily r)) ℂ).comp (fun ν : c.support => ratIndicator ν.1)
    fun a b e => Subtype.ext (symm_eq_of_ratIndicator_eq (q _ (m _ a.2)) (q _ (m _ b.2)) e)
  refine Fintype.linearIndependent_iff.1 li (fun ν => c ν (act2 γ.1 T) - (den γ.1 T).det ^ k * c ν T)
    (funext fun S => ?_) ⟨μ, hμ⟩
  have hSymm := isSymm_add_transpose_self S.toAdd
  obtain ⟨a, -, -, b⟩ := H.symmetric_corner_translation hT hSymm
  have := i γ hγ _ a
  rw [(b γ (hΓ γ hγ)).1, (b γ (hΓ γ hγ)).2, ← sub_eq_zero, Finset.sum_apply, Finset.sum_apply, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_coe_sort] at this
  rw [Finset.sum_apply, Pi.zero_apply, ← this]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [(w ν).idx _ (H.arithmetic_action_mem (hΓ γ hγ) hT) _ hSymm, (w ν).idx _ hT _ hSymm]
  change _ * traceCharacter _ _ = _
  ring

def certificateBoxes (k : ℕ) (γ : SubFamily (g + r)) : (CoordinateFamily (g + r) → ℂ) →ₗ[ℂ] CoordinateFamily (g + r) → ℂ where
  toFun f T := f (act2 γ.1 T) / (den γ.1 T).det ^ k
  map_add' _ _ := funext fun _ => add_div _ _ _
  map_smul' _ _ := funext fun _ => mul_div_assoc _ _ _
theorem IsBoundedFourierJacobiFunction.certificateBoxes (H : FiniteCoords) {𝒯} (l : GradingRep g M 𝒯) {γ : SubFamily (g + r)} (p : FixesLowVectors γ) (h : IsBoundedFourierJacobiFunction M (2 * k) μ f) :
    IsBoundedFourierJacobiFunction M (2 * k) μ (certificateBoxes k γ f) := by
  obtain ⟨C, c0, b⟩ := h.rowSchedule
  refine ⟨((h.holomorphic.comp (differentiableOn_action γ.1 fun T a => H.det_den_ne_zero p a) fun T a => H.arithmetic_action_mem p a).mul
    (((differentiable_on_det_of_entries (A := fun T => den γ.1 (Matrix.of T)) (differentiableOn_affine_entry _ _ _)).pow k).inv
      fun T a => pow_ne_zero _ (H.det_den_ne_zero p a))).congr fun T _ => div_eq_mul_inv _ _,
    fun T a S s => ?_, C, c0, fun T a => ?_⟩
  · change f _ / _ = _ * (f _ / _)
    rw [((H.symmetric_corner_translation a s).2.2.2 γ p).1, ((H.symmetric_corner_translation a s).2.2.2 γ p).2, h.idx _ (H.arithmetic_action_mem p a) S s, mul_div_assoc]
  · have := b _ (H.arithmetic_action_mem p a)
    rw [H.theta_norm_transform l p a, norm_tailWitt, H.im_fiber_arithmetic_action p a, ← norm_tailWitt] at this
    change ‖f _ / _‖ ≤ _
    rw [norm_div, norm_pow, div_le_iff₀ (pow_pos (norm_pos_iff.2 (H.det_den_ne_zero p a)) k)]
    exact this.trans_eq (by ring)

theorem exists_modular_form_zero_iff_orbit (H : FiniteCoords) {𝒯} (l : GradingRep g M 𝒯) {Γ Γ₁ : Subgroup (SubFamily (g + r))} (hΓ : ∀ γ ∈ Γ, FixesLowVectors γ)
    (hFiniteReps : ∃ G : Set (SubFamily (g + r)), G.Finite ∧ ∀ γ ∈ Γ, ∃ γ' ∈ G, γ' ∈ Γ ∧ γ'⁻¹ * γ ∈ Γ₁)
    {𝒬 : ℕ → Set (ReducedFourVertexData r ℚ)} (q : respectsWeights 𝒬) {d : ℕ} (h : f ∈ uniformAuxiliaryCoordinateData g M (2 * k) (𝒬 d)) (i : HasModularTransformationLaw Γ₁ k f) :
    ∃ n, ∃ F ∈ uniformAuxiliaryCoordinateData g M (2 * (n * k)) (𝒬 (n * d)), HasModularTransformationLaw Γ (n * k) F ∧
      ∀ T ∈ siegelBlockMatrices g r, F T = 0 ↔ ∃ γ ∈ Γ, f (act2 γ.1 T) = 0 := by
  obtain ⟨G, hGSpec, hFiniteReps⟩ := hFiniteReps
  have : Finite (Γ ⧸ Γ₁.subgroupOf Γ) := Set.finite_univ_iff.1
    (((hGSpec.preimage Subtype.val_injective.injOn).image QuotientGroup.mk).subset fun x _ => by
      obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨γ', a, b, c⟩ := hFiniteReps γ γ.2
      exact ⟨⟨γ', b⟩, a, QuotientGroup.eq.2 c⟩)
  have := Fintype.ofFinite (Γ ⧸ Γ₁.subgroupOf Γ)
  have hBoxTransform : ∀ γ ∈ Γ, ∀ δ ∈ Γ, ∀ T ∈ siegelBlockMatrices g r, certificateBoxes k δ f (act2 γ.1 T) = (den γ.1 T).det ^ k * certificateBoxes k (δ * γ) f T :=
    fun γ a δ b T t => by
      change f _ / _ = _ * (f _ / _)
      have := H.det_den_ne_zero (hΓ γ a) t
      rw [H.action_mul_apply3 (hΓ γ a) (hΓ δ b) t, H.den_det_mul (hΓ γ a) (hΓ δ b) t, mul_pow]; field_simp
  have hOutEq : ∀ γ : Γ, ∀ T ∈ siegelBlockMatrices g r,
      certificateBoxes k ((QuotientGroup.mk γ : Γ ⧸ Γ₁.subgroupOf Γ).out : Γ).1⁻¹ f T = certificateBoxes k γ.1⁻¹ f T := fun γ T t => by
    obtain ⟨η, e⟩ := QuotientGroup.mk_out_eq_mul (Γ₁.subgroupOf Γ) γ
    have a := hΓ _ (Γ.inv_mem γ.2)
    have b := hΓ _ (Γ.inv_mem η.1.2)
    have := H.det_den_ne_zero b (H.arithmetic_action_mem a t)
    rw [e, Subgroup.coe_mul, _root_.mul_inv_rev]
    change f _ / _ = f _ / _
    rw [H.action_mul_apply3 a b t, H.den_det_mul a b t, i η.1.1⁻¹ (Γ₁.inv_mem η.2) _ (H.arithmetic_action_mem a t), mul_pow, mul_div_mul_left _ _ (pow_ne_zero k this)]
  refine ⟨Fintype.card (Γ ⧸ Γ₁.subgroupOf Γ), ∏ x : Γ ⧸ Γ₁.subgroupOf Γ, certificateBoxes k (x.out : Γ).1⁻¹ f, ?_, fun γ a T t => ?_,
    fun T t => ?_⟩
  · have := prod_mem_jacobiSpan q Finset.univ (k := fun _ => 2 * k) (d := fun _ => d) fun (x : Γ ⧸ Γ₁.subgroupOf Γ) _ =>
      linearMap_mem_span_of_generators (certificateBoxes k (x.out : Γ).1⁻¹) (fun μ a f b => (b.certificateBoxes H l (hΓ _ (Γ.inv_mem x.out.2))).scheme_bound_of_auxiliary_inputs a) h
    simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_left_comm] using this
  · rw [Finset.prod_apply, Finset.prod_apply, ← Equiv.prod_comp (MulAction.toPerm (⟨γ, a⟩⁻¹ : Γ)) fun x => certificateBoxes k _ f T,
      mul_comm _ k, pow_mul, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [hBoxTransform γ a _ (Γ.inv_mem x.out.2) T t, MulAction.toPerm_apply, ← MulAction.Quotient.mk_smul_out, hOutEq _ T t]
    simp
  · rw [Finset.prod_apply, Finset.prod_eq_zero_iff]
    have z : ∀ γ ∈ Γ, certificateBoxes k γ f T = 0 ↔ f (act2 γ.1 T) = 0 := fun γ a =>
      div_eq_zero_iff.trans (or_iff_left (pow_ne_zero _ (H.det_den_ne_zero (hΓ γ a) t)))
    exact ⟨fun ⟨x, _, e⟩ => ⟨_, Γ.inv_mem x.out.2, (z _ (Γ.inv_mem x.out.2)).1 e⟩, fun ⟨γ, a, e⟩ =>
      ⟨QuotientGroup.mk ⟨γ⁻¹, Γ.inv_mem a⟩, Finset.mem_univ _, by rw [hOutEq _ T t, inv_inv]; exact (z γ a).2 e⟩⟩

end MixedShimura2.ProjectiveTransfer
