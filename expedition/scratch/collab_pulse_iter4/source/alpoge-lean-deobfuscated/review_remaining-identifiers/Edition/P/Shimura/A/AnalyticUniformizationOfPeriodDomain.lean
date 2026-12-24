/- Reading edition
Establishes analyticity lemmas for linear and adjoint maps and an explicit lift, then
constructs a convex parameter set with an analytic map onto the period domain component
near a base point.
-/

import P.Shimura.E.EigenstructureOfBasePeriodPoint

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace MixedShimura3.S
open Matrix Complex PureShimura2 PureShimura2.L Set Filter Topology
open MixedShimura2 (local_rules)
variable {n m : ℕ} {D : ActionCompatibilityData n} {y y₀ : Vec2 n ℝ} {ξ δ : Vec2 n ℂ}

def uniformLevelBound : Prop := ∀ n (D : ActionCompatibilityData n) y₀, IsHodgeGenerator D y₀ → ∃ (O : Set (Vec2 n ℂ)) (Ψ : Vec2 n ℂ → Vec2 n ℂ), Convex ℝ O ∧ 0 ∈ O ∧ Ψ 0 = m₀ D y₀ ∧
  (∀ ξ ∈ O, ad D.L ℂ (m₀ D y₀) *ᵥ ξ = -ξ ∧ (∀ᶠ ζ in 𝓝 ξ, ad D.L ℂ (m₀ D y₀) *ᵥ ζ = -ζ → ζ ∈ O) ∧ AnalyticAt ℝ Ψ ξ ∧ AdFixesOffset D (m₀ D y₀) ξ (Ψ ξ)) ∧
  Ψ '' O = {μ | ∃ y ∈ tailComplementSum D y₀, ∃ v ∈ G D ℝ 1, ∃ s ∈ G D ℂ 2, μ = periodPoint D y v s}
section
variable {E F F' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] {w : E}
theorem analyticAt_linearMap_comp2 (T : F →ₗ[ℝ] F') {f : E → F} (h : AnalyticAt ℝ f w) : AnalyticAt ℝ (fun x => T (f x)) w :=
  ((LinearMap.toContinuousLinearMap T).analyticAt _).comp h
theorem analyticAt_const_smul (c : ℂ) {f : E → Vec2 n ℂ} (h : AnalyticAt ℝ f w) : AnalyticAt ℝ (fun x => c • f x) w :=
  analyticAt_linearMap_comp2 ((LinearMap.lsmul ℂ _ c).restrictScalars ℝ) h
theorem analytic_at_const_mul_vec (A : Matrix (Fin m) (Fin n) ℂ) {f : E → Vec2 n ℂ} (h : AnalyticAt ℝ f w) : AnalyticAt ℝ (fun x => A *ᵥ f x) w :=
  analyticAt_linearMap_comp2 (A.mulVecLin.restrictScalars ℝ) h
theorem analyticAt_ad_mulVec {f g : E → Vec2 n ℂ} (h : AnalyticAt ℝ f w) (h' : AnalyticAt ℝ g w) : AnalyticAt ℝ (fun x => ad D.L ℂ (f x) *ᵥ g x) w :=
  analyticAt_pi_iff.2 fun i => Finset.univ.analyticAt_fun_sum fun j _ =>
    (analyticAt_linearMap_comp2 ((entryLinearMap ℂ ℂ i j ∘ₗ adLinear D.L ℂ).restrictScalars ℝ) h).fun_mul (analyticAt_pi_iff.1 h' j)
theorem analytic_at_inv_entry {k : E → SquareMatrix n ℝ} (h : ∀ p q, AnalyticAt ℝ (fun y => k y p q) w) (h0 : (k w).det ≠ 0) (p q) :
    AnalyticAt ℝ (fun y => (k y)⁻¹ p q) w := by
  let R : Subring (E → ℝ) :=
    { carrier := {f | AnalyticAt ℝ f w}
      mul_mem' := AnalyticAt.mul
      add_mem' := AnalyticAt.add
      neg_mem' := AnalyticAt.neg
      one_mem' := analyticAt_const
      zero_mem' := analyticAt_const }
  let H : SquareMatrix n R := Matrix.of fun p q => ⟨_, h p q⟩
  let e : E → R →+* ℝ := fun y => (Pi.evalRingHom (fun _ => ℝ) y).comp R.subtype
  have h1 : AnalyticAt ℝ (fun y => (k y).det) w := AnalyticAt.congr H.det.2 (Eventually.of_forall fun y => (e y).map_det H)
  refine ((h1.fun_inv h0).fun_mul (H.adjugate p q).2).congr (Eventually.of_forall fun y => ?_)
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  exact congrArg _ (congrFun (congrFun ((e y).map_adjugate H) p) q)
end
theorem twistedBlock_analyticAt {L : LieLattice2 n} {b : Vec2 n ℝ} (h : b ∈ shiftedVertexProduct L y) : AnalyticAt ℝ (twistedBlock L y) b := by
  have a : ∀ p q, AnalyticAt ℝ (fun x => ad L ℝ x p q) b := fun p q => analyticAt_linearMap_comp2 (entryLinearMap ℝ ℝ p q ∘ₗ adLinear L ℝ) analyticAt_id
  exact analyticAt_pi_iff.2 fun i => Finset.univ.analyticAt_fun_sum fun j _ => (Finset.univ.analyticAt_fun_sum fun k _ =>
    (analytic_at_inv_entry (k := fun x => 1 - ad L ℝ x) (fun p q => analyticAt_const.fun_sub (a p q)) (isUnit_det_one_sub_ad h).ne_zero i k).fun_mul
      ((analyticAt_const (v := (1 : SquareMatrix n ℝ) k j)).fun_add (a k j))).fun_mul (analyticAt_const (v := y j))
theorem real_part_eigen_lifts {L : LieLattice2 n} (e : ad L ℂ (permutationTags y) *ᵥ ξ = -I • ξ) : weightAt L y (reLm ∘ ξ) ∧ Lie.residue_partition_sum_mem L y (reLm ∘ ξ) = ξ := by
  rw [ad_complexify] at e
  have a : ad L ℝ y *ᵥ (reLm ∘ ξ) = imLm ∘ ξ := (comp_complexify_mulVec reLm _ ξ).symm.trans ((congrArg (reLm ∘ ·) e).trans (funext fun i => by simp))
  have b : ad L ℝ y *ᵥ (imLm ∘ ξ) = -(reLm ∘ ξ) := (comp_complexify_mulVec imLm _ ξ).symm.trans ((congrArg (imLm ∘ ·) e).trans (funext fun i => by simp))
  exact ⟨isOdd_iff_ad_sq.2 (by rw [a, b]), by rw [Lie.residue_partition_sum_mem, Lie.monoElt, a, ← eq_re_add_i_smul_im]⟩
theorem ratCast_mulVec_complexify2 (α : Matrix (Fin m) (Fin n) ℚ) (y : Vec2 n ℝ) : hqMem3 ℂ α *ᵥ permutationTags y = permutationTags (hqMem3 ℝ α *ᵥ y) := by
  rw [← complexify_mulVec3, ← map_rat_matrix ofRealHom]; rfl
namespace IntegralAdjoints
variable {L' : LieLattice2 m} {α : Matrix (Fin m) (Fin n) ℚ} {β : Matrix (Fin n) (Fin m) ℚ} (A : IntegralAdjoints D L' α β) (h : IsHodgeGenerator D y₀)
include A
theorem mul_vec_base_period (y : Vec2 n ℝ) : hqMem3 ℂ α *ᵥ m₀ D y = -I • permutationTags (hqMem3 ℝ α *ᵥ y) := by
  rw [m₀, mulVec_sub, mulVec_smul, mulVec_smul, A.annihilates_weight_vector, ratCast_mulVec_complexify2, smul_zero, sub_zero]
theorem norm_charpoly_root_le (e : ad D.L ℂ (m₀ D y) *ᵥ ξ = -ξ) : ad L' ℂ (permutationTags (hqMem3 ℝ α *ᵥ y)) *ᵥ hqMem3 ℂ α *ᵥ ξ = -I • hqMem3 ℂ α *ᵥ ξ := by
  have := congrArg (fun x => I • hqMem3 ℂ α *ᵥ x) e
  simpa [A.alpha_ad_mulVec2, A.mul_vec_base_period, ad_smul, ad_neg, neg_mulVec, smul_mulVec, smul_smul, mulVec_neg, -mulVec_mulVec] using this
include h
theorem eq_zero_of_killing_orthogonal4 (d0 : δ ∈ G D ℂ 0) (q : hqMem3 ℂ α *ᵥ δ = 0) (p : ∀ z ∈ G D ℝ 0, hqMem3 ℝ α *ᵥ z = 0 → permutationTags z ⬝ᵥ killingMatrix2 D.L ℂ *ᵥ δ = 0) : δ = 0 :=
  eq_zero_of_comp_real_dual_eq_zero fun f => by
    have a : hqMem3 ℝ α *ᵥ (f ∘ δ) = 0 := by
      rw [← comp_complexify_mulVec, show local_rules (hqMem3 ℝ α) = hqMem3 ℂ α from map_rat_matrix ofRealHom α, q]; exact funext fun _ => f.map_zero
    have b : ∀ z ∈ G D ℝ 0, hqMem3 ℝ α *ᵥ z = 0 → z ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ (f ∘ δ) = 0 := fun z u v => by
      rw [← comp_complexify_mulVec, ← f.map_zero, ← p z u v, killing_complexify]
      simp [dotProduct, permutationTags, local_rules, ← real_smul]
    exact A.matrixCentralizer h (comp_mem_real_grade f d0) a (b _ w0 A.annihilates_weight_vector) (b _ (comp_mem_real_grade f d0) a)
theorem ten_pow_eight_le_T (hy : y ∈ tailComplementSum D y₀) (x0 : ξ ∈ G D ℂ 0) (e : ad D.L ℂ (m₀ D y₀) *ᵥ ξ = -ξ) (b : reLm ∘ (hqMem3 ℂ α *ᵥ ξ) ∈ shiftedVertexProduct L' (hqMem3 ℝ α *ᵥ y₀))
    (q : hqMem3 ℝ α *ᵥ y = twistedBlock L' (hqMem3 ℝ α *ᵥ y₀) (reLm ∘ (hqMem3 ℂ α *ᵥ ξ))) : AdFixesOffset D (m₀ D y₀) ξ (m₀ D y) := by
  have a := basePoint_mem_grade_zero (tailComplementSum.is_integral_saturated hy)
  have k := sub_mem a (add_mem (basePoint_mem_grade_zero h) x0)
  refine sub_eq_zero.1 (A.eq_zero_of_killing_orthogonal4 h (sub_mem (ad_mem_grade a k) k) ?_ fun z z0 hZSpec => ?_)
  · have := cayley_shift_eigen (D := ⟨m, L', _, A.periodPoints2 h⟩) (A.periodPoints2 h) b
    rw [← q, (real_part_eigen_lifts (A.norm_charpoly_root_le e)).2, Datum2.complexAdjoint] at this
    rw [mulVec_sub, A.alpha_ad_mulVec2, show hqMem3 ℂ α *ᵥ (m₀ D y - (m₀ D y₀ + ξ)) = -I • (permutationTags (hqMem3 ℝ α *ᵥ y) - (permutationTags (hqMem3 ℝ α *ᵥ y₀) + I • hqMem3 ℂ α *ᵥ ξ)) by
      rw [mulVec_sub, mulVec_add, A.mul_vec_base_period, A.mul_vec_base_period, smul_sub, smul_add, smul_smul]; simp, A.mul_vec_base_period, ad_smul, smul_mulVec, mulVec_smul, this,
      smul_smul (-I) I]
    simp
  · have c : ∀ a ∈ G D ℂ 0, ∀ b, permutationTags z ⬝ᵥ killingMatrix2 D.L ℂ *ᵥ ad D.L ℂ a *ᵥ b = 0 := fun a u b => by
      rw [← neg_eq_zero, ← killing_ad_mulVec_left, ad_mul_vec_antisymm, (A.mul_vec_eq_zero_iff_central_grade_zero (of_real_mem_grade z0)).1 (by rw [ratCast_mulVec_complexify2, hZSpec, complexify_zero2]) a u]; simp
    rw [mulVec_sub, dotProduct_sub, c _ a, show m₀ D y - (m₀ D y₀ + ξ) = -I • permutationTags (y - y₀) + ad D.L ℂ (m₀ D y₀) *ᵥ ξ by
      rw [e, m₀, m₀, show permutationTags (y - y₀) = permutationTags y - permutationTags y₀ from map_sub (complexifyLinear n) _ _]; module, mulVec_add, dotProduct_add, c _ (basePoint_mem_grade_zero h),
      mulVec_smul, dotProduct_smul, ← LT.A.killing_real_cast, (A.share_channel_of_mem_component h hy).2 z z0 hZSpec]
    simp
theorem exists_linear_lift_of_differences : ∃ γ : Vec2 m ℝ →ₗ[ℝ] Vec2 n ℝ, ∀ y ∈ tailComplementSum D y₀, y₀ + γ (hqMem3 ℝ α *ᵥ y - hqMem3 ℝ α *ᵥ y₀) = y := by
  let S : Submodule ℝ (Vec2 n ℝ) := G D ℝ 0 ⊓
    { carrier := {d | ∀ z ∈ G D ℝ 0, hqMem3 ℝ α *ᵥ z = 0 → z ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ d = 0}
      add_mem' := fun a b z u v => by rw [mulVec_add, dotProduct_add, a z u v, b z u v, add_zero]
      zero_mem' := fun _ _ _ => by simp
      smul_mem' := fun _ _ a z u v => by rw [mulVec_smul, dotProduct_smul, a z u v, smul_zero] }
  obtain ⟨γ, l⟩ := ((hqMem3 ℝ α).mulVecLin ∘ₗ S.subtype).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun d q =>
    Subtype.ext (A.matrixCentralizer h d.2.1 q (d.2.2 _ w0 A.annihilates_weight_vector) (d.2.2 _ d.2.1 q)))
  exact ⟨S.subtype ∘ₗ γ, fun y q => by
    rw [← mulVec_sub, ← eq_sub_iff_add_eq']
    exact congrArg Subtype.val (LinearMap.congr_fun l ⟨y - y₀, sub_mem (S := Submodule ℝ _) (tailComplementSum.is_integral_saturated q).1 h.1, (A.share_channel_of_mem_component h q).2⟩)⟩
end IntegralAdjoints
def lift (D : ActionCompatibilityData n) (y : Vec2 n ℝ) (ξ : Vec2 n ℂ) : Vec2 n ℂ :=
  let v := ((-2 : ℝ) • reLm : ℂ →ₗ[ℝ] ℝ) ∘ (ad D.L ℂ (m₀ D y) *ᵥ hMulBound6 D ℂ *ᵥ ξ)
  periodPoint D y v (BinaryPolynomial2 D ℂ *ᵥ ξ - (2 : ℂ)⁻¹ • ad D.L ℂ (permutationTags v) *ᵥ hMulBound6 D ℂ *ᵥ ξ)
theorem lift_analyticAt {f : Vec2 n ℂ → Vec2 n ℝ} (h : AnalyticAt ℝ f ξ) : AnalyticAt ℝ (fun x => lift D (f x) x) ξ := by
  have a : AnalyticAt ℝ (fun x => m₀ D (f x)) ξ := (analyticAt_const_smul _ (analyticAt_linearMap_comp2 (complexifyLinear n) h)).fun_sub analyticAt_const
  have b := analytic_at_const_mul_vec (hMulBound6 D ℂ) (analyticAt_id (z := ξ))
  have c := analyticAt_linearMap_comp2 (complexifyLinear n ∘ₗ ((-2 : ℝ) • reLm).compLeft _) (analyticAt_ad_mulVec (D := D) a b)
  have d := (a.fun_add (analyticAt_ad_mulVec (D := D) c a)).fun_add (analyticAt_const_smul 2⁻¹ (analyticAt_ad_mulVec (D := D) c (analyticAt_ad_mulVec (D := D) c a)))
  simp only [lift, liftPair_eq_mulVec_basePoint, e2, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
  exact d.fun_add (analyticAt_ad_mulVec ((analytic_at_const_mul_vec _ analyticAt_id).fun_sub (analyticAt_const_smul _ (analyticAt_ad_mulVec c b))) d)
theorem exists_convex_analytic_chart_of_hodge_generator : uniformLevelBound := fun n D y₀ h => by
  obtain ⟨m, L', α, β, A⟩ := exists_integral_adjoints D
  obtain ⟨γ, g⟩ := A.exists_linear_lift_of_differences h
  obtain ⟨χ, p⟩ := h.2.2.1
  replace p : ArithmeticCompatibleForms D y₀ χ := fun v q => (p v q).2
  have P := A.periodPoints2 h
  let b : Vec2 n ℂ →ₗ[ℝ] Vec2 m ℝ := reLm.compLeft _ ∘ₗ (hqMem3 ℂ α).mulVecLin.restrictScalars ℝ
  have hRealPartEqB : ∀ ξ, reLm ∘ (hqMem3 ℂ α *ᵥ jNumeratorPoly2 D ℂ *ᵥ ξ) = b ξ := fun ξ => by rw [mulVec_mulVec, A.alpha_mul_projZero]; rfl
  have k : ∀ ξ, b ξ ∈ shiftedVertexProduct L' (hqMem3 ℝ α *ᵥ y₀) → ∃ y ∈ tailComplementSum D y₀, hqMem3 ℝ α *ᵥ y = twistedBlock L' (hqMem3 ℝ α *ᵥ y₀) (b ξ) := fun ξ q =>
    (A.bij_on_hermitian_domain h).surjOn ((hermitianDomain_complexModel_eq_image P).1.ge ⟨_, q, rfl⟩)
  have hRealPartMem : ∀ y ∈ tailComplementSum D y₀, ∀ ξ, _ ∈ G D ℝ 1 := fun y q ξ => comp_mem_real_grade ((-2 : ℝ) • reLm) (ad_mem_grade (basePoint_mem_grade_zero (tailComplementSum.is_integral_saturated q)) (proj_one_mul_vec_mem_grade_one ξ))
  have hs := fun y q ξ => sub_mem (rho_inv_mul_rho ξ) (Submodule.smul_mem _ (2 : ℂ)⁻¹ (ad_mem_grade_two2 (of_real_mem_grade (hRealPartMem y q ξ)) (proj_one_mul_vec_mem_grade_one ξ)))
  refine ⟨{ξ | ad D.L ℂ (m₀ D y₀) *ᵥ ξ = -ξ} ∩ b ⁻¹' shiftedVertexProduct L' (hqMem3 ℝ α *ᵥ y₀),
    fun ξ => lift D (y₀ + γ (twistedBlock L' (hqMem3 ℝ α *ᵥ y₀) (b ξ) - hqMem3 ℝ α *ᵥ y₀)) ξ, Convex.inter (fun u a v c s t _ _ _ => ?_)
    (convex_cayleyDomain.linear_preimage b), ⟨by simp, by simpa using (zero_mem_and_eq P).1⟩, ?_, fun ξ q => ⟨q.1, ?_, lift_analyticAt (analyticAt_const.fun_add
      (analyticAt_linearMap_comp2 γ (((twistedBlock_analyticAt q.2).comp (analyticAt_linearMap_comp2 b analyticAt_id)).fun_sub analyticAt_const))), ?_⟩, subset_antisymm ?_ ?_⟩
  · rw [mem_ofPred, mulVec_add, mulVec_smul, mulVec_smul, a, c, smul_neg, smul_neg, neg_add]
  · simp only [map_zero, ← (zero_mem_and_eq P).2, sub_self, add_zero, lift, mulVec_zero, smul_zero]
    rw [show _ ∘ (0 : Vec2 n ℂ) = 0 from funext fun _ => map_zero _, liftPair_zero_eq h (zero_mem _), add_zero]
  · filter_upwards [b.continuous_of_finiteDimensional.continuousAt.preimage_mem_nhds (anti_fixed_ball_mem_nhds (D := ⟨m, L', _, P⟩) P q.2)]
      with ζ a e using ⟨e, a (real_part_eigen_lifts (A.norm_charpoly_root_le e)).1⟩
  · obtain ⟨y, a, e⟩ := k ξ q.2
    obtain ⟨e0, e1⟩ := ad_neg_eigenvector_projections (basePoint_mem_grade_zero h) q.1
    have t := A.ten_pow_eight_le_T h a (proj_zero_mul_vec_mem_grade_zero ξ) e0 (hRealPartEqB ξ ▸ q.2) (hRealPartEqB ξ ▸ e)
    have := hMulLe17 h (tailComplementSum.is_integral_saturated a) (proj_zero_mul_vec_mem_grade_zero ξ) e0 t (hRealPartMem y a ξ) (hs y a ξ) (SliceAndProjectionIdentities h (tailComplementSum.is_integral_saturated a) (proj_zero_mul_vec_mem_grade_zero ξ) e0 t p ((A.share_channel_of_mem_component h a).1 χ p) (proj_one_mul_vec_mem_grade_one ξ) e1)
    rw [sub_add_cancel, exists_scaled_trace_projection] at this
    simp only [← e, g y a]
    exact this
  · rintro _ ⟨ξ, q, rfl⟩
    obtain ⟨y, a, e⟩ := k ξ q.2
    exact ⟨y, a, _, hRealPartMem y a ξ, _, hs y a ξ, by simp only [← e, g y a]; rfl⟩
  rintro _ ⟨y, a, v, c, s, d, rfl⟩
  obtain ⟨u, u1, hUEq⟩ := (hermitianDomain_complexModel_eq_image P).1.le (A.maps_to_hermitian_domain h a)
  obtain ⟨ξ, x0, e, f⟩ : ∃ ξ ∈ G D ℂ 0, ad D.L ℂ (m₀ D y₀) *ᵥ ξ = -ξ ∧ reLm ∘ (hqMem3 ℂ α *ᵥ ξ) = u := by
    have z := residue_eigen_negI (D := ⟨m, L', _, P⟩) u1.1
    have i := A.beta_mulVec_mem_grade_zero (Lie.residue_partition_sum_mem L' (hqMem3 ℝ α *ᵥ y₀) u)
    refine ⟨negProj (ad D.L ℂ (m₀ D y₀)) *ᵥ hqMem3 ℂ β *ᵥ Lie.residue_partition_sum_mem L' (hqMem3 ℝ α *ᵥ y₀) u, ?_, by rw [mulVec_mulVec, mul_negProj (ad_basePoint_cube_eq_self h), neg_mulVec],
      .trans (congrArg (reLm ∘ ·) (?_ : _ = Lie.residue_partition_sum_mem L' (hqMem3 ℝ α *ᵥ y₀) u)) (residue_re_eq (D := ⟨m, L', _, P⟩) (hqMem3 ℝ α *ᵥ y₀) u)⟩
    · rw [negProj, smul_mulVec, sub_mulVec, ← mulVec_mulVec]
      exact Submodule.smul_mem _ _ (sub_mem (ad_mem_grade (basePoint_mem_grade_zero h) (ad_mem_grade (basePoint_mem_grade_zero h) i)) (ad_mem_grade (basePoint_mem_grade_zero h) i))
    · simp only [Datum2.complexAdjoint] at z
      simp only [negProj, smul_mulVec, sub_mulVec, ← mulVec_mulVec, mulVec_smul, mulVec_sub, A.alpha_ad_mulVec2, A.mul_vec_base_period, A.alpha_beta_mulVec, ad_smul, z]
      match_scalars; ring_nf; simp; norm_num
  obtain ⟨t1, t2, hAuxRelation⟩ := HeightSizeComparisons h (tailComplementSum.is_integral_saturated a) x0 e (A.ten_pow_eight_le_T h a x0 e (f ▸ u1) (f ▸ hUEq.symm)) (of_real_mem_grade c)
  have hSumMem := add_mem d (Submodule.smul_mem _ (2 : ℂ)⁻¹ (ad_mem_grade_two2 (of_real_mem_grade c) t1))
  obtain ⟨p0, p1, p2⟩ := uniqueness_of_components x0 t1 hSumMem
  have hRealPartEq := (hRealPartEqB _).symm.trans ((congrArg (fun x => reLm ∘ (hqMem3 ℂ α *ᵥ x)) p0).trans f)
  refine ⟨_, ⟨?_, (congrArg (· ∈ _) hRealPartEq).mpr u1⟩, ?_⟩
  · rw [mem_ofPred, mulVec_add, mulVec_add _ ξ, e, t2, finiteness_statement_holds h hSumMem]; abel
  · simp only [hRealPartEq, hUEq, g y a, lift, p1, p2, hAuxRelation, hEigenCoord (tailComplementSum.is_integral_saturated a) c, add_sub_cancel_right]
end MixedShimura3.S
