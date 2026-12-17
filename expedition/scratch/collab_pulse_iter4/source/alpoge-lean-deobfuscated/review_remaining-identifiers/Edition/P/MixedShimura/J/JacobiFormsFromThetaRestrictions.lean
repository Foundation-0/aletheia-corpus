/- Reading edition
Proves Jacobi forms are closed under sums, computes the action on block points and
exponential tails, and shows restrictions of theta-built functions give Jacobi forms with
controlled zero loci.
-/

import P.MixedShimura.J.JacobiFormLiftToSiegelModular

set_option autoImplicit false

noncomputable section
namespace MixedShimura2.OptimalProof
open Matrix Complex Siegel2 MvPolynomial MixedShimura2.ProjectiveTransfer
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n M k m : ℕ} {c : ℝ} {𝒯 : Finset (Finset (LayeredIndex g M))}

theorem isJacobiForm_add {Γ : Subgroup (SubFamily g)} {f f' : CoordinateFamily g → (Fin g → ℂ) → ℂ} (h : IsJacobiForm Γ k m f) (h' : IsJacobiForm Γ k m f') :
    IsJacobiForm Γ k m (f + f') := by
  refine ⟨h.holo.add h'.holo, fun γ a τ b z => ?_, fun τ b z x y => ?_, fun γ c c0 => ?_⟩
  · simp only [Pi.add_apply, h.inv γ a τ b, h'.inv γ a τ b, mul_add]
  · show f τ _ + f' τ _ = _ * (f τ z + f' τ z)
    rw [h.shiftOverlap τ b, h'.shiftOverlap τ b, mul_add]
  · obtain ⟨C, hC⟩ := h.bdd γ c c0
    obtain ⟨C', hC'⟩ := h'.bdd γ c c0
    refine ⟨C + C', fun τ a b z => (norm_add_le _ _).trans ?_⟩
    rw [add_mul, add_mul]
    exact add_le_add (hC τ a b z) (hC' τ a b z)

theorem isJacobiForm_sum {Γ : Subgroup (SubFamily g)} {ι : Type} (s : Finset ι) {f : ι → CoordinateFamily g → (Fin g → ℂ) → ℂ}
    (h : ∀ i ∈ s, IsJacobiForm Γ k m (f i)) : IsJacobiForm Γ k m (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => isJacobiForm_add)
    ⟨differentiableOn_const 0, by simp, by simp, fun _ _ _ => ⟨0, by simp⟩⟩ h

theorem tailWitt_single_zero (μ : ReducedFourVertexData (n + 1) ℚ) (t : ℂ) : traceCharacter μ (t • single 0 0 1) = hIdem4 (μ 0 0 * t) := by
  rw [traceCharacter, Matrix.mul_smul, trace_smul, trace_mul_single]
  simp [mul_comm]

theorem diagonal_transform_one : size2 (1 : Fin n → ℂ) = 0 := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [size2, diagonal_apply]

theorem signMatrix_eq_add_diag (p : SiegelFiberTorusPoint g n) : signMatrix p = signMatrix (p.1, p.2.1, 1) + idempotent_combination_mul g (size2 p.2.2) := by
  ext i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  simp only [signMatrix, idempotent_combination_mul, diagonal_transform_one, Matrix.add_apply, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
  rcases i with i | i <;> rcases j with j | j <;> simp

theorem character_logDiag_add_corner (μ : ReducedFourVertexData (n + 1) ℚ) (α : Fin n → ℕ) (h : ∀ j, μ j.succ j.succ = α j / 2) {y : Fin n → ℂ}
    (hy : ∀ j, y j ≠ 0) : traceCharacter μ (size2 y) = ∏ j, y j ^ α j := by
  have : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  simp only [traceCharacter, size2, trace, diag_apply, mul_diagonal, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_zero,
    zero_add, Matrix.map_apply, h, hIdem4, Finset.mul_sum, exp_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  conv_rhs => rw [← exp_log (hy j), ← exp_nat_mul]
  congr 1
  push_cast
  field_simp

theorem action_blockPoint_eq (H : FiniteCoords) {γ : SubFamily (g + (n + 1))} {γ₀ : SubFamily g} {l : SymplecticIndex g → ℤ} {κ} (d : IsBlockLift γ γ₀ (firstColumnMatrix n l) κ) {τ : CoordinateFamily g}
    (hτ : τ ∈ siegelProof g) (v : SymplecticIndex g → ℝ) {s : CoordinateFamily (n + 1)} (hs : s.IsSymm) : act2 γ.1 (point2 τ (firstColumnMatrix n v) s) =
      point2 (act2 γ₀.1 τ) (firstColumnMatrix n (toR (intToRat γ₀.1) *ᵥ v + fun i => (l i : ℝ))) (s + local_rules (realMatrix κ) +
        (-(logDeriv2 (fun i => (l i : ℝ)) (toR (intToRat γ₀.1) *ᵥ v) : ℂ)) • single 0 0 1) := by
  have e : realMatrix (hBoxCompat (firstColumnMatrix n l)) = firstColumnMatrix n fun i => (l i : ℝ) := by
    rw [hBoxCompat, realMatrix, colEmbed_map _ Int.cast_zero, colEmbed_map _ Rat.cast_zero]
    simp
  rw [H.action_on_grid_components hτ _ hs d, shift2, e, mul_colEmbed, colEmbed_add, scaledBoxBudget, Matrix.mul_assoc, Matrix.mul_assoc, mul_colEmbed (J _ _), mul_colEmbed (J _ _),
    colEmbed_transpose_mul, colEmbed_transpose_mul, add_assoc]
  congr 2
  have := symplecticPairing_antisymm (fun i => (l i : ℝ)) (toR (intToRat γ₀.1) *ᵥ v)
  rw [logDeriv2] at this
  rw [this, logDeriv2]
  ext i j
  simp only [local_rules, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.single_apply]
  split_ifs <;> simp
  ring

theorem isJacobiForm_of_restriction (H : FiniteCoords) (exceptionRateNNReal : ThetaBoundAboveImaginaryFloor) (hRegimeBound : JacobiRealModelStatement) (l : GradingRep g M 𝒯) {Γ : Subgroup (SubFamily g)} {baseForm : Subgroup (SubFamily (g + (n + 1)))}
    (ex : ∀ γ₀ ∈ Γ, ∀ x : SymplecticIndex g → ℤ, ∃ γ ∈ baseForm, IsBlockLift γ γ₀ (firstColumnMatrix n x) 0) {μ : ReducedFourVertexData (n + 1) ℚ} {u : CoordinateFamily (g + (n + 1)) → ℂ}
    (h : IsBoundedFourierJacobiFunction M (2 * k) μ u) (i : HasModularTransformationLaw baseForm k u) (hm : μ 0 0 = m) : IsJacobiForm Γ k m fun τ z => u (signMatrix (τ, z, 1)) := by
  have hSiegelProp : ∀ τ ∈ siegelProof g, ∀ (v : SymplecticIndex g → ℝ) (t : ℂ),
      u (point2 τ (firstColumnMatrix n v) (0 + t • single 0 0 1)) = hIdem4 (m * t) * u (point2 τ (firstColumnMatrix n v) 0) := fun τ a v t => by
    rw [H.point_to_model_add_corner a _ isSymm_zero, h.idx _ (H.mem_hom_iff_intertwines a _ isSymm_zero) _ (smul_single_isSymm t), tailWitt_single_zero, hm, Rat.cast_natCast]
  have e0 : hIdem4 0 = 1 := by simp [hIdem4]
  have hModEq : ∀ τ ∈ siegelProof g, ∀ v, twistedJacobiFunction m (fun τ z => u (signMatrix (τ, z, 1))) τ v = u (point2 τ (firstColumnMatrix n v) 0) := fun τ a v => by
    rw [twistedJacobiFunction, embedPoint_eq_pointToModel, diagonal_transform_one, hSiegelProp τ a, mul_right_comm, ← exp_two_pi_i_add2, add_neg_cancel, e0, one_mul]
  have law : ∀ γ₀ ∈ Γ, ∀ (x : SymplecticIndex g → ℤ), ∀ τ ∈ siegelProof g, ∀ v,
      u (point2 (act2 γ₀.1 τ) (firstColumnMatrix n (toR (intToRat γ₀.1) *ᵥ v + fun i => (x i : ℝ))) 0) =
        hIdem4 (m * (logDeriv2 (fun i => (x i : ℝ)) (toR (intToRat γ₀.1) *ᵥ v) : ℝ)) * ((den γ₀.1 τ).det ^ k * u (point2 τ (firstColumnMatrix n v) 0)) := by
    intro γ₀ a x τ b v
    obtain ⟨γ, p, d⟩ := ex γ₀ a x
    have := i γ p _ (H.mem_hom_iff_intertwines b (firstColumnMatrix n v) isSymm_zero)
    rw [H.det_den_eq_det_den_base d, H.tau_point_to_model b _ isSymm_zero, action_blockPoint_eq H d b v isSymm_zero,
      show (0 : CoordinateFamily (n + 1)) + local_rules (realMatrix (0 : ReducedFourVertexData (n + 1) ℚ)) = 0 by ext; simp [local_rules, realMatrix],
      hSiegelProp _ (CongruenceAndGaloisLifting.arithmeticAction_mem_of_terms H.routing_lower_bound γ₀ b)] at this
    rw [← this, ← mul_assoc, ← exp_two_pi_i_add2, mul_neg, add_neg_cancel, e0, one_mul]
  refine ((hRegimeBound g).2 Γ k m _).2 ⟨h.holomorphic.comp (f := fun (p : (Fin g → Fin g → ℂ) × (Fin g → ℂ)) i j =>
    signMatrix (Matrix.of p.1, p.2, (1 : Fin n → ℂ)) i j) (Differentiable.differentiableOn (differentiable_pi.2 fun i =>
      differentiable_pi.2 fun j => ?_)) fun p a => (lift_mem_and_topBlock H hRegimeBound (p := (Matrix.of p.1, p.2, 1))
        ⟨a, fun _ => one_ne_zero⟩).1, fun γ a τ b v => ?_, fun τ b v x => ?_, fun γ c c0 => ?_⟩
  · obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    have hDiffComp : ∀ a b, Differentiable ℂ fun p : (Fin g → Fin g → ℂ) × (Fin g → ℂ) => firstColumnMatrix n p.2 a b := fun a b => by
      refine Fin.cases ?_ (fun b => ?_) b
      · show Differentiable ℂ fun p : (Fin g → Fin g → ℂ) × (Fin g → ℂ) => p.2 a
        fun_prop
      · exact differentiable_const (0 : ℂ)
    simp only [signMatrix, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
    rcases i with i | i <;> rcases j with j | j
    · show Differentiable ℂ fun p : (Fin g → Fin g → ℂ) × (Fin g → ℂ) => p.1 i j
      fun_prop
    · exact hDiffComp i j
    · exact hDiffComp j i
    · exact differentiable_const (size2 1 i j)
  · have := law γ a 0 τ b v
    rw [show (fun i => (((0 : SymplecticIndex g → ℤ) i : ℤ) : ℝ)) = 0 by funext i; simp, add_zero, logDeriv2, zero_dotProduct, ofReal_zero,
      mul_zero, e0, one_mul] at this
    rw [hModEq _ (CongruenceAndGaloisLifting.arithmeticAction_mem_of_terms H.routing_lower_bound γ b), hModEq τ b, this]
  · have := law 1 Γ.one_mem x τ b v
    have d1 : den (1 : SubFamily g).1 τ = 1 := by
      ext i j
      simp [den, toBlocks₂₁, toBlocks₂₂, Matrix.mul_apply, one_apply]
    rw [CongruenceAndGaloisLifting.arithmeticAction_one_apply H.routing_lower_bound, show toR (intToRat (1 : SubFamily g).1) = 1 by ext i j; simp [toR, intToRat, one_apply, apply_ite], one_mulVec, d1,
      det_one, one_pow, one_mul] at this
    rw [hModEq τ b, hModEq τ b, this, logDeriv2]
  · obtain ⟨C, C0, b⟩ := h.rowSchedule
    choose D hD using fun x : LayeredIndex g M => exceptionRateNNReal g (fun i => ((x i : ℕ) : ℚ) / M) c c0
    obtain ⟨γ', d⟩ := H.exists_block_lift_of_integral_correction γ (0 : IsPowerProductForm g (n + 1) ℤ) isSymm_zero fun i j => ⟨0, by simp [hBoxCompat]⟩
    refine ⟨C * ‖D‖ ^ (2 * k), fun τ t hTauMem v => ?_⟩
    have a := CongruenceAndGaloisLifting.arithmeticAction_mem_of_terms H.routing_lower_bound γ t
    have t0 := H.mem_hom_iff_intertwines t (0 : IsPowerProductForm g (n + 1) ℝ) isSymm_zero
    have n0 := H.theta_norm_transform l d.gammaValid t0 k
    rw [H.tau_arithmetic_action d t0, H.det_den_eq_det_den_base d, H.tau_point_to_model t _ isSymm_zero] at n0
    have n1 : ‖thetaConstantAtLevel M τ‖ ≤ ‖D‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun x =>
      (hD x _ t hTauMem).trans ((le_abs_self _).trans (norm_le_pi_norm D x))
    rw [hModEq _ a]
    refine (b _ (H.mem_hom_iff_intertwines a _ isSymm_zero)).trans ?_
    rw [H.subspaceBlock_pointToModel a _ isSymm_zero, H.tau_point_to_model a _ isSymm_zero, tailWitt_zero_right, norm_one, mul_one, n0, mul_comm (‖_‖ ^ k),
      ← mul_assoc]
    gcongr

def symmetricHalfIntegralDiagonalSet (n d : ℕ) : Set (ReducedFourVertexData (n + 1) ℚ) := {μ | μ.IsSymm ∧ μ 0 0 = d / 2 ∧ ∀ j : Fin n, ∃ a : ℕ, μ j.succ j.succ = a / 2}

theorem halfIntegralWeights_closed : respectsWeights (symmetricHalfIntegralDiagonalSet n) := by
  refine ⟨⟨isSymm_zero, by simp, fun _ => ⟨0, by simp⟩⟩, fun i j a x b y => ⟨x.1.add y.1, ?_, fun l => ?_⟩⟩
  · rw [Matrix.add_apply, x.2.1, y.2.1, Nat.cast_add, add_div]
  · obtain ⟨p, hp⟩ := x.2.2 l
    obtain ⟨q, hq⟩ := y.2.2 l
    exact ⟨p + q, by rw [Matrix.add_apply, hp, hq, Nat.cast_add, add_div]⟩

theorem exists_theta_degrees (H : FiniteCoords) (b1 : hBOne) (G : Good g M c 𝒯) (blockSumEmbedding : ThetaFamilyStructure g (n + 1) M 𝒯) (D : AsympMonotone g (n + 1) M (hENondegenerate2 n)) :
    ∃ d₀ m₀ : ℕ, (∀ i, (fun T => D.θ T i) ∈ uniformAuxiliaryCoordinateData g M d₀ (symmetricHalfIntegralDiagonalSet n m₀)) ∧
      ∀ (s : ℂ) x, monomialMap D.α (s • x) = s ^ d₀ • monomialMap D.α x := by
  have : ∀ (o : UpperIndex (n + 1)) i, ∃ a : ℕ, pairIndicator o i * pairIndicator o i = a := fun o i => by
    rcases o with _ | p
    · exact ⟨0, by simp [pairIndicator]⟩
    · simp only [pairIndicator, Option.elim]
      split_ifs
      exacts [⟨1, by simp⟩, ⟨0, by simp⟩]
  choose degree20 hDegree22 using this
  obtain ⟨d₀, m₀, h⟩ : ∃ d₀ m₀ : ℕ, ∀ i, ∑ x ∈ (D.α i).support, D.α i x = d₀ ∧
      ∑ x ∈ (D.α i).support, D.α i x * degree20 x.1 0 = m₀ := by
    rcases isEmpty_or_nonempty (Fin D.n) with e | ⟨⟨i₀⟩⟩
    · exact ⟨0, 0, fun i => e.elim i⟩
    refine ⟨_, _, fun i => ⟨(D.hom i i₀).1, Nat.cast_injective (R := ℚ) (a₂ := ∑ x ∈ (D.α i₀).support,
      D.α i₀ x * degree20 x.1 0) ?_⟩⟩
    have := (D.hom i i₀).2 _ (Submodule.mem_span_singleton_self _)
    have e : ∀ y : Fin (n + 1) → ℚ, y ⬝ᵥ (single 0 0 1 : ReducedFourVertexData (n + 1) ℚ) *ᵥ y = y 0 * y 0 := fun y => by
      simp [dotProduct, mulVec, Matrix.single_apply, ite_and]
    simpa only [Finsupp.sum, e, hDegree22, Nat.cast_sum, Nat.cast_mul] using this
  refine ⟨d₀, m₀, fun i => ?_, fun s x => funext fun i => ?_⟩
  · have := prod_mem_jacobiSpan halfIntegralWeights_closed (D.α i).support fun x _ => pow_mem_jacobiSpan halfIntegralWeights_closed ((hasThetaTransport_coord H b1 G blockSumEmbedding x).scheme_bound_of_auxiliary_inputs (Q := symmetricHalfIntegralDiagonalSet n (degree20 x.1 0))
      ⟨Matrix.IsSymm.ext fun a b => by simp [ProjectiveTransfer.segmentProfile, mul_comm], by simp [ProjectiveTransfer.segmentProfile, hDegree22], fun j => ⟨degree20 x.1 j.succ, by
        simp [ProjectiveTransfer.segmentProfile, hDegree22]⟩⟩) (D.α i x)
    simp only [mul_one, (h i).1, (h i).2] at this
    convert this using 1
    funext T
    simp [AsympMonotone.θ, monomialMap, Finsupp.prod]
  · simp only [monomialMap, Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, (h i).1]

theorem exists_jacobi_form_zero_locus (H : FiniteCoords) (st : ModularAndThetaFormPowerComparison) (exceptionRateNNReal : ThetaBoundAboveImaginaryFloor) (b1 : hBOne) (hRegimeBound : JacobiRealModelStatement) (G : Good g M c 𝒯) (blockSumEmbedding : ThetaFamilyStructure g (n + 1) M 𝒯)
    (D : AsympMonotone g (n + 1) M (hENondegenerate2 n)) {Γ : Subgroup (SubFamily g)} {baseForm : Subgroup (SubFamily (g + (n + 1)))} (hP : ∀ γ ∈ baseForm, FixesLowVectors γ)
    (ex : ∀ γ₀ ∈ Γ, ∀ x : SymplecticIndex g → ℤ, ∃ γ ∈ baseForm, IsBlockLift γ γ₀ (firstColumnMatrix n x) 0) {h : CoordinateFamily (g + (n + 1)) → ℂ} (hh : h ∈ F.coordForm D.θ) :
    ∃ f ∈ jacobiPolynomialFunctions Γ n, ∀ p ∈ univ2 g n, f p = 0 ↔ ∃ γ ∈ baseForm, h (act2 γ.1 (signMatrix p)) = 0 := by
  classical
  obtain ⟨k, P, hom, -, rfl⟩ := hh
  obtain ⟨d₀, m₀, t1, t2⟩ := exists_theta_degrees H b1 G blockSumEmbedding D
  obtain ⟨e, e0, hEWitness⟩ := wt H st G.grading_rep (θ := co (r := n + 1) M) fun T t x => coord_none_eq_thetaNull b1 t x
  obtain ⟨S, hS⟩ := blockSumEmbedding.fin
  have w := pow_mem_jacobiSpan halfIntegralWeights_closed (homogeneous_eval_mem_jacobiSpan halfIntegralWeights_closed t1 hom) (2 * e)
  rw [mul_assoc] at w
  obtain ⟨j, Φ, a, b, d⟩ := exists_modular_form_zero_iff_orbit H G.grading_rep hP (Γ₁ := degree_closure_realization g (n + 1) M) (exists_finite_coset_reps_in_subgroup S.finite_toSet fun γ m =>
    ((hS γ (hP γ m)).2).imp fun _ x => ⟨x.1, x.2.2⟩) halfIntegralWeights_closed w fun γ m T t => by
      obtain ⟨m1, hM1Spec⟩ := (blockSumEmbedding.mem γ).1 m
      obtain ⟨s, -, hs⟩ := hM1Spec T t
      have : eval (s ^ d₀ • monomialMap D.α (co M T)) P = (s ^ d₀) ^ k * eval (monomialMap D.α (co M T)) P :=
        CongruenceAndGaloisLifting.evalTwo_smul_of_isHomogeneous hom (RingHom.id ℂ) (s ^ d₀) _
      change eval (monomialMap _ _) P ^ _ = _ * eval (monomialMap _ _) P ^ _
      rw [pow_mul _ e, ← hEWitness γ m1 hM1Spec T t s hs, hs, t2, this]
      ring
  obtain ⟨s, u, x, rfl⟩ := split H hP a (fun μ h => h.1) b
  have : ∀ μ : ReducedFourVertexData (n + 1) ℚ, ∃ α : Fin n → ℕ, μ ∈ s → ∀ j, μ j.succ j.succ = α j / 2 := fun μ => by
    by_cases m : μ ∈ s
    · choose α hα using (x μ m).1.2.2
      exact ⟨α, fun _ => hα⟩
    · exact ⟨0, fun k => absurd k m⟩
  choose α hα using this
  refine ⟨_, ⟨_, j * (e * (k * m₀)), s.image α, fun a => ∑ μ ∈ s.filter fun μ => α μ = a, fun τ z => u μ (signMatrix (τ, z, 1)),
    fun a _ => isJacobiForm_sum _ fun μ m => isJacobiForm_of_restriction H exceptionRateNNReal hRegimeBound G.grading_rep ex (x μ (Finset.mem_filter.1 m).1).2.1
      (x μ (Finset.mem_filter.1 m).1).2.2 (by
        rw [(x μ (Finset.mem_filter.1 m).1).1.2.1]
        push_cast
        ring), rfl⟩, fun p hp => Iff.trans (Eq.congr_left ?_) ((d _ (lift_mem_and_topBlock H hRegimeBound hp).1).trans (by simp [e0.ne']))⟩
  rw [Finset.sum_apply, ← Finset.sum_fiberwise_of_maps_to fun μ m => Finset.mem_image_of_mem α m]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Finset.sum_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun μ m => ?_
  obtain ⟨m1, rfl⟩ := Finset.mem_filter.1 m
  rw [signMatrix_eq_add_diag p, (x μ m1).2.1.idx _ (lift_mem_and_topBlock H hRegimeBound (p := (p.1, p.2.1, 1)) ⟨hp.1, fun _ => one_ne_zero⟩).1 (size2 p.2.2)
    (isSymm_diagonal _), character_logDiag_add_corner μ _ (hα μ m1) hp.2, mul_comm]

end MixedShimura2.OptimalProof
