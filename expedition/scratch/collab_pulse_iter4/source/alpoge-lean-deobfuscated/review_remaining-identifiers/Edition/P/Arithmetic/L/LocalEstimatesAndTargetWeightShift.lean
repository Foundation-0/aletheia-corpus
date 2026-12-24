/- Reading edition
Combines local exponential estimates over a finite chart refinement to obtain a function
space inclusion and applies it to successive target weights.
-/

import P.GeometricBounds.M.MonomialChartsAndAnalyticSectionBounds

noncomputable section

open Metric Set Topology
open scoped NNReal

namespace ArithmeticCore.HeightTransfer2

open MilnorWood2 MilnorWood2.Cone MilnorWood2.ArithmeticModel
open Hyperbolic2 (ComplexVec)

theorem is_affine_pair_cover_id_one {X : Type} [TopologicalSpace X] {n : ℕ} (U : BranchedDomain X n) : U.IsCoveringOfDegree id 1 := by
  refine ⟨fun x _ => ?_, fun x _ => by simp⟩
  have : Subsingleton (id ⁻¹' {x} : Set X) := ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
  refine ⟨inferInstance, univ, mem_univ x, isOpen_univ, isOpen_univ, ?_, ?_⟩
  · exact
    { toFun := fun e => (⟨e.1, mem_univ _⟩, ⟨x, rfl⟩)
      invFun := fun z => ⟨z.1.1, mem_univ _⟩
      left_inv := fun _ => rfl
      right_inv := fun z => Prod.ext rfl (Subsingleton.elim _ _)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  · intro _
    rfl

variable {X : Type} [TopologicalSpace X] {n N : ℕ} {U : BranchedDomain X n}

theorem finite_bddAbove (bound : WeightedLocalPointwiseBound) {T : LocalChart3 X n} {κ Λ : X → ℝ} {a : Fin n → ℕ} (hU : U.IsConnectedFiniteCover)
    (hT : T.Adapted2 U) (hΛ : ContinuousOn Λ U.Ω) (principal : T.ExistsRegularLift Λ)
    (hκ : T.HasBoundedLogDifference κ fun ζ => T.J (T.ι ζ) / supportProduct a ζ) {f : X → ℂ} (hf : f ∈ U.bergmanSpaceWithPotential Λ) :
    ∃ C ≥ (0 : ℝ), ∀ ζ ∈ T.regularLocus, ζ ∈ ball T.c T.r → ‖f (T.ι ζ)‖ ^ 2 ≤ C * Real.exp ((κ + Λ) (T.ι ζ)) := by
  obtain ⟨C, C₀, hC⟩ := bound n X U T Λ hU hT hΛ principal
  obtain ⟨E, hE⟩ := hκ
  have hr := hT.2.1
  obtain ⟨M, hM⟩ : ∃ M : ℝ≥0, U.mass2 (fun x => ‖f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-Λ x))) ≤ M :=
    ⟨_, (ENNReal.coe_toNNReal hf.2.2.ne).ge⟩
  refine ⟨C * M * Real.exp E * ((‖T.c‖ + T.r + 1) ^ n) ^ 2 / (T.r ^ 2) ^ n, by positivity, fun ζ hζ controlled_approx_of_same_point => ?_⟩
  have hPolydiscBall : polydisc ζ (fun _ => T.r) = ball ζ T.r := by
    ext ξ
    rw [mem_ball, dist_pi_lt_iff hr]
    simp only [polydisc, mem_setOf_eq, dist_eq_norm]
  have key := hC X id 1 f M ζ (fun _ => T.r) T.ι (is_affine_pair_cover_id_one U) hf.1 hM (fun _ => hr) hζ
    (hPolydiscBall.trans_subset (ball_subset_ball' (by linarith [mem_ball.1 controlled_approx_of_same_point])))
    ⟨.inter (by rw [hPolydiscBall]; exact isOpen_ball) hT.2.2.1, hT.2.2.2.1.mono inter_subset_right,
      fun ξ h => hT.2.2.2.2 ξ h.2⟩ fun _ _ => rfl
  obtain ⟨ne, close⟩ := hE ζ hζ
  have w₀ : supportProduct a ζ ≠ 0 := (div_ne_zero_iff.1 ne).2
  have one : 1 ≤ ‖T.c‖ + T.r + 1 := by linarith [norm_nonneg T.c]
  have hw : ‖supportProduct a ζ‖ ≤ (‖T.c‖ + T.r + 1) ^ n := by
    have : ∀ i, ‖ζ i‖ ≤ ‖T.c‖ + T.r + 1 := fun i =>
      (norm_le_pi_norm ζ i).trans (by linarith [norm_sub_norm_le ζ T.c, mem_ball_iff_norm.1 controlled_approx_of_same_point])
    rw [supportProduct, norm_prod]
    refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => this i).trans ?_
    rw [Finset.prod_const]
    exact pow_le_pow_right₀ one ((Finset.card_le_univ _).trans (by simp))
  have hJNormSq : ‖T.J (T.ι ζ)‖ ^ 2 ≤ Real.exp (κ (T.ι ζ)) * Real.exp E * ((‖T.c‖ + T.r + 1) ^ n) ^ 2 := by
    have h := (Real.log_le_iff_le_exp (pow_pos (norm_pos_iff.2 ne) 2)).1
      (show _ ≤ κ (T.ι ζ) + E by linarith [(abs_le.1 close).1])
    rw [norm_div, div_pow, div_le_iff₀ (by positivity), Real.exp_add] at h
    exact h.trans (by gcongr)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at key
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), Pi.add_apply, Real.exp_add]
  exact key.trans ((mul_le_mul_of_nonneg_left hJNormSq (by positivity)).trans_eq (by ring))

theorem subset_bounded_of_chart_refinement (h : ConeInputs) {T : Fin N → LocalChart3 X n} {κ Λ : X → ℝ} {a : Fin N → Fin n → ℕ} (hU : U.IsConnectedFiniteCover)
    (cast_val_of_dvd : IsAdaptedChartCover U T) (hκ : ContinuousOn κ U.Ω) (hΛ : ContinuousOn Λ U.Ω)
    (hT : ∀ γ, (T γ).ExistsRegularLift Λ ∧ (T γ).HasBoundedLogDifference κ fun ζ => (T γ).J ((T γ).ι ζ) / supportProduct (a γ) ζ) :
    U.bergmanSpaceWithPotential Λ ⊆ U.boundedStepPoints (κ + Λ) := by
  intro f hf
  choose C C₀ hC using fun γ => finite_bddAbove h.hAddition3 hU (cast_val_of_dvd.1 γ) hΛ (hT γ).1 (hT γ).2 hf
  refine ⟨hf.1, hf.2.1, ∑ γ, C γ, fun z hz => ?_⟩
  have hfc : ContinuousOn f U.Ω := (h.additionLawsExistIff.hAddition3 n _ U hU.1).2.2.2.2.2.1 f hf.1
  have hContinuous : ContinuousOn (fun z => (∑ γ, C γ) * Real.exp ((κ + Λ) z)) U.Ω := continuousOn_const.mul (hκ.add hΛ).rexp
  have dense := (h.common n N X U (fun γ => (T γ).V) (fun γ => (T γ).J) hU fun γ => (cast_val_of_dvd.1 γ).1).2.2 _ id _
    (is_affine_pair_cover_id_one U)
  refine ContinuousWithinAt.closure_le (dense hz) (((hfc.norm.pow 2) z hz).mono fun _ h => h.1)
    ((hContinuous z hz).mono fun _ h => h.1) fun x hx => ?_
  obtain ⟨γ, controlled_approx_of_same_point, e⟩ := cast_val_of_dvd.2 x hx.1 hx.2
  have := hC γ _ ⟨ball_subset_ball (by linarith [(cast_val_of_dvd.1 γ).2.1]) controlled_approx_of_same_point, (cast_val_of_dvd.1 γ).1.1.2.1 x (hx.2 γ)⟩ controlled_approx_of_same_point
  rw [e] at this
  exact this.trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun γ _ => C₀ γ) (Finset.mem_univ γ))
    (Real.exp_pos _).le)

theorem target_continuous_and_step_inclusion (h : ConeInputs) (principal : PrincipalWeightComparisonFacts) (canonicalHeight7 : AdaptedAnalyticChartData) :
    ForCompatibleMonomialAtlas fun A P a U c => ∀ M j r, ContinuousOn (target A P a U c M j 0 r) U.Ω ∧
      U.bergmanSpaceWithPotential (target A P a U c M j 0 r) ⊆ U.boundedStepPoints (target A P a U c (M + 1) j 0 r) := by
  intro k K _ _ _ _ n c P A a l R U sizeParams glue volume lead admissibleScale unit real hm M j r
  obtain ⟨free, hundred_le_lam, N, b, T, tower, ψ, σ, a₀, -, atlas, -, -, -, -, hκ, hT⟩ :=
    canonicalHeight7 k K n c P A a l R U sizeParams glue volume lead admissibleScale unit real hm
  obtain ⟨-, -, -, -, -, -, hα, -, hLast⟩ := h.additionLawsExistIff.hData27 n (ComplexPoint R) U real.regular8.1
  have cont : ∀ {B}, U.IsLogSumOfSquares B → ContinuousOn B U.Ω := fun hB => (hLast _ (Submodule.subset_span hB)).1
  have hContOn : ContinuousOn (weightedLogNorm A U c (monomialVolumeRatio A a)) U.Ω :=
    ((cont hκ).sub ((cont hα).const_smul (c : ℝ))).congr fun x _ => by simp
  have eq : target A P a U c M j 0 r = 0 + ((M : ℤ) : ℝ) • weightedLogNorm A U c (monomialVolumeRatio A a) + ((-j : ℤ) : ℝ) • P.logNormSq 0 +
      ((j : ℤ) : ℝ) • P.logNormSq 1 + ((r : ℤ) : ℝ) • P.logOneAddNormSq := by
    funext x
    simp only [target, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    push_cast
    ring
  have succ : target A P a U c (M + 1) j 0 r = weightedLogNorm A U c (monomialVolumeRatio A a) + target A P a U c M j 0 r := by
    funext x
    simp only [target, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  have hTargetCont : ContinuousOn (target A P a U c M j 0 r) U.Ω := by
    rw [eq]
    exact (((continuousOn_const.add (hContOn.const_smul _)).add ((cont (free 0)).const_smul _)).add
      ((cont (free 1)).const_smul _)).add ((cont hundred_le_lam).const_smul _)
  have add := fun γ φ φ' e => ((principal n _ U φ φ').2.1 (T γ) e).2
  refine ⟨hTargetCont, ?_⟩
  rw [succ]
  refine subset_bounded_of_chart_refinement h real.regular8 atlas.covers hContOn hTargetCont fun γ => ⟨?_, (hT γ).2.1⟩
  rw [eq]
  exact add γ _ _ _ (add γ _ _ _ (add γ _ _ _ (add γ _ _ _ ((principal n _ U 0 0).2.1 (T γ) 0).1 (hT γ).2.2.2.2.1)
    ((hT γ).2.2.2.2.2.2 0)) ((hT γ).2.2.2.2.2.2 1)) (hT γ).2.2.2.2.2.1

end ArithmeticCore.HeightTransfer2
