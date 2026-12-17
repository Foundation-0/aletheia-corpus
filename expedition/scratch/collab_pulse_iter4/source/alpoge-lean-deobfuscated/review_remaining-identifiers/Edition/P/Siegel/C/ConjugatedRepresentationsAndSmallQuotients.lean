/- Reading edition
Records conjugated representations, monotonicity of small quotient properties, exponential
growth inequalities, and assembles finite level and joint consequence statements from the
main supplied hypotheses on Siegel actions.
-/

import P.Siegel.T.TwistedOrbitSetsAndConjugationLemmas
set_option autoImplicit false
noncomputable section
namespace Siegel2.uniformHeightOrSubspace.G
open Matrix Complex Filter Topology Metric
open Siegel2.AnalyticUniformization (hNLeMul3 Point3 sym upperTriangularCoords heightSubmodule act5 imagPartMatrix repMatrix conjAction3 StepFiber ParameterFiberPair actFiber IsEquivariantSheetCover upperHalf ackermannBound2 IsCommutatorStable)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem arithmeticAction_mul_apply (routing_lower_bound : GramDeterminantBounds) (β α : SubFamily g) {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) : act2 (β * α).1 τ = act2 β.1 (act2 α.1 τ) := by
  obtain ⟨a1, a2, -, hGSpec⟩ := routing_lower_bound g
  rw [a1, a1, a1, Submonoid.coe_mul, rat_matrix_mul]
  exact ((hGSpec _ (a2 α).1).2 τ h).2.2 _ (a2 β).1
theorem arithmeticAction_one_apply (routing_lower_bound : GramDeterminantBounds) (τ : CoordinateFamily g) : act2 (1 : SubFamily g).1 τ = τ := by
  rw [(routing_lower_bound g).1, show intToRat (1 : SubFamily g).1 = 1 from castMatrix_one2 (R := ℚ)]; exact ((routing_lower_bound g).2.2.1 τ).1
theorem conjHom_apply {G : Type} [Group G] (α : SubFamily g) (ρ : G →* SubFamily g) (γ : G) : conjHom α ρ γ = α * ρ γ * α⁻¹ := rfl
theorem has_small_quotient_mono {G : Type} [Group G] {K c c' : ℕ} {p q : G → Prop} (h : ∀ γ, p γ → q γ) (hc : c ≤ c') :
    IsSpanQuotient K c q → IsSpanQuotient K c' p := fun ⟨w, hw⟩ =>
  ⟨w, fun γ => (Set.ncard_le_ncard (fun _ hj => h _ hj) (Set.toFinite _)).trans ((hw γ).trans hc)⟩
theorem small_mono27 {τ : CoordinateFamily g} {Y Y' : ℝ} (h : Y ≤ Y') : Small2 τ Y → Small2 τ Y' :=
  fun ⟨n, N, a, b, c, d, e⟩ => ⟨n, N, a, b, c, d, e.trans h⟩
theorem up {W : ℝ} (hW : 2 ≤ W) {c c' : ℕ} (h : c ≤ c') : (W + 1) ^ c ≤ W ^ (2 * c') := by
  rw [pow_mul]
  exact (pow_le_pow_left₀ (by linarith) (by nlinarith) c).trans (pow_le_pow_right₀ (by nlinarith) h)
theorem two_le_exp_of_two_le {Y : ℝ} (h : 2 ≤ Y) : 2 ≤ Real.exp Y := by linarith [Real.add_one_le_exp Y]
theorem exists_eq_one_add_four_smul {x : TensorMatrix g ℤ} (h : placeDividesInt 4 (x - 1)) : ∃ z : TensorMatrix g ℤ, x = 1 + 4 • z := by
  choose z hz using h
  refine ⟨of z, eq_add_of_sub_eq' ?_⟩
  ext a b; rw [hz]; simp
theorem twistMap2 {G : Type} [Group G] (σ σ' : G →* SubFamily g) (h : ∀ γ, CongruentMod 4 (σ γ).1 1) (h' : ∀ γ, CongruentMod 4 (σ' γ).1 1)
    (y : TensorMatrix g ℤ) : IsAffineModFour fun γ => adjointKron (σ γ) * y * adjointKron (σ' γ)⁻¹ := fun γ => by
  obtain ⟨p, hp⟩ := exists_eq_one_add_four_smul (kroneckerConj_congr_one_mod_four _ (h γ))
  obtain ⟨q, hq⟩ := exists_eq_one_add_four_smul (kroneckerConj_congr_one_mod_four _ (congr_inv_of_congr _ (h' γ)))
  refine ⟨(AddMonoidHom.mulRight (1 + 4 • q)).comp (AddMonoidHom.mulLeft p) + AddMonoidHom.mulRight q, fun δ => ?_⟩
  simp only [map_mul, _root_.mul_inv_rev, kroneckerConj_mul, AddMonoidHom.add_apply, AddMonoidHom.comp_apply,
    AddMonoidHom.coe_mulLeft, AddMonoidHom.coe_mulRight]
  rw [hp, hq]
  noncomm_ring

theorem fin (height_bound_of_growth_and_placement : SpanCongruenceBound) (gp : QuadraticFieldExtensionBound) (g c₁ c₂ : ℕ) : ∃ c : ℕ, ∀ (G : Type) [Group G] (σ σ' : G →* SubFamily g) (A : Set G)
    (y : TensorMatrix g ℤ) (Y : ℝ) (K m : ℕ), Submonoid.closure A = ⊤ → (∀ γ, CongruentMod 4 (σ γ).1 1) → (∀ γ, CongruentMod 4 (σ' γ).1 1) →
    2 ≤ Y → 2 ≤ Real.exp Y ^ c₁ → Control (Real.exp Y ^ c₁) y → TaggedSlotIndex σ A (Real.exp Y ^ c₁) → TaggedSlotIndex σ' A (Real.exp Y ^ c₁) → 0 < m →
    (m : ℝ) ≤ (Real.exp Y ^ c₁) ^ c₂ → ∃ levelPowerOperator : ℕ, 0 < levelPowerOperator ∧ (levelPowerOperator : ℝ) ≤ Real.exp ((Y + K) ^ c) ∧ ∀ l : ℕ, l.Prime →
      ¬ l ∣ levelPowerOperator → ∀ v v' : TensorMatrix g ℤ, ((∀ γ, placeDividesInt l (adjointKron (σ γ) * y * adjointKron (σ' γ)⁻¹ * v - v' * (adjointKron (σ γ) * y * adjointKron (σ' γ)⁻¹))) →
        l ∣ m) → IsSpanQuotient K c fun γ => placeDividesInt l (adjointKron (σ γ) * y * adjointKron (σ' γ)⁻¹ * v - v' * (adjointKron (σ γ) * y * adjointKron (σ' γ)⁻¹)) := by
  obtain ⟨c₃, height_bound_of_growth_and_placement⟩ := height_bound_of_growth_and_placement g
  obtain ⟨c₄, gp⟩ := gp g
  obtain ⟨c, hc⟩ := exists_pow_bound_const_mul (c₁ * c₂ + c₁ * (c₃ + 1)) (c₄ + 1)
  refine ⟨c + c₄, fun G _ σ σ' A y Y K m gen f f' hY hB hy s s' m1 hPairSpec => ?_⟩
  obtain ⟨b, -⟩ := height_bound_of_growth_and_placement G σ σ' A y _ hB hy fun a ha => ⟨(s a ha).1, (s a ha).2, s' a ha⟩
  obtain ⟨levelPowerOperator, n1, neg_one_zpow_mul_self3, level7⟩ := gp G _ A K ((Real.exp Y ^ c₁) ^ (c₃ + 1)) gen (twistMap2 σ σ' f f' y) (hB.trans (scale_le_level_bound hB _))
    fun k γ hw => bound_mono8 (b k γ hw).1
      (pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega)) _)
  refine ⟨m * levelPowerOperator, Nat.mul_pos m1 n1, ?_, fun l hl hd v v' h => ?_⟩
  · have hK : (0 : ℝ) ≤ K := K.cast_nonneg
    have hW : 2 ≤ Y + K := by linarith
    rw [Nat.cast_mul]
    refine (mul_le_mul hPairSpec neg_one_zpow_mul_self3 (by positivity) (by positivity)).trans ?_
    simp only [← pow_mul, ← pow_add]
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 (le_trans ?_ ((hc _ hW).trans (pow_le_pow_right₀ (by linarith) (Nat.le_add_right c c₄))))
    have h1 : ((K : ℝ) + 2) ^ c₄ ≤ (Y + K) ^ c₄ := pow_le_pow_left₀ (by positivity) (by linarith) _
    have h2 : 1 ≤ (Y + K) ^ c₄ := one_le_pow₀ (by linarith)
    push_cast
    rw [pow_succ, ← mul_assoc]
    refine mul_le_mul ?_ (by linarith) (by linarith) (by positivity)
    rw [add_mul]
    exact add_le_add (le_mul_of_one_le_right (by positivity) h2) (mul_le_mul_of_nonneg_left h1 (by positivity))
  · refine (level7 l hl (fun k => hd (k.mul_left _)) (AddMonoidHom.mulRight v - AddMonoidHom.mulLeft v')).elim
      (fun k => (hd ((h k).mul_right _)).elim) (has_small_quotient_mono (fun _ k => k) (by omega))

theorem joint_consequence_of_inputs (en : LieEnvelopeDimensionCondition) (hNormSmul : MainReduction3) (g c₀ : ℕ) : ∃ c : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* SubFamily g) 𝒯 A a τ₀ (Y : ℝ),
    TaggedIndex c₀ ρ 𝒯 A a τ₀ Y → Control (Real.exp Y) (hcLe2 (τ₀ false)) → ∀ s ∈ 𝒯, ∀ 𝔥, IsSubalgebraAdmissible 𝔥 (s false) →
    Core (ρ false) 𝔥 (s false) → Small2 (s false) (Y ^ c) := by
  obtain ⟨c₁, en⟩ := en g
  obtain ⟨c₂, hNormSmul⟩ := hNormSmul g c₀
  refine ⟨(c₂ + 2) * c₁, fun G _ ρ 𝒯 A a τ₀ Y D hb s hs 𝔥 ha hc => ?_⟩
  obtain ⟨τ, hτ, hPrime7, N, h1, h2, h3, h4⟩ := hNormSmul G ρ 𝒯 A a τ₀ Y D hb
  refine small_mono27 ?_ (en G ρ 𝒯 𝔥 hPrime7 N D.weightedColumnBlocks s hs τ hτ ha hc h1 h2 (h4 s hs))
  have hY := D.two
  have h5 : 1 ≤ Y ^ c₂ := one_le_pow₀ (by linarith)
  have hFourLeYSq : 4 ≤ Y ^ 2 := by nlinarith
  rw [pow_mul, pow_add]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith) _

theorem exists_pow_dominates (C : ℝ) (hC : 1 ≤ C) : ∃ c : ℕ, ∀ E : ℝ, 2 ≤ E → E ≤ E ^ c ∧ C * (E * (E * E)) * E ≤ E ^ c ∧
    C * E * E ≤ E ^ c ∧ 2 * (C * E * E + 1) ≤ E ^ c := by
  obtain ⟨c, hc⟩ := exists_pow_bound_const_mul C 4
  refine ⟨c, fun E hE => ?_⟩
  have h := hc E hE
  have h1 : 4 ≤ E * E := by nlinarith
  have h2 : E * E ≤ C * E * E := by nlinarith
  have h3 : C * E * E * 4 ≤ C * E ^ 4 := by nlinarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

theorem main_theorem4 : FixedPointLiftFromInputs := fun routing_lower_bound hBlock5 gram_bound_holds _ height_bound_of_growth_and_placement hEstimate13 gp r2 en hNormSmul conjugation_invariance g c₀ => by
  obtain ⟨C, hC, gram_bound_holds⟩ := gram_bound_holds g
  obtain ⟨_, -, hEstimate13⟩ := hEstimate13 g
  obtain ⟨c₁, sz⟩ := exists_pow_dominates C hC
  obtain ⟨c₂, r2⟩ := r2 g
  obtain ⟨c₃, fin⟩ := fin height_bound_of_growth_and_placement gp g c₁ c₂
  obtain ⟨c₄, joint_consequence_of_inputs⟩ := joint_consequence_of_inputs en hNormSmul g c₀
  refine ⟨2 * (c₃ + c₄), fun G _ ρ 𝒯 A a τ₀ Y α T 𝔥 N v K D hb s hs ha hp hN hT t1 t2 hTSpec => ?_⟩
  have D' := (conjugation_invariance g).1 c₀ G ρ 𝒯 A a τ₀ Y (fun _ => α) D
  obtain ⟨g1, g2⟩ := (conjugation_invariance g).2 α _ ha.1.1
  obtain ⟨hPrime7, hc, ha'⟩ := g2 𝔥 ha
  have hp' := (hEstimate13 𝔥 _ N v ((hBlock5 g _).2.1 𝔥 ha.1).1 hp).2.2.2.2 α hPrime7 hc
  have hY := D.two
  have le : Real.exp Y ≤ Real.exp (Y + 1) := Real.exp_le_exp.2 (by linarith)
  have hE := two_le_exp_of_two_le D'.two
  obtain ⟨hOneLeZ2, -, hDeg13, hSizeAux⟩ := sz _ hE
  have m0 := D.weightedColumnBlocks.mem _ D.base.2.2.2.1 false
  have m1 := (siegel_action_mem_and_equivariant routing_lower_bound α m0).1
  have hb' := bound_mono8 hb le
  have rowSchedule : ∀ γ : SubFamily g, Eqv (Real.exp (Y + 1)) (act2 α.1 (τ₀ false)) (act2 γ.1 (act2 α.1 (τ₀ false))) → _ := fun γ h =>
    (((gram_bound_holds _ m1).2.2.2 _ (siegel_action_mem_and_equivariant routing_lower_bound γ m1).1).2 _ (by linarith) h).2.2.2.2.2 _ γ rfl hb'
  have sh : TaggedSlotIndex (conjHom α (ρ false)) A (Real.exp (Y + 1) ^ c₁) := fun x hx =>
    ⟨bound_mono8 (rowSchedule _ (D'.eq x hx false)).1 hDeg13, bound_mono8 (rowSchedule _ (D'.eq x hx false)).2 hDeg13⟩
  have e : ∀ γ, (conjHom α (ρ false) γ).1 - 1 = α.1 * ((ρ false γ).1 - 1) * (α⁻¹).1 := fun γ => by
    rw [mul_sub, sub_mul, mul_one, coe_mul_coe_inv2]; rfl
  have hExpBound : Control (Real.exp (Y + 1) ^ c₁) (adTensor ((conjHom α (ρ false) T).1 - 1)) := by
    refine bound_mono8 (adMatrix_entryBound_two_mul (isLinearApproach_sub (rowSchedule _ ?_).1 isLinearApproach_one)) hSizeAux
    have k := (((gram_bound_holds _ m0).2.2.2 _ (siegel_action_mem_and_equivariant routing_lower_bound _ m0).1).2 _ (by linarith [two_le_exp_of_two_le hY]) hT).2.1 _ le
    have := (((gram_bound_holds _ m0).2.2.2 _ (siegel_action_mem_and_equivariant routing_lower_bound _ m0).1).2 _ (by linarith) k).2.2.2.1 α
    rwa [← arithmeticAction_mul_apply routing_lower_bound _ _ m0, conjHom_apply, inv_mul_cancel_right, arithmeticAction_mul_apply routing_lower_bound _ _ m0]
  refine (r2 G _ _ A _ T hPrime7 N _ D'.weightedColumnBlocks D.gen (hE.trans hOneLeZ2) sh hExpBound (fun h => t1 ?_) ?_ ?_ _ ⟨s, hs, rfl⟩
    ((hBlock5 g _).2.1 hPrime7 ha'.1).1 hp' (hN.trans (le.trans hOneLeZ2))).imp
    (fun h => g1 _ (small_mono27 (up hY (by omega)) (joint_consequence_of_inputs G _ _ A _ _ _ D' hb' _ ⟨s, hs, rfl⟩ hPrime7 ha' h)))
    fun ⟨m, k1_2, k2, hLower8⟩ => ?_
  · simpa [conjHom_apply] using h
  · rw [e]
    linear_combination (norm := noncomm_ring) α.1 * ((ρ false T).1 - 1) * coe_inv_mul_coe2 α * ((ρ false T).1 - 1) * (α⁻¹).1
      + α.1 * t2 * (α⁻¹).1
  · rw [e]
    have z : ∀ γ : SubFamily g, repMatrix ℤ γ = γ.1 := fun γ => by ext; simp [repMatrix]
    have := conjAct_infSymplectic α _ hTSpec
    rwa [conjAction3, z, z] at this
  · obtain ⟨levelPowerOperator, n1, neg_one_zpow_mul_self3, level7⟩ := fin G _ _ A _ _ K m D.gen (D'.weightedColumnBlocks.four false) (D'.weightedColumnBlocks.four false) D'.two
      (hE.trans hOneLeZ2) hExpBound sh sh k1_2 k2
    refine ⟨levelPowerOperator, n1, neg_one_zpow_mul_self3.trans (Real.exp_le_exp.2 ?_), fun l hl hd => has_small_quotient_mono (fun γ h => ?_) (by omega)
      (level7 l hl hd _ _ fun h => hLower8 l fun γ => by simpa only [adjoint_conj_commOp_eq_conj_element] using h γ)⟩
    · rw [add_right_comm]; exact up (by linarith [K.cast_nonneg (α := ℝ)]) (by omega)
    · rw [adjoint_conj_commOp_eq_conj_element, e, ← kroneckerConj_conj_adMatrix]
      convert dvdEntries_mul_right (dvdEntries_mul_left (adjointKron α) h) (adjointKron α⁻¹) using 1
      generalize adTensor ((ρ false (γ * T * γ⁻¹)).1 - 1) = x
      linear_combination (norm := noncomm_ring) adjointKron α * x * kroneckerConj_inv_mul α * v * adjointKron α⁻¹ - adjointKron α * v * kroneckerConj_inv_mul α * x * adjointKron α⁻¹

theorem oneUnitWitt : TwistedCongruenceFromInputs := fun routing_lower_bound hBlock5 gram_bound_holds _ height_bound_of_growth_and_placement hEstimate13 gp hGroupSpec r1 en hNormSmul conjugation_invariance g c₀ => by
  obtain ⟨C, hC, gram_bound_holds⟩ := gram_bound_holds g
  obtain ⟨_, -, hEstimate13⟩ := hEstimate13 g
  obtain ⟨c₁, sz⟩ := exists_pow_dominates C hC
  obtain ⟨c₂, r1⟩ := r1 g
  obtain ⟨c₃, fin⟩ := fin height_bound_of_growth_and_placement gp g c₁ c₂
  obtain ⟨c₄, joint_consequence_of_inputs⟩ := joint_consequence_of_inputs en hNormSmul g c₀
  refine ⟨2 * (c₃ + c₄), fun G _ ρ 𝒯 A a τ₀ Y α κ b 𝔥 N v K D hb s hs ha hp hN hKappa cl q0 hActionSpec ne => ?_⟩
  let β : Bool → SubFamily g := fun j => cond j (α * κ⁻¹) α
  have D' := (conjugation_invariance g).1 c₀ G ρ 𝒯 A a τ₀ Y β D
  obtain ⟨g1, g2⟩ := (conjugation_invariance g).2 α _ ha.1.1
  obtain ⟨hPrime7, hc, ha'⟩ := g2 𝔥 ha
  have hp' := (hEstimate13 𝔥 _ N v ((hBlock5 g _).2.1 𝔥 ha.1).1 hp).2.2.2.2 α hPrime7 hc
  have hY := D.two
  have le : Real.exp Y ≤ Real.exp (Y + 1) := Real.exp_le_exp.2 (by linarith)
  have hE := two_le_exp_of_two_le D'.two
  have hOneLeExpY : 1 ≤ Real.exp Y := by linarith [two_le_exp_of_two_le hY]
  obtain ⟨hOneLeZ2, hSizeBound, hDeg13, -⟩ := sz _ hE
  have m0 := D.weightedColumnBlocks.mem _ D.base.2.2.2.1
  have m1 := D'.weightedColumnBlocks.mem _ D'.base.2.2.2.1
  have mb' := (siegel_action_mem_and_equivariant routing_lower_bound α hKappa).1
  have mk := (siegel_action_mem_and_equivariant routing_lower_bound κ hKappa).1
  have hActionCancel : act2 (α * κ⁻¹).1 (act2 κ.1 b) = act2 α.1 b := by rw [← arithmeticAction_mul_apply routing_lower_bound _ _ hKappa, inv_mul_cancel_right]
  have hb' := bound_mono8 hb le
  have hActionAux := (((gram_bound_holds _ (m1 false)).2.2.2 _ mb').2 _ hOneLeExpY ((((gram_bound_holds _ (m0 false)).2.2.2 _ hKappa).2 _ hOneLeExpY q0).2.2.2.1 α)).2.2.2.2.1
    _ hb
  have hActionProduct := (((gram_bound_holds _ (m0 true)).2.2.2 _ mk).2 _ hOneLeExpY hActionSpec).2.2.2.1 (α * κ⁻¹)
  rw [hActionCancel] at hActionProduct
  have hActionConsequence := bound_mono8 ((((gram_bound_holds _ mb').2.2.2 _ (m1 true)).2 _ hOneLeExpY
    (((gram_bound_holds _ (m1 true)).2.2.2 _ mb').2 _ hOneLeExpY hActionProduct).1).2.2.2.2.1 _ hActionAux)
    (show _ ≤ Real.exp (Y + 1) * (Real.exp (Y + 1) * Real.exp (Y + 1)) by gcongr)
  have rowSchedule : ∀ j, ∀ x ∈ A, ∀ B, Control B (hcLe2 (modularAction β τ₀ j)) → _ := fun j x hx B h =>
    (((gram_bound_holds _ (m1 j)).2.2.2 _ (siegel_action_mem_and_equivariant routing_lower_bound _ (m1 j)).1).2 _ (by linarith) (D'.eq x hx j)).2.2.2.2.2 B _ rfl h
  have sh : ∀ j, TaggedSlotIndex (conjHom (β j) (ρ j)) A (Real.exp (Y + 1) ^ c₁) := by
    rintro (_ | _) x hx
    · exact ⟨bound_mono8 (rowSchedule false x hx _ hb').1 hDeg13, bound_mono8 (rowSchedule false x hx _ hb').2 hDeg13⟩
    · exact ⟨bound_mono8 (rowSchedule true x hx _ hActionConsequence).1 hSizeBound, bound_mono8 (rowSchedule true x hx _ hActionConsequence).2 hSizeBound⟩
  have hConstMemClosure : (fun _ => act2 α.1 b) ∈ closure (modularAction β '' 𝒯) := by
    have co : ContinuousOn (modularAction β) {τ | ∀ j, τ j ∈ siegelProof g} := continuousOn_pi.2 fun j => by
      simp only [modularAction, (routing_lower_bound g).1]
      exact ((routing_lower_bound g).2.2.2 _ ((routing_lower_bound g).2.1 _).1).1.comp (continuous_apply j).continuousOn fun τ h => h j
    have := ((co (fun j => cond j (act2 κ.1 b) b) (by rintro (_ | _); exacts [hKappa, mk])).mono
      D.weightedColumnBlocks.mem).mem_closure_image cl
    convert this using 1
    funext j
    cases j
    · rfl
    · exact hActionCancel.symm
  have hs' : modularAction β s ∈ modularAction β '' 𝒯 := ⟨s, hs, rfl⟩
  refine (r1 G _ _ A _ _ hPrime7 N _ ((hGroupSpec g).2 G _ _ D'.weightedColumnBlocks).1 D.gen (hE.trans hOneLeZ2) sh ⟨hConstMemClosure, fun _ => mb'⟩ _
    ⟨subset_closure hs', D'.weightedColumnBlocks.mem _ hs'⟩ ((hBlock5 g _).2.1 hPrime7 ha'.1).1 hp' (hN.trans (le.trans hOneLeZ2)) fun h => ne ?_).imp
    (fun h => g1 _ (small_mono27 (up hY (by omega)) (joint_consequence_of_inputs G _ _ A _ _ _ D' hb' _ hs' hPrime7 ha' h)))
    fun ⟨m, k1_2, k2, hLower8⟩ => ?_
  · have : act2 (κ * α⁻¹).1 (act2 (α * κ⁻¹).1 (s true)) = act2 (κ * α⁻¹).1 (act2 α.1 (s false)) := congrArg _ h
    rwa [← arithmeticAction_mul_apply routing_lower_bound _ _ (D.weightedColumnBlocks.mem s hs _), ← arithmeticAction_mul_apply routing_lower_bound _ _ (D.weightedColumnBlocks.mem s hs _), inv_mul_cancel_right,
      show κ * α⁻¹ * (α * κ⁻¹) = 1 by group, arithmeticAction_one_apply routing_lower_bound] at this
  · obtain ⟨levelPowerOperator, n1, neg_one_zpow_mul_self3, level7⟩ := fin G _ _ A 1 _ K m D.gen (D'.weightedColumnBlocks.four true) (D'.weightedColumnBlocks.four false) D'.two
      (hE.trans hOneLeZ2) (bound_mono8 isLinearApproach_one (by linarith)) (sh true) (sh false) k1_2 k2
    refine ⟨levelPowerOperator, n1, neg_one_zpow_mul_self3.trans (Real.exp_le_exp.2 ?_), fun l hl hd v' => has_small_quotient_mono (fun γ h => ?_) (by omega)
      (level7 l hl hd _ (adjointKron (α * κ⁻¹) * v' * adjointKron (α * κ⁻¹)⁻¹) fun h => hLower8 l _ fun γ => by
        simpa only [mul_one, ← kroneckerConj_mul] using h γ)⟩
    · rw [add_right_comm]; exact up (by linarith [K.cast_nonneg (α := ℝ)]) (by omega)
    · have e : adjointKron (conjHom (β true) (ρ true) γ) * 1 * adjointKron (conjHom (β false) (ρ false) γ)⁻¹ =
          adjointKron (α * κ⁻¹) * adjointKron (ρ true γ * κ * (ρ false γ)⁻¹) * adjointKron α⁻¹ := by
        simp only [mul_one, ← kroneckerConj_mul, conjHom_apply, β, cond_true, cond_false]
        congr 1; group
      rw [e]
      convert dvdEntries_mul_right (dvdEntries_mul_left (adjointKron (α * κ⁻¹)) h) (adjointKron α⁻¹) using 1
      generalize adjointKron (ρ true γ * κ * (ρ false γ)⁻¹) = x
      generalize α * κ⁻¹ = δ
      linear_combination (norm := noncomm_ring) adjointKron δ * x * kroneckerConj_inv_mul α * v * adjointKron α⁻¹ - adjointKron δ * v' * kroneckerConj_inv_mul δ * x * adjointKron α⁻¹

end Siegel2.uniformHeightOrSubspace.G
