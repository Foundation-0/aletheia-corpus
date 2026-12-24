/- Reading edition
Shows low blocks multiply for matrices fixing low vectors, truncated theta values
transform under level-compatible symplectic matrices up to a power, converge at cusps, and
assembles the monodromy transport statement.
-/

import P.MixedShimura.C.CuspLimitsOfPeriodCurves
import P.MixedShimura.E.ExponentialGrowthRatesAndDivisibility
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.Special2.OrbitCountingAndSpecialization
open Matrix Complex Siegel2 Filter Topology Metric
open Siegel2.AnalyticUniformization (Point3 sym ParameterFiberPair StepFiber IsEquivariantSheetCover upperHalf actFiber act5)
open Siegel2.FrobeniusProjectiveFiltration (integralHull integralClosureSubring baseKernel val intPolyEval ImportedModel SeparatedByPoints IsSaturated2 diagonalEqualizer HasPermutationExpansion)
open Siegel2.uniformHeightOrSubspace (AuxVar2 toFamily2 intToComplex IsCharacteristicCover placeDividesInt Control IsHeightBounded3 complexify2 shiftedRenamedPoly netParams IsFiniteUpToGroup IsUpperRayLift upperRay IsSpanQuotient upper_companion isAlgebraicAlongCurve hasExpAsymptotic IsAdaptedPoint reindex_finSuccEquiv_apply mem_closure_of_nat_mul_mem)
variable {g r M m n : ℕ}
open Siegel2.uniformHeightOrSubspace.R (iff_analytic_mem_closure isIntegralAnalytic_congr mul36 isIntegralAnalytic_sub isIntegralAnalytic_pow isIntegralAnalytic_ratConst valuation_le_one5 valuation_lt_one_of_tendsto_zero valuation_eq_one_of_mul_eq_one6 exp_pow_eq_one)

theorem low_block_mul_of_fixes_low {a b : MatrixFamily (g + r) ℤ} (ha : ∀ j, a *ᵥ low ℤ g j = low ℤ g j)
    (hb : ∀ j, b (.inr (Fin.natAdd g j)) = Pi.single (.inr (Fin.natAdd g j)) 1) : castBlock (a * b) = castBlock a * castBlock b := by
  have cn : ∀ (i : Fin g) (k : Fin r), Fin.castAdd r i ≠ Fin.natAdd g k := fun i k e => by
    have := congrArg Fin.val e
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    omega
  ext i j
  have h1 : ∀ k, a (Sum.map (Fin.castAdd r) (Fin.castAdd r) i) (.inl (Fin.natAdd g k)) = 0 := fun k => by
    have := congrFun (ha k) (Sum.map (Fin.castAdd r) (Fin.castAdd r) i)
    rw [low, mulVec_single_one, Pi.single_eq_of_ne (by rcases i with i | i <;> simp [cn])] at this
    exact this
  have h2 : ∀ k, b (.inr (Fin.natAdd g k)) (Sum.map (Fin.castAdd r) (Fin.castAdd r) j) = 0 := fun k => by
    rw [hb, Pi.single_eq_of_ne (by rcases j with j | j <;> simp [cn])]
  simp only [castBlock, submatrix_apply, mul_apply, Fintype.sum_sum_type, Fin.sum_univ_add, h1, h2, zero_mul, mul_zero,
    Finset.sum_const_zero, add_zero, Sum.map_inl, Sum.map_inr]
theorem adjoint_projector_of_local (hA : ModularThetaTransformStatement) (lw : Lw g M) {γ : SubFamily (g + r)} (h : HasLocalProductExpansion M γ) (L : ℕ) : adjointProjector L γ.1 :=
  (hA g r M lw (fun _ => ⟨0, pos_of_level_witness lw⟩) γ h.1 fun a b => dvd_trans (by norm_num) (h.2 a b)).2.1 L
theorem local_product_expansion_mul (l : auxiliaryForms) (hA : ModularThetaTransformStatement) (lw : Lw g M) {γ δ : SubFamily (g + r)} (h : HasLocalProductExpansion M γ) (h' : HasLocalProductExpansion M δ) : HasLocalProductExpansion M (γ * δ) :=
  ⟨mul_mem h.1 h'.1, GaloisActionOnDomainPoints.congr_iff_limMatrix_eq.2 (by
    rw [Submonoid.coe_mul, low_block_mul_of_fixes_low (fixes_low_of_mem_level_group l h.1) fun j => ((adjoint_projector_of_local hA lw h' 1).2.2 j).1, map_mul, GaloisActionOnDomainPoints.congr_iff_limMatrix_eq.1 h.2,
      GaloisActionOnDomainPoints.congr_iff_limMatrix_eq.1 h'.2, ← map_mul, mul_one])⟩
theorem truncated_power_transform (hA : ModularThetaTransformStatement) (lw : Lw g M) (c₀ : LayeredIndex g M) {γ : SubFamily (g + r)} (h : HasLocalProductExpansion M γ) {L : ℕ} (hL : 0 < L) : ∃ k : ℕ,
    ∀ T ∈ siegelBlockMatrices g r, MixedShimura2.co M T (none, c₀) ≠ 0 → ∀ a, hom_isSaturated_mono L c₀ T a = Special2.seq2 M ^ k * hom_isSaturated_mono L c₀ (act2 γ.1 T) (γ.1 *ᵥ a) :=
  let ⟨_, _, k, hk⟩ := hA g r M lw c₀ γ h.1 fun a b => dvd_trans (by norm_num) (h.2 a b)
  ⟨k, fun T h1 h2 => (hk T h1 h2 L hL).1⟩
theorem truncated_power_tendsto_cusp (b1 : hBOne) {β : ℂ → CoordinateFamily (g + r)} {b : CoordinateFamily (g + r)} (h : isCuspLimit β b) {c₀ : LayeredIndex g M}
    (h0 : MixedShimura2.co M b (none, c₀) ≠ 0) (L : ℕ) (a : AuxVar2 (g + r)) :
    Tendsto (fun t : ℝ => hom_isSaturated_mono L c₀ (β (t * I)) a) atTop (𝓝 (hom_isSaturated_mono L c₀ b a)) :=
  (rank_structure_tendsto_cusp b1 h _).div (rank_structure_tendsto_cusp b1 h _) h0

set_option maxHeartbeats 600000 in
theorem monodromy_transport_of_inputs (hUniformization8 : AnalyticUniformization.ActionCocycleIdentities) (l : auxiliaryForms) (b1 : hBOne) (hM : isBoundedMeasurable2) (exists_growth_exponent : Siegel2.uniformHeightOrSubspace.AlgebraicFunctionHasExpOrder) (hA : ModularThetaTransformStatement) (H : ThetaTorsionAxiomsStatement) (theta_congruence_up_to_sign : ThetaCongruenceRigidityStatement)
    (hi : TruncatedSpanValuationBound) : MonodromyTransportStatement := by
  intro g r M m n lw 𝕃 _ _ _ I c₀ C' t S X Z T ξ ev N c Y hYBound 𝒮 Γ ρ s y k β remaining_condition R i γ κ u₀ O p n₀ 𝓗 D C P o hParam monoElt lp hHyp
    hDifference q
  have hLProp := l.orbitEquiv
  have M0 := pos_of_level_witness lw
  have hLeOfDvd := Nat.le_of_dvd M0 lw.1
  have hOddPow : Odd (p ^ n₀) := (lp.odd_of_ne_two (by omega)).pow
  have hCoprimeSmall : ∀ x : ℤ, 0 < x → x < p → IsCoprime x (p ^ n₀ : ℕ) := fun x h1 h2 => by
    rw [Nat.cast_pow]
    exact ((Nat.prime_iff_prime_int.1 lp).coprime_iff_not_dvd.2 fun d => absurd (Int.le_of_dvd h1 d)
      (not_le.2 h2)).symm.pow_right
  generalize p ^ n₀ = L at *
  have hPos := hOddPow.pos
  have B := P.monoElt i
  have B' : IsUpperRayLift 𝒮 s y fun u => actFiber γ.1 (β i u) := ⟨fun u hu => (AnalyticAt.comp (g := act5 γ.1)
      (f := fun u => (β i u).1) ((hUniformization8 _ _).2 _ ((C.intCast_mulVec_eq.cast_val_of_dvd.mem _ (B.2 u hu)).2 _ γ.2)).1
      (analyticAt_fst.comp (B.1 u hu))).prod (analyticAt_snd.comp (B.1 u hu)),
    fun u hu => C.intCast_mulVec_eq.cast_val_of_dvd.exists_stabilize_of_monotone _ γ.2 _ (B.2 u hu)⟩
  obtain ⟨e₀, he₀⟩ := exists_exponent_integral_truncated hi lw D C
  have hDiffExp : Differentiable ℂ fun u => (s : ℂ) * ex u := by unfold ex; fun_prop
  have hStepFiberEstimate : ∀ {β : ℂ → StepFiber (augmentedCoordinates g r) (Fin m)}, IsUpperRayLift 𝒮 s y β → ∀ j a E, BoundedWittIndex L a → (t.isLeft ∨ e₀ r ≤ E) →
      isAlgebraicAlongCurve s y fun u => (s * ex u) ^ E * hom_isSaturated_mono L c₀ (principalSymmetricBlock j (β u).1) a := fun {β} B j a E h1 h2 =>
    iff_analytic_mem_closure.2 ⟨fun u hu => ((hDiffExp.analyticAt u).pow E).mul (AnalyticAt.comp (g := fun v => hom_isSaturated_mono L c₀ (principalSymmetricBlock j v) a)
      (f := fun u => (β u).1) (truncated_power_analytic b1 j (counting_criterion_coordinates C j (B.2 u hu)).1 (counting_criterion_coordinates C j (B.2 u hu)).2.1 L a)
      (analyticAt_fst.comp (B.1 u hu))), fun u hu => he₀ _ (B.2 u hu) j L r E a hPos (sum_abs_upper_tail_le h1) h2⟩
  have hq : (upperRay s y u₀, q) ∈ 𝒮 := B'.2 _ o.1
  have h₀ := B.2 _ o.1
  obtain ⟨ty, -, hRel14⟩ := counting_point_properties D C hq
  have le : ∀ i, O.valuation (q.2 i) ≤ 1 := fun i => by have := valuation_le_one5 exists_growth_exponent o (curve_second_coordinate_bound D C B' i); exact this
  obtain ⟨t1, t2, htSpec⟩ := counting_criterion_coordinates C true hq
  rcases t with ⟨U, c₁⟩ | ⟨Z₀, w, c₁⟩
  · obtain ⟨hKappa, b, l1, hRoutingLower⟩ := monoElt
    obtain ⟨c', 𝒯, hWeightedBound, -⟩ := lw.2.1 g (.inl rfl)
    obtain ⟨_, -, lc⟩ := exists_limit_coords_cusp b1 exists_growth_exponent (hM g r M c' 𝒯 hWeightedBound) D C B
    have hZetaEq : q.2 I.ζ = Special2.seq2 M := (C.periodPoints2 _ hq).1.2.2.2.2.1
    have hValuationOne : O.valuation (Special2.seq2 M) = 1 := Siegel2.ValuationGaloisDescent.valuation_eq_one_of_root_of_unity _ (by positivity) (exp_pow_eq_one M0)
    have hPowProp : ∀ k : ℕ, isAlgebraicAlongCurve s y fun _ => Special2.seq2 M ^ k := fun k =>
      isIntegralAnalytic_pow (isIntegralAnalytic_congr (curve_second_coordinate_bound D C B I.ζ) fun u hu => (C.periodPoints2 _ (B.2 u hu)).1.2.2.2.2.1) k
    have hAuxProp : ∀ j a, BoundedWittIndex L a → isAlgebraicAlongCurve s y fun u => hom_isSaturated_mono L c₀ (principalSymmetricBlock j (β i u).1) a := fun j a h =>
      isIntegralAnalytic_congr (hStepFiberEstimate B j a 0 h (.inl rfl)) fun u _ => by rw [pow_zero, one_mul]
    have hInvProp : HasLocalProductExpansion M (ρ false γ)⁻¹ := map_inv (ρ false) γ ▸ C.st false γ⁻¹
    have hConjMem4 : HasLocalProductExpansion M (ρ true γ * κ * (ρ false γ)⁻¹) := local_product_expansion_mul l hA lw (local_product_expansion_mul l hA lw (C.st _ _) hKappa) hInvProp
    obtain ⟨k₁, hFirstPow⟩ := truncated_power_transform hA lw c₀ hInvProp hPos
    obtain ⟨k₂, hSecondPow⟩ := truncated_power_transform hA lw c₀ hKappa hPos
    obtain ⟨k₃, hThirdPow⟩ := truncated_power_transform hA lw c₀ (C.st true γ) hPos
    have back : act2 (ρ false γ)⁻¹.1 (principalSymmetricBlock false q.1) = principalSymmetricBlock false (β i u₀).1 := by
      have a1 := covariant_matrix_action_eq hUniformization8 hLProp C γ⁻¹ hq false
      have a2 := action_mul_apply hUniformization8 C γ⁻¹ γ h₀
      rw [inv_mul_cancel] at a2
      rw [← map_inv, ← a1]
      exact congrArg (principalSymmetricBlock false) ((congrArg Prod.fst a2).symm.trans (hUniformization8 _ _).1)
    have rel : ∀ x, BoundedWittIndex L x → O.valuation (hom_isSaturated_mono L c₀ (principalSymmetricBlock false q.1) x - Special2.seq2 M ^ (k₁ + k₂ + k₃) *
        hom_isSaturated_mono L c₀ (principalSymmetricBlock true q.1) ((ρ true γ * κ * (ρ false γ)⁻¹).1 *ᵥ x)) < 1 := fun x hx => by
      rw [hFirstPow _ (counting_criterion_coordinates C false hq).1 (counting_criterion_coordinates C false hq).2.1, back, Submonoid.coe_mul, Submonoid.coe_mul, ← mulVec_mulVec,
        ← mulVec_mulVec, pow_add, mul_assoc, show principalSymmetricBlock true q.1 = _ from covariant_matrix_action_eq hUniformization8 hLProp C γ h₀ true,
        ← hThirdPow _ (counting_criterion_coordinates C true h₀).1 (counting_criterion_coordinates C true h₀).2.1, pow_add, mul_assoc, ← mul_sub, map_mul, map_pow, hValuationOne, one_pow,
        one_mul]
      have ha := (bounded_index_mulVec_iff hA lw hInvProp).2 hx
      generalize ((ρ false γ)⁻¹).1 *ᵥ x = a at ha
      have t0 := (truncated_power_tendsto_cusp b1 l1 (lc _ _ l1).1 L a).sub
        ((truncated_power_tendsto_cusp b1 hRoutingLower (lc _ _ hRoutingLower).1 L (κ.1 *ᵥ a)).const_mul (Special2.seq2 M ^ k₂))
      rw [← hSecondPow _ l1.1 (lc _ _ l1).1, sub_self] at t0
      have := valuation_lt_one_of_tendsto_zero exists_growth_exponent o (isIntegralAnalytic_sub (hAuxProp false a ha) (mul36 (hPowProp k₂) (hAuxProp true _ ((bounded_index_mulVec_iff hA lw hKappa).2 ha)))) t0
      exact this
    rw [hZetaEq]
    refine ⟨?_, fun h => ⟨_, hConjMem4, ⟨_, rel⟩, h⟩⟩
    rintro ⟨γ', s', ⟨k', hPowSpec⟩, h⟩
    have h0 : Special2.seq2 M ^ (k₁ + k₂ + k₃) ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
    have hML : (M * L : ℂ) ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.2 M0.ne') (Nat.cast_ne_zero.2 hPos.ne')
    refine hDifference _ _ ⟨1, isCoprime_one_left, fun _ => rfl, ?_⟩ h
    rw [one_smul]
    refine (theta_congruence_up_to_sign g r M L c₀ lw.1 hOddPow _ t1 (Special2.seq2 M ^ k' / Special2.seq2 M ^ (k₁ + k₂ + k₃)) O _ _
      (valuation_eq_one_of_mul_eq_one6 (by have := valuation_le_one5 exists_growth_exponent o (isIntegralAnalytic_ratConst (M * L)); push_cast at this; exact this)
        (by have := valuation_le_one5 exists_growth_exponent o (isIntegralAnalytic_ratConst (M * L)⁻¹); push_cast at this; exact this) (mul_inv_cancel₀ hML))
      (by rw [map_div₀, map_pow, map_pow, hValuationOne]; simp)
      ⟨fun c => htSpec c ▸ (O.valuation_le_one_iff _).1 (le _), U, ty.1, fun c hc =>
        htSpec c ▸ valuation_eq_one_of_prod_unit (le _) (fun _ => le _) ty.2.2.1 hc⟩ (adjoint_projector_of_local hA lw hConjMem4 L) (adjoint_projector_of_local hA lw s' L) fun x hx => ?_).1
    have := O.valuation.map_sub_lt (hPowSpec x hx) (rel x hx)
    rwa [sub_sub_sub_cancel_left, ← mul_div_cancel₀ (Special2.seq2 M ^ k') h0, mul_assoc (Special2.seq2 M ^ (k₁ + k₂ + k₃)), ← mul_sub,
      map_mul, map_pow, hValuationOne,
      one_pow, one_mul] at this
  · obtain ⟨Q, -, hQ⟩ := D.div
    have hExpEq : (s : ℂ) * ex u₀ = q.2 I.z * MvPolynomial.aeval q.2 Q := hRel14 Q hQ
    have hExpNeZero : (s : ℂ) * ex u₀ ≠ 0 := counting_point_base_ne_zero C hq
    have z0 : q.2 I.z ≠ 0 := left_ne_zero_of_mul (hExpEq ▸ hExpNeZero)
    have hExpProp : isAlgebraicAlongCurve s y fun u => (s : ℂ) * ex u := iff_analytic_mem_closure.2 ⟨fun u _ => hDiffExp.analyticAt u, fun u _ => FrobeniusProjectiveFiltration.var_mem_rational_hull (upperRay s y u) none⟩
    have hLimExp : hasExpAsymptotic (fun u => (s : ℂ) * ex u) 1 := ⟨s, ofReal_ne_zero.2 P.pos.ne', tendsto_const_nhds.congr fun u => by
      rw [Rat.cast_one, one_mul, mul_div_cancel_right₀ _ (FrobeniusInputs.ex_ne_zero u)]⟩
    have wz : O.valuation (s * ex u₀) ≤ O.valuation (q.2 I.z) := by
      rw [hExpEq, map_mul]
      exact mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2
        (FrobeniusProjectiveFiltration.aeval_mem O (fun i => (O.valuation_le_one_iff _).1 (le i)) Q))
    have hValPos : 0 < O.valuation (s * ex u₀) := zero_lt_iff.2 ((map_ne_zero _).2 hExpNeZero)
    have g1 : O.valuation (s * ex u₀) ≠ 1 := (lt_of_le_of_lt wz hParam).ne
    have az := curve_second_coordinate_bound D C B I.z
    obtain ⟨s₀, s0, sz⟩ := exists_growth_exponent _ s y _ az ⟨u₀, o.1, z0⟩
    have hValuationRelation : IsRationalPower (O.valuation (s * ex u₀)) (O.valuation (q.2 I.z)) s₀ := section_growth_of_exp_asymptotic o hExpProp hLimExp az s0 sz
    have s1 : s₀ ≤ 1 := (o.2.2 _ _ _ _ hExpProp az hLimExp sz).1 wz
    have s2 : 0 < s₀ := not_le.1 fun h => absurd hParam (not_lt.2 (by
      simpa using (o.2.2 _ _ _ _ (Siegel2.uniformHeightOrSubspace.constant_one_admissible s y).1 az (Siegel2.uniformHeightOrSubspace.constant_one_admissible s y).2 sz).2 h))
    obtain ⟨e0, e1, e2⟩ := P.remaining_condition i
    obtain ⟨μ, hμ⟩ := FrobeniusInputs.exp_asymptotic_shift_integrality (w := 0) (T := remaining_condition i) sz fun u a => by
      rw [e2 u a, ← Int.cast_zero, Rat.cast_intCast, FrobeniusInputs.ex_intCast, one_mul]; rfl
    rw [add_zero] at hμ
    have hIndexLeY : remaining_condition i ≤ Y := by exact_mod_cast e1
    have hMuPos : 0 < μ := by
      have : (0 : ℚ) < μ := hμ ▸ mul_pos s2 (by exact_mod_cast e0)
      exact_mod_cast this
    have μ1 : μ ≤ remaining_condition i := by
      have : (μ : ℚ) ≤ remaining_condition i := hμ ▸ mul_le_of_le_one_left (by positivity) s1
      exact_mod_cast this
    have c2 := hCoprimeSmall 2 two_pos (by omega)
    have hCoprime : IsCoprime (-2 * μ) L := c2.neg_left.mul_left (hCoprimeSmall μ hMuPos (by omega))
    have hConjMap : ρ true (γ * R i * γ⁻¹) = ρ true γ * ρ true (R i) * (ρ true γ)⁻¹ := by rw [map_mul, map_mul, map_inv]
    obtain ⟨hWittLeft, hWittRight⟩ := Siegel2.uniformHeightOrSubspace.R.conj_unipotent_square_zero (ρ true γ) _ (P.wittVariables i true).1 (P.wittVariables i true).2
    rw [← hConjMap] at hWittLeft hWittRight
    have ord : ∀ a η, HasLinearLift L a → hom_isSaturated_mono L c₀ (principalSymmetricBlock true q.1) ((4 : ℤ) • a + (2 * L : ℤ) • toGeometricPoint3 η) ≠ 0 → ∃ σ : ℚ, ∀ (D : ℕ) (k : ℤ),
        (O.valuation (hom_isSaturated_mono L c₀ (principalSymmetricBlock true q.1) ((4 : ℤ) • a + (2 * L : ℤ) • toGeometricPoint3 η)) ^ D = O.valuation (q.2 I.z) ^ k ↔
          D * σ = k * s₀) ∧ (D * σ = k * s₀ → IsLevelCongruent L ((ρ true (γ * R i * γ⁻¹)).1 - 1) (-2 * μ) a D k) := fun a η ha h0 => by
      have hRelation := hStepFiberEstimate B' true _ _ (bounded_index_four_smul_add ha (2 * L) η) (.inr le_rfl)
      obtain ⟨σ, hSigmaSpec, hConjMem4⟩ := exists_growth_exponent _ s y _ hRelation ⟨u₀, o.1, mul_ne_zero (pow_ne_zero _ hExpNeZero) h0⟩
      have v : IsRationalPower (O.valuation (s * ex u₀)) (O.valuation (s * ex u₀) ^ e₀ r *
          O.valuation (hom_isSaturated_mono L c₀ (principalSymmetricBlock true q.1) ((4 : ℤ) • a + (2 * L : ℤ) • toGeometricPoint3 η))) σ := by
        rw [← map_pow, ← map_mul]; exact section_growth_of_exp_asymptotic o hExpProp hLimExp hRelation hSigmaSpec hConjMem4
      refine ⟨_, fun D k => ⟨pow_eq_iff_growth_rates hValPos g1 (section_growth_sub_of_pow_mul hValPos v) hValuationRelation D k, encoded_implication_of_asymptotic hA H lw (e := remaining_condition i)
        (τ := fun u => principalSymmetricBlock true (actFiber γ.1 (β i u)).1) (C.st true _) hWittLeft hPos (c2.mul_left (hCoprimeSmall M (by omega) (by omega)))
        (fun u hu => ⟨(counting_criterion_coordinates C true (B'.2 u hu)).1, (counting_criterion_coordinates C true (B'.2 u hu)).2.1, ?_⟩) hμ (exp_asymptotic_sub_of_scaled P.pos hConjMem4)⟩⟩
      have a1 := action_mul_apply hUniformization8 C γ (R i) (B.2 u hu)
      have a2 := action_mul_apply hUniformization8 C (γ * R i * γ⁻¹) γ (B.2 u hu)
      rw [inv_mul_cancel_right, a1] at a2
      refine Eq.trans ?_ (covariant_matrix_action_eq hUniformization8 hLProp C (γ * R i * γ⁻¹) (B'.2 u hu) true)
      rw [e2 u hu]
      exact congrArg (fun x : StepFiber (augmentedCoordinates g r) (Fin m) => principalSymmetricBlock true x.1) a2
    constructor
    · rintro ⟨N', s', h1, h2, h3, h4⟩
      have hRel14 := place_divides_of_form_divisible (A := s' • ((ρ true (γ * R i * γ⁻¹)).1 - 1) - (-2 * μ) • N') hPos c2 (fun a b => by
        generalize (ρ true (γ * R i * γ⁻¹)).1 - 1 = ν at hWittRight
        rw [show (s' • ν - (-2 * μ) • N')ᵀ * J (Fin (g + r)) ℤ + J (Fin (g + r)) ℤ * (s' • ν - (-2 * μ) • N') =
          s' • (νᵀ * J (Fin (g + r)) ℤ + J (Fin (g + r)) ℤ * ν) +
            (2 * μ) • (N'ᵀ * J (Fin (g + r)) ℤ + J (Fin (g + r)) ℤ * N') by
            simp only [transpose_sub, transpose_smul, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]; module,
          show νᵀ * J (Fin (g + r)) ℤ + J (Fin (g + r)) ℤ * ν = 0 from hWittRight, smul_zero, zero_add]
        exact (h2.1 a b).mul_left _) fun a ha => by
        obtain ⟨η, D', k', ⟨d0, d1⟩, d2⟩ := h4 a ha
        obtain ⟨σ, hσ⟩ := ord a η ha fun e => by
          rw [e, map_zero, zero_pow d0.ne'] at d1
          exact zpow_ne_zero k' ((map_ne_zero _).2 z0) d1.symm
        exact divides_form_of_two_implications d0 ((hσ D' k').2 ((hσ D' k').1.1 d1)) d2
      exact hDifference ((ρ true (γ * R i * γ⁻¹)).1 - 1) _ (packed_stages_trans (y := s' • ((ρ true (γ * R i * γ⁻¹)).1 - 1))
        (packed_stages_symm ⟨s', h1, by simp, GaloisActionOnDomainPoints.congr_iff_limMatrix_eq.2 rfl⟩) ⟨_, hCoprime, by simp, hRel14⟩) h3
    · refine fun h => ⟨(ρ true (γ * R i * γ⁻¹)).1 - 1, _, hCoprime, ⟨fun a b => ?_, fun j a => ?_⟩, h, fun a ha => ?_⟩
      · exact Dvd.intro 0 ((mul_zero _).trans (congrFun (congrFun hWittRight a) b).symm)
      · rw [sub_mulVec, one_mulVec, (C.intCast_mulVec_eq.grp _).2.2 true j, sub_self]; exact dvd_zero _
      · obtain ⟨η, hη⟩ := (MixedShimura2.ValuationGaloisDescent.truncated_block_and_nonvanishing H hPos.ne' t1 t2).2 ((4 : ℤ) • a)
        obtain ⟨σ, hσ⟩ := ord a η ha hη
        have e : ((σ / s₀).den : ℚ) * σ = (σ / s₀).num * s₀ := by
          rw [← Rat.den_mul_eq_num, mul_assoc, div_mul_cancel₀ _ s2.ne']
        exact ⟨η, _, _, ⟨(σ / s₀).pos, (hσ _ _).1.2 e⟩, (hσ _ _).2 e⟩
end MixedShimura2.Special2.OrbitCountingAndSpecialization
