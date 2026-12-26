/- Reading edition
Represents scaled fourth powers of theta fibre determinants by bounded bihomogeneous
systems and establishes a separation bound at suitable levels.
-/

import P.Periods.E.ExplicitLevelEightBounds
import P.AdditionalResults.B.BihomogeneousFourierSystemsAndPoleBounds
import P.Periods.F.FourierIntegralityOfThetaDeterminants
import P.AdditionalResults.E.ExpandedCoreFourImportBundlePart2

namespace PeriodLatticeRealization

open Transcendence.K Matrix Complex ArithmeticCore.AbelianHeights2 ArithmeticCore.AbelianHeights2.FaltingsHeightBounds HeightConstants

open private finite_card_le_transformations norm_iteratedJump_eq_theta norm_thetaConstant_eq_theta norm_iteratedJump_inl_eq hasDerivAt_of_root_of_unity_mul from P.Periods.B.BihomogeneousThetaSystemConstruction

variable {g M : ℕ}

private theorem exists_theta_fibre_det_system (hL : reductionConstant g ≤ M) (h₄ : 4 ∣ M) {O : Subring ℂ}
    (hO : ∀ z : ℂ, z ^ (4 * M ^ 2) = 1 → z ∈ O) (f : Option (Fin g) → LayeredIndex (Fin g) M) {P₀ : ThetaEvaluationPoint g} (h₀ : CellAssignment P₀.1) :
    ∃ (S : Type) (_ : Fintype S) (X : ScalarBihomogeneousSystem (Sym2 (Fin g) ⊕ Fin g) (LayeredIndex (Fin g) M) (LayeredIndex (Fin g) M) (LayeredIndex (Fin g) 2) S
      8 (4 * (g + 1))), X.Sized2 (combinedDimensionLevelBound g M) ∧ X.Over O ∧ ∃ s : S, ∀ P : ThetaEvaluationPoint g, CellAssignment P.1 → ∃ ξ ∈ X.domain,
        X.base s ξ = thetaConstant M P.1 ∧ X.fibre s ξ = thetaSeries M P.1 P.2 ∧
          X.form s ξ = (M ^ (8 * (g + 1)) : ℕ) * thetaFibreDeterminant M f P ^ 4 := by
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold reductionConstant; positivity) hL).ne'
  have h₂ : Even M := even_iff_two_dvd.2 ((show 2 ∣ 4 by norm_num).trans h₄)
  obtain ⟨fin, card⟩ := finite_card_le_transformations (g := g) hM ThetaTransformation2.IsBiTotal
  let := Fintype.ofFinite {s : ThetaTransformation2 g M // s.IsBiTotal}
  obtain ⟨χ, hχ, ne⟩ := exists_nonvanishing_quarter_cover theta_first_jet_translation_law exists_nonzero_theta_level_two hM h₄ h₀
  obtain ⟨o, o₁, o₂⟩ := ThetaTransformation2.exists_identity_change (g := g) (M := M)
  obtain ⟨hNe, hR⟩ := uniform_lower_bound_of_reduced g
  have hC := norm_thetaJetEntry_le g hM (mul_ne_zero two_ne_zero hNe)
  generalize hn : M ^ (8 * (g + 1)) = n
  let W (s : ThetaTransformation2 g M) (P : ThetaEvaluationPoint g) : ℂ :=
    (of fun i t : Option (Fin g) => s.transformedJetRow P (.inr (f i)) (.inl (t.elim (.inl true) .inr))).det
  have c₁ : Fintype.card (Sym2 (Fin g) ⊕ Fin g) ≤ (g + 2) ^ 2 := by
    have := Fintype.card_le_of_surjective _ (Sym2.mk_surjective (α := Fin g))
    rw [Fintype.card_prod, Fintype.card_fin] at this
    rw [Fintype.card_sum, Fintype.card_fin]
    nlinarith
  have c₂ : Fintype.card (LayeredIndex (Fin g) M) = M ^ (2 * g) := by simp [two_mul, pow_add]
  have c₃ : M ^ (2 * g) ≤ M ^ (2 * g * (g + 1)) := Nat.pow_le_pow_right hM.bot_lt (by nlinarith)
  have ex : ∀ s : ThetaTransformation2 g M, HasBoundedFourierExpansion {ξ | CellAssignment (thetaPointOfCoords M ξ).1} (combinedDimensionLevelBound g M) fun ξ =>
      fourierMonomial (thetaCoordinateShiftExponent g M) ξ ^ (4 * (g + 1)) * (n * W s (thetaPointOfCoords M ξ) ^ 4) := fun s => by
    have k := s.hasBoundedFourierExpansion_det_pow_four hM (fun i => .inr (f i)) fun t => .inl (t.elim (.inl true) .inr)
    simp only [Sum.isRight_inr, Finset.filter_true, Finset.card_univ, Fintype.card_option, Fintype.card_fin, hn] at k
    refine k.mono (le_trans ?_ (show 4 * ((g + 2) * (M ^ 2 + M + 2 + 2 * g + (g + 2) ^ 2) + (g + 1).factorial) ≤ _ by
      unfold combinedDimensionLevelBound; omega))
    nlinarith [Nat.mul_le_mul_left (g + 1) c₁]
  have up : ∀ (s : ThetaTransformation2 g M) ξ, ThetaPointLowerBound M (2 * factorialPowerBound g) (thetaPointOfCoords M ξ) →
      (∀ r t, ‖s.transformedJetRow (thetaPointOfCoords M ξ) r t‖ ≤ combinedDimensionLevelBound g M) ∧
        ‖n * W s (thetaPointOfCoords M ξ) ^ 4‖ ≤ combinedDimensionLevelBound g M := fun s ξ hξ => by
    have k := fun r t => (norm_iteratedJump_eq_theta hM s _ r t).trans_le (hC _ (ThetaPointLowerBound.isSiegel_of_lowerBound (mul_ne_zero two_ne_zero hNe) hξ) hξ _ _)
    have le : n * ((g + 1).factorial * (3 ^ ((g + 4) * (2 * factorialPowerBound g)) * 4 ^ g) ^ (g + 1)) ^ 4 ≤ combinedDimensionLevelBound g M := by
      rw [← hn]
      exact Nat.le_add_left _ _
    generalize 3 ^ ((g + 4) * (2 * factorialPowerBound g)) * 4 ^ g = C at k le
    refine ⟨fun r t => (k r t).trans (Nat.cast_le.2 (le_trans ?_ le)), le_trans ?_ (Nat.cast_le.2 le)⟩
    · exact (((Nat.le_self_pow g.succ_ne_zero C).trans (Nat.le_mul_of_pos_left _ (g + 1).factorial_pos)).trans
        (Nat.le_self_pow four_ne_zero _)).trans (Nat.le_mul_of_pos_left _ (hn ▸ pow_pos hM.bot_lt _))
    · rw [norm_mul, norm_pow, Complex.norm_natCast]
      push_cast
      gcongr
      exact (det_le (abv := NormedField.toAbsoluteValue ℂ) fun i j => k _ _).trans_eq (by simp)
  have both : ∀ {s t : ThetaTransformation2 g M} {P Q Z}, s.AffineCompatible P Q → t.AffineCompatible P Z → ∃ c d : ℂ, c ≠ 0 ∧ d ≠ 0 ∧
      (fun a => s.transformedJetRow Q (.inl a) (.inl (.inl false))) = c • (fun a => t.transformedJetRow Z (.inl a) (.inl (.inl false))) ∧
      (fun b => s.transformedJetRow Q (.inr b) (.inl (.inl true))) = d • (fun b => t.transformedJetRow Z (.inr b) (.inl (.inl true))) ∧
      n * W s Q ^ 4 = c ^ 8 * d ^ (4 * (g + 1)) * (n * W t Z ^ 4) := by
    rintro s t P Q Z ⟨c, d, hc, hd, h₁⟩ ⟨c', d', hc', hd', h₃⟩
    refine ⟨c' / c, d' / d, div_ne_zero hc' hc, div_ne_zero hd' hd, funext fun a => ?_, funext fun b => ?_, ?_⟩
    · have e : c * _ = c' * _ := (h₁.value2 (.inl a) false).symm.trans (h₃.value2 (.inl a) false)
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← e, mul_div_cancel_left₀ _ hc]
    · have e : d * _ = d' * _ := (h₁.value2 (.inr b) true).symm.trans (h₃.value2 (.inr b) true)
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← e, mul_div_cancel_left₀ _ hd]
    · rw [mul_left_comm, div_pow, div_pow, div_mul_div_comm, div_mul_eq_mul_div, ← h₃.stableLead f, h₁.stableLead f,
        mul_div_cancel_left₀ _ (mul_ne_zero (pow_ne_zero _ hc) (pow_ne_zero _ hd))]
  let X : ScalarBihomogeneousSystem (Sym2 (Fin g) ⊕ Fin g) (LayeredIndex (Fin g) M) (LayeredIndex (Fin g) M) (LayeredIndex (Fin g) 2)
      {s : ThetaTransformation2 g M // s.IsBiTotal} 8 (4 * (g + 1)) :=
    { domain := {ξ | CellAssignment (thetaPointOfCoords M ξ).1}
      reduced := {ξ | IsReducedThetaPoint M (thetaPointOfCoords M ξ)}
      base := fun s ξ a => s.1.transformedJetRow (thetaPointOfCoords M ξ) (.inl a) (.inl (.inl false))
      fibre := fun s ξ b => s.1.transformedJetRow (thetaPointOfCoords M ξ) (.inr b) (.inl (.inl true))
      form := fun s ξ => n * W s.1 (thetaPointOfCoords M ξ) ^ 4
      denominator := thetaCoordinateShiftExponent g M
      map19 := χ
      isOpen := isOpen_posDef_coords
      isPreconnected := isPreconnected_posDef_coords
      hSiegel4 := fun ξ hξ => (IsReducedThetaPoint.reduced hξ).siegelProof
      hPeriodShift := fun ξ hξ t ht => posDef_add_upper_half hξ ht
      leftFourier := fun s a => ⟨_, by simpa using s.1.hasBoundedFourierExpansion_inl_entry hM (.inl a) false⟩
      rightFourier := fun s b => ⟨_, by simpa using s.1.hasBoundedFourierExpansion_inl_entry hM (.inr b) true⟩
      hasBoundedFourierExpansion_frame := fun s => ⟨_, ex s.1⟩
      conjugate := fun s s' ξ hξ => by
        obtain ⟨P, h₁, h₃⟩ := s.2.2 _ hξ
        obtain ⟨Q, k₁, k₃⟩ := s'.2.1 P h₁
        obtain ⟨compositeMap, rfl⟩ := exists_theta_coords_of_is_symm hM k₁.1
        exact ⟨compositeMap, k₁, both h₃ k₃⟩
      reduce := fun s ξ hξ => by
        obtain ⟨P, h₁, h₃⟩ := s.2.2 _ hξ
        obtain ⟨t, Q, k₁, k₂, k₃⟩ := exists_reduced_theta_point hM h₂ h₁
        obtain ⟨compositeMap, rfl⟩ := exists_theta_coords_of_is_symm hM k₂.reduced.symm
        exact ⟨⟨t, k₁⟩, compositeMap, k₂, both h₃ k₃⟩
      upper := ⟨M ^ 2 * (4 * g + 8) * factorialPowerBound g, combinedDimensionLevelBound g M,
        {ξ | ThetaPointLowerBound M (2 * factorialPowerBound g) (thetaPointOfCoords M ξ)}, fun ξ hξ => (hR M hM _ hξ).double_radius hNe,
        fun ξ hξ => ThetaPointLowerBound.isSiegel_of_lowerBound (mul_ne_zero two_ne_zero hNe) hξ, fun ξ hξ B hB t ht => (hR M hM _ hξ).shift hNe hB ht,
        fun s ξ hξ => ⟨fun _ => (up s.1 ξ hξ).1 _ _, fun _ => (up s.1 ξ hξ).1 _ _, (up s.1 ξ hξ).2⟩⟩
      lower := fun s ξ hξ => by
        obtain ⟨a, ha⟩ := (IsReducedThetaPoint.reduced hξ).exists_char_theta_norm_ge_half hL
        obtain ⟨b, hb⟩ := IsReducedThetaPoint.exists_char_theta_norm_ge_half hξ hL
        obtain ⟨a, rfl⟩ := s.1.leftSurj a
        obtain ⟨b, rfl⟩ := s.1.rightSurj b
        exact ⟨⟨a, ha.trans_eq (norm_iteratedJump_inl_eq hM _ (IsReducedThetaPoint.reduced hξ).siegelProof a).symm⟩, b,
          hb.trans_eq (norm_iteratedJump_eq_theta hM s.1 (thetaPointOfCoords M ξ) (.inr b) (.inl (.inl true))).symm⟩
      compact := fun δ hδ => by
        obtain ⟨t, ht⟩ : ∃ t : ℝ, t = Real.pi / (32 * (g + 1).factorial) := ⟨_, rfl⟩
        have t0 : 0 < t := by rw [ht]; positivity
        obtain ⟨K, k₁, k₂, k₃⟩ := exists_compact_of_imaginaryTrace_le (g := g) hM
          (12 ^ (2 * (g + 1).factorial * g) / δ / t)
        refine ⟨_, is_compact_theta_point_preimage hM k₁, fun ξ hξ => k₂ _ hξ, fun s ξ hξ h => k₃ _ hξ ?_⟩
        obtain ⟨c, hc⟩ := s.1.rowSupportSize χ hχ (scaledShiftPoint 4 (1, 0)) ⟨_, sub_zero _⟩
        have e := (h c).trans ((norm_iteratedJump_inl_eq hM _ (IsReducedThetaPoint.reduced hξ).siegelProof _).trans_le
          ((IsReducedThetaPoint.reduced hξ).theta_norm_le_of_quarter_class hc))
        rw [← ht, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀' (Real.exp_pos _), ← le_div_iff₀ hδ] at e
        rw [le_div_iff₀' t0]
        linarith [Real.add_one_le_exp (t * imaginaryTrace2 (thetaPointOfCoords M ξ).1)]
      nonempty4 := by
        obtain ⟨ξ, rfl⟩ := exists_theta_coords_of_is_symm hM h₀.1
        refine ⟨⟨o, o₁⟩, ξ, h₀, fun c => ?_⟩
        rw [o₂, ← norm_ne_zero_iff]
        exact (norm_thetaConstant_eq_theta hM h₀ _).trans_ne (norm_ne_zero_iff.2 (ne c))
      phaseBound := fun s ξ hξ c d v hc hd => by
        have h4 : 4 * M ^ 2 ≠ 0 := by positivity
        simp only [theta_point_of_coords_add_smul] at hc hd
        refine coords_eq_zero_of_theta_point_zero hM ((IsReducedThetaPoint.reduced hξ).eq_zero_of_proportional_derivatives hL
          (theta_point_period_is_symm v) (c := c) (d := d) (fun b => ?_) fun b => ?_)
        · obtain ⟨a, rfl⟩ := s.1.leftSurj b
          exact hasDerivAt_of_root_of_unity_mul h4 (s.1.hPhasePow (.inl a)) (hc a)
        · obtain ⟨a, rfl⟩ := s.1.rightSurj b
          exact hasDerivAt_of_root_of_unity_mul h4 (s.1.hPhasePow (.inr a)) (hd a) }
  have two : (g + 2) ^ 2 + 2 * g ≤ combinedDimensionLevelBound g M := le_trans (by nlinarith [Nat.zero_le (M ^ 2 + M)])
    (show 4 * ((g + 2) * (M ^ 2 + M + 2 + 2 * g + (g + 2) ^ 2)) ≤ _ by unfold combinedDimensionLevelBound; omega)
  have sized : X.Sized2 (combinedDimensionLevelBound g M) :=
    { card := ⟨by omega, by unfold combinedDimensionLevelBound; omega, by unfold combinedDimensionLevelBound; omega, by
        rw [← Nat.card_eq_fintype_card, combinedDimensionLevelBound]; omega⟩
      degree := le_trans (b := g * M ^ 2) (by simp [X, thetaCoordinateShiftExponent, Finsupp.degree_eq_sum])
        (by unfold combinedDimensionLevelBound; omega)
      base := fun s a => by simpa using (s.1.hasBoundedFourierExpansion_inl_entry hM (.inl a) false).mono (B := combinedDimensionLevelBound g M) (by omega)
      fibre := fun s b => by simpa using (s.1.hasBoundedFourierExpansion_inl_entry hM (.inr b) true).mono (B := combinedDimensionLevelBound g M) (by omega)
      form := fun s => ex s.1
      upper := fun ξ hξ B hB t ht => by
        have k := (hR M hM _ hξ).shift hNe (le_trans (by unfold combinedDimensionLevelBound; omega) hB) ht
        exact ⟨ThetaPointLowerBound.isSiegel_of_lowerBound (mul_ne_zero two_ne_zero hNe) k, fun s =>
          ⟨fun _ => (up s.1 _ k).1 _ _, fun _ => (up s.1 _ k).1 _ _, (up s.1 _ k).2⟩⟩ }
  have inside : X.Over O :=
    { base := fun s a => by simpa using s.1.scaled_entry_mem_fourierFunctions hO (.inl a) false
      fibre := fun s b => by simpa using s.1.scaled_entry_mem_fourierFunctions hO (.inr b) true
      form := fun s => by
        have k := s.1.det_pow_mem_fourierFunctions hO (fun i => .inr (f i)) fun t => .inl (t.elim (.inl true) .inr)
        simp only [Sum.isRight_inr, Finset.filter_true, Finset.card_univ, Fintype.card_option, Fintype.card_fin,
          hn] at k
        exact k }
  refine ⟨_, _, X, sized, inside, ⟨o, o₁⟩, fun P hP => ?_⟩
  obtain ⟨ξ, rfl⟩ := exists_theta_coords_of_is_symm hM hP.1
  refine ⟨ξ, hP, ?_, ?_, ?_⟩ <;> simp only [X, W, o₂] <;> rfl

private theorem differentiable_theta_series2 {Ω : Matrix (Fin g) (Fin g) ℂ} (h : CellAssignment Ω) (b : LayeredIndex (Fin g) M) :
    Differentiable ℂ fun z => thetaSeries M Ω z b := by
  obtain ⟨f, f₁, f₂⟩ := h.holomorphic.translateWitt h (point2 b)
  obtain ⟨P, hP⟩ := h.exists_differential_equiv_rat
  have e : (fun z => thetaSeries M Ω z b) = fun z => thetaCharacteristicPhase b * f z := by
    funext z
    obtain ⟨a, rfl⟩ := P.surjective z
    have e := congrFun (right_jet_eq_weighted_theta_sum (P := (Ω, remaining_condition Ω a)) h b) (.inl (.inl true))
    simp only [thetaJetEntry, combinedThetaValue, Sum.isRight_inr, ite_true, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, weightedThetaSeries4,
      thetaJetWeight, one_mul] at e
    have e' := (translate_theta_char_eq_tsum h.1 (point2 b) a).symm.trans (f₂ a)
    rw [ofReal_one, one_mul] at e'
    rw [hP, e, mul_left_cancel₀ (ex_ne_zero2 _) e']
  rw [e]
  exact f₁.const_mul _

private theorem wronskian_eq_div_two_pi_i {τ : Matrix (Fin g) (Fin g) ℂ} (h : sourceSiegel τ) (z : Fin g → ℂ)
    (f : Option (Fin g) → ThetaCharacteristic g M) :
    thetaFibreDeterminant M f (τ, z) = thetaWronskianDet M τ z f / (2 * Real.pi * Complex.I) ^ g := by
  have e := det_mul_row (fun t : Option (Fin g) => t.elim (1 : ℂ) fun _ => (2 * Real.pi * Complex.I)⁻¹)
    (of fun s t : Option (Fin g) => t.elim (thetaSeries M τ z (f s)) fun j =>
      fderiv ℂ (fun w => thetaSeries M τ w (f s)) z (Pi.single j 1))
  rw [Fintype.prod_option] at e
  simp only [Option.elim_none, Option.elim_some, one_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at e
  rw [div_eq_inv_mul, ← inv_pow, thetaWronskianDet, ← e, thetaFibreDeterminant]
  congr 1
  ext s t
  cases t with
  | none => simp [thetaJetEntry, combinedThetaValue]
  | some j =>
    have d := ((differentiable_theta_series2 h (f s)) z).hasFDerivAt.hasLineDerivAt (Pi.single j 1)
    simp only [HasLineDerivAt, ← Pi.single_smul, smul_eq_mul, mul_one] at d
    simp only [of_apply, Option.elim_some, thetaJetEntry, combinedThetaValue, Sum.elim_inr, d.deriv, div_eq_inv_mul]

theorem theta_separation_factorial_bound :
    JacobianIntegralityLevel thetaLevelBound separationFactorialBound := by
  intro g
  refine ⟨by unfold thetaLevelBound reductionConstant; positivity, fun M hM hd => ⟨Nat.factorial_pos _, fun f => ?_⟩⟩
  have le : 4 * reductionConstant g ≤ M := Nat.le_of_dvd hM hd
  have h4 : 4 * M ^ 2 ≠ 0 := by positivity
  have hζ := Complex.isPrimitiveRoot_exp _ h4
  generalize exp (2 * Real.pi * I / (4 * M ^ 2 : ℕ)) = ζ at hζ
  have key : IsBoundedIntegralRelation (levelEightDegreeBound g M) (algebraic_dependence_degree (thetaSystemBound g M) * (4 * M ^ 2) * 4 ^ g * 4)
      {d : ThetaEvaluationPoint g × ℂˣ × ℂˣ | sourceSiegel d.1.1}
      (fun d => Sum.elim (fun c => (d.2.1 : ℂ) * thetaConstant M d.1.1 c)
        fun c => (d.2.2 : ℂ) * thetaSeries M d.1.1 d.1.2 c)
      fun d => d.2.1 ^ 2 * d.2.2 ^ (g + 1) * thetaFibreDeterminant M f d.1 := by
    rcases Set.eq_empty_or_nonempty {P : ThetaEvaluationPoint g | sourceSiegel P.1} with e | ⟨P₀, h₀⟩
    · refine ⟨1, 1, one_ne_zero, Nat.succ_le_of_lt ?_, by simp, by simp,
        fun P hP => absurd hP (Set.eq_empty_iff_forall_notMem.1 e P.1)⟩
      unfold levelEightDegreeBound dependenceHeightBound
      positivity
    have := NeZero.mk h4
    obtain ⟨S, _, X, hA, hO, s, hX⟩ := exists_theta_fibre_det_system (by omega) ((dvd_mul_right _ _).trans hd)
      (O := (Algebra.adjoin ℤ {ζ}).toSubring) (fun z hz => by
        obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
        exact pow_mem (Algebra.self_mem_adjoin_singleton ℤ ζ) i) f h₀
    refine IsBoundedIntegralRelation.of_nat_mul_pow (pow_ne_zero _ hM.ne') four_ne_zero ((X.bounded_relation_of_cyclotomic_coefficients hA h4 hζ.pow_eq_one hO (by omega)
      (by omega) (e := 4 ^ g) (by positivity) ?_ s).transfer MvPolynomial.X fun ⟨P, c, d⟩ hP => ?_)
    · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← mul_pow, Nat.reduceMul]
      omega
    · obtain ⟨ξ, hξ, e₁, e₂, e₃⟩ := hX P hP
      refine ⟨(ξ, c, d), hξ, ?_, fun r => by simp only [e₁, e₂, MvPolynomial.aeval_X]⟩
      simp only [e₃]
      ring
  obtain ⟨q, h₁, h₂, h₃⟩ := key.exists_monic_bounded_denominators
  refine ⟨q, h₁, h₂, fun τ z s t hτ => ?_⟩
  rw [← wronskian_eq_div_two_pi_i hτ]
  exact h₃ ((τ, z), s, t) hτ

end PeriodLatticeRealization
