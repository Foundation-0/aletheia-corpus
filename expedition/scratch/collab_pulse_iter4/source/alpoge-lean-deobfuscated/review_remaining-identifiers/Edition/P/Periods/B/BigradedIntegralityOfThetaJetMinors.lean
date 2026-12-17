/- Reading edition
Uses a fourth-power transformation law and a prescribed count of right rows to establish
bigraded integrality of theta jet determinants.
-/

import P.AdditionalResults.I.IntegralityOfScaledFourierForms
import P.Periods.R.ReductionOfThetaEvaluationPoints
import P.Periods.T.ThetaJetDeterminantTransformationLaws
import P.Periods.Q.QuadraticRemaindersAndCompactBounds
import P.Periods.T.ThetaJetBoundsAndDerivativeRigidity
import P.Periods.B.BoundedFourierExpansionThetaMinors
import P.Periods.E.ExplicitThetaReductionParameters

namespace PeriodLatticeRealization

open Transcendence.K Matrix Complex ArithmeticCore.AbelianHeights2 HeightConstants

variable {g M : ℕ}

private theorem finite2 (hM : M ≠ 0) : Finite (ThetaTransformation2 g M) := by
  have h : 0 < 4 * M ^ 2 := by positivity
  refine Finite.of_injective (β := (LayeredIndex (Fin g) M → LayeredIndex (Fin g) M) × (LayeredIndex (Fin g) M → LayeredIndex (Fin g) M) ×
    (ThetaRowIndex g M → Polynomial.nthRootsFinset (4 * M ^ 2) (1 : ℂ))) (fun s => (s.left, s.right,
      fun b => ⟨s.phase b, (Polynomial.mem_nthRootsFinset h 1).2 (s.hPhasePow b)⟩)) fun s t e => ?_
  exact ThetaTransformation2.ext (congrArg (·.1) e) (congrArg (·.2.1) e)
    (funext fun b => congrArg Subtype.val (congrFun (congrArg (·.2.2) e) b))

private theorem norm_entry_eq (hM : M ≠ 0) (s : ThetaTransformation2 g M) (P : ThetaEvaluationPoint g) (r : ThetaRowIndex g M)
    (t : ThetaColumnIndex g) : ‖s.transformedJetRow P r t‖ = ‖thetaJetEntry M P (r.map s.left s.right) t‖ := by
  rw [ThetaTransformation2.transformedJetRow, Pi.smul_apply, norm_smul, norm_eq_one_of_pow_eq_one (s.hPhasePow r) (by positivity),
    one_mul]

private theorem norm_thetaConstant_eq_norm_theta (hM : M ≠ 0) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : CellAssignment Ω) (b : LayeredIndex (Fin g) M) :
    ‖thetaConstant M Ω b‖ = ‖thetaChar Ω (point2 b)‖ := by
  rw [theta_constant_eq_phase_mul_char h.1, norm_mul, norm_eq_one_of_pow_eq_one (theta_phase_pow_eq_one2 b) (by positivity),
    one_mul]

private theorem norm_entry_eq_norm_theta (hM : M ≠ 0) (s : ThetaTransformation2 g M) {P : ThetaEvaluationPoint g} (h : CellAssignment P.1)
    (a : LayeredIndex (Fin g) M) : ‖s.transformedJetRow P (.inl a) (.inl (.inl false))‖ = ‖thetaChar P.1 (point2 (s.left a))‖ :=
  (norm_entry_eq hM s P (.inl a) (.inl (.inl false))).trans (norm_thetaConstant_eq_norm_theta hM h (s.left a))

private theorem hasDerivAt_of_root_of_unity_mul {F : ℂ → ℂ} {η c x : ℂ} {n : ℕ} (hn : n ≠ 0) (hη : η ^ n = 1)
    (h : HasDerivAt (fun t => η * F t) (c * (η * x)) 0) : HasDerivAt F (c * x) 0 := by
  have h0 : η ≠ 0 := fun e => by simp [e, hn] at hη
  simpa only [mul_left_comm c, inv_mul_cancel_left₀ h0] using h.const_mul η⁻¹

theorem theta_jet_det_bigraded_integral (hL : reductionConstant g ≤ M) (h₄ : 4 ∣ M) {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : ι → ThetaRowIndex g M) (u : ι → ThetaColumnIndex g) {k m : ℕ} (hk : k ≠ 0) (hm : m ≠ 0)
    (hf : (Finset.univ.filter fun i => (f i).isRight).card = m)
    (law : ∀ (s : ThetaTransformation2 g M) c d P Q, s.HasTriangularJetRelation c d P Q →
      (of fun i j => thetaJetEntry M P (f i) (u j)).det ^ 4 =
        c ^ (4 * k) * d ^ (4 * m) * (of fun i j => s.transformedJetRow Q (f i) (u j)).det ^ 4) :
    IsBigradedIntegral M k m fun P => (of fun i j => thetaJetEntry M P (f i) (u j)).det := by
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold reductionConstant; positivity) hL).ne'
  have h₂ : Even M := even_iff_two_dvd.2 ((show 2 ∣ 4 by norm_num).trans h₄)
  have := finite2 (g := g) hM
  have := Fintype.ofFinite {s : ThetaTransformation2 g M // s.IsBiTotal}
  rcases Set.eq_empty_or_nonempty {P : ThetaEvaluationPoint g | sourceSiegel P.1} with e | ⟨P₀, h₀⟩
  · exact ⟨1, Polynomial.monic_one, fun P hP => absurd hP (Set.eq_empty_iff_forall_notMem.1 e P.1)⟩
  obtain ⟨χ, hχ, ne⟩ := exists_nonvanishing_quarter_cover theta_first_jet_translation_law exists_nonzero_theta_level_two hM h₄ h₀
  obtain ⟨o, o₁, o₂⟩ := ThetaTransformation2.exists_identity_change (g := g) (M := M)
  obtain ⟨R, hRNeZero, hR⟩ := exists_uniform_remainder_bound g
  have hC := norm_thetaJetEntry_le g hM (mul_ne_zero two_ne_zero hRNeZero)
  generalize ((3 ^ ((g + 4) * (2 * R)) * 4 ^ g : ℕ) : ℝ) = C at hC
  obtain ⟨n, hn⟩ : ∃ n, n = M ^ (8 * Fintype.card ι) := ⟨_, rfl⟩
  have both : ∀ {s t : ThetaTransformation2 g M} {P Q Z}, s.AffineCompatible P Q → t.AffineCompatible P Z → ∃ c d : ℂ, c ≠ 0 ∧ d ≠ 0 ∧
      (fun a => s.transformedJetRow Q (.inl a) (.inl (.inl false))) = c • (fun a => t.transformedJetRow Z (.inl a) (.inl (.inl false))) ∧
      (fun b => s.transformedJetRow Q (.inr b) (.inl (.inl true))) = d • (fun b => t.transformedJetRow Z (.inr b) (.inl (.inl true))) ∧
      n * (of fun i j => s.transformedJetRow Q (f i) (u j)).det ^ 4 =
        c ^ (4 * k) * d ^ (4 * m) * (n * (of fun i j => t.transformedJetRow Z (f i) (u j)).det ^ 4) := by
    rintro s t P Q Z ⟨c, d, hc, hd, h₁⟩ ⟨c', d', hc', hd', h₃⟩
    refine ⟨c' / c, d' / d, div_ne_zero hc' hc, div_ne_zero hd' hd, funext fun a => ?_, funext fun b => ?_, ?_⟩
    · have e : c * _ = c' * _ := (h₁.value2 (.inl a) false).symm.trans (h₃.value2 (.inl a) false)
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← e, mul_div_cancel_left₀ _ hc]
    · have e : d * _ = d' * _ := (h₁.value2 (.inr b) true).symm.trans (h₃.value2 (.inr b) true)
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← e, mul_div_cancel_left₀ _ hd]
    · rw [mul_left_comm, div_pow, div_pow, div_mul_div_comm, div_mul_eq_mul_div, ← law _ _ _ _ _ h₃, law _ _ _ _ _ h₁,
        mul_div_cancel_left₀ _ (mul_ne_zero (pow_ne_zero _ hc) (pow_ne_zero _ hd))]
  let X : ScalarBihomogeneousSystem (Sym2 (Fin g) ⊕ Fin g) (LayeredIndex (Fin g) M) (LayeredIndex (Fin g) M) (LayeredIndex (Fin g) 2)
      {s : ThetaTransformation2 g M // s.IsBiTotal} (4 * k) (4 * m) :=
    { domain := {ξ | CellAssignment (thetaPointOfCoords M ξ).1}
      reduced := {ξ | IsReducedThetaPoint M (thetaPointOfCoords M ξ)}
      base := fun s ξ a => s.1.transformedJetRow (thetaPointOfCoords M ξ) (.inl a) (.inl (.inl false))
      fibre := fun s ξ b => s.1.transformedJetRow (thetaPointOfCoords M ξ) (.inr b) (.inl (.inl true))
      form := fun s ξ => n * (of fun i j => s.1.transformedJetRow (thetaPointOfCoords M ξ) (f i) (u j)).det ^ 4
      denominator := thetaCoordinateShiftExponent g M
      map19 := χ
      isOpen := isOpen_posDef_coords
      isPreconnected := isPreconnected_posDef_coords
      hSiegel4 := fun ξ hξ => (IsReducedThetaPoint.reduced hξ).siegelProof
      hPeriodShift := fun ξ hξ t ht => posDef_add_upper_half hξ ht
      leftFourier := fun s a => ⟨_, by simpa using s.1.hasBoundedFourierExpansion_inl_entry hM (.inl a) false⟩
      rightFourier := fun s b => ⟨_, by simpa using s.1.hasBoundedFourierExpansion_inl_entry hM (.inr b) true⟩
      hasBoundedFourierExpansion_frame := fun s => ⟨_, hf ▸ hn ▸ s.1.hasBoundedFourierExpansion_det_pow_four hM f u⟩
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
      upper := by
        refine ⟨M ^ 2 * (4 * g + 8) * R, max C (n * ((Fintype.card ι).factorial • C ^ Fintype.card ι) ^ 4),
          {ξ | ThetaPointLowerBound M (2 * R) (thetaPointOfCoords M ξ)}, fun ξ hξ => (hR M hM _ hξ).double_radius hRNeZero,
          fun ξ hξ => ThetaPointLowerBound.isSiegel_of_lowerBound (mul_ne_zero two_ne_zero hRNeZero) hξ,
          fun ξ hξ B hB t ht => (hR M hM _ hξ).shift hRNeZero hB ht, fun s ξ hξ => ?_⟩
        have k : ∀ r t, ‖s.1.transformedJetRow (thetaPointOfCoords M ξ) r t‖ ≤ C := fun r t =>
          (norm_entry_eq hM _ _ r t).trans_le (hC _ (ThetaPointLowerBound.isSiegel_of_lowerBound (mul_ne_zero two_ne_zero hRNeZero) hξ) hξ _ _)
        refine ⟨fun a => le_max_of_le_left (k _ _), fun b => le_max_of_le_left (k _ _), le_max_of_le_right ?_⟩
        rw [norm_mul, norm_pow, Complex.norm_natCast]
        gcongr
        exact det_le (abv := NormedField.toAbsoluteValue ℂ) fun i j => k _ _
      lower := fun s ξ hξ => by
        obtain ⟨a, ha⟩ := (IsReducedThetaPoint.reduced hξ).exists_char_theta_norm_ge_half hL
        obtain ⟨b, hb⟩ := IsReducedThetaPoint.exists_char_theta_norm_ge_half hξ hL
        obtain ⟨a, rfl⟩ := s.1.leftSurj a
        obtain ⟨b, rfl⟩ := s.1.rightSurj b
        exact ⟨⟨a, ha.trans_eq (norm_entry_eq_norm_theta hM _ (IsReducedThetaPoint.reduced hξ).siegelProof a).symm⟩, b,
          hb.trans_eq (norm_entry_eq hM s.1 (thetaPointOfCoords M ξ) (.inr b) (.inl (.inl true))).symm⟩
      compact := fun δ hδ => by
        obtain ⟨t, ht⟩ : ∃ t : ℝ, t = Real.pi / (32 * (g + 1).factorial) := ⟨_, rfl⟩
        have t0 : 0 < t := by rw [ht]; positivity
        obtain ⟨K, k₁, k₂, k₃⟩ := exists_compact_of_imaginaryTrace_le (g := g) hM
          (12 ^ (2 * (g + 1).factorial * g) / δ / t)
        refine ⟨_, is_compact_theta_point_preimage hM k₁, fun ξ hξ => k₂ _ hξ, fun s ξ hξ h => k₃ _ hξ ?_⟩
        obtain ⟨c, hc⟩ := s.1.rowSupportSize χ hχ (scaledShiftPoint 4 (1, 0)) ⟨_, sub_zero _⟩
        have e := (h c).trans ((norm_entry_eq_norm_theta hM _ (IsReducedThetaPoint.reduced hξ).siegelProof _).trans_le
          ((IsReducedThetaPoint.reduced hξ).theta_norm_le_of_quarter_class hc))
        rw [← ht, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀' (Real.exp_pos _), ← le_div_iff₀ hδ] at e
        rw [le_div_iff₀' t0]
        linarith [Real.add_one_le_exp (t * imaginaryTrace2 (thetaPointOfCoords M ξ).1)]
      nonempty4 := by
        obtain ⟨ξ, rfl⟩ := exists_theta_coords_of_is_symm hM h₀.1
        refine ⟨⟨o, o₁⟩, ξ, h₀, fun c => ?_⟩
        rw [o₂, ← norm_ne_zero_iff]
        exact (norm_thetaConstant_eq_norm_theta hM h₀ _).trans_ne (norm_ne_zero_iff.2 (ne c))
      phaseBound := fun s ξ hξ c d v hc hd => by
        have h4 : 4 * M ^ 2 ≠ 0 := by positivity
        simp only [theta_point_of_coords_add_smul] at hc hd
        refine coords_eq_zero_of_theta_point_zero hM ((IsReducedThetaPoint.reduced hξ).eq_zero_of_proportional_derivatives hL
          (theta_point_period_is_symm v) (c := c) (d := d) (fun b => ?_) fun b => ?_)
        · obtain ⟨a, rfl⟩ := s.1.leftSurj b
          exact hasDerivAt_of_root_of_unity_mul h4 (s.1.hPhasePow (.inl a)) (hc a)
        · obtain ⟨a, rfl⟩ := s.1.rightSurj b
          exact hasDerivAt_of_root_of_unity_mul h4 (s.1.hPhasePow (.inr a)) (hd a) }
  refine IsIntegralOverCoordinates.of_nsmul_pow (n := n) (hn ▸ pow_ne_zero _ hM) four_ne_zero
    ((X.scaled_form_is_integral (by omega) (by omega) ⟨o, o₁⟩).transfer MvPolynomial.X fun ⟨P, c, d⟩ hP => ?_)
  obtain ⟨ξ, rfl⟩ := exists_theta_coords_of_is_symm (P := P) hM hP.1
  refine ⟨(ξ, c, d), hP, ?_, fun r => ?_⟩
  · simp only [X, o₂]
    ring
  · rw [MvPolynomial.aeval_X]
    cases r <;> simp only [X, o₂] <;> rfl

end PeriodLatticeRealization
