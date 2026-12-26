/- Reading edition
Defines an explicit combined dimension and level bound. Relates norms of iterated jumps to
theta values and constructs a bounded bihomogeneous system whose base, fibre and form
recover theta constants and series.
-/

import P.AdditionalResults.B.BihomogeneousFourierSystem
import P.Periods.T.ThetaJetFactorizationAndLowerBounds
import P.Periods.R.ReductionOfThetaEvaluationPoints
import P.Periods.T.ThetaJetDeterminantTransformationLaws
import P.Periods.Q.QuadraticRemaindersAndCompactBounds
import P.Periods.T.ThetaJetBoundsAndDerivativeRigidity
import P.Periods.B.BoundedFourierExpansionThetaMinors

namespace PeriodLatticeRealization

open Transcendence.K Matrix Complex ArithmeticCore.AbelianHeights2 HeightConstants

def combinedDimensionLevelBound (g N : ℕ) : ℕ := (N ^ (2 * g) * (4 * N ^ 2)) ^ (2 * N ^ (2 * g)) + N ^ (2 * g * (g + 1)) + g * N ^ 2 +
  4 * ((g + 2) * (N ^ 2 + N + 2 + 2 * g + (g + 2) ^ 2) + (g + 1).factorial) + N ^ 2 * (4 * g + 8) * factorialPowerBound g +
  N ^ (8 * (g + 1)) * ((g + 1).factorial * (3 ^ ((g + 4) * (2 * factorialPowerBound g)) * 4 ^ g) ^ (g + 1)) ^ 4

variable {g N : ℕ}

private theorem finite_card_le_transformations (hN : N ≠ 0) (p : ThetaTransformation2 g N → Prop) :
    Finite {s // p s} ∧ Nat.card {s // p s} ≤ (N ^ (2 * g) * (4 * N ^ 2)) ^ (2 * N ^ (2 * g)) := by
  have h : 0 < 4 * N ^ 2 := by positivity
  let f : {s // p s} → ThetaRowIndex g N → LayeredIndex (Fin g) N × Polynomial.nthRootsFinset (4 * N ^ 2) (1 : ℂ) := fun s b =>
    (b.elim s.1.left s.1.right, ⟨s.1.phase b, (Polynomial.mem_nthRootsFinset h 1).2 (s.1.hPhasePow b)⟩)
  have inj : Function.Injective f := fun s t e => Subtype.ext <| ThetaTransformation2.ext
    (funext fun b => congrArg Prod.fst (congrFun e (.inl b))) (funext fun b => congrArg Prod.fst (congrFun e (.inr b)))
    (funext fun b => congrArg (·.2.1) (congrFun e b))
  refine ⟨.of_injective f inj, (Nat.card_le_card_of_injective f inj).trans ?_⟩
  have e : Nat.card (LayeredIndex (Fin g) N) = N ^ (2 * g) := by simp [two_mul, pow_add]
  rw [Nat.card_fun, Nat.card_prod, Nat.card_sum, e, Nat.card_eq_finsetCard, ← two_mul]
  gcongr
  exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)

private theorem norm_iteratedJump_eq_theta (hM : N ≠ 0) (s : ThetaTransformation2 g N) (P : ThetaEvaluationPoint g) (r : ThetaRowIndex g N)
    (t : ThetaColumnIndex g) : ‖s.transformedJetRow P r t‖ = ‖thetaJetEntry N P (r.map s.left s.right) t‖ := by
  rw [ThetaTransformation2.transformedJetRow, Pi.smul_apply, norm_smul, norm_eq_one_of_pow_eq_one (s.hPhasePow r) (by positivity),
    one_mul]

private theorem norm_thetaConstant_eq_theta (hM : N ≠ 0) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : CellAssignment Ω) (b : LayeredIndex (Fin g) N) :
    ‖thetaConstant N Ω b‖ = ‖thetaChar Ω (point2 b)‖ := by
  rw [theta_constant_eq_phase_mul_char h.1, norm_mul, norm_eq_one_of_pow_eq_one (theta_phase_pow_eq_one2 b) (by positivity),
    one_mul]

private theorem norm_iteratedJump_inl_eq (hM : N ≠ 0) (s : ThetaTransformation2 g N) {P : ThetaEvaluationPoint g} (h : CellAssignment P.1)
    (a : LayeredIndex (Fin g) N) : ‖s.transformedJetRow P (.inl a) (.inl (.inl false))‖ = ‖thetaChar P.1 (point2 (s.left a))‖ :=
  (norm_iteratedJump_eq_theta hM s P (.inl a) (.inl (.inl false))).trans (norm_thetaConstant_eq_theta hM h (s.left a))

private theorem hasDerivAt_of_root_of_unity_mul {F : ℂ → ℂ} {η c x : ℂ} {n : ℕ} (hn : n ≠ 0) (hη : η ^ n = 1)
    (h : HasDerivAt (fun t => η * F t) (c * (η * x)) 0) : HasDerivAt F (c * x) 0 := by
  have h0 : η ≠ 0 := fun e => by simp [e, hn] at hη
  simpa only [mul_left_comm c, inv_mul_cancel_left₀ h0] using h.const_mul η⁻¹

theorem exists_bihomogeneous_theta_system (hN : 2 * reductionConstant g ≤ N) (h₂ : Even N) : ∃ (S : Type) (_ : Fintype S)
    (X : BihomogeneousSystem (Sym2 (Fin g) ⊕ Fin g) (LayeredIndex (Fin g) N) (LayeredIndex (Fin g) N) (Option (Fin g) → LayeredIndex (Fin g) N) S 8
      (4 * (g + 1))) (r t : ℝ), X.Sized2 (combinedDimensionLevelBound g N) ∧ 4 ^ g * r < t ∧
      (∀ χ, IsCharacteristicCover2 χ → X.HasBaseDecay χ t) ∧ X.HasExponentialLowerBound r ∧
      ∃ (s : S) (n : ℂ), ∀ P : ThetaEvaluationPoint g, CellAssignment P.1 → ∃ ξ ∈ X.domain, X.base s ξ = thetaConstant N P.1 ∧
        X.fibre s ξ = thetaSeries N P.1 P.2 ∧ X.form s ξ = fun f => n * thetaFibreDeterminant N f P ^ 4 := by
  have hL : reductionConstant g ≤ N := by omega
  have hM : N ≠ 0 := (lt_of_lt_of_le (by unfold reductionConstant; positivity) hL).ne'
  obtain ⟨fin, card⟩ := finite_card_le_transformations (g := g) hM ThetaTransformation2.IsBiTotal
  let := Fintype.ofFinite {s : ThetaTransformation2 g N // s.IsBiTotal}
  obtain ⟨o, o₁, o₂⟩ := ThetaTransformation2.exists_identity_change (g := g) (M := N)
  obtain ⟨hNe, hR⟩ := uniform_lower_bound_of_reduced g
  have hC := norm_thetaJetEntry_le g hM (mul_ne_zero two_ne_zero hNe)
  obtain ⟨n, hn⟩ : ∃ n, n = N ^ (8 * Fintype.card (Option (Fin g))) := ⟨_, rfl⟩
  let W (s : ThetaTransformation2 g N) (P : ThetaEvaluationPoint g) (f : Option (Fin g) → LayeredIndex (Fin g) N) : ℂ :=
    (of fun i t : Option (Fin g) => s.transformedJetRow P (.inr (f i)) (.inl (t.elim (.inl true) .inr))).det
  have c₁ : Fintype.card (Sym2 (Fin g) ⊕ Fin g) ≤ (g + 2) ^ 2 := by
    have := Fintype.card_le_of_surjective _ (Sym2.mk_surjective (α := Fin g))
    rw [Fintype.card_prod, Fintype.card_fin] at this
    rw [Fintype.card_sum, Fintype.card_fin]
    nlinarith
  have c₂ : Fintype.card (LayeredIndex (Fin g) N) = N ^ (2 * g) := by simp [two_mul, pow_add]
  have c₃ : N ^ (2 * g) ≤ N ^ (2 * g * (g + 1)) := Nat.pow_le_pow_right hM.bot_lt (by nlinarith)
  have ex : ∀ (s : ThetaTransformation2 g N) f, HasBoundedFourierExpansion {ξ | CellAssignment (thetaPointOfCoords N ξ).1} (combinedDimensionLevelBound g N) fun ξ =>
      fourierMonomial (thetaCoordinateShiftExponent g N) ξ ^ (4 * (g + 1)) * (n * W s (thetaPointOfCoords N ξ) f ^ 4) := fun s f => by
    have k := s.hasBoundedFourierExpansion_det_pow_four hM (fun i => .inr (f i)) fun t => .inl (t.elim (.inl true) .inr)
    rw [← hn] at k
    simp only [Sum.isRight_inr, Finset.filter_true, Finset.card_univ, Fintype.card_option, Fintype.card_fin] at k
    refine k.mono (le_trans ?_ (show 4 * ((g + 2) * (N ^ 2 + N + 2 + 2 * g + (g + 2) ^ 2) + (g + 1).factorial) ≤ _ by
      unfold combinedDimensionLevelBound; omega))
    nlinarith [Nat.mul_le_mul_left (g + 1) c₁]
  have up : ∀ (s : ThetaTransformation2 g N) ξ, ThetaPointLowerBound N (2 * factorialPowerBound g) (thetaPointOfCoords N ξ) →
      (∀ r t, ‖s.transformedJetRow (thetaPointOfCoords N ξ) r t‖ ≤ combinedDimensionLevelBound g N) ∧
        ∀ f, ‖n * W s (thetaPointOfCoords N ξ) f ^ 4‖ ≤ combinedDimensionLevelBound g N := fun s ξ hξ => by
    have k := fun r t => (norm_iteratedJump_eq_theta hM s _ r t).trans_le (hC _ (ThetaPointLowerBound.isSiegel_of_lowerBound (mul_ne_zero two_ne_zero hNe) hξ) hξ _ _)
    have le : n * ((g + 1).factorial * (3 ^ ((g + 4) * (2 * factorialPowerBound g)) * 4 ^ g) ^ (g + 1)) ^ 4 ≤ combinedDimensionLevelBound g N := by
      rw [hn, Fintype.card_option, Fintype.card_fin]
      exact Nat.le_add_left _ _
    generalize 3 ^ ((g + 4) * (2 * factorialPowerBound g)) * 4 ^ g = C at k le
    refine ⟨fun r t => (k r t).trans (Nat.cast_le.2 (le_trans ?_ le)), fun f => le_trans ?_ (Nat.cast_le.2 le)⟩
    · exact (((Nat.le_self_pow g.succ_ne_zero C).trans (Nat.le_mul_of_pos_left _ (g + 1).factorial_pos)).trans
        (Nat.le_self_pow four_ne_zero _)).trans (Nat.le_mul_of_pos_left _ (hn ▸ pow_pos hM.bot_lt _))
    · rw [norm_mul, norm_pow, Complex.norm_natCast]
      push_cast
      gcongr
      exact (det_le (abv := NormedField.toAbsoluteValue ℂ) fun i j => k _ _).trans_eq (by simp)
  have both : ∀ {s t : ThetaTransformation2 g N} {P Q Z}, s.AffineCompatible P Q → t.AffineCompatible P Z → ∃ c d : ℂ, c ≠ 0 ∧ d ≠ 0 ∧
      (fun a => s.transformedJetRow Q (.inl a) (.inl (.inl false))) = c • (fun a => t.transformedJetRow Z (.inl a) (.inl (.inl false))) ∧
      (fun b => s.transformedJetRow Q (.inr b) (.inl (.inl true))) = d • (fun b => t.transformedJetRow Z (.inr b) (.inl (.inl true))) ∧
      (fun f => n * W s Q f ^ 4) = (c ^ 8 * d ^ (4 * (g + 1))) • fun f => n * W t Z f ^ 4 := by
    rintro s t P Q Z ⟨c, d, hc, hd, h₁⟩ ⟨c', d', hc', hd', h₃⟩
    refine ⟨c' / c, d' / d, div_ne_zero hc' hc, div_ne_zero hd' hd, funext fun a => ?_, funext fun b => ?_,
      funext fun f => ?_⟩
    · have e : c * _ = c' * _ := (h₁.value2 (.inl a) false).symm.trans (h₃.value2 (.inl a) false)
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← e, mul_div_cancel_left₀ _ hc]
    · have e : d * _ = d' * _ := (h₁.value2 (.inr b) true).symm.trans (h₃.value2 (.inr b) true)
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← e, mul_div_cancel_left₀ _ hd]
    · rw [Pi.smul_apply, smul_eq_mul, mul_left_comm, div_pow, div_pow, div_mul_div_comm, div_mul_eq_mul_div,
        ← h₃.stableLead f, h₁.stableLead f, mul_div_cancel_left₀ _ (mul_ne_zero (pow_ne_zero _ hc) (pow_ne_zero _ hd))]
  let X : BihomogeneousSystem (Sym2 (Fin g) ⊕ Fin g) (LayeredIndex (Fin g) N) (LayeredIndex (Fin g) N) (Option (Fin g) → LayeredIndex (Fin g) N)
      {s : ThetaTransformation2 g N // s.IsBiTotal} 8 (4 * (g + 1)) :=
    { domain := {ξ | CellAssignment (thetaPointOfCoords N ξ).1}
      reduced := {ξ | IsReducedThetaPoint N (thetaPointOfCoords N ξ)}
      base := fun s ξ a => s.1.transformedJetRow (thetaPointOfCoords N ξ) (.inl a) (.inl (.inl false))
      fibre := fun s ξ b => s.1.transformedJetRow (thetaPointOfCoords N ξ) (.inr b) (.inl (.inl true))
      form := fun s ξ f => n * W s.1 (thetaPointOfCoords N ξ) f ^ 4
      denominator := thetaCoordinateShiftExponent g N
      size := fun ξ => imaginaryTrace2 (thetaPointOfCoords N ξ).1
      isOpen := isOpen_posDef_coords
      isPreconnected := isPreconnected_posDef_coords
      hSiegel4 := fun ξ hξ => (IsReducedThetaPoint.reduced hξ).siegelProof
      hPeriodShift := fun ξ hξ t ht => posDef_add_upper_half hξ ht
      leftFourier := fun s a => ⟨_, by simpa using s.1.hasBoundedFourierExpansion_inl_entry hM (.inl a) false⟩
      rightFourier := fun s b => ⟨_, by simpa using s.1.hasBoundedFourierExpansion_inl_entry hM (.inr b) true⟩
      hasBoundedFourierExpansion_frame := fun s f => ⟨_, ex s.1 f⟩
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
      upper := ⟨N ^ 2 * (4 * g + 8) * factorialPowerBound g, combinedDimensionLevelBound g N,
        {ξ | ThetaPointLowerBound N (2 * factorialPowerBound g) (thetaPointOfCoords N ξ)}, fun ξ hξ => (hR N hM _ hξ).double_radius hNe,
        fun ξ hξ => ThetaPointLowerBound.isSiegel_of_lowerBound (mul_ne_zero two_ne_zero hNe) hξ, fun ξ hξ B hB t ht => (hR N hM _ hξ).shift hNe hB ht,
        fun s ξ hξ => ⟨fun _ => (up s.1 ξ hξ).1 _ _, fun _ => (up s.1 ξ hξ).1 _ _, (up s.1 ξ hξ).2⟩⟩
      lower := fun s ξ hξ => by
        obtain ⟨a, ha⟩ := (IsReducedThetaPoint.reduced hξ).exists_char_theta_norm_ge_half hL
        obtain ⟨b, hb⟩ := IsReducedThetaPoint.exists_char_theta_norm_ge_half hξ hL
        obtain ⟨a, rfl⟩ := s.1.leftSurj a
        obtain ⟨b, rfl⟩ := s.1.rightSurj b
        exact ⟨⟨a, ha.trans_eq (norm_iteratedJump_inl_eq hM _ (IsReducedThetaPoint.reduced hξ).siegelProof a).symm⟩, b,
          hb.trans_eq (norm_iteratedJump_eq_theta hM s.1 (thetaPointOfCoords N ξ) (.inr b) (.inl (.inl true))).symm⟩
      compact := fun t => by
        obtain ⟨K, k₁, k₂, k₃⟩ := exists_compact_of_imaginaryTrace_le (g := g) hM t
        exact ⟨_, is_compact_theta_point_preimage hM k₁, fun ξ hξ => k₂ _ hξ, fun ξ hξ h => k₃ _ hξ h⟩
      phaseBound := fun s ξ hξ c d v hc hd => by
        have h4 : 4 * N ^ 2 ≠ 0 := by positivity
        simp only [theta_point_of_coords_add_smul] at hc hd
        refine coords_eq_zero_of_theta_point_zero hM ((IsReducedThetaPoint.reduced hξ).eq_zero_of_proportional_derivatives hL
          (theta_point_period_is_symm v) (c := c) (d := d) (fun b => ?_) fun b => ?_)
        · obtain ⟨a, rfl⟩ := s.1.leftSurj b
          exact hasDerivAt_of_root_of_unity_mul h4 (s.1.hPhasePow (.inl a)) (hc a)
        · obtain ⟨a, rfl⟩ := s.1.rightSurj b
          exact hasDerivAt_of_root_of_unity_mul h4 (s.1.hPhasePow (.inr a)) (hd a) }
  obtain ⟨r, c, hc, hr, low⟩ := exists_fibre_det_exp_lower_bound hN
  have two : (g + 2) ^ 2 + 2 * g ≤ combinedDimensionLevelBound g N := le_trans (by nlinarith [Nat.zero_le (N ^ 2 + N)])
    (show 4 * ((g + 2) * (N ^ 2 + N + 2 + 2 * g + (g + 2) ^ 2)) ≤ _ by unfold combinedDimensionLevelBound; omega)
  have sized : X.Sized2 (combinedDimensionLevelBound g N) :=
    { card := ⟨by omega, by unfold combinedDimensionLevelBound; omega, by unfold combinedDimensionLevelBound; omega, by
        rw [Fintype.card_fun, c₂, Fintype.card_option, Fintype.card_fin, ← pow_mul, combinedDimensionLevelBound]; omega, by
        rw [← Nat.card_eq_fintype_card, combinedDimensionLevelBound]; omega⟩
      degree := le_trans (b := g * N ^ 2) (by simp [X, thetaCoordinateShiftExponent, Finsupp.degree_eq_sum])
        (by unfold combinedDimensionLevelBound; omega)
      base := fun s a => by simpa using (s.1.hasBoundedFourierExpansion_inl_entry hM (.inl a) false).mono (B := combinedDimensionLevelBound g N) (by omega)
      fibre := fun s b => by simpa using (s.1.hasBoundedFourierExpansion_inl_entry hM (.inr b) true).mono (B := combinedDimensionLevelBound g N) (by omega)
      form := fun s f => ex s.1 f
      upper := fun ξ hξ B hB t ht => by
        have k := (hR N hM _ hξ).shift hNe (le_trans (by unfold combinedDimensionLevelBound; omega) hB) ht
        exact ⟨ThetaPointLowerBound.isSiegel_of_lowerBound (mul_ne_zero two_ne_zero hNe) k, fun s =>
          ⟨fun _ => (up s.1 _ k).1 _ _, fun _ => (up s.1 _ k).1 _ _, (up s.1 _ k).2⟩⟩ }
  refine ⟨_, _, X, r, _, sized, hr, fun χ hχ => ⟨12 ^ (2 * (g + 1).factorial * g), fun s ξ hξ => ?_⟩,
    ⟨c, hc, fun s ξ hξ => ?_⟩, ⟨o, o₁⟩, n, fun P hP => ?_⟩
  · obtain ⟨a, ha⟩ := s.1.rowSupportSize χ hχ (scaledShiftPoint 4 (1, 0)) ⟨_, sub_zero _⟩
    exact ⟨a, (norm_iteratedJump_inl_eq hM _ (IsReducedThetaPoint.reduced hξ).siegelProof _).trans_le ((IsReducedThetaPoint.reduced hξ).theta_norm_le_of_quarter_class ha)⟩
  · obtain ⟨f, hf⟩ := low _ (IsReducedThetaPoint.reduced hξ)
    obtain ⟨f, rfl⟩ := s.1.rightSurj.comp_left f
    refine ⟨f, hf.trans ?_⟩
    have e : W s.1 (thetaPointOfCoords N ξ) f =
        (∏ i, s.1.phase (.inr (f i))) * thetaFibreDeterminant N (s.1.right ∘ f) (thetaPointOfCoords N ξ) := det_mul_column _ _
    change _ ≤ ‖n * W s.1 (thetaPointOfCoords N ξ) f ^ 4‖
    rw [e, norm_mul, norm_pow, norm_mul, norm_prod, Complex.norm_natCast,
      Finset.prod_eq_one fun i _ => norm_eq_one_of_pow_eq_one (s.1.hPhasePow _) (by positivity), one_mul]
    exact le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.2 (hn ▸ Nat.pos_of_ne_zero (pow_ne_zero _ hM)))
  · obtain ⟨ξ, rfl⟩ := exists_theta_coords_of_is_symm hM hP.1
    refine ⟨ξ, hP, ?_, ?_, ?_⟩ <;> simp only [X, W, o₂] <;> rfl

end PeriodLatticeRealization
