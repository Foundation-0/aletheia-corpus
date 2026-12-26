/- Reading edition
Counts characteristic points, shows stage coordinates depend only on sampled values, and
proves upper and lower norm bounds for transformed theta stage vectors on reduction
domains.
-/

import P.Periods.T.ThetaJetTranslationAndNonvanishing

namespace PeriodLatticeRealization

open Transcendence.K Matrix

variable {g N M R : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} {F : Set (Matrix (Fin g) (Fin g) ℂ)} {a a' : V (Fin g)}
  {χ : LayeredIndex (Fin g) 2 → LayeredIndex (Fin g) M} {γ : ThetaCharTransformation (Fin g)}

private theorem card_characteristics (g M : ℕ) : Fintype.card (LayeredIndex (Fin g) M) = M ^ (2 * g) := by
  simp [two_mul, pow_add]

theorem card_half_characteristics (g : ℕ) : Fintype.card (LayeredIndex (Fin g) 2) = 4 ^ g := by
  rw [card_characteristics, pow_mul]; norm_num

theorem layered_point_reduces_to_zero_of_dvd (hM : M ≠ 0) (hN : N ∣ M) (b : LayeredIndex (Fin g) N) : CongruentModLattice M (point2 b) 0 := by
  simpa using (add_torsion_point_reduces_to 0 b).of_dvd3 hM hN

theorem stageSlot_congr {ρ ρ' : V (Fin g) → Option (Fin g) → ℂ} (h : ∀ b : LayeredIndex (Fin g) M, ρ (point2 b) = ρ' (point2 b))
    (h' : ∀ b : LayeredIndex (Fin g) N, ρ (a + point2 b) = ρ' (a + point2 b)) : thetaExpressionValue2 N M a χ ρ = thetaExpressionValue2 N M a χ ρ' := by
  funext i
  rcases i with b | b | ⟨I, b⟩ <;> simp only [thetaExpressionValue2, h, h']

theorem ThetaCharTransformation.AffineCompatible.exists_ne_zero_stageSlot_eq_smul (hP : ThetaJetTranslationLaws) (hPos22 : CellAssignment Ω) (hAssignTarget : CellAssignment Ω') (h : γ.AffineCompatible Ω Ω') :
    ∃ c : ℂ, c ≠ 0 ∧ thetaExpressionValue2 N M a χ (jets Ω) = c • thetaExpressionValue2 N M a χ (γ.transformedJets Ω') := by
  obtain ⟨c, hc, hT, hW⟩ := h
  have h₀ (a : V (Fin g)) : jets Ω a none = c * γ.transformedJets Ω' a none := by
    rw [(hP g Ω hPos22 a).1, hT, ThetaCharTransformation.transformedJets, (hP g Ω' hAssignTarget _).1, mul_assoc]
  refine ⟨c ^ coordinateHeightExponent g, pow_ne_zero _ hc, funext fun i => ?_⟩
  rcases i with b | b | ⟨I, b⟩
  · simp only [thetaExpressionValue2, h₀, Pi.smul_apply, smul_eq_mul, mul_pow]
  · simp only [thetaExpressionValue2, h₀, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, card_half_characteristics, coordinateHeightExponent, fourPowerFactor]
    ring
  · have h₁ : (of fun i j => ex (sym (point2 (I i)) a) * γ.transformedJets Ω' (a + point2 (I i)) j).det =
        (∏ i, ex (sym (point2 (I i)) a)) * ((∏ i, γ.phase (a + point2 (I i))) *
          jetDeterminant Ω' fun i => γ.map (a + point2 (I i))) := by
      rw [← mul_assoc, ← Finset.prod_mul_distrib, ← det_scaled_jets_eq_prod_mul_wronskian]
      simp only [ThetaCharTransformation.transformedJets, mul_assoc]
    have h₂ := congrArg (· ^ 4 ^ g) (hW fun i => a + point2 (I i))
    simp only [← pow_mul, Fintype.card_fin] at h₂
    simp only [thetaExpressionValue2, Pi.smul_apply, smul_eq_mul]
    rw [h₁, det_scaled_jets_eq_prod_mul_wronskian Ω (fun i => ex (sym (point2 (I i)) a)) fun i => a + point2 (I i), h₀, coordinateHeightExponent, fourPowerFactor]
    simp only [mul_pow, h₂]
    ring

theorem ThetaCharTransformation.transformedJets_eq_rootOfUnity_mul (hP : ThetaJetTranslationLaws) (γ : ThetaCharTransformation (Fin g)) (hM : M ≠ 0) (h₂ : Even M) (ha : CongruentModLattice M a 0) :
    ∃ (b : LayeredIndex (Fin g) M) (η : ℂ), η ^ (4 * M) = 1 ∧ ∀ Ω, CellAssignment Ω → ∀ j, γ.transformedJets Ω a j = η * jets Ω (point2 b) j := by
  obtain ⟨l, rfl⟩ := reduces_to_zero_iff.1 ha
  obtain ⟨b, hb⟩ := (((γ.reducesTo_map _ _ _).2 ha).trans (γ.map_zero.of_dvd3 hM h₂.two_dvd)).exists_point_of_nested_bound hM
  rw [zero_add] at hb
  obtain ⟨η, -, hη, h⟩ := hb.exists_unit_phase_mul_jets hP
  refine ⟨b, γ.phase (scaledShiftPoint M l) * η, ?_, fun Ω hPos22 j => by rw [ThetaCharTransformation.transformedJets, h Ω hPos22, mul_assoc]⟩
  rw [mul_pow, γ.hPhasePow M l h₂, one_mul, show 4 * M = 2 * M * 2 by ring, pow_mul,
    hη M (layered_point_reduces_to_zero_of_dvd hM dvd_rfl b), one_pow]

theorem exists_finite_transformation_representatives (hP : ThetaJetTranslationLaws) (hM : M ≠ 0) (h₂ : Even M) (hN : N ∣ M) (ha : CongruentModLattice M a 0)
    (χ : LayeredIndex (Fin g) 2 → LayeredIndex (Fin g) M) : ∃ (S : Type) (_ : Fintype S) (δ : S → ThetaCharTransformation (Fin g)),
      Fintype.card S ≤ symplecticClassCountBound g M ∧ (∀ s, (δ s).IsBiTotal) ∧ ∀ γ : ThetaCharTransformation (Fin g), γ.IsBiTotal → ∃ s, ∀ Ω, CellAssignment Ω →
        thetaExpressionValue2 N M a χ (γ.transformedJets Ω) = thetaExpressionValue2 N M a χ ((δ s).transformedJets Ω) := by
  classical
  have h₄ : 4 * M ≠ 0 := by omega
  have : NeZero (4 * M) := ⟨h₄⟩
  have hζ := Complex.isPrimitiveRoot_exp _ h₄
  set ζ := Complex.exp (2 * Real.pi * Complex.I / ((4 * M : ℕ) : ℂ))
  let p : LayeredIndex (Fin g) M ⊕ LayeredIndex (Fin g) N → V (Fin g) := Sum.elim point2 fun b => a + point2 b
  have hp : ∀ x, CongruentModLattice M (p x) 0 := by
    rintro (b | b)
    · exact layered_point_reduces_to_zero_of_dvd hM dvd_rfl b
    · exact ((add_torsion_point_reduces_to a b).of_dvd3 hM hN).trans ha
  let assignmentCondition (γ : ThetaCharTransformation (Fin g)) (κ : LayeredIndex (Fin g) M ⊕ LayeredIndex (Fin g) N → LayeredIndex (Fin g) M × Fin (4 * M)) : Prop :=
    ∀ x Ω, CellAssignment Ω → ∀ j, γ.transformedJets Ω (p x) j = ζ ^ ((κ x).2 : ℕ) * jets Ω (point2 (κ x).1) j
  have hc (γ : ThetaCharTransformation (Fin g)) : ∃ κ, assignmentCondition γ κ := by
    choose b η hη h using fun x => γ.transformedJets_eq_rootOfUnity_mul hP hM h₂ (hp x)
    choose k hk hk' using fun x => hζ.eq_pow_of_pow_eq_one (hη x)
    exact ⟨fun x => (b x, ⟨k x, hk x⟩), fun x Ω hPos22 j => by rw [h x Ω hPos22, ← hk' x]⟩
  refine ⟨{κ // ∃ γ : ThetaCharTransformation (Fin g), γ.IsBiTotal ∧ assignmentCondition γ κ}, inferInstance, fun s => s.2.choose, ?_,
    fun s => s.2.choose_spec.1, fun γ hγ => ?_⟩
  · refine (Fintype.card_subtype_le _).trans ?_
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_sum, card_characteristics, card_characteristics, Fintype.card_fin, symplecticClassCountBound]
    refine Nat.pow_le_pow_right (by positivity) ?_
    have := Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.pos_of_ne_zero hM) hN) (2 * g)
    omega
  · obtain ⟨κ, hκ⟩ := hc γ
    have he : ∃ γ : ThetaCharTransformation (Fin g), γ.IsBiTotal ∧ assignmentCondition γ κ := ⟨γ, hγ, hκ⟩
    have key (Ω) (hPos22 : CellAssignment Ω) (x) : γ.transformedJets Ω (p x) = he.choose.transformedJets Ω (p x) :=
      funext fun j => (hκ x Ω hPos22 j).trans (he.choose_spec.2 x Ω hPos22 j).symm
    exact ⟨⟨κ, he⟩, fun Ω hPos22 => stageSlot_congr (fun b => key Ω hPos22 (.inl b)) fun b => key Ω hPos22 (.inr b)⟩

theorem norm_transformed_stageSlot_le (hB : JetValueBound) (hM : M ≠ 0) (hR : R ≠ 0) (h : ImaginaryPartLowerBound (1 / R) Ω) :
    ‖thetaExpressionValue2 N M a χ (γ.transformedJets Ω)‖ ≤ thetaValueBound g M R := by
  set B : ℝ := (10 * R) ^ (g + 1) with hBDef
  have hR₁ : (1 : ℝ) ≤ R := by exact_mod_cast Nat.pos_of_ne_zero hR
  have hM₁ : (1 : ℝ) ≤ M := by exact_mod_cast Nat.pos_of_ne_zero hM
  have hf : (1 : ℝ) ≤ (g + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have hB₁ : 1 ≤ B := one_le_pow₀ (by linarith)
  have hNormEntryLeB (a j) : ‖γ.transformedJets Ω a j‖ ≤ B := by
    rw [ThetaCharTransformation.transformedJets, norm_mul, γ.norm_phase, one_mul]
    exact hB g R Ω hR h _ j
  set T : ℝ := (g + 1).factorial * (M * B) ^ (g + 1) with hT
  have hOneLeMB : 1 ≤ (M : ℝ) * B := one_le_mul_of_one_le_of_one_le hM₁ hB₁
  have hBLeT : B ≤ T :=
    ((le_mul_of_one_le_left (by linarith) hM₁).trans (le_self_pow₀ hOneLeMB (by omega))).trans
      (le_mul_of_one_le_left (by positivity) hf)
  have hCastEqTPow : (thetaValueBound g M R : ℝ) = T ^ coordinateHeightExponent g := by
    rw [thetaValueBound, hT, hBDef]
    push_cast
    rfl
  rw [hCastEqTPow]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rcases i with b | b | ⟨I, b⟩
  · rw [thetaExpressionValue2, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((hNormEntryLeB _ _).trans hBLeT) _
  · have hp : ‖∏ c, γ.transformedJets Ω (point2 (χ c)) none‖ ≤ T ^ 4 ^ g := by
      rw [norm_prod, ← card_half_characteristics, ← Finset.card_univ, ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun _ _ => (hNormEntryLeB _ _).trans hBLeT
    rw [thetaExpressionValue2, norm_mul, norm_pow, norm_pow]
    calc _ ≤ (T ^ 4 ^ g) ^ 4 * T ^ ((g + 2) * fourPowerFactor g + 1) := by
          gcongr
          exact (hNormEntryLeB _ _).trans hBLeT
      _ = _ := by rw [coordinateHeightExponent, fourPowerFactor]; ring
  · have hd : ‖(of fun i j => ex (sym (point2 (I i)) a) * γ.transformedJets Ω (a + point2 (I i)) j).det‖ ≤
        (g + 1).factorial * B ^ (g + 1) := by
      have := Matrix.det_le (abv := NormedField.toAbsoluteValue ℂ) (x := B)
        (A := of fun i j => ex (sym (point2 (I i)) a) * γ.transformedJets Ω (a + point2 (I i)) j) fun i j => by
          change ‖ex (sym (point2 (I i)) a) * γ.transformedJets Ω (a + point2 (I i)) j‖ ≤ B
          rw [norm_mul, norm_exp_real_eq_one2, one_mul]
          exact hNormEntryLeB _ _
      rwa [Fintype.card_option, Fintype.card_fin, nsmul_eq_mul] at this
    have hT₁ : 1 ≤ T := hB₁.trans hBLeT
    have hd' : ‖(M : ℂ) ^ g * (of fun i j => ex (sym (point2 (I i)) a) * γ.transformedJets Ω (a + point2 (I i)) j).det‖ ≤ T := by
      rw [norm_mul, norm_pow, Complex.norm_natCast, hT, mul_pow]
      calc _ ≤ (M : ℝ) ^ (g + 1) * ((g + 1).factorial * B ^ (g + 1)) := by
            gcongr
            omega
        _ = _ := by ring
    rw [thetaExpressionValue2, norm_mul, norm_pow]
    calc _ ≤ T ^ fourPowerFactor g * T := by
          gcongr
          exact (hNormEntryLeB _ _).trans hBLeT
      _ ≤ _ := by
          rw [← pow_succ, coordinateHeightExponent]
          exact pow_le_pow_right₀ hT₁ (by nlinarith [Nat.zero_le (fourPowerFactor g)])

theorem ThetaReductionDomain.exists_char_norm_transformedJets_ge_half (hP : ThetaJetTranslationLaws) (h : ThetaReductionDomain N R F) (hM : M ≠ 0) (h₂ : Even M) (hN : N ∣ M)
    (hPos22 : Ω ∈ F) (γ : ThetaCharTransformation (Fin g)) : ∃ b : LayeredIndex (Fin g) M, 1 / 2 ≤ ‖γ.transformedJets Ω (point2 b) none‖ := by
  obtain ⟨b₀, hb₀⟩ := h.null Ω hPos22
  obtain ⟨b, hb⟩ := γ.exists_torsion_preimage_mod_lattice hM h₂ (layered_point_reduces_to_zero_of_dvd hM hN b₀)
  obtain ⟨η, hη, -, hj⟩ := hb.exists_unit_phase_mul_jets hP
  refine ⟨b, ?_⟩
  rwa [ThetaCharTransformation.transformedJets, norm_mul, γ.norm_phase, one_mul, hj Ω (h.siegelProof Ω hPos22), norm_mul, hη, one_mul,
    (hP g Ω (h.siegelProof Ω hPos22) _).1]

theorem ThetaReductionDomain.one_le_scaled_stageSlot_norm (hP : ThetaJetTranslationLaws) (h : ThetaReductionDomain N R F) (hM : M ≠ 0) (h₂ : Even M) (hN : N ∣ M)
    (hPos22 : Ω ∈ F) : 1 ≤ 2 ^ coordinateHeightExponent g * ‖thetaExpressionValue2 N M a χ (γ.transformedJets Ω)‖ := by
  obtain ⟨b, hb⟩ := h.exists_char_norm_transformedJets_ge_half hP hM h₂ hN hPos22 γ
  have h₁ := norm_le_pi_norm (thetaExpressionValue2 N M a χ (γ.transformedJets Ω)) (.inl b)
  rw [thetaExpressionValue2, norm_pow] at h₁
  calc (1 : ℝ) = 2 ^ coordinateHeightExponent g * (1 / 2) ^ coordinateHeightExponent g := by rw [← mul_pow]; norm_num
    _ ≤ _ := by
        gcongr
        exact (pow_le_pow_left₀ (by norm_num) hb _).trans h₁

end PeriodLatticeRealization
