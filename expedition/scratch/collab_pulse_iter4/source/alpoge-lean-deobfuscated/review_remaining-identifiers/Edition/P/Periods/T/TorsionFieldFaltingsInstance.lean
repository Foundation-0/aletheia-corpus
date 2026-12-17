/- Reading edition
Verifies the torsion field instance of the Faltings height bounds for abelian heights,
using level four times M squared and positivity of the resulting constants.
-/

import P.AbelianHeights.F.FaltingsHeightUpperBounds
import P.Periods.T.TorsionFieldDegreeBoundsPart2

namespace PeriodLatticeRealization

open Transcendence.K AbelianVarietyArithmetic Hypotheses ThetaArithmetic.T Torsion5 diagonalEqualizer diagonalEqualizer.stepFiber Matrix Module NumberField ArithmeticCore.AbelianHeights2 FieldOfDefinitionBounds

theorem torsion_field_instance_holds : ArithmeticCore.AbelianHeights2.FaltingsHeightBounds.TorsionFieldInstance := by
  intro M hM hBound g d
  have N₀ : 4 * M ^ 2 ≠ 0 := by positivity
  refine ⟨by unfold ArithmeticCore.AbelianHeights2.FaltingsHeightBounds.torsionFieldDegreeBound2; positivity, ?_⟩
  unfold ArithmeticCore.AbelianHeights2.FaltingsHeightBounds.torsionFieldDegreeBound2
  rintro K _ A σ Ω S rfl rfl s ⟨U, t, u, N, x, hN, ker⟩ good
  obtain ⟨e, rfl⟩ : ∃ e : AlgNumbers →+* ℂ, e.comp (algebraMap K AlgNumbers) = σ := by
    let _ := σ.toAlgebra
    have : Algebra.IsAlgebraic ℚ AlgNumbers := AlgebraicClosure.isAlgebraic ℚ
    have : Algebra.IsAlgebraic K AlgNumbers := .tower_top (K := ℚ) K
    exact ⟨_, (IsAlgClosed.lift : AlgNumbers →ₐ[K] ℂ).comp_algebraMap⟩
  let B : AbelianVariety3 K := ⟨A.toOver, A.grp, A.proper, A.integral⟩
  replace x : IsNormalizedExponential (X := B) t u := ⟨x.1, x.2, x.3, x.4⟩
  replace s : CellAssignment Ω := s
  obtain ⟨P, hP⟩ := s.exists_differential_equiv_rat
  let j : V (Fin A.dim) →+ KernelTestBounds B e := (u.comp N.mulVecLin.toAddMonoidHom).comp P.toLinearEquiv.toAddMonoidHom
  have hj (a) : j a = u (N *ᵥ remaining_condition Ω a) := by rw [← hP]; rfl
  have principal (l) : j (localShiftPoint l) = 0 := (hj _).trans ((ker _).2 ⟨Sum.elim l.1 l.2, period_map_int_eq_fromCols_mulVec Ω (Sum.elim l.1 l.2)⟩)
  have tr : ExplicitRepresentation B Ω j := ⟨rfl, s, ⟨fun a z => by
    obtain ⟨l, q⟩ := (ker _).1 ((hj a).symm.trans z)
    rw [← period_map_int_eq_fromCols_mulVec, ← hP] at q
    exact mem_lattice_iff_eq_integral_shift.2 ⟨_, P.injective q⟩, 1, one_ne_zero, fun l q => (mem_lattice_iff_eq_integral_shift.1 q).elim fun v q => by
      rw [one_smul, q, principal]⟩, U, t, u, N, x, hN, hj⟩
  obtain ⟨L, _, le, deg, root, fix⟩ := exists_torsion_field_degree_bound2 B N₀
  let _ := (IntermediateField.inclusion le).toRingHom.toAlgebra
  let ι : L →ₐ[K] AlgNumbers := ⟨algebraMap L AlgNumbers, fun _ => rfl⟩
  have emb := theta_level_projective_immersion s (even_iff_two_dvd.2 (.trans (by decide) hBound)) hM.ne'
  obtain ⟨c₀, n₀⟩ := Function.ne_iff.1 (emb.2 (remaining_condition Ω 0))
  choose y hy using fun c => Transcendence.K.mem_base_of_galois_fixed 1 (e.comp (algebraMap L AlgNumbers)).fieldRange
    (x := thetaCharacteristicPhase c * (thetaLevel M Ω (remaining_condition Ω 0) c / thetaLevel M Ω (remaining_condition Ω 0) c₀)) fun τ hτ => by
      have hσ (z) (m : z ∈ K) : τ (e z) = e z := hτ _ ⟨⟨z, le m⟩, rfl⟩
      obtain ⟨γ, hγ⟩ := exists_restriction_to_algebraic e hσ
      obtain ⟨ε, hε⟩ := diagonalEqualizer.K.exists_rational_exponential_lift e
      obtain ⟨phase, k⟩ := galois_action_theta_conjugate (hσ := hσ) tr principal hM.ne' hBound (hτ _ ⟨⟨ε (1 / 8), root _ (e.injective (by
        obtain ⟨k, rfl⟩ := hBound
        rw [map_pow, hε, map_one, ← zpow_natCast, ← ex_int_mul,
          PiIExponential.ex_eq_of_sub_even (t := 0) (16 * k ^ 2) (by push_cast; ring), PiIExponential.ex_zero]))⟩, (hε _).trans (by simp)⟩) fun Q o => by
        obtain ⟨Q, rfl⟩ := exists_geometric_torsion_lift (torsion_card_of_geometric_torsion Torsion5.geometric_divisibility_and_torsion) rfl N₀ o
        exact ((FixingAutomorphisms.map_map_of_comp_eq2 rfl _ _ (comp_embedding_eq_of_fixes hσ) Q).trans (FixingAutomorphisms.map_map_of_comp_eq2 (RingHom.ext fun z => (hγ z).symm) _ _ _ Q).symm).trans
          (congrArg _ (((fix γ).1 fun z m => e.injective ((hγ z).symm.trans (hτ _ ⟨⟨z, m⟩, rfl⟩))).2 Q
            (map_injective_of_field B e rfl (((CoordinateFamily.map B e rfl).map_nsmul _ _).trans (o.trans (map_zero _).symm)))))
      obtain ⟨a, ha⟩ := k 0 0 (by rw [map_zero, map_zero])
      have a₀ : a ≠ 0 := fun o => n₀ (by simpa [o] using congrFun ha c₀)
      rw [map_mul, map_div₀, phase, congrFun ha, congrFun ha]
      exact congrArg _ (mul_div_mul_left _ _ a₀)
  simp only [one_pow, pow_one] at hy
  clear y
  choose y hy using hy
  have := GaloisActionOnAlgIntegers.twoVarietyResultProof K
  have : IsScalarTower ℚ K L := .of_algebraMap_eq' (Subsingleton.elim _ _)
  have : Normal K ι.fieldRange := IntermediateField.normal_iff_forall_map_le'.2 fun δ => by
    rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
    let δ' : absoluteGaloisGroup K := ⟨δ.toRingEquiv, fun z m => δ.commutes ⟨z, m⟩⟩
    refine ⟨⟨δ z, Hypotheses.mem_base_of_galois_fixed fun γ => δ.symm_apply_eq.1 ((fix (δ'⁻¹ * AbelianVarietyArithmetic.upper_companion le γ * δ')).2
      ⟨fun r q => δ.symm_apply_eq.2 (γ.2 _ (root (δ r) (by rw [← map_pow, q, map_one]))), fun Q q => ?_⟩ z z.2)⟩, rfl⟩
    rw [mul_smul, mul_smul, ((fix (AbelianVarietyArithmetic.upper_companion le γ)).1 γ.2).2 _ (by rw [smul_comm, q, smul_zero]), inv_smul_smul]
  have : Normal K L := .of_algEquiv (show L ≃ₐ[K] ι.fieldRange from .ofInjectiveField ι).symm
  have := NeZero.mk (pow_ne_zero 2 hM.ne')
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot AlgNumbers (M ^ 2)
  refine ⟨L, _, ‹_›, _, ι, e.comp (algebraMap L AlgNumbers), y, ⟨⟩, le_add_right (((Nat.le_mul_of_pos_left _ finrank_pos).trans_eq
    (finrank_mul_finrank ℚ K L)).trans deg), rfl, ⟨thetaLevel M Ω (remaining_condition Ω 0) c₀, funext fun c => ?_⟩,
    ⟨⟨ζ, root _ (by rw [mul_comm, pow_mul, hζ.1, one_pow])⟩, .of_map_of_injective (f := algebraMap L AlgNumbers) hζ
      Subtype.val_injective⟩, fun γ k q => ((fix ⟨γ.toRingEquiv, fun z m => k ⟨z, m⟩⟩).1 fun z m => q ⟨z, m⟩).2,
    fun w hw hf p _ hpOver => Ideal.ramificationIdx_eq_one_iff.1 ?_⟩
  · have v := congrFun (s.shifted_eq_exp_smul M 0) c
    simp only [Transcendence.K.scaledTranslatedThetaChar, Transcendence.K.translateWitt, smul_zero, zero_add, sym, Prod.fst_zero, Prod.snd_zero, dotProduct_zero,
      show hcLe2 (0 : Fin A.dim → ℝ) = 0 from rfl] at v
    rw [Pi.smul_apply, Function.comp_apply, hy, smul_eq_mul, mul_left_comm, mul_div_cancel₀ _ n₀,
      theta_constant_eq_phase_mul_char s.1]
    simpa [PiIExponential.ex_zero] using Or.inl v
  let v : AbelianVarietyGalois.FinitePlace6 L := ⟨p, ‹_›, Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot p⟩
  rw [show w = v.under (𝓞 K) from IsDedekindDomain.HeightOneSpectrum.ext hpOver.1] at hw hf
  have nd : ((4 * M ^ 2 : ℕ) : 𝓞 K) ∉ (v.under (𝓞 K)).asIdeal := fun c => hf
    (Ideal.mem_of_dvd _ (Nat.cast_dvd_cast (Nat.dvd_factorial N₀.bot_lt le_add_self)) c)
  refine ramificationIdx_eq_one_of_inertia_fixes (fun _ => rfl) v fun γ ⟨F, h⟩ => (fix γ).2
    ⟨fun z => Inertia3.inertia_fixes_root_of_unity ⟨F.p, F.e, F.above⟩ (fun c => nd (Int.cast_natCast (R := 𝓞 K) _ ▸ c)) h, fun Q => ?_⟩
  exact good _ hw (.ofRingEquiv (f := γ.1) (map_ratCast γ.1)) (fun z => γ.2 z z.2)
    ⟨F.p, F.prime, F.e, F.above, fun z q => (congrArg (‖F.e <| γ.1 z - ·‖) (pow_one z)).ge.trans_lt (h z q)⟩ _ Q nd


end PeriodLatticeRealization
