/- Reading edition
Track the phases of theta values under scaling and the Galois
action on period points. Construct a complex uniformization whose
balanced period kernel agrees with the given rational kernel.
-/

import P.AbelianHeights.T.ThetaHeightReductionStatements
import P.Periods.T.ThetaRatioFunctionFieldRepresentation

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Dual.BalancedUniformizationExists

open Transcendence.K AbelianVarietyArithmetic Hypotheses ThetaArithmetic.T Torsion5 Jacobian2 diagonalEqualizer diagonalEqualizer.stepFiber Matrix Filter Topology PeriodLatticeRealization

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem period_map_with_tensor_eq_sum_elim (Ω : Matrix (Fin g) (Fin g) ℂ) (b : RatCharSpace (Fin g)) :
    Transcendence.K.remaining_condition Ω (withTensor b) = Dual.remaining_condition Ω (Sum.elim b.1 b.2) := by
  rw [Dual.remaining_condition, fromCols_mulVec, one_mulVec, Transcendence.K.remaining_condition]
  congr 2 <;> exact funext fun i => by simp [re, hcLe2]

theorem period_point_mem_lattice {a : V (Fin g)} (h : a ∈ standardLattice2 g) : Transcendence.K.remaining_condition Ω a ∈ periodLattice3 Ω := by
  obtain ⟨l, rfl⟩ := mem_lattice_iff_eq_integral_shift.1 h
  exact ⟨Sum.elim l.1 l.2, (period_map_int_eq_fromCols_mulVec Ω (Sum.elim l.1 l.2)).symm⟩

theorem phase_eq_pow {M : ℕ} (b : LayeredIndex (Fin g) M) : ∃ r : ℚ, thetaCharacteristicPhase b = ex r :=
  ⟨∑ i, ((b.1 i : ℕ) : ℚ) / M * (((b.2 i : ℕ) : ℚ) / M), by
    simp [thetaCharacteristicPhase, point2, hcLe2, dotProduct]⟩

theorem theta_scaled_eq_const_mul_level (s : CellAssignment Ω) (z : Fin g → ℂ) : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ b : LayeredIndex (Fin g) 4,
    thetaSeries 4 Ω ((4 : ℂ) • z) b = κ * (thetaCharacteristicPhase b * thetaLevel 4 Ω z b) := by
  obtain ⟨P, hP⟩ := s.exists_differential_equiv_rat
  obtain ⟨a, rfl⟩ := P.surjective z
  obtain ⟨d, d₀, hd⟩ := exists_common_theta_series_factor (M := 4) s ((4 : ℝ) • a)
  refine ⟨d * ex (4 ^ 2 * (hcLe2 a.1 ⬝ᵥ Transcendence.K.remaining_condition Ω a)), mul_ne_zero d₀ (PiIExponential.ex_ne_zero _), fun b => ?_⟩
  have v := congrFun (s.shifted_eq_exp_smul 4 a) b
  simp only [Transcendence.K.scaledTranslatedThetaChar, Pi.smul_apply, smul_eq_mul, Nat.cast_ofNat] at v
  rw [hP, show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, ← periodMap_smul, hd, theta_const_eq_translate s, v]
  push_cast
  ring

theorem period_point_aut_conjugate_self {e : AlgNumbers →+* ℂ} {c : ℂ} {E : ℚ → AlgNumbers} {θ : RatCharSpace (Fin g) → AlgNumbers} (hFinMod : ArithmeticThetaValues e Ω c E θ) {σ : RingAut ℂ}
    (h : ∀ x, σ (e x) = e x) (a : RatCharSpace (Fin g)) : IsAutConjugate (thetaLevel 4 Ω) σ (Transcendence.K.remaining_condition Ω (withTensor a)) (Transcendence.K.remaining_condition Ω (withTensor a)) := by
  have c₀ : c ≠ 0 := (exists_nonzero_half_translate hFinMod 0).elim fun _ => left_ne_zero_of_mul
  have val (b) : scaledTranslatedThetaChar 4 Ω (withTensor a) b = c * e (levelThetaCoord 4 E θ a b) := by
    rw [← LevelFourTheta.rational_theta_coords_eq_complex, Torsion5.levelThetaCoord, Torsion5.levelThetaCoord, map_mul, hFinMod.ex, hFinMod.exceptionRateNNReal, mul_left_comm]
  refine aut_conjugate_of_scaled_theta hFinMod.sg (d := σ c / c) fun b => ?_
  rw [val, map_mul, h]
  field_simp

theorem aut_conjugate_of_lattice_translate (s : CellAssignment Ω) {σ : RingAut ℂ} {z w w' : Fin g → ℂ} (h : IsAutConjugate (thetaLevel 4 Ω) σ z w)
    (hw : w - w' ∈ periodLattice3 Ω) : IsAutConjugate (thetaLevel 4 Ω) σ z w' := by
  obtain ⟨d, hd⟩ := h
  obtain ⟨c, hc⟩ := ((theta_level_projective_immersion s (by decide) four_ne_zero).fibre w w').2 hw
  exact ⟨d * c, by rw [hd, hc, mul_smul]⟩

end ArithmeticCore.AbelianHeights2.Dual.BalancedUniformizationExists

namespace ArithmeticCore.AbelianHeights2.Dual

open Transcendence.K AbelianVarietyArithmetic Hypotheses ThetaArithmetic.T Torsion5 Jacobian2 diagonalEqualizer diagonalEqualizer.stepFiber Matrix Filter Topology PeriodLatticeRealization BalancedUniformizationExists AlgebraicGeometry

theorem balanced_uniformization_exists : BalancedUniformizationExists := by
  intro _ K M _ A ε g X π hPi
  obtain ⟨j, t, hπ⟩ := hPi.hAnalytic2
  obtain ⟨U, hU, u', N, hx, hN, hNSpec⟩ := t.exp
  have s := t.sg
  obtain ⟨P, hP⟩ := s.exists_differential_equiv_rat
  let u : (Fin g → ℂ) →+ A.points2 ((algebraMap AlgebraicNumbers3 ℂ).comp (algebraMap K AlgebraicNumbers3)) :=
    u'.comp N.mulVecLin.toAddMonoidHom
  have hu (a) : j a = u (P a) := by rw [hP]; exact hNSpec a
  have huEq (z) : u z = j (P.symm z) := by rw [hu, P.apply_symm_apply]
  obtain ⟨m, m₀, hm⟩ := t.ker.2
  let B : AbelianVariety3 K := ⟨A.toOver, A.grp, A.proper, A.integral⟩
  have inj := Hypotheses.map_injective_of_field B (i := algebraMap K AlgNumbers) (algebraMap AlgebraicNumbers3 ℂ) rfl
  refine ⟨m, u, Nat.pos_of_ne_zero m₀, ⟨fun z hz => ?_, ?_, fun O ⟨v⟩ => ?_, fun σ h z => ?_⟩, fun b => ?_⟩
  · rw [huEq] at hz
    obtain ⟨l, hl⟩ := mem_lattice_iff_eq_integral_shift.1 (t.ker.1 hz)
    refine ⟨Sum.elim l.1 l.2, ?_⟩
    rw [← P.apply_symm_apply z, hl, hP]
    refine (period_map_int_eq_fromCols_mulVec X.Ω (Sum.elim l.1 l.2)).trans ?_
    simp [Dual.remaining_condition]
  · rintro z ⟨n, rfl⟩
    have e : P.symm (Dual.remaining_condition X.Ω fun j => (m : ℚ) * n j) = m • localShiftPoint (n ∘ Sum.inl, n ∘ Sum.inr) :=
      P.injective (by
        rw [P.apply_symm_apply, map_nsmul, hP, period_map_int_eq_fromCols_mulVec, Dual.remaining_condition, ← Nat.cast_smul_eq_nsmul ℂ, ← mulVec_smul]
        congr 1
        funext i
        simp)
    rw [huEq, e]
    exact hm _ (mem_lattice_iff_eq_integral_shift.2 ⟨_, rfl⟩)
  · have hx' : AbelianVariety2.IsNormalizedUniformization (A := A) hU u' := ⟨hx.1, hx.2, hx.3, hx.4⟩
    let T := (N.toLinearEquiv' (N.invertibleOfIsUnitDet hN.isUnit)).toContinuousLinearEquiv
    have op : IsOpen {w | ⊤ ≤ (Additive.toMul (u' w)).left ⁻¹ᵁ O} := (hx'.isOpenPreimage O 0).1
    have de : Dense {w | ⊤ ≤ (Additive.toMul (u' w)).left ⁻¹ᵁ O} := fun w =>
      mem_closure_iff_frequently.2 (frequently_point_mem_open hx' ⟨v.1, v.2⟩ w)
    exact residual_of_dense_open (op.preimage T.continuous) (de.preimage T.isOpenMap)
  · let τ : RingAut ℂ := σ.toRingEquiv
    have h₁ : ∀ x : AlgNumbers, τ (algebraMap AlgebraicNumbers3 ℂ x) = algebraMap AlgebraicNumbers3 ℂ x := fun x => σ.commutes x
    have hσ : ∀ x ∈ K, τ (algebraMap AlgebraicNumbers3 ℂ x) = algebraMap AlgebraicNumbers3 ℂ x := fun x _ => h₁ x
    have hTorsionConjugacy (n : ℕ) (a a' : V (Fin g)) (n₀ : n ≠ 0) (q : j (n • a) = 0) (p : conjugateMap B hσ (j a) = j a') :
        IsAutConjugate (thetaLevel 4 X.Ω) τ (Transcendence.K.remaining_condition X.Ω a) (Transcendence.K.remaining_condition X.Ω a') := by
      rw [map_torsion_eq_of_fixes_algebraics h₁ (isOfFinAddOrder_iff_nsmul_eq_zero.2
        ⟨n, Nat.pos_of_ne_zero n₀, by rw [← map_nsmul]; exact q⟩)] at p
      obtain ⟨a₀, rfl⟩ := RationalLattice.exists_rational_preimage ((mem_lattice_iff_eq_integral_shift.1 (t.ker.1 q)).elim fun l q' =>
        ⟨n, l, n₀, (Nat.cast_smul_eq_nsmul ℝ n _).trans q'⟩)
      refine aut_conjugate_of_lattice_translate s (period_point_aut_conjugate_self X.hFinMod h₁ a₀) ?_
      rw [← hP, ← map_sub, hP]
      exact period_point_mem_lattice (t.ker.1 (by rw [AddMonoidHom.mem_ker, map_sub, p, sub_self]))
    obtain ⟨a', ha'⟩ := t.jet_block_map_eq_top (conjugateMap B hσ (j (P.symm z)))
    refine ⟨P a', ?_, ?_⟩
    · rw [← hu, ha', huEq]
      rfl
    · have hTrans := aut_conjugate_of_torsion_case (hσ := hσ) t hTorsionConjugacy ha'.symm
      rw [← hP, P.apply_symm_apply] at hTrans
      obtain ⟨d, hd⟩ := hTrans
      obtain ⟨κ, hKappaNe, hκ⟩ := theta_scaled_eq_const_mul_level s z
      obtain ⟨κ', hKappaPrimeNe, hκ'⟩ := theta_scaled_eq_const_mul_level s (P a')
      refine ⟨τ κ * d / κ', funext fun b => ?_⟩
      obtain ⟨r, hr⟩ := phase_eq_pow b
      have fix : τ (thetaCharacteristicPhase b) = thetaCharacteristicPhase b := by rw [hr, ← X.hFinMod.ex, h₁]
      have hb := congrFun hd b
      simp only [Pi.smul_apply, smul_eq_mul] at hb ⊢
      change τ (thetaSeries 4 X.Ω ((4 : ℂ) • z) b) = _
      rw [hκ, hκ', map_mul, map_mul, fix, hb]
      field_simp
  · rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker, ← period_map_with_tensor_eq_sum_elim, ← hP, ← hu, ← hπ]
    exact ⟨fun k => inj (k.trans (map_zero _).symm), fun k => by rw [k]; exact map_zero _⟩

end ArithmeticCore.AbelianHeights2.Dual
