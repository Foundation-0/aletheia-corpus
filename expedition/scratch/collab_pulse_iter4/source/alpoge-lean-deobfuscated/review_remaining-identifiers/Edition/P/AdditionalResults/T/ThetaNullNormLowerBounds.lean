/- Reading edition
Shows theta norms are invariant under lattice shifts and that theta nulls at torsion
characteristics never all vanish. Derives a lower bound 1 ≤ 2^g times the theta null
vector norm.
-/

import P.AdditionalResults.S.StandalonePairImportBundle
import P.AdditionalResults.P.PrimitiveRootCompatibility
import P.AdditionalResults.A.AbstractThetaRelationsAndCoordinates
import P.AdditionalResults.T.ThetaNormRatioBound
import P.AdditionalResults.C.ComplexThetaAdditionIdentity
import P.AdditionalResults.G.GaloisEquivarianceOfThetaCoordinates
import P.AdditionalResults.T.ThetaNullConeDefinitions

set_option linter.unusedSectionVars false
open Module Matrix Transcendence.K Torsion5 AbelianVarietyArithmetic
noncomputable section
namespace diagonalEqualizer.K.IsFormulaDefinable

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem m_smul_torsion_mem {m : ℕ} (b : LayeredIndex (Fin g) m) : m • hpq2 b ∈ intLattice (Fin g) := by
  rcases eq_or_ne m 0 with rfl | h
  · rw [zero_smul]; exact zero_mem _
  have : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 h
  refine mem_int_lattice_iff2.2 ⟨(fun i => (b.1 i : ℕ), fun i => (b.2 i : ℕ)), ?_⟩
  ext i <;> simp [ofIntPair, hpq2] <;> field_simp

theorem nsmul_mem_of_dvd4 {m k : ℕ} (d : m ∣ k) {a : RatCharSpace (Fin g)} (h : m • a ∈ intLattice _) : k • a ∈ intLattice _ := by
  obtain ⟨c, rfl⟩ := d
  rw [mul_comm, mul_smul]
  exact nsmul_mem h _

theorem norm_theta_add_lattice (s : CellAssignment Ω) (x : V (Fin g)) (l) : ‖thetaChar Ω (x + localShiftPoint l)‖ = ‖thetaChar Ω x‖ := by
  rw [theta_add_int_lattice s, norm_mul, ← Complex.ofReal_intCast, ← Complex.ofReal_sub, norm_ex_real, one_mul]

theorem thetaNull_nonvanishing (d : 2 ∣ r) (z : r ≠ 0) (s : CellAssignment Ω) : HoldsOnEveryCoset (thetaNullVector r Ω · ≠ 0) := by
  intro b
  obtain ⟨c, hc⟩ := Function.ne_iff.1 (s.thetaTorsion_ne_zero even_two two_ne_zero ((2 : ℝ)⁻¹ • withTensor (hpq2 b)))
  have h1 : thetaChar Ω (withTensor (hpq2 b + hpq2 c)) ≠ 0 := by
    simp only [Transcendence.K.scaledTranslatedThetaChar, translateWitt, Pi.zero_apply, Nat.cast_ofNat] at hc
    rw [smul_inv_smul₀ two_ne_zero] at hc
    rw [to_real_add2, to_real_torsion_rep c]
    exact right_ne_zero_of_mul hc
  obtain ⟨i, l, e⟩ := exists_torsion_rep_add_int z (b := hpq2 b + hpq2 c) (by
    rw [smul_add]; exact add_mem (m_smul_torsion_mem b) (nsmul_mem_of_dvd4 d (m_smul_torsion_mem c)))
  refine ⟨i, ?_, ?_⟩
  · rw [show hpq2 i - hpq2 b = hpq2 c - ofIntPair l by rw [sub_eq_sub_iff_add_eq_add, ← e, add_comm], smul_sub]
    exact sub_mem (nsmul_mem_of_dvd4 (by norm_num) (m_smul_torsion_mem c)) (nsmul_mem (mem_int_lattice_iff2.2 ⟨l, rfl⟩) _)
  · rw [e, to_real_add2, to_real_of_int_pair, ← norm_ne_zero_iff, norm_theta_add_lattice s, norm_ne_zero_iff] at h1
    exact h1

theorem norm_theta_le_norm_thetaNull (z : r ≠ 0) (s : CellAssignment Ω) {a : RatCharSpace (Fin g)} (h : r • a ∈ intLattice _) : ‖thetaChar Ω (withTensor a)‖ ≤ ‖thetaNullVector r Ω‖ := by
  obtain ⟨i, l, rfl⟩ := exists_torsion_rep_add_int z h
  rw [to_real_add2, to_real_of_int_pair, norm_theta_add_lattice s]
  exact norm_le_pi_norm (thetaNullVector r Ω) i

theorem exists_theta_norm_max (s : CellAssignment Ω) : ∃ x, 1 ≤ ‖thetaChar Ω x‖ ∧ ∀ y, ‖thetaChar Ω y‖ ≤ ‖thetaChar Ω x‖ := by
  obtain ⟨K, hKCompact, hKSpec⟩ := exists_compact_fundamental_domain (n := Fin g)
  obtain ⟨x, -, hx⟩ := hKCompact.exists_isMaxOn ((hKSpec 0).imp fun _ h => h.1)
    s.holomorphic.continuous2.norm.continuousOn
  have all : ∀ y, ‖thetaChar Ω y‖ ≤ ‖thetaChar Ω x‖ := fun y => by
    obtain ⟨u, hu, l, rfl⟩ := hKSpec y
    rw [norm_theta_add_lattice s]
    exact hx hu
  refine ⟨x, ?_, all⟩
  have h := QuasiPeriodic.fourierCoeff_thetaChar_zero s 0
  have z : QuasiPeriodic.intVecToComplex (0 : Fin g → ℤ) = 0 := funext fun i => by simp [QuasiPeriodic.intVecToComplex]
  simp only [QuasiPeriodic.co, QuasiPeriodic.realVecToComplex_zero, z, zero_dotProduct, mul_zero, add_zero, neg_zero, ex_zero2,
    one_mul] at h
  have := MeasureTheory.norm_setIntegral_le_of_norm_le_const (μ := MeasureTheory.volume)
    (s := QuasiPeriodic.ResidueVector (0 : Fin g → ℝ)) (f := fun y => thetaChar Ω (0, y)) (C := ‖thetaChar Ω x‖)
    (by rw [QuasiPeriodic.volume_unitCube2]; simp) fun y _ => all _
  rw [h] at this
  simpa [MeasureTheory.measureReal_def, QuasiPeriodic.volume_unitCube2] using this

theorem low (d : 2 ∣ r) (z : r ≠ 0) (s : CellAssignment Ω) : 1 ≤ 2 ^ g * ‖thetaNullVector r Ω‖ := by
  obtain ⟨x, x1, hx⟩ := exists_theta_norm_max s
  obtain ⟨c, hc⟩ := (complex_theta_system s two_ne_zero).exists_torsion_shift_prod_norm_le
  have hNormNonneg := norm_nonneg (thetaNullVector r Ω)
  set N := ‖thetaNullVector r Ω‖ with hN
  set S := ‖thetaChar Ω x‖
  have key : ∀ a : RatCharSpace (Fin g), 2 ^ g * ‖thetaChar Ω (withTensor a)‖ ^ 4 ≤ 2 ^ g * (2 ^ g * (N ^ 3 * S)) := fun a => by
    have h := congrArg norm (hc ![0, (2 : ℚ) • a, 0, 0])
    have e : ((2 : ℕ) : ℚ)⁻¹ • ∑ j : Fin (2 * 2), ![0, (2 : ℚ) • a, 0, 0] j = a := by
      simp [Fin.sum_univ_four, smul_smul]
    have ev := (complex_theta_system s two_ne_zero).even a
    rw [e, Fin.prod_univ_four] at h
    simp only [Matrix.cons_val, zero_sub, two_smul, add_sub_cancel_right, ev, norm_mul, norm_pow,
      Fintype.card_fin, Nat.cast_ofNat, Complex.norm_ofNat] at h
    refine (le_of_eq (by rw [← h]; ring)).trans ((norm_sum_le _ _).trans
      ((Finset.sum_le_card_nsmul _ _ (N ^ 3 * S) fun b _ => ?_).trans (le_of_eq ?_)))
    · have t := norm_theta_le_norm_thetaNull z s (nsmul_mem_of_dvd4 d (m_smul_torsion_mem b))
      rw [norm_mul, ← Complex.ofReal_ratCast, norm_ex_real, one_mul, Fin.prod_univ_four]
      simp only [Matrix.cons_val, zero_add, norm_mul]
      have := hx (withTensor (a + a + hpq2 b))
      calc _ ≤ N * S * N * N := by gcongr
        _ = _ := by ring
    · simp [mul_assoc]
  have cl : IsClosed {y : V (Fin g) | 2 ^ g * ‖thetaChar Ω y‖ ^ 4 ≤ 2 ^ g * (2 ^ g * (N ^ 3 * S))} :=
    isClosed_le (continuous_const.mul (s.holomorphic.continuous2.norm.pow 4)) continuous_const
  have h1 : 2 ^ g * S ^ 4 ≤ 2 ^ g * (2 ^ g * (N ^ 3 * S)) :=
    (cl.closure_subset_iff.2 (by rintro _ ⟨a, -, rfl⟩; exact key a)) (dense_pow_torsion le_rfl x)
  have h2 := le_of_mul_le_mul_left h1 (by positivity)
  rw [← mul_assoc, pow_succ] at h2
  have h3 := (one_le_pow₀ x1).trans (le_of_mul_le_mul_right h2 (by positivity))
  have p : (1 : ℝ) ≤ 2 ^ g := one_le_pow₀ one_le_two
  by_contra! H
  have : N ≤ 1 := by nlinarith
  have : N ^ 3 ≤ N := pow_le_of_le_one hNormNonneg this (by norm_num)
  nlinarith

end diagonalEqualizer.K.IsFormulaDefinable

end
