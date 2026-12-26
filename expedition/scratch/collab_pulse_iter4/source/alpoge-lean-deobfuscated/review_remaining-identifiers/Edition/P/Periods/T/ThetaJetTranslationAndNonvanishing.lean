/- Reading edition
Combines lattice translation laws and theta reduction to obtain nonzero Wronskians of
torsion translates and representatives covering quarter classes with nonzero theta values.
-/

import P.Periods.T.ThetaJetCoordinateHeightParameters
import P.Periods.C.CompositionOfThetaCharacteristicChanges

namespace PeriodLatticeRealization

open Transcendence.K Transcendence.K.PiIExponential Matrix

variable {g N M R : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} {F : Set (Matrix (Fin g) (Fin g) ℂ)} {a a' : V (Fin g)}
  {χ : LayeredIndex (Fin g) 2 → LayeredIndex (Fin g) M} {γ : ThetaCharTransformation (Fin g)}

private theorem torsion_add2 (n : ℕ) (l l' : (Fin g → ℤ) × (Fin g → ℤ)) :
    scaledShiftPoint n (l + l') = scaledShiftPoint n l + scaledShiftPoint n l' := by
  rw [scaledShiftPoint, latticePoint_add, smul_add, scaledShiftPoint, scaledShiftPoint]

private theorem fractional_lattice_point_neg (n : ℕ) (l : (Fin g → ℤ) × (Fin g → ℤ)) : scaledShiftPoint n (-l) = -scaledShiftPoint n l := by
  ext <;> simp [scaledShiftPoint, localShiftPoint]

private theorem exists_residue_plus_multiple (hN : N ≠ 0) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    ∃ (b : LayeredIndex (Fin g) N) (l' : (Fin g → ℤ) × (Fin g → ℤ)), l = up b + (N : ℤ) • l' := by
  have := NeZero.mk hN
  obtain ⟨r, hr⟩ := reduce2 (m := N) l
  obtain ⟨l', hl⟩ := hr 0
  exact ⟨r, l', by rw [zero_add] at hl; rw [← hl, show up (0 : LayeredIndex (Fin g) N) = 0 by ext <;> simp [up], zero_add]⟩

theorem CongruentModLattice.symm (h : CongruentModLattice N a a') : CongruentModLattice N a' a := by
  obtain ⟨l, hl⟩ := h
  exact ⟨-l, by rw [fractional_lattice_point_neg, ← hl, neg_sub]⟩

theorem CongruentModLattice.of_dvd3 (hM : M ≠ 0) (hN : N ∣ M) (h : CongruentModLattice N a a') : CongruentModLattice M a a' := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨k, rfl⟩ := hN
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul hM)
  refine ⟨(k : ℤ) • l, ?_⟩
  rw [hl, scaledShiftPoint, scaledShiftPoint, latticePoint_zsmul, smul_smul, Nat.cast_mul, mul_inv, Int.cast_natCast, inv_mul_cancel_right₀ hk]

theorem add_torsion_point_reduces_to (a : V (Fin g)) (b : LayeredIndex (Fin g) N) : CongruentModLattice N (a + point2 b) a := by
  exact ⟨up b, by rw [add_sub_cancel_left, torsionPoint_eq_inv_smul, scaledShiftPoint]⟩

theorem reduces_to_zero_iff : CongruentModLattice N a 0 ↔ ∃ l, a = scaledShiftPoint N l := by
  simp only [CongruentModLattice, sub_zero]

theorem CongruentModLattice.exists_point_of_nested_bound (hN : N ≠ 0) (h : CongruentModLattice N a' a) : ∃ b : LayeredIndex (Fin g) N, CongruentModLattice 1 a' (a + point2 b) := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨b, l', rfl⟩ := exists_residue_plus_multiple hN l
  refine ⟨b, l', ?_⟩
  rw [← sub_sub, hl, torsionPoint_eq_inv_smul, scaledShiftPoint, scaledShiftPoint, latticePoint_add, latticePoint_zsmul, smul_add, add_sub_cancel_left, Int.cast_natCast,
    inv_smul_smul₀ (Nat.cast_ne_zero.2 hN), Nat.cast_one, inv_one, one_smul]

theorem ThetaCharTransformation.exists_point_of_nested_bound (γ : ThetaCharTransformation (Fin g)) (a : V (Fin g)) (hN : N ≠ 0) (b : LayeredIndex (Fin g) N) :
    ∃ b' : LayeredIndex (Fin g) N, CongruentModLattice 1 (γ.map (a + point2 b')) (γ.map a + point2 b) := by
  have h : CongruentModLattice N (γ.map (γ.map.symm (γ.map a + point2 b))) (γ.map a) := by
    rw [Equiv.apply_symm_apply]
    exact add_torsion_point_reduces_to _ _
  obtain ⟨b', hb⟩ := ((γ.reducesTo_map _ _ _).1 h).exists_point_of_nested_bound hN
  exact ⟨b', by simpa only [Equiv.apply_symm_apply] using (γ.reducesTo_map _ _ _).2 hb.symm⟩

theorem ThetaCharTransformation.exists_torsion_preimage_mod_lattice (γ : ThetaCharTransformation (Fin g)) (hM : M ≠ 0) (h₂ : Even M) (h : CongruentModLattice M a 0) :
    ∃ b : LayeredIndex (Fin g) M, CongruentModLattice 1 (γ.map (point2 b)) a := by
  have h' : CongruentModLattice M (γ.map (γ.map.symm a)) (γ.map 0) := by
    rw [Equiv.apply_symm_apply]
    exact h.trans (γ.map_zero.of_dvd3 hM h₂.two_dvd).symm
  obtain ⟨b, hb⟩ := ((γ.reducesTo_map _ _ _).1 h').exists_point_of_nested_bound hM
  exact ⟨b, by simpa only [Equiv.apply_symm_apply, zero_add] using (γ.reducesTo_map _ _ _).2 hb.symm⟩

theorem CongruentModLattice.exists_unit_phase_mul_jets (hP : ThetaJetTranslationLaws) (h : CongruentModLattice 1 a' a) : ∃ η : ℂ, ‖η‖ = 1 ∧
    (∀ M, CongruentModLattice M a 0 → η ^ (2 * M) = 1) ∧ ∀ Ω, CellAssignment Ω → ∀ j, jets Ω a' j = η * jets Ω a j := by
  obtain ⟨m, hm⟩ := h
  rw [scaledShiftPoint, Nat.cast_one, inv_one, one_smul, sub_eq_iff_eq_add'] at hm
  refine ⟨_, ?_, fun M hM => ?_, fun Ω hPos22 j => hm ▸ (hP g Ω hPos22 a).2 m j⟩
  · rw [← Complex.ofReal_intCast, ← Complex.ofReal_add, ex, mul_right_comm, ← Complex.ofReal_mul,
      Complex.norm_exp_ofReal_mul_I]
  · obtain ⟨l, rfl⟩ := reduces_to_zero_iff.1 hM
    rcases eq_or_ne M 0 with rfl | h0
    · simp
    have hMNe : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h0
    rw [ex, ← Complex.exp_nat_mul, ← Complex.exp_int_mul_two_pi_mul_I
      (l.1 ⬝ᵥ m.2 - l.2 ⬝ᵥ m.1 + M * (m.1 ⬝ᵥ m.2)), scaledShiftPoint, sym_smul_left, sym_latticePoint]
    congr 1
    push_cast
    field_simp

theorem wronskian_norm_eq_of_reduces_to (hP : ThetaJetTranslationLaws) (hPos22 : CellAssignment Ω) {A A' : Option (Fin g) → V (Fin g)}
    (h : ∀ i, CongruentModLattice 1 (A i) (A' i)) : ‖jetDeterminant Ω A‖ = ‖jetDeterminant Ω A'‖ := by
  choose η h1 _ h2 using fun i => (h i).exists_unit_phase_mul_jets hP
  have h3 : jetDeterminant Ω A = (∏ i, η i) * jetDeterminant Ω A' := by
    simp only [jetDeterminant, h2 _ Ω hPos22]
    exact det_mul_column η _
  simp [h3, h1]

theorem det_scaled_jets_eq_prod_mul_wronskian (Ω : Matrix (Fin g) (Fin g) ℂ) (η : Option (Fin g) → ℂ) (A : Option (Fin g) → V (Fin g)) :
    (of fun i j => η i * jets Ω (A i) j).det = (∏ i, η i) * jetDeterminant Ω A := by
  exact det_mul_column η _

theorem norm_exp_real_eq_one2 (t : ℝ) : ‖ex t‖ = 1 := by
  rw [ex, mul_right_comm, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]

theorem ThetaReductionDomain.exists_nonzero_translated_wronskian (hP : ThetaJetTranslationLaws) (hA : ThetaTransformationAlongForwardSteps) (h : ThetaReductionDomain N R F) (hN : N ≠ 0)
    (hPos22 : CellAssignment Ω) (a : V (Fin g)) : ∃ I : Option (Fin g) → LayeredIndex (Fin g) N, (jetDeterminant Ω fun i => a + point2 (I i)) ≠ 0 := by
  obtain ⟨Ω', hF, hs⟩ := h.reduce Ω hPos22
  obtain ⟨γ, -, c, hc, -, hw⟩ := hA g Ω Ω' hPos22 hs
  obtain ⟨c', C, s, t, hc', -, hd⟩ := h.decay
  obtain ⟨I, hI⟩ := (hd Ω' hF).1 (γ.map a)
  choose I' hI' using fun i => γ.exists_point_of_nested_bound a hN (I i)
  rw [← wronskian_norm_eq_of_reduces_to hP (h.siegelProof Ω' hF) hI'] at hI
  refine ⟨I', fun h0 => ?_⟩
  have h1 := hw fun i => a + point2 (I' i)
  rw [h0, zero_pow four_ne_zero] at h1
  exact pow_ne_zero 4 (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hc) (Finset.prod_ne_zero_iff.2 fun i _ =>
    norm_ne_zero_iff.1 ((γ.norm_phase _).trans_ne one_ne_zero)))
    (norm_pos_iff.1 ((mul_pos hc' (Real.exp_pos _)).trans_le hI))) h1.symm

theorem ThetaReductionDomain.theta_nonvanishing_of_reduction (hP : ThetaJetTranslationLaws) (hA : ThetaTransformationAlongForwardSteps) (h : ThetaReductionDomain N R F) (hN : N ≠ 0) :
    TangentDeterminantNonzero g N := by
  intro Ω hPos22 a h0
  obtain ⟨I, hI⟩ := h.exists_nonzero_translated_wronskian hP hA hN hPos22 a
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => ex_ne_zero _) hI
    ((det_scaled_jets_eq_prod_mul_wronskian Ω (fun i => ex (sym (point2 (I i)) a)) fun i => a + point2 (I i)).symm.trans (congrFun h0 I))

theorem exists_nonvanishing_quarter_cover (hP : ThetaJetTranslationLaws) (hC : ThetaNonvanishingModuloHalfLattice) (hM : M ≠ 0) (h₄ : 4 ∣ M) (hPos22 : CellAssignment Ω) :
    ∃ χ : LayeredIndex (Fin g) 2 → LayeredIndex (Fin g) M, IsCharacteristicCover2 χ ∧ ∀ c, thetaChar Ω (point2 (χ c)) ≠ 0 := by
  have key (c : LayeredIndex (Fin g) 2) : ∃ b : LayeredIndex (Fin g) M, CongruentModLattice 2 (point2 b) (scaledShiftPoint 4 (up c)) ∧ thetaChar Ω (point2 b) ≠ 0 := by
    obtain ⟨a, ha, h0⟩ := hC g Ω hPos22 (scaledShiftPoint 4 (up c))
    obtain ⟨b, hb⟩ := ((ha.of_dvd3 hM (Dvd.dvd.trans (by norm_num) h₄)).trans
      ((reduces_to_zero_iff.2 ⟨_, rfl⟩).of_dvd3 hM h₄)).exists_point_of_nested_bound hM
    rw [zero_add] at hb
    obtain ⟨η, -, -, hη⟩ := hb.exists_unit_phase_mul_jets hP
    refine ⟨b, (hb.symm.of_dvd3 two_ne_zero (one_dvd 2)).trans ha, fun h => h0 ?_⟩
    rw [← (hP g Ω hPos22 a).1, hη Ω hPos22, (hP g Ω hPos22 _).1, h, mul_zero]
  choose χ h1 h2 using key
  refine ⟨χ, fun q hq => ?_, h2⟩
  obtain ⟨l, rfl⟩ := reduces_to_zero_iff.1 hq
  obtain ⟨c, l', rfl⟩ := exists_residue_plus_multiple two_ne_zero l
  refine ⟨c, (h1 c).trans (CongruentModLattice.symm ⟨l', ?_⟩)⟩
  rw [torsion_add2, add_sub_cancel_left, scaledShiftPoint, scaledShiftPoint, latticePoint_zsmul, smul_smul]
  norm_num

end PeriodLatticeRealization
