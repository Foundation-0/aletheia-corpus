/- Reading edition
Shows that characteristic changes preserve positive even-level lattice points and that
compatible theta transformations admit identity and composition operations.
-/

import P.Periods.T.ThetaReductionAndTransformationCriteria
import P.AdditionalResults.A.AlgebraicityOfThetaTorsionValues

namespace PeriodLatticeRealization

open Transcendence.K Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν]

omit [Fintype ν] [DecidableEq ν] in
theorem CongruentModLattice.refl2 (n : ℕ) (a : V ν) : CongruentModLattice n a a :=
  ⟨0, by rw [scaledShiftPoint, PiIExponential.latticePoint_zero, smul_zero, sub_self]⟩

omit [Fintype ν] [DecidableEq ν] in
theorem CongruentModLattice.trans {n : ℕ} {a b c : V ν} (h : CongruentModLattice n a b) (h' : CongruentModLattice n b c) :
    CongruentModLattice n a c := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨l', hl'⟩ := h'
  exact ⟨l + l', by rw [← sub_add_sub_cancel a b c, hl, hl', scaledShiftPoint, scaledShiftPoint, scaledShiftPoint, PiIExponential.latticePoint_add, smul_add]⟩

omit [Fintype ν] [DecidableEq ν] in
theorem CongruentModLattice.of_level_two_of_even {n : ℕ} {a b : V ν} (hn : Even n) (h0 : n ≠ 0) (h : CongruentModLattice 2 a b) :
    CongruentModLattice n a b := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨k, rfl⟩ := hn
  have hCastNeZero : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  refine ⟨(k : ℤ) • l, ?_⟩
  rw [hl, scaledShiftPoint, scaledShiftPoint, PiIExponential.latticePoint_zsmul, smul_smul]
  congr 1
  push_cast
  rw [← two_mul]
  field_simp

omit [Fintype ν] [DecidableEq ν] in
theorem ThetaCharTransformation.map_even_level_lattice_point (γ : ThetaCharTransformation ν) {M : ℕ} (hM : Even M) (h0 : M ≠ 0)
    (l : (ν → ℤ) × (ν → ℤ)) : ∃ l', γ.map (scaledShiftPoint M l) = scaledShiftPoint M l' := by
  obtain ⟨l', hl⟩ := ((γ.reducesTo_map M (scaledShiftPoint M l) 0).2 ⟨l, sub_zero _⟩).trans (γ.map_zero.of_level_two_of_even hM h0)
  exact ⟨l', by rwa [sub_zero] at hl⟩

theorem ThetaCharTransformation.exists_identity_change : ∃ γ : ThetaCharTransformation ν, ∀ Ω, γ.AffineCompatible Ω Ω :=
  ⟨⟨Equiv.refl _, fun _ => 1, fun _ _ _ => Iff.rfl, CongruentModLattice.refl2 _ _, fun _ => norm_one,
    fun _ _ _ => one_pow _⟩, fun Ω => ⟨1, one_ne_zero, fun a => by simp, fun A => by simp⟩⟩

theorem ThetaCharTransformation.exists_composite_change (γ δ : ThetaCharTransformation ν) :
    ∃ ε : ThetaCharTransformation ν, ∀ Ω W Z, γ.AffineCompatible Ω W → δ.AffineCompatible W Z → ε.AffineCompatible Ω Z := by
  refine ⟨⟨γ.map.trans δ.map, fun a => γ.phase a * δ.phase (γ.map a),
    fun n a a' => (δ.reducesTo_map n _ _).trans (γ.reducesTo_map n a a'),
    ((δ.reducesTo_map 2 _ _).2 γ.map_zero).trans δ.map_zero,
    fun a => by rw [norm_mul, γ.norm_phase, δ.norm_phase, one_mul], fun M l hM => ?_⟩, ?_⟩
  · obtain rfl | h0 := eq_or_ne M 0
    · exact pow_zero _
    · obtain ⟨l', hl⟩ := γ.map_even_level_lattice_point hM h0 l
      rw [mul_pow, hl, γ.hPhasePow M l hM, δ.hPhasePow M l' hM, one_mul]
  · rintro Ω W Z ⟨c, c0, h₁, h₂⟩ ⟨d, d0, k₁, k₂⟩
    refine ⟨c * d, mul_ne_zero c0 d0, fun a => ?_, fun A => ?_⟩
    · rw [h₁, k₁]
      simp only [Equiv.trans_apply]
      ring
    · rw [h₂, mul_pow, k₂]
      simp only [Equiv.trans_apply, Finset.prod_mul_distrib]
      ring

end PeriodLatticeRealization
