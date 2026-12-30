import AbelianVarieties.EffectiveTheta.Tangent.Defs
import AbelianVarieties.ThetaFunctions.ThetaSeries.TorsionValues

namespace ThetaBound

open AnalyticThetaSeries.K Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν]

omit [Fintype ν] [DecidableEq ν] in
theorem Congruent.refl (n : ℕ) (a : V ν) : Congruent n a a :=
  ⟨0, by rw [torsion, ThetaTorsionValues.lat_zero, smul_zero, sub_self]⟩

omit [Fintype ν] [DecidableEq ν] in
theorem Congruent.trans {n : ℕ} {a b c : V ν} (h : Congruent n a b) (h' : Congruent n b c) :
    Congruent n a c := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨l', hl'⟩ := h'
  exact ⟨l + l', by rw [← sub_add_sub_cancel a b c, hl, hl', torsion, torsion, torsion, ThetaTorsionValues.lat_add, smul_add]⟩

omit [Fintype ν] [DecidableEq ν] in
theorem Congruent.of_two {n : ℕ} {a b : V ν} (hn : Even n) (h0 : n ≠ 0) (h : Congruent 2 a b) :
    Congruent n a b := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨k, rfl⟩ := hn
  have k0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  refine ⟨(k : ℤ) • l, ?_⟩
  rw [hl, torsion, torsion, ThetaTorsionValues.lat_smul, smul_smul]
  congr 1
  push_cast
  rw [← two_mul]
  field_simp

omit [Fintype ν] [DecidableEq ν] in
theorem Move.exists_map_torsion (γ : Move ν) {M : ℕ} (hM : Even M) (h0 : M ≠ 0)
    (l : (ν → ℤ) × (ν → ℤ)) : ∃ l', γ.map (torsion M l) = torsion M l' := by
  obtain ⟨l', hl⟩ := ((γ.congruent M (torsion M l) 0).2 ⟨l, sub_zero _⟩).trans (γ.map_zero.of_two hM h0)
  exact ⟨l', by rwa [sub_zero] at hl⟩

theorem Move.exists_refl : ∃ γ : Move ν, ∀ Ω, γ.Carries Ω Ω :=
  ⟨⟨Equiv.refl _, fun _ => 1, fun _ _ _ => Iff.rfl, Congruent.refl _ _, fun _ => norm_one,
    fun _ _ _ => one_pow _⟩, fun Ω => ⟨1, one_ne_zero, fun a => by simp, fun A => by simp⟩⟩

theorem Move.exists_trans (γ δ : Move ν) :
    ∃ ε : Move ν, ∀ Ω W Z, γ.Carries Ω W → δ.Carries W Z → ε.Carries Ω Z := by
  refine ⟨⟨γ.map.trans δ.map, fun a => γ.phase a * δ.phase (γ.map a),
    fun n a a' => (δ.congruent n _ _).trans (γ.congruent n a a'),
    ((δ.congruent 2 _ _).2 γ.map_zero).trans δ.map_zero,
    fun a => by rw [norm_mul, γ.norm_phase, δ.norm_phase, one_mul], fun M l hM => ?_⟩, ?_⟩
  · obtain rfl | h0 := eq_or_ne M 0
    · exact pow_zero _
    · obtain ⟨l', hl⟩ := γ.exists_map_torsion hM h0 l
      rw [mul_pow, hl, γ.phase_pow M l hM, δ.phase_pow M l' hM, one_mul]
  · rintro Ω W Z ⟨c, c0, h₁, h₂⟩ ⟨d, d0, k₁, k₂⟩
    refine ⟨c * d, mul_ne_zero c0 d0, fun a => ?_, fun A => ?_⟩
    · rw [h₁, k₁]
      simp only [Equiv.trans_apply]
      ring
    · rw [h₂, mul_pow, k₂]
      simp only [Equiv.trans_apply, Finset.prod_mul_distrib]
      ring

end ThetaBound
