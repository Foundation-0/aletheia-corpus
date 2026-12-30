module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.Statements

@[expose] public section

namespace AbcNumberFields.ThetaHeights

private lemma twistExponent_eq_ofReal {g : ℕ} (M k : ℕ) (c : Characteristic g M) :
    (∑ j, ((c.1 j : ℕ) : ℂ) * ((k * (c.2 j : ℕ) / M : ℕ) : ℂ) / M) =
      ((∑ j, ((c.1 j : ℕ) : ℝ) * ((k * (c.2 j : ℕ) / M : ℕ) : ℝ) / M : ℝ) : ℂ) := by
  push_cast
  rfl

private lemma norm_twistScalar {g : ℕ} (M k : ℕ) (c : Characteristic g M) :
    ‖twistScalar M k c‖ = 1 := by
  rw [twistScalar, twistExponent_eq_ofReal]
  set r : ℝ := ∑ j, ((c.1 j : ℕ) : ℝ) * ((k * (c.2 j : ℕ) / M : ℕ) : ℝ) / M
  have h : 2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) = ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma twistCharacteristic_one {g M : ℕ} (hM : 0 < M) (c : Characteristic g M) :
    twistCharacteristic hM 1 c = c := by
  refine Prod.ext rfl ?_
  funext j
  exact Fin.ext (by simp [twistCharacteristic, Nat.mod_eq_of_lt (c.2 j).isLt])

private lemma twistScalar_one {g M : ℕ} (c : Characteristic g M) : twistScalar M 1 c = 1 := by
  have h : ∀ j, ((c.2 j : ℕ) / M : ℕ) = 0 := fun j => Nat.div_eq_of_lt (c.2 j).isLt
  simp [twistScalar, h]

theorem twistScalarFacts_holds : TwistScalarFacts :=
  fun _ _ hM k => ⟨norm_twistScalar _ k, twistCharacteristic_one hM, twistScalar_one⟩

end AbcNumberFields.ThetaHeights
