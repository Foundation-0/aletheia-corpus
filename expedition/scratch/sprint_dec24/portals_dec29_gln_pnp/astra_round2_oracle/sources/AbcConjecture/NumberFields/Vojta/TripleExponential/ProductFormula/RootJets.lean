module

public import AbcConjecture.NumberFields.Vojta.TripleExponential.ProductFormula
public import AbcConjecture.NumberFields.SharpDiscriminant.EffectiveDescent.PrimeIdentity

@[expose] public section

namespace AbcNumberFields.V.Four
open AbcNumberFields.V.Cover

private theorem rootBound_le_pow (N c n : ℕ) : rootBound N c n ≤ 2 * c * (N + 2) ^ n := by
  induction n with
  | zero => simp only [rootBound, pow_zero]; omega
  | succ n ih =>
    rw [rootBound, pow_succ]
    nlinarith [Nat.mul_le_mul_left (N + 1) ih,
      Nat.le_mul_of_pos_right (2 * c) (show 0 < (N + 2) ^ n by positivity)]

private theorem mul_pow_le_leastPolyDominating {a N c n : ℕ} (hn : n ≤ a) :
    2 * c * (N + 2) ^ n ≤ fair a (N + c) := by
  set B := a + (N + c) + 2 with hB
  have h1 : 1 ≤ B := by omega
  have h2 : 2 * c ≤ B ^ 2 := by nlinarith
  have h3 : (N + 2) ^ n ≤ B ^ a :=
    (Nat.pow_le_pow_left (by omega) n).trans (Nat.pow_le_pow_right h1 hn)
  have h4 : 2 + a ≤ (a + 10) ^ 2 := by nlinarith
  calc 2 * c * (N + 2) ^ n ≤ B ^ 2 * B ^ a := Nat.mul_le_mul h2 h3
    _ = B ^ (2 + a) := (pow_add B 2 a).symm
    _ ≤ B ^ ((a + 10) ^ 2) := Nat.pow_le_pow_right h1 h4
    _ = fair a (N + c) := rfl

private theorem leastDominatingBound_le_of_step {a : ℕ} {G G' : ℕ → ℕ} (h : Step a G G') (b : ℕ) :
    fair a b ≤ G' b := by
  obtain ⟨⟨hmono, hfair⟩, hit⟩ := h
  have hid : id ≤ G := fun x =>
    ((show x ≤ a + x + 2 by omega).trans (Nat.le_self_pow (by positivity) _)).trans (hfair x)
  have h8 : b ≤ G^[8] b := Function.id_le_iterate_of_id_le hid 8 b
  calc fair a b ≤ G b := hfair b
    _ ≤ G (G^[8] b) := hmono h8
    _ = G^[9] b := (Function.iterate_succ_apply' G 8 b).symm
    _ ≤ G' b := hit b

theorem rootJetsPowerOf_holds : RootJetsPowerOf := by
  intro a G G' h N c n hn
  exact ⟨rootBound N c n, (rootBound_le_pow N c n).trans ((mul_pow_le_leastPolyDominating hn).trans
    (leastDominatingBound_le_of_step h _)), AbcNumberFields.SharpDiscriminant.Loc.Sized.rootJets_at spanLaws N c n⟩

end AbcNumberFields.V.Four

end
