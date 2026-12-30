module
public import AbcConjecture.NumberFields.BinaryForm.Certificate.ExponentsStatement

@[expose] public section

namespace AbcNumberFields.BinaryForm.Cert

namespace CountNumerals

theorem succ_le_two_pow (q : ℕ) : q + 1 ≤ 2 ^ q := Nat.lt_two_pow_self

end CountNumerals

theorem countNumerals : CountNumerals := by
  intro q
  have h := CountNumerals.succ_le_two_pow q
  unfold massExp massExp'
  constructor
  · calc 8 * (q + 1) * 2 = 16 * (q + 1) := by ring
      _ ≤ 16 * 2 ^ q := Nat.mul_le_mul_left 16 h
      _ = 2 ^ (q + 4) := by ring
  · calc 8 * (q + 1) * 2 * 2 ^ 2 * 2 ^ ((q + 4 + 1) * 2) = (q + 1) * 2 ^ (2 * q + 16) := by ring
      _ ≤ 2 ^ q * 2 ^ (2 * q + 16) := Nat.mul_le_mul_right _ h
      _ = 2 ^ (3 * q + 16) := by ring

end AbcNumberFields.BinaryForm.Cert
