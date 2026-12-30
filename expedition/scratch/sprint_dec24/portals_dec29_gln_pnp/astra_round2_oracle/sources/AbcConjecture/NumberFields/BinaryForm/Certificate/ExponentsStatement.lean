module
public import AbcConjecture.NumberFields.BinaryForm.Certificate.Defs

@[expose] public section

namespace AbcNumberFields.BinaryForm.Cert

def CountNumerals : Prop :=
  ∀ q : ℕ, 8 * (q + 1) * 2 ≤ 2 ^ massExp q ∧ 8 * (q + 1) * 2 * 2 ^ 2 * 2 ^ ((massExp q + 1) * 2) ≤ 2 ^ massExp' q

def BoundsComputable : Prop := ∀ q : ℕ, Computable (certificateDepth q) ∧ Computable (certificateDegree q)

end AbcNumberFields.BinaryForm.Cert
