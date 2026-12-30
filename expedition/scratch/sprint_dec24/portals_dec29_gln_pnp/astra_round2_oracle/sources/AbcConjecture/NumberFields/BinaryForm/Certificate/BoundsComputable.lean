module
public import AbcConjecture.NumberFields.BinaryForm.Certificate.ExponentsStatement

@[expose] public section

namespace AbcNumberFields.BinaryForm.Cert

namespace BoundsComputable

theorem four_pow_eq_iterate (n : ℕ) : 4 ^ n = (fun x : ℕ => 4 * x)^[n] 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ← ih, pow_succ, mul_comm]

theorem primrec_certificateDepth (q : ℕ) : Primrec (certificateDepth q) := by
  have hexp : Primrec fun l : ℕ => (l + massExp q + 1) / 2 :=
    Primrec.nat_div.comp
      (Primrec.nat_add.comp (Primrec.nat_add.comp .id (.const _)) (.const _)) (.const _)
  have hmul : Primrec₂ fun (_ : ℕ) (x : ℕ) => 4 * x :=
    Primrec.nat_mul.comp₂ (Primrec₂.const 4) Primrec₂.right
  refine (Primrec.nat_sub.comp (Primrec.nat_iterate hexp (.const 1) hmul) (.const 1)).of_eq
    fun l => ?_
  simp only [certificateDepth, four_pow_eq_iterate]

theorem primrec_start (q : ℕ) :
    Primrec fun l => 2 * (8 * (certificateDepth q l + 1) ^ 2 * (l + (auxConst q + 2))) := by
  have hsucc : Primrec fun l => certificateDepth q l + 1 :=
    Primrec.nat_add.comp (primrec_certificateDepth q) (.const 1)
  refine (Primrec.nat_mul.comp (.const 2) (Primrec.nat_mul.comp
    (Primrec.nat_mul.comp (.const 8) (Primrec.nat_mul.comp hsucc hsucc))
    (Primrec.nat_add.comp .id (.const (auxConst q + 2))))).of_eq fun l => ?_
  simp only [sq, id]

theorem primrec_certificateDegree (q : ℕ) : Primrec (certificateDegree q) :=
  have pow : Primrec₂ fun a b : ℕ => a ^ b := Primrec₂.unpaired'.1 Nat.Primrec.pow
  pow.comp (Primrec.nat_add.comp (primrec_start q) (.const 1))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 4) (primrec_certificateDepth q)) (.const 2))

end BoundsComputable

open BoundsComputable in
theorem boundsComputable : BoundsComputable :=
  fun q => ⟨(primrec_certificateDepth q).to_comp, (primrec_certificateDegree q).to_comp⟩

end AbcNumberFields.BinaryForm.Cert
