/- Reading edition
Establishes closure of primitive recursive and computable natural number functions under
addition, multiplication, exponentiation, and factorial.
-/

import P.Hypersurfaces.E.EffectiveFormBoundsAndCertificates

set_option autoImplicit false

namespace SmoothHypersurfaces2.Vojta
namespace ArithmeticComputability

theorem primrec_pow : Primrec₂ fun a b : ℕ => a ^ b := Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem primrec_factorial2 : Primrec Nat.factorial :=
  (Primrec.nat_rec₁ (f := fun n ih : ℕ => (n + 1) * ih) 1
    (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd).to₂).of_eq fun n => by
    induction n with
    | zero => rfl
    | succ n ih => exact (congrArg ((n + 1) * ·) ih).trans (Nat.factorial_succ n).symm

end ArithmeticComputability

theorem arithmetic_computability : ArithmeticComputability2 := fun _ _ =>
  ⟨fun hf hg => ⟨Primrec.nat_add.comp hf hg, Primrec.nat_mul.comp hf hg, ArithmeticComputability.primrec_pow.comp hf hg, ArithmeticComputability.primrec_factorial2.comp hf⟩,
    fun hf hg => ⟨Primrec.nat_add.to_comp.comp hf hg, Primrec.nat_mul.to_comp.comp hf hg, ArithmeticComputability.primrec_pow.to_comp.comp hf hg,
      ArithmeticComputability.primrec_factorial2.to_comp.comp hf⟩⟩

end SmoothHypersurfaces2.Vojta
