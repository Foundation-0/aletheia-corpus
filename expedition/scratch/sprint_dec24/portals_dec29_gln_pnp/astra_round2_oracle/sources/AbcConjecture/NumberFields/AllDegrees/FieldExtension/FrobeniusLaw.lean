import AbcConjecture.NumberFields.AllDegrees.ScalarExtension
import AbcConjecture.NumberFields.AllDegrees.FieldExtension.FrobeniusLaw.ExtensionOfScalars

namespace AbcNumberFields.DegreeFree
open AbcFoundations

theorem exists_frobeniusArithReduction (A : Arith) (P : Nat.Primes) :
    ∃ r : Reduction A.toLeveledPartitionPartyModel (A.bars P) (Kbar P), ∀ {ι κ : Type} [Fintype ι] [Fintype κ]
      (t : Matrix κ ι (Kbar P)) (S : A.M.Sub ι),
      FiniteLengthSystem.lg (M := r.res.M) ((r.red S).map (t.map fun x => x ^ (P : ℕ))) = FiniteLengthSystem.lg (M := r.res.M) ((r.red S).map t) := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  obtain ⟨r, hr⟩ := exists_frobeniusReduction (K' := Kbar P) (restrictReduction (ZMod P) (arithReduction A P))
  exact ⟨r, fun t S => by simpa only [ZMod.card] using hr t S⟩

noncomputable def frobeniusReduction (A : Arith) (P : Nat.Primes) : Reduction A.toLeveledPartitionPartyModel (A.bars P) (Kbar P) :=
  (exists_frobeniusArithReduction A P).choose

noncomputable def _root_.AbcFoundations.Arith.withFrobenius (A : Arith) : Arith :=
  { A with
    res := fun P => (frobeniusReduction A P).res
    red := fun P => (frobeniusReduction A P).red
    reduction_length := fun P => (frobeniusReduction A P).reduction_length
    red_F := fun P => (frobeniusReduction A P).red_F
    red_act := fun P => (frobeniusReduction A P).red_act
    red_oplus := fun P => (frobeniusReduction A P).red_oplus
    red_map := fun P => (frobeniusReduction A P).red_map }

theorem frobeniusLaw_withFrobenius (A : Arith) : FrobeniusLaw A.withFrobenius :=
  fun P _ _ _ _ t S => (exists_frobeniusArithReduction A P).choose_spec t S

def _root_.AbcFoundations.Degree.withFrobenius {A : Arith} (d : Degree A) : Degree A.withFrobenius :=
  { d with }

theorem existsFrobeniusArith : ExistsFrobeniusArith := fun ⟨A⟩ => ⟨A.withFrobenius, frobeniusLaw_withFrobenius A⟩

end AbcNumberFields.DegreeFree
