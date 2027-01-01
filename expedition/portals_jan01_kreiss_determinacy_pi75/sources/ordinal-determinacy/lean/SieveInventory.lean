import SieveExterior

namespace Sieve
universe u
variable {S : Type u} [Membership S S]

/-- Metatheoretic range of interpretations. No additional object-language
    large cardinal or choice assumptions are built into this predicate. -/
def Standard (V : Region S) :=
  closed V ∧ WellFounded (fun a b : {x // V x} => a.val ∈ b.val) ∧
    ∀ a b, V a → V b → (∀ x, x ∈ a ↔ x ∈ b) → a = b

def Inventory (V : Region S) :=
  Joint V ∧ A V ∧ B V ∧ C V ∧ D V ∧ E V ∧ F V ∧ G V ∧ SameWitness V ∧
  Words V ∧ Bare V ∧ (ZF V → criterion V)

#check @Joint
#check @SameWitness
#check @A
#check @B
#check @C
#check @D
#check @E
#check @F
#check @G
#check @Words
#check @Bare
#check @patterns
#check @criterion
#print axioms Inventory
#print axioms Standard
end Sieve
