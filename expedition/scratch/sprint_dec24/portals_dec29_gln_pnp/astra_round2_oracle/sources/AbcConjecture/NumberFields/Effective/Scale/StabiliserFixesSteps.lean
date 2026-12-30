import AbcConjecture.NumberFields.Effective.Scale.StatementPrerequisites
import AbcConjecture.NumberFields.Effective.Scale.Arithmetic

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Scale
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.E.Rep AbcNumberFields.E.Exact
open AbcNumberFields.G (Blk BlockVariableName)

theorem isUnit_prime_cast_pow {P q : Nat.Primes} (h : P ≠ q) (n : ℕ) :
    IsUnit (((q : ℕ) : ZMod ((P : ℕ) ^ n))) := by
  refine (ZMod.isUnit_iff_coprime _ _).2 (Nat.Coprime.pow_right n ((Nat.coprime_primes q.2 P.2).2 ?_))
  exact fun e => h (Subtype.ext e.symm)

theorem fixFactsOf : FixFactsOf := by
  intro _ hframe A d n ι _ _ K dep τ a
  refine ⟨fun z s t b => ?_, fun U x hU => ?_⟩
  · intro P hP hPq E hE h hh
    have hF := (hframe ((P : ℕ) ^ n) a.q a.Mx z E (isUnit_prime_cast_pow hPq n)).1 hE
    obtain ⟨κ₁, l, hz⟩ := (K.S.exact P hP).zeta
    have hfix : (fun α => variableMap₂ h (auxiliaryPrimeFrame a.q a.Mx z E α)) = auxiliaryPrimeFrame a.q a.Mx z E := by
      funext α
      rcases α with ⟨β, _ | _⟩
      · funext ω
        show variableMap₂ h (E (β, false)) ω + ((z (G.Blk.l β) : ℤ) : ZMod ((P : ℕ) ^ n)) * variableMap₂ h (E (β, true)) ω =
          E (β, false) ω + ((z (G.Blk.l β) : ℤ) : ZMod ((P : ℕ) ^ n)) * E (β, true) ω
        rw [hh, hh]
      · funext ω
        show ((a.q : ℕ) : ZMod ((P : ℕ) ^ n)) ^ a.Mx (G.Blk.l β) * variableMap₂ h (E (β, true)) ω =
          ((a.q : ℕ) : ZMod ((P : ℕ) ^ n)) ^ a.Mx (G.Blk.l β) * E (β, true) ω
        rw [hh]
    show ((A.res P).act.hom h).app Unit ((K.S.ζ' P (auxiliaryPrimeFrame a.q a.Mx z E) (G.wt dep s t)).step b) =
      (K.S.ζ' P (auxiliaryPrimeFrame a.q a.Mx z E) (G.wt dep s t)).step b
    rw [← LeveledPartitionPartyModel.mv_step, ← LeveledPartitionPartyModel.smul_def, hz.equi _ _ h hF, hfix]
  · intro P hP hPq E hE h hh
    induction x with
    | atom i => exact hU i P hP hPq E hE h hh
    | sup x y ihx ihy =>
      show ((A.res P).act.hom h).app Unit (x.eval _ ⊔ y.eval _) = x.eval _ ⊔ y.eval _
      rw [PP.Hom.app_sup, ihx, ihy]
    | inf x y ihx ihy =>
      show ((A.res P).act.hom h).app Unit (x.eval _ ⊓ y.eval _) = x.eval _ ⊓ y.eval _
      rw [PP.Hom.app_inf, ihx, ihy]

end AbcNumberFields.E.Scale
