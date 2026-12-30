import AbcConjecture.NumberFields.Effective.RulesAtOnePrime.LengthStatement

namespace AbcNumberFields.E.MachineQ.RulesAtPrimeProofs
open AbcFoundations
open AbcFoundations.WittJets (LatticeWord)
open AbcFoundations.WittJets.AutomorphicFormDictionary (wordSize₂)

theorem tightWord : TightWord := by
  intro T s m dp w ε L v x hx hw
  induction x with
  | atom a =>
    have h := L.tight v a hx.1 hx.2
    show -((3 * ((1 : ℕ) : ℝ) - 2) * ε) ≤ L.Ψ v (L.val a)
    push_cast
    linarith
  | sup x y ih ih' =>
    have hxy : x.All (fun a => At.IsOccurringAtom T m a ∧ At.For T v a) ∧ y.All (fun a => At.IsOccurringAtom T m a ∧ At.For T v a) := hx
    have hw' : wordSize₂ x + wordSize₂ y ≤ w := hw
    have hok : (LatticeWord.inf x y).All (At.IsOccurringAtom T m) :=
      (⟨hxy.1.mono fun _ h => h.1, hxy.2.mono fun _ h => h.1⟩ :
        x.All (At.IsOccurringAtom T m) ∧ y.All (At.IsOccurringAtom T m))
    have ht : L.Ψ v (x.eval L.val ⊓ y.eval L.val) ≤ ε := L.top v (LatticeWord.inf x y) hok hw'
    have hs := L.super v x y
    have hio := L.iota_nonneg₂ x y
    have hx' := ih hxy.1 (by omega)
    have hy' := ih' hxy.2 (by omega)
    show -((3 * ((wordSize₂ x + wordSize₂ y : ℕ) : ℝ) - 2) * ε) ≤ L.Ψ v (x.eval L.val ⊔ y.eval L.val)
    push_cast
    linarith
  | inf x y ih ih' =>
    have hxy : x.All (fun a => At.IsOccurringAtom T m a ∧ At.For T v a) ∧ y.All (fun a => At.IsOccurringAtom T m a ∧ At.For T v a) := hx
    have hw' : wordSize₂ x + wordSize₂ y ≤ w := hw
    have hok : (LatticeWord.sup x y).All (At.IsOccurringAtom T m) :=
      (⟨hxy.1.mono fun _ h => h.1, hxy.2.mono fun _ h => h.1⟩ :
        x.All (At.IsOccurringAtom T m) ∧ y.All (At.IsOccurringAtom T m))
    have ht : L.Ψ v (x.eval L.val ⊔ y.eval L.val) ≤ ε := L.top v (LatticeWord.sup x y) hok hw'
    have hs := L.super v x y
    have hio := L.iota_nonneg₂ x y
    have hx' := ih hxy.1 (by omega)
    have hy' := ih' hxy.2 (by omega)
    show -((3 * ((wordSize₂ x + wordSize₂ y : ℕ) : ℝ) - 2) * ε) ≤ L.Ψ v (x.eval L.val ⊓ y.eval L.val)
    push_cast
    linarith

theorem ioLeOf : IotaWordBoundReduction := by
  intro hT T s m dp w ε L hε v x x' hx hx' hw
  have hok : ∀ y : LatticeWord (At T), y.All (fun a => At.IsOccurringAtom T m a ∧ At.For T v a) → y.All (At.IsOccurringAtom T m) :=
    fun y hy => hy.mono fun _ h => h.1
  have hsup : L.Ψ v (x.eval L.val ⊔ x'.eval L.val) ≤ ε :=
    L.top v (LatticeWord.sup x x') (⟨hok x hx, hok x' hx'⟩ : x.All (At.IsOccurringAtom T m) ∧ x'.All (At.IsOccurringAtom T m)) hw
  have hinf : L.Ψ v (x.eval L.val ⊓ x'.eval L.val) ≤ ε :=
    L.top v (LatticeWord.inf x x') (⟨hok x hx, hok x' hx'⟩ : x.All (At.IsOccurringAtom T m) ∧ x'.All (At.IsOccurringAtom T m)) hw
  have hs := L.super v x x'
  have h1 := hT T s m dp w ε L v x hx (by omega)
  have h2 := hT T s m dp w ε L v x' hx' (by omega)
  have hcast : ((wordSize₂ x : ℝ) + (wordSize₂ x' : ℝ)) * ε ≤ (w : ℝ) * ε :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hw) hε
  nlinarith

end AbcNumberFields.E.MachineQ.RulesAtPrimeProofs
