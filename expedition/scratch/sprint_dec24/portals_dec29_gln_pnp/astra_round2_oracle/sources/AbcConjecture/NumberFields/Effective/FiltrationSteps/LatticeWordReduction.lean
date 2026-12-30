module

public import AbcConjecture.NumberFields.Effective.FiltrationSteps.NormalIntervals
import AbcConjecture.Foundations.Places.FiltrationHeights.Local

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace AbcNumberFields.E.Steps
open AbcFoundations AbcFoundations.Heights AbcFoundations.WittJets HCone ValLat

private theorem val_red_eq (A : Arith) (P : Nat.Primes) (U : A.M.Sub Unit) : val (A.red P U) = val U := A.reduction_length P U

private theorem val_red_sup_sub_le (A : Arith) (d : Degree A) (P : Nat.Primes) {U U' : A.M.Sub Unit}
    (h : A.Word U) (h' : A.Word U') :
    val (A.red P (U ⊔ U')) - val (A.red P U ⊔ A.red P U') ≤ A.supDef P U U' := by
  have fin := Arith.tauAtE_ne_top P
    (d.summable (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) _ (Arith.word_osum_of_word h h'))
  have cast : ∀ (K : Type) [CommRing K],
      intCastMatrix₂ K (Matrix.fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) = Matrix.fromCols 1 1 :=
    fun K _ => by ext i (j | j) <;> simp
  obtain ⟨le, index⟩ := A.red_map P (Matrix.fromCols (1 : Matrix Unit Unit ℤ) 1) (Arith.subDirectSum U U')
  have bound := ENNReal.toReal_mono fin index
  rw [FiniteLengthSystem.toReal_rel_of_le le, ← Arith.tauAt_eq, ← Arith.supDef_eq] at bound
  simpa only [Arith.subDirectSum, cast, A.red_oplus, PP.Sub.map_fromCols, PP.Sub.map_one, FiniteLengthSystem.val_eq_length] using bound

theorem d1_red_sup_inf_le : R1 := by
  intro A d P U U' h h'
  have bound := val_red_sup_sub_le A d P h h'
  rw [d1_comm, d1_of_le ((A.red P).mono.le_map_sup U U'), d1_of_le ((A.red P).mono.map_inf_le U U')]
  refine ⟨bound, ?_⟩
  have above := modular U U'
  have below := modular (A.red P U) (A.red P U')
  simp only [val_red_eq] at bound below ⊢
  linarith

private theorem d1_sup_sup_le {L : Type*} [Lattice L] [ValLat L] (a a' b b' : L) :
    d1 (a ⊔ a') (b ⊔ b') ≤ d1 a b + d1 a' b' := by
  have right := d1_sup_le a' b' b
  rw [sup_comm a', sup_comm b'] at right
  linarith [d1_triangle (a ⊔ a') (b ⊔ a') (b ⊔ b'), d1_sup_le a b a']

private theorem d1_inf_inf_le {L : Type*} [Lattice L] [ValLat L] (a a' b b' : L) :
    d1 (a ⊓ a') (b ⊓ b') ≤ d1 a b + d1 a' b' := by
  have right := d1_inf_le a' b' b
  rw [inf_comm a', inf_comm b'] at right
  linarith [d1_triangle (a ⊓ a') (b ⊓ a') (b ⊓ b'), d1_inf_le a b a']

private theorem word_eval (A : Arith) {α : Type} (f : α → A.M.Sub Unit) (x : LatticeWord α)
    (hx : x.All (fun a => A.Word (f a))) : A.Word (x.eval f) := by
  induction x with
  | atom a => exact hx
  | sup x y ih ih' => exact Arith.word_sup (ih hx.1) (ih' hx.2)
  | inf x y ih ih' => exact Arith.word_inf (ih hx.1) (ih' hx.2)

theorem d1_red_eval_le_of_d1_red_sup_inf : R2_of := by
  intro hR1 A d P α f V x hx
  induction x with
  | atom a =>
    show d1 (A.red P (f a)) (V a) ≤ d1 (A.red P (f a)) (V a) + 0
    linarith
  | sup x y ih ih' =>
    have e := hR1 A d P (x.eval f) (y.eval f) (word_eval A f x hx.1) (word_eval A f y hx.2)
    have t := d1_triangle (A.red P (x.eval f ⊔ y.eval f)) (A.red P (x.eval f) ⊔ A.red P (y.eval f))
      (x.eval V ⊔ y.eval V)
    have s := d1_sup_sup_le (A.red P (x.eval f)) (A.red P (y.eval f)) (x.eval V) (y.eval V)
    have i1 := ih hx.1
    have i2 := ih' hx.2
    show d1 (A.red P (x.eval f ⊔ y.eval f)) (x.eval V ⊔ y.eval V) ≤
      (sumAt (fun a => d1 (A.red P (f a)) (V a)) x + sumAt (fun a => d1 (A.red P (f a)) (V a)) y) +
      (redDef A P f x + redDef A P f y + A.supDef P (x.eval f) (y.eval f))
    linarith [e.1]
  | inf x y ih ih' =>
    have e := hR1 A d P (x.eval f) (y.eval f) (word_eval A f x hx.1) (word_eval A f y hx.2)
    have t := d1_triangle (A.red P (x.eval f ⊓ y.eval f)) (A.red P (x.eval f) ⊓ A.red P (y.eval f))
      (x.eval V ⊓ y.eval V)
    have s := d1_inf_inf_le (A.red P (x.eval f)) (A.red P (y.eval f)) (x.eval V) (y.eval V)
    have i1 := ih hx.1
    have i2 := ih' hx.2
    show d1 (A.red P (x.eval f ⊓ y.eval f)) (x.eval V ⊓ y.eval V) ≤
      (sumAt (fun a => d1 (A.red P (f a)) (V a)) x + sumAt (fun a => d1 (A.red P (f a)) (V a)) y) +
      (redDef A P f x + redDef A P f y + A.supDef P (x.eval f) (y.eval f))
    linarith [e.2]

end AbcNumberFields.E.Steps
