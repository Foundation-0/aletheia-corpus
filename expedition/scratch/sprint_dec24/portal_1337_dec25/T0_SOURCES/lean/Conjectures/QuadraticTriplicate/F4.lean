import Conjectures.QuadraticTriplicate.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FinCases

/-!
# The field with four elements and quadratic forms commuting with an order-three action
-/

set_option linter.unusedSectionVars false

namespace Conjectures.QuadraticTriplicate

open Finset

/-- The field with four elements, `re + im * ω` with `ω ^ 2 = ω + 1`. -/
structure F4 where
  re : ZMod 2
  im : ZMod 2
  deriving DecidableEq

namespace F4

instance : Fintype F4 :=
  Fintype.ofEquiv (ZMod 2 × ZMod 2)
    { toFun := fun p => ⟨p.1, p.2⟩, invFun := fun x => (x.re, x.im),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }

instance : Zero F4 := ⟨⟨0, 0⟩⟩
instance : One F4 := ⟨⟨1, 0⟩⟩
instance : Add F4 := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Neg F4 := ⟨fun x => x⟩
instance : Mul F4 :=
  ⟨fun x y => ⟨x.re * y.re + x.im * y.im, x.re * y.im + x.im * y.re + x.im * y.im⟩⟩
instance : Inv F4 := ⟨fun x => x * x⟩

instance : CommRing F4 where
  add_assoc := by decide
  zero_add := by decide
  add_zero := by decide
  add_comm := by decide
  neg_add_cancel := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  left_distrib := by decide
  right_distrib := by decide
  mul_comm := by decide
  zero_mul := by decide
  mul_zero := by decide
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Field F4 where
  inv := Inv.inv
  exists_pair_ne := ⟨0, 1, by decide⟩
  mul_inv_cancel := by decide
  inv_zero := by decide
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl

/-- A root of `X ^ 2 + X + 1`. -/
def w : F4 := ⟨0, 1⟩

lemma add_self (x : F4) : x + x = 0 := by revert x; decide

instance : CharP F4 2 := CharTwo.of_one_ne_zero_of_two_eq_zero (by decide) (by decide)

lemma card : Fintype.card F4 = 4 := by decide

lemma w_sq : w * w = w + 1 := by decide

lemma mk_eq (a b : ZMod 2) : (⟨a, b⟩ : F4) = ⟨a, 0⟩ + w * ⟨b, 0⟩ := by
  revert a b; decide

lemma cases (c : F4) : c = 0 ∨ c = 1 ∨ c = w ∨ c = w * w := by revert c; decide

@[simp] lemma add_re (x y : F4) : (x + y).re = x.re + y.re := rfl
@[simp] lemma add_im (x y : F4) : (x + y).im = x.im + y.im := rfl
@[simp] lemma zero_re : (0 : F4).re = 0 := rfl
@[simp] lemma zero_im : (0 : F4).im = 0 := rfl

end F4

open F4

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

/-- A linear map satisfying `J ^ 2 + J + 1 = 0`. -/
def Rot (J : V →+ V) : Prop := ∀ x, J (J x) + J x + x = 0

namespace Rot

variable {J : V →+ V} (hJ : Rot J)
include hJ

lemma sq (x : V) : J (J x) = x + J x := by
  have h := hJ x
  have h2 : J (J x) + (J x + x) = 0 := by rw [← add_assoc]; exact h
  rw [add_eq_zero_iff_eq'] at h2
  rw [h2, add_comm]

lemma cube (x : V) : J (J (J x)) = x := by
  rw [hJ.sq x, map_add, hJ.sq x, add_comm x, ← add_assoc, QuadraticTriplicate.add_self, zero_add]

lemma injective : Function.Injective J := fun x y h => by
  rw [← hJ.cube x, ← hJ.cube y, h]

lemma eq_zero_iff (x : V) : J x = 0 ↔ x = 0 :=
  ⟨fun h => hJ.injective (by rw [h, map_zero]), fun h => by rw [h, map_zero]⟩

lemma ne_self {x : V} (hx : x ≠ 0) : J x ≠ x := by
  intro h
  have := hJ x
  rw [h, h, QuadraticTriplicate.add_self, zero_add] at this
  exact hx this

end Rot

/-- Multiplication by an element of `F4`, with `w` acting as `J`. -/
def sm (J : V →+ V) (c : F4) (x : V) : V :=
  (if c.re = 1 then x else 0) + (if c.im = 1 then J x else 0)

lemma sm_zero (J : V →+ V) (x : V) : sm J 0 x = 0 := by simp [sm]

lemma sm_one (J : V →+ V) (x : V) : sm J 1 x = x := by
  have h1 : (1 : F4).re = 1 := rfl
  have h2 : (1 : F4).im = 0 := rfl
  simp [sm, h1, h2]

lemma sm_w (J : V →+ V) (x : V) : sm J w x = J x := by simp [sm, w]

lemma sm_w_sq (J : V →+ V) (x : V) : sm J (w * w) x = x + J x := by
  have h1 : (w * w).re = 1 := by decide
  have h2 : (w * w).im = 1 := by decide
  simp [sm, h1, h2]

/-- `A` is linear over `F4`. -/
def IsLin (J : V →+ V) (A : V →+ F4) : Prop := ∀ x, A (J x) = w * A x

lemma IsLin.sm {J : V →+ V} {A : V →+ F4} (hA : IsLin J A) (c : F4) (x : V) :
    A (sm J c x) = c * A x := by
  rcases F4.cases c with rfl | rfl | rfl | rfl
  · rw [sm_zero, map_zero, zero_mul]
  · rw [sm_one, one_mul]
  · rw [sm_w, hA]
  · rw [sm_w_sq, map_add, hA]
    have : (w * w : F4) = 1 + w := by decide
    rw [this]; ring

/-- The polar form of an `F4`-valued map. -/
def pol (h : V → F4) (x y : V) : F4 := h (x + y) + h x + h y

/-- A quadratic form over `F4`, for the structure given by `J`. -/
structure IsQF (J : V →+ V) (h : V → F4) : Prop where
  rot : ∀ x, h (J x) = w * w * h x
  add_left : ∀ x y z, pol h (x + y) z = pol h x z + pol h y z
  prot : ∀ x y, pol h (J x) y = w * pol h x y

lemma pol_comm (h : V → F4) (x y : V) : pol h x y = pol h y x := by
  unfold pol; rw [add_comm x y]; ring

namespace IsQF

variable {J : V →+ V} {h : V → F4} (hh : IsQF J h)
include hh

lemma add_right (x y z : V) : pol h x (y + z) = pol h x y + pol h x z := by
  rw [pol_comm, hh.add_left, pol_comm h y, pol_comm h z]

lemma zero : h 0 = 0 := by
  have h1 := hh.add_left 0 0 0
  simp only [pol, add_zero, F4.add_self, zero_add] at h1
  exact h1

lemma pol_zero_right (x : V) : pol h x 0 = 0 := by
  unfold pol; rw [add_zero, hh.zero, add_zero, F4.add_self]

lemma pol_self (x : V) : pol h x x = 0 := by
  unfold pol
  rw [QuadraticTriplicate.add_self, hh.zero, zero_add, F4.add_self]

lemma map_add (x y : V) : h (x + y) = h x + h y + pol h x y := by
  unfold pol
  linear_combination (-(h x) - h y) * (CharTwo.two_eq_zero (R := F4))

lemma sm (c : F4) (x : V) : h (sm J c x) = c * c * h x := by
  rcases F4.cases c with rfl | rfl | rfl | rfl
  · rw [sm_zero, hh.zero, zero_mul, zero_mul]
  · rw [sm_one, one_mul, one_mul]
  · rw [sm_w, hh.rot]
  · rw [sm_w_sq]
    have e : x + J x = J (J x) → h (x + J x) = w * w * (w * w * h x) := fun e => by
      rw [e, hh.rot, hh.rot]
    have h3 : h (x + J x) = w * h x := by
      -- expand the left side using the polar form
      have hpx : pol h x (J x) = w * pol h x x := by
        rw [pol_comm, hh.prot]
      rw [hh.map_add, hh.rot, hpx, hh.pol_self, mul_zero, add_zero]
      have : (w : F4) = 1 + w * w := by decide
      linear_combination (-(h x)) * this
    rw [h3]
    have : (w : F4) = w * w * (w * w) := by decide
    linear_combination (h x) * this

lemma pol_sm_left (c : F4) (x y : V) :
    pol h (Conjectures.QuadraticTriplicate.sm J c x) y = c * pol h x y := by
  have hz : pol h 0 y = 0 := by rw [pol_comm, hh.pol_zero_right]
  rcases F4.cases c with rfl | rfl | rfl | rfl
  · rw [sm_zero, hz, zero_mul]
  · rw [sm_one, one_mul]
  · rw [sm_w, hh.prot]
  · rw [sm_w_sq, hh.add_left, hh.prot]
    have : (w * w : F4) = 1 + w := by decide
    rw [this]; ring

lemma pol_sm_right (c : F4) (x y : V) :
    pol h x (Conjectures.QuadraticTriplicate.sm J c y) = c * pol h x y := by
  rw [pol_comm, hh.pol_sm_left, pol_comm]

end IsQF

/-- The binary quadratic maps with `g x + g (J x) + g (J (J x)) = 0`. -/
structure IsJQuad (J : V →+ V) (g : V → ZMod 2) : Prop where
  quad : ∀ x y z, polar g (x + y) z = polar g x z + polar g y z
  line : ∀ x, g x + g (J x) + g (J (J x)) = 0

/-- The `F4`-form attached to a binary quadratic. -/
def formOf (J : V →+ V) (g : V → ZMod 2) (x : V) : F4 := ⟨g (J x), g x⟩

lemma pol_formOf (J : V →+ V) (g : V → ZMod 2) (x y : V) :
    pol (formOf J g) x y = ⟨polar g (J x) (J y), polar g x y⟩ := by
  simp only [pol, formOf, polar, map_add]
  rfl

namespace IsJQuad

variable {J : V →+ V} {g : V → ZMod 2} (hg : IsJQuad J g) (hJ : Rot J)
include hg

lemma zero : g 0 = 0 := by
  have h := hg.line 0
  simp only [map_zero] at h
  revert h
  generalize g 0 = a
  revert a; decide

include hJ

lemma isQF : IsQF J (formOf J g) := by
  have rot : ∀ x, formOf J g (J x) = w * w * formOf J g x := by
    intro x
    have h := hg.line x
    have h2 : g (J (J x)) = g x + g (J x) := by
      revert h
      generalize g (J (J x)) = a
      generalize g (J x) = b
      generalize g x = c
      revert a b c; decide
    simp only [formOf, h2]
    generalize g (J x) = b
    generalize g x = c
    revert b c; decide
  have addl : ∀ x y z, pol (formOf J g) (x + y) z
      = pol (formOf J g) x z + pol (formOf J g) y z := by
    intro x y z
    rw [pol_formOf, pol_formOf, pol_formOf, map_add, hg.quad, hg.quad]
    rfl
  refine ⟨rot, addl, ?_⟩
  set h := formOf J g with hh
  have addr : ∀ x y z, pol h x (y + z) = pol h x y + pol h x z := by
    intro x y z
    rw [pol_comm, addl, pol_comm h y, pol_comm h z]
  have a : ∀ x y, pol h (J x) (J y) = w * w * pol h x y := by
    intro x y
    unfold pol
    rw [← _root_.map_add, rot, rot, rot]; ring
  have b : ∀ x y, pol h (x + J x) (y + J y) = w * pol h x y := by
    intro x y
    rw [← hJ.sq x, ← hJ.sq y, a, a]
    have : (w * w * (w * w) : F4) = w := by decide
    rw [← mul_assoc, this]
  have sw : ∀ x y, pol h x (J y) = pol h (J x) y := by
    intro x y
    have e := b x y
    rw [addl, addr, addr, a] at e
    have key : ∀ p q r : F4, p + q + (r + w * w * p) = w * p → q = r := by decide
    exact key _ _ _ e
  intro x y
  have e := a x y
  rw [← sw, hJ.sq, addr] at e
  have key : ∀ p q : F4, p + q = w * w * p → q = w * p := by decide
  rw [← sw]
  exact key _ _ e

end IsJQuad

/-- Counting the preimage of a set under a surjective additive map. -/
lemma card_preimage {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (φ : V →+ G)
    (hφ : Function.Surjective φ) (S : Finset G) :
    (univ.filter fun x => φ x ∈ S).card * Fintype.card G = Fintype.card V * S.card := by
  have hfib : ∀ a : G, (univ.filter fun x => φ x = a).card
      = (univ.filter fun x => φ x = 0).card := by
    intro a
    obtain ⟨x₀, rfl⟩ := hφ a
    refine Finset.card_equiv (Equiv.addRight (-x₀)) fun x => ?_
    simp only [mem_filter, mem_univ, true_and, Equiv.coe_addRight]
    rw [← sub_eq_add_neg, map_sub, sub_eq_zero]
  have h : ∀ S : Finset G, (univ.filter fun x => φ x ∈ S).card
      = S.card * (univ.filter fun x => φ x = 0).card := by
    intro S
    rw [Finset.card_eq_sum_card_fiberwise (f := φ) (t := S)
      (fun x hx => by simpa using hx)]
    refine Finset.sum_const_nat fun a ha => ?_
    rw [← hfib a]
    congr 1
    ext x
    simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    intro e; rw [e]; exact ha
  have hu : Fintype.card V = Fintype.card G * (univ.filter fun x => φ x = 0).card := by
    simpa using h univ
  rw [h S, hu]; ring

end Conjectures.QuadraticTriplicate
