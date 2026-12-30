import ForMathlib.Compatibility02.Lemmas

open Finset

namespace Circuit

open Classical in
noncomputable def propIndicator {R : Type} [Zero R] [One R] (p : Prop) : R := if p then 1 else 0

section Indicator
variable {R J : Type} [CommMonoidWithZero R] {p q : Prop}

@[simp] theorem propIndicator_true : (propIndicator True : R) = 1 := if_pos trivial

@[simp] theorem propIndicator_false : (propIndicator False : R) = 0 := if_neg not_false

theorem propIndicator_of_neg (h : ¬p) : (propIndicator p : R) = 0 := if_neg h

theorem propIndicator_eq_ite [Decidable p] : (propIndicator p : R) = if p then 1 else 0 := by
  by_cases h : p <;> simp [h]

@[simp, norm_cast] theorem intCast_propIndicator {R : Type} [CommRing R] (p : Prop) :
    ((propIndicator p : ℤ) : R) = propIndicator p := by
  simp [propIndicator]

theorem propIndicator_and : (propIndicator (p ∧ q) : R) = propIndicator p * propIndicator q := by
  by_cases h : p <;> simp [h]

theorem propIndicator_forall [Fintype J] {p : J → Prop} :
    (propIndicator (∀ j, p j) : R) = ∏ j, propIndicator (p j) := by
  classical
  simp [propIndicator_eq_ite, Fintype.prod_boole]

@[simp] theorem sum_propIndicator_eq_mul {R : Type} [CommRing R] [Fintype J] (j : J) (f : J → R) :
    ∑ i, propIndicator (i = j) * f i = f j := by
  classical
  simp [propIndicator_eq_ite]

end Indicator

noncomputable def solutionCount {I A D : Type} [Fintype A] [DecidableEq A] [Fintype D]
    (r : I ⊕ A → I ⊕ A → D → D → Prop) (x : I → D) : ℤ :=
  ∑ s : A → D, propIndicator (∀ u v, r u v (u.elim x s) (v.elim x s))

section ShortList
open Fintype (card)
variable {α β : Type} {Q : ℕ}

variable (Q) in
abbrev places (l : List α) (i : Fin Q) : Option α := l[i.1]?

theorem eq_of_places_eq {l l' : List α} (h : l.length ≤ Q) (h' : l'.length ≤ Q)
    (eq : places Q l = places Q l') :
    l = l' :=
  List.ext_getElem?' fun i hi => congrFun eq ⟨i, hi.trans_le (max_le h h')⟩

abbrev ShortList (α : Type) := {l : List α // l ≠ [] ∧ l.length ≤ 4}

theorem ShortList.ne_nil (x : ShortList α) : x.1 ≠ [] := x.2.1

theorem ShortList.length_le (x : ShortList α) : x.1.length ≤ 4 := x.2.2

def ShortList.map (f : α → β) (l : ShortList α) : ShortList β := ⟨l.1.map f, by simpa using l.2⟩

theorem ShortList.injective : (fun x : ShortList α => places 4 x.1).Injective :=
  fun x y eq => Subtype.ext (eq_of_places_eq x.length_le y.length_le eq)

noncomputable instance [Fintype α] : Fintype (ShortList α) := .ofInjective _ ShortList.injective

theorem ShortList.card_le [Fintype α] : card (ShortList α) ≤ (card α + 1) ^ 4 := by
  simpa using Fintype.card_le_of_injective _ (@injective α)

end ShortList

end Circuit
