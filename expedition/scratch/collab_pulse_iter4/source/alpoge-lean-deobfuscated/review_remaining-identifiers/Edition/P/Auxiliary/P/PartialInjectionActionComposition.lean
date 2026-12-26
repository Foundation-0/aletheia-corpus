/- Reading edition
Defines pushing values along partial maps, partial injectivity, restriction, composition
and shifted placements, proving that injectivity is preserved and computing the
pushed-forward values through each construction.
-/

module
public import P.Auxiliary.R.RoutingSizeArithmeticAndConstruction

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.IndexSet
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.empty2

variable {O P Q G J J' : Type}

abbrev routedValue2 [Fintype O] (φ : O → Option P) (v : O → F) (p : P) : F := maskedPushforward (fun _ => 1) φ v (some p)

def IsPartialInjection (φ : O → Option P) : Prop := ∀ a b p, φ a = some p → φ b = some p → a = b

section
variable [Fintype O] {φ : O → Option P} {v : O → F} {p : P}

lemma action_eq_sum (φ : O → Option P) (v : O → F) (p : P) : routedValue2 φ v p = ∑ o, indicator2 (φ o = some p) * v o := by
  simp [routedValue2, maskedPushforward]

lemma action_eq_of_partial_injection (h : IsPartialInjection φ) {o : O} (e : φ o = some p) : routedValue2 φ v p = v o := by
  rw [action_eq_sum, sum_eq_single o (fun b _ hb => by rw [bool_indicator_of_false (fun e' => hb (h _ _ _ e' e)), zero_mul]) (by simp)]
  rw [bool_indicator_of_true e, one_mul]

lemma action_eq_zero_of_no_preimage (e : ∀ o, φ o ≠ some p) : routedValue2 φ v p = 0 := by
  rw [action_eq_sum]
  exact sum_eq_zero fun o _ => by rw [bool_indicator_of_false (e o), zero_mul]

lemma exists_preimage_of_action_eq_one (e : routedValue2 φ v p = 1) : ∃ o, φ o = some p := by
  by_contra hn
  exact zero_ne_one ((action_eq_zero_of_no_preimage fun o ho => hn ⟨o, ho⟩).symm.trans e)

lemma action_congr_fiber {φ' : O → Option Q} {q : Q} (e : ∀ o, φ o = some p ↔ φ' o = some q) : routedValue2 φ v p = routedValue2 φ' v q := by
  rw [action_eq_sum, action_eq_sum]
  exact sum_congr rfl fun o _ => by rw [bool_indicator_congr (e o)]

lemma action_comp [Fintype P] (φ : O → Option P) (ψ : P → Option Q) (v : O → F) (q : Q) :
    routedValue2 ψ (routedValue2 φ v) q = routedValue2 (fun o => (φ o).bind ψ) v q := by
  simp only [action_eq_sum, mul_sum, ← mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun o _ => ?_
  rw [← sum_mul]
  congr 1
  rcases φ o with _ | p₀
  · simp
  · rw [sum_eq_single p₀ (fun b _ hb => by rw [bool_indicator_of_false (p := some p₀ = some b) (by simpa using Ne.symm hb), mul_zero]) (by simp)]
    simp
end

def restrictLeft (Ψ : O → Option (G × (J ⊕ P))) (o : O) : Option (G × J) :=
  (Ψ o).bind fun p => p.2.elim (fun s => some (p.1, s)) fun _ => none

lemma restrict_left_eq_some_iff {Ψ : O → Option (G × (J ⊕ P))} {o : O} {p : G × J} : restrictLeft Ψ o = some p ↔ Ψ o = some (p.1, .inl p.2) := by
  unfold restrictLeft
  rcases Ψ o with _ | ⟨g, s | j⟩ <;> simp [Prod.ext_iff]

lemma IsPartialInjection.exists_int_lift_of_reduction {Ψ : O → Option (G × (J ⊕ P))} (h : IsPartialInjection Ψ) : IsPartialInjection (restrictLeft Ψ) := by
  intro a b p ha hb
  rw [restrict_left_eq_some_iff] at ha hb
  exact h a b _ ha hb

def composeLeft (Ψ : O → Option (G × (J ⊕ P))) (leftMap2 : G × J → Option (G × Q)) (o : O) : Option (G × (Q ⊕ P)) :=
  (Ψ o).bind fun p => p.2.elim (fun s => (leftMap2 (p.1, s)).map (Prod.map id .inl)) fun j => some (p.1, .inr j)

section
variable {Ψ : O → Option (G × (J ⊕ P))} {leftMap2 : G × J → Option (G × Q)} {o : O} {g : G}

lemma compose_left_inl_iff {q : Q} : composeLeft Ψ leftMap2 o = some (g, .inl q) ↔ (restrictLeft Ψ o).bind leftMap2 = some (g, q) := by
  unfold composeLeft restrictLeft
  rcases Ψ o with _ | ⟨g', s | j⟩ <;> simp

lemma compose_left_inr_iff {j : P} : composeLeft Ψ leftMap2 o = some (g, .inr j) ↔ Ψ o = some (g, .inr j) := by
  unfold composeLeft
  rcases Ψ o with _ | ⟨g', s | j'⟩ <;> simp

lemma IsPartialInjection.composeLeft (h : IsPartialInjection Ψ) (h' : IsPartialInjection leftMap2) : IsPartialInjection (composeLeft Ψ leftMap2) := by
  rintro a b ⟨g, q | j⟩ ha hb
  · rw [compose_left_inl_iff, Option.bind_eq_some_iff] at ha hb
    obtain ⟨x, hx, hx'⟩ := ha
    obtain ⟨y, hy, hy'⟩ := hb
    obtain rfl := h' _ _ _ hx' hy'
    exact h.exists_int_lift_of_reduction a b _ hx hy
  · rw [compose_left_inr_iff] at ha hb
    exact h _ _ _ ha hb

lemma compose_left_ne_none (h : Ψ o ≠ none) (h' : ∀ p, restrictLeft Ψ o = some p → leftMap2 p ≠ none) : composeLeft Ψ leftMap2 o ≠ none := by
  obtain ⟨⟨g', s | j⟩, e⟩ := Option.ne_none_iff_exists'.mp h
  · obtain ⟨r, hSomeEq⟩ := Option.ne_none_iff_exists'.mp (h' (g', s) (restrict_left_eq_some_iff.mpr e))
    simp [composeLeft, e, hSomeEq]
  · simp [composeLeft, e]

variable [Fintype O] [Fintype G] [Fintype J] (v : O → F)
lemma action_compose_left_inl (q : Q) : routedValue2 (composeLeft Ψ leftMap2) v (g, .inl q) = routedValue2 leftMap2 (routedValue2 (restrictLeft Ψ) v) (g, q) := by
  rw [action_comp]
  exact action_congr_fiber fun o => compose_left_inl_iff
lemma action_compose_left_inr (j : P) : routedValue2 (composeLeft Ψ leftMap2) v (g, .inr j) = routedValue2 Ψ v (g, .inr j) := by
  exact action_congr_fiber fun o => compose_left_inr_iff
lemma action_restrict_left (p : G × J) : routedValue2 (restrictLeft Ψ) v p = routedValue2 Ψ v (p.1, .inl p.2) := by
  exact action_congr_fiber fun o => restrict_left_eq_some_iff
end

def shiftPlacement {T : ℕ} (d : P → BinaryVector T) (φ : BinaryVector T → J → Option P) (o : BinaryVector T × J) : Option (BinaryVector T × P) :=
  (φ o.1 o.2).map fun p => (o.1 + d p, p)

section
variable {T : ℕ} {d : P → BinaryVector T} {φ : BinaryVector T → J → Option P}
lemma shift_placement_eq_some_iff {o : BinaryVector T × J} {p : BinaryVector T × P} : shiftPlacement d φ o = some p ↔ φ o.1 o.2 = some p.2 ∧ o.1 + d p.2 = p.1 := by
  unfold shiftPlacement
  rcases φ o.1 o.2 with _ | r
  · simp
  · simp only [Option.map_some, Option.some.injEq, Prod.ext_iff]
    constructor
    · rintro ⟨h1, rfl⟩
      exact ⟨rfl, h1⟩
    · rintro ⟨rfl, h1⟩
      exact ⟨h1, rfl⟩

lemma IsPartialInjection.shiftPlacement (h : ∀ g, IsPartialInjection (φ g)) : IsPartialInjection (shiftPlacement d φ) := by
  intro a b p ha hb
  rw [shift_placement_eq_some_iff] at ha hb
  have e1 : a.1 = b.1 := add_right_cancel (ha.2.trans hb.2.symm)
  have e2 : a.2 = b.2 := h b.1 _ _ _ (by rw [← e1]; exact ha.1) hb.1
  exact Prod.ext e1 e2

lemma action_shift_placement [Fintype J] (v : BinaryVector T × J → F) (g : BinaryVector T) (p : P) :
    routedValue2 (shiftPlacement d φ) v (g + d p, p) = routedValue2 (φ g) (fun a => v (g, a)) p := by
  rw [action_eq_sum, action_eq_sum, Fintype.sum_prod_type, sum_eq_single g]
  · refine sum_congr rfl fun a _ => ?_
    congr 1
    exact bool_indicator_congr (by rw [shift_placement_eq_some_iff]; simp)
  · intro x _ hx
    refine sum_eq_zero fun a _ => ?_
    rw [bool_indicator_of_false, zero_mul]
    rw [shift_placement_eq_some_iff]
    rintro ⟨-, e⟩
    exact hx (by simpa using e)
  · simp
end

end
end AuxiliaryTheory.SignedSumProduct.IndexSet
