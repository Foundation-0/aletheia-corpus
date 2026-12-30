module

public import AbcConjecture.Foundations.DiagonalArgument.Rearrangement.Dealing

@[expose] public section

namespace AbcFoundations.Diagonal.Place
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit nv vn nv_vn_of_lt_two_pow nv_lt_two_pow binaryValue_injective binaryValue_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.nil

variable {O P Q G J J' : Type}

abbrev mv [Fintype O] (φ : O → Option P) (v : O → F) (p : P) : F := moved (fun _ => 1) φ v (some p)

def IsPartialInjective (φ : O → Option P) : Prop := ∀ a b p, φ a = some p → φ b = some p → a = b

section
variable [Fintype O] {φ : O → Option P} {v : O → F} {p : P}

lemma mv_eq (φ : O → Option P) (v : O → F) (p : P) : mv φ v p = ∑ o, ind (φ o = some p) * v o := by
  simp [mv, moved]

lemma mv_apply_of_eq_some (h : IsPartialInjective φ) {o : O} (e : φ o = some p) : mv φ v p = v o := by
  rw [mv_eq, Fintype.sum_eq_single o fun o' n => by rw [ind_neg fun e' => n (h _ _ _ e' e), zero_mul]]
  simp [e]

lemma mv_miss (e : ∀ o, φ o ≠ some p) : mv φ v p = 0 := by
  rw [mv_eq]; exact sum_eq_zero fun o _ => by rw [ind_neg (e o), zero_mul]

lemma exists_of_mv (e : mv φ v p = 1) : ∃ o, φ o = some p := by
  by_contra h
  rw [mv_miss fun o e => h ⟨o, e⟩] at e
  exact zero_ne_one e

lemma mv_congr {φ' : O → Option Q} {q : Q} (e : ∀ o, φ o = some p ↔ φ' o = some q) : mv φ v p = mv φ' v q := by
  simp only [mv_eq, e]

lemma mv_bind [Fintype P] (φ : O → Option P) (ψ : P → Option Q) (v : O → F) (q : Q) :
    mv ψ (mv φ v) q = mv (fun o => (φ o).bind ψ) v q := by
  simp only [mv_eq, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun o _ => ?_
  cases h : φ o with
  | none => simp
  | some p => simp [ind_eq]
end

def lft (Ψ : O → Option (G × (J ⊕ P))) (o : O) : Option (G × J) :=
  (Ψ o).bind fun p => p.2.elim (fun s => some (p.1, s)) fun _ => none

lemma lft_eq_some_iff {Ψ : O → Option (G × (J ⊕ P))} {o : O} {p : G × J} : lft Ψ o = some p ↔ Ψ o = some (p.1, .inl p.2) := by
  unfold lft
  rcases Ψ o with _ | ⟨g, s | s⟩ <;> simp [Prod.ext_iff]

lemma IsPartialInjective.lft {Ψ : O → Option (G × (J ⊕ P))} (h : IsPartialInjective Ψ) : IsPartialInjective (lft Ψ) := fun a b p e e' =>
  h a b _ (lft_eq_some_iff.1 e) (lft_eq_some_iff.1 e')

def cmp (Ψ : O → Option (G × (J ⊕ P))) (Ψ' : G × J → Option (G × Q)) (o : O) : Option (G × (Q ⊕ P)) :=
  (Ψ o).bind fun p => p.2.elim (fun s => (Ψ' (p.1, s)).map (Prod.map id .inl)) fun j => some (p.1, .inr j)

section
variable {Ψ : O → Option (G × (J ⊕ P))} {Ψ' : G × J → Option (G × Q)} {o : O} {g : G}

lemma cmp_inl {q : Q} : cmp Ψ Ψ' o = some (g, .inl q) ↔ (lft Ψ o).bind Ψ' = some (g, q) := by
  unfold cmp lft
  rcases Ψ o with _ | ⟨g, s | s⟩ <;> simp [Prod.ext_iff]

lemma cmp_inr {j : P} : cmp Ψ Ψ' o = some (g, .inr j) ↔ Ψ o = some (g, .inr j) := by
  unfold cmp
  rcases Ψ o with _ | ⟨g, s | s⟩ <;> simp [Prod.ext_iff]

lemma IsPartialInjective.cmp (h : IsPartialInjective Ψ) (h' : IsPartialInjective Ψ') : IsPartialInjective (cmp Ψ Ψ') := by
  rintro a b ⟨g, q | j⟩ e e'
  · obtain ⟨p, e1, e2⟩ := Option.bind_eq_some_iff.1 (cmp_inl.1 e)
    obtain ⟨p', e3, e4⟩ := Option.bind_eq_some_iff.1 (cmp_inl.1 e')
    obtain rfl := h' _ _ _ e2 e4
    exact h.lft _ _ _ e1 e3
  · exact h _ _ _ (cmp_inr.1 e) (cmp_inr.1 e')

lemma cmp_ne_none (h : Ψ o ≠ none) (h' : ∀ p, lft Ψ o = some p → Ψ' p ≠ none) : cmp Ψ Ψ' o ≠ none := by
  unfold cmp
  rcases e : Ψ o with _ | ⟨g, s | s⟩
  · exact absurd e h
  · simpa using h' (g, s) (lft_eq_some_iff.2 e)
  · simp

variable [Fintype O] [Fintype G] [Fintype J] (v : O → F)
lemma mv_cmp_inl (q : Q) : mv (cmp Ψ Ψ') v (g, .inl q) = mv Ψ' (mv (lft Ψ) v) (g, q) := by
  rw [mv_bind]; exact mv_congr fun _ => cmp_inl
lemma mv_cmp_inr (j : P) : mv (cmp Ψ Ψ') v (g, .inr j) = mv Ψ v (g, .inr j) := mv_congr fun _ => cmp_inr
lemma mv_lft_eq_mv_inl (p : G × J) : mv (lft Ψ) v p = mv Ψ v (p.1, .inl p.2) := mv_congr fun _ => lft_eq_some_iff
end

def glob {T : ℕ} (d : P → Bits T) (φ : Bits T → J → Option P) (o : Bits T × J) : Option (Bits T × P) :=
  (φ o.1 o.2).map fun p => (o.1 + d p, p)

section
variable {T : ℕ} {d : P → Bits T} {φ : Bits T → J → Option P}
lemma glob_eq {o : Bits T × J} {p : Bits T × P} : glob d φ o = some p ↔ φ o.1 o.2 = some p.2 ∧ o.1 + d p.2 = p.1 := by
  unfold glob
  cases φ o.1 o.2 with
  | none => simp
  | some s => simp only [Option.map_some, Option.some.injEq, Prod.ext_iff]; grind

lemma IsPartialInjective.glob (h : ∀ g, IsPartialInjective (φ g)) : IsPartialInjective (glob d φ) := by
  rintro ⟨g, a⟩ ⟨g', b⟩ p e e'
  obtain ⟨e1, e2⟩ := glob_eq.1 e
  obtain ⟨e3, e4⟩ := glob_eq.1 e'
  obtain rfl : g = g' := add_right_cancel (e2.trans e4.symm)
  exact congrArg _ (h g a b _ e1 e3)

lemma mv_glob [Fintype J] (v : Bits T × J → F) (g : Bits T) (p : P) :
    mv (glob d φ) v (g + d p, p) = mv (φ g) (fun a => v (g, a)) p := by
  simp only [mv_eq, glob_eq, Fintype.sum_prod_type, add_left_inj]
  rw [Fintype.sum_eq_single g fun g' n => by simp [n]]
  simp
end

end
end AbcFoundations.Diagonal.Place
