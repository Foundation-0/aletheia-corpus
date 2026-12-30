module

public import AbcConjecture.Foundations.HadamardValuedLattices
public import AbcConjecture.Foundations.WittJets.Definitions.Word

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.WittJets.AutomorphicFormDictionary
open FiniteLengthSystem PP

def wordSize₂ {α : Type} : LatticeWord α → ℕ
  | .atom _ => 1
  | .sup x y => wordSize₂ x + wordSize₂ y
  | .inf x y => wordSize₂ x + wordSize₂ y
theorem wordSize_map {α β : Type} (f : α → β) (x : LatticeWord α) : wordSize₂ (x.map f) = wordSize₂ x := by
  induction x with
  | atom a => rfl
  | sup x y ih ih' => exact congrArg₂ (· + ·) ih ih'
  | inf x y ih ih' => exact congrArg₂ (· + ·) ih ih'

variable {L L' : Type} [RkLat L] [RkLat L'] {O M : L} {f : L → L'} {c e : ℝ} {α : Type} {s : α → L} {b : α → L'}

theorem one_le_wordSize₂ (x : LatticeWord α) : 1 ≤ wordSize₂ x := by
  induction x with
  | atom a => exact le_rfl
  | sup x y ih _ => exact ih.trans (Nat.le_add_right ..)
  | inf x y ih _ => exact ih.trans (Nat.le_add_right ..)

private theorem exists_atom {q : α → Prop} {x : LatticeWord α} (hx : x.All q) : ∃ a, q a := by
  induction x with
  | atom a => exact ⟨a, hx⟩
  | sup x y ih _ => exact ih hx.1
  | inf x y ih _ => exact ih hx.1

private theorem d1_sup_sup (a a' b b' : L) : ValLat.d1 (a ⊔ b) (a' ⊔ b') ≤ ValLat.d1 a a' + ValLat.d1 b b' := by
  have h := ValLat.d1_sup_le b b' a'
  rw [sup_comm b, sup_comm b'] at h
  linarith [ValLat.d1_triangle (a ⊔ b) (a' ⊔ b) (a' ⊔ b'), ValLat.d1_sup_le a a' b]

private theorem d1_inf_inf (a a' b b' : L) : ValLat.d1 (a ⊓ b) (a' ⊓ b') ≤ ValLat.d1 a a' + ValLat.d1 b b' := by
  have h := ValLat.d1_inf_le b b' a'
  rw [inf_comm b, inf_comm b'] at h
  linarith [ValLat.d1_triangle (a ⊓ b) (a' ⊓ b) (a' ⊓ b'), ValLat.d1_inf_le a a' b]

private theorem abs_rel_sub_le (a a' b b' : L) :
    |ValLat.rel a b - ValLat.rel a' b'| ≤ ValLat.d1 a a' + ValLat.d1 b b' := by
  rw [ValLat.d1_eq, ValLat.d1_eq, abs_le]
  constructor <;> linarith [ValLat.rel_triangle a a' b, ValLat.rel_triangle a' b' b, ValLat.rel_triangle a' a b',
    ValLat.rel_triangle a b b', ValLat.rel_nonneg a a', ValLat.rel_nonneg a' a, ValLat.rel_nonneg b b',
    ValLat.rel_nonneg b' b]

private theorem d1_map_sup (inf : ∀ S S', O ≤ S' → f (S ⊓ S') = f S ⊓ f S')
    (len : ∀ S, O ≤ S → S ≤ M → |val (f S) - (val S - c)| ≤ e) {S S' : L} (h : O ≤ S ∧ S ≤ M)
    (h' : O ≤ S' ∧ S' ≤ M) : ValLat.d1 (f (S ⊔ S')) (f S ⊔ f S') ≤ 4 * e := by
  have hO : O ≤ S ⊔ S' := h.1.trans le_sup_left
  have mono : ∀ T, T ≤ S ⊔ S' → f T ≤ f (S ⊔ S') := fun T hT => by
    rw [← inf_eq_left, ← inf T _ hO, inf_eq_left.2 hT]
  have e₁ := abs_le.1 (len _ hO (sup_le h.2 h'.2))
  have e₂ := abs_le.1 (len _ (le_inf h.1 h'.1) (inf_le_left.trans h.2))
  have e₃ := abs_le.1 (len _ h.1 h.2)
  have e₄ := abs_le.1 (len _ h'.1 h'.2)
  rw [inf S S' h'.1] at e₂
  rw [ValLat.d1_comm, ValLat.d1_of_le (sup_le (mono S le_sup_left) (mono S' le_sup_right))]
  linarith [ValLat.modular S S', ValLat.modular (f S) (f S')]

theorem word_near (inf : ∀ S S', O ≤ S' → f (S ⊓ S') = f S ⊓ f S')
    (len : ∀ S, O ≤ S → S ≤ M → |val (f S) - (val S - c)| ≤ e) {x : LatticeWord α}
    (hx : x.All fun a => (O ≤ s a ∧ s a ≤ M) ∧ ValLat.d1 (f (s a)) (b a) ≤ e) :
    (O ≤ x.eval s ∧ x.eval s ≤ M) ∧ ValLat.d1 (f (x.eval s)) (x.eval b) ≤ (5 * wordSize₂ x - 4) * e := by
  have he : 0 ≤ e := by
    obtain ⟨a, -, ha⟩ := exists_atom hx
    exact (ValLat.d1_nonneg ..).trans ha
  induction x with
  | atom a => exact ⟨hx.1, hx.2.trans_eq (by simp only [wordSize₂]; push_cast; ring)⟩
  | sup x y ih ih' =>
    obtain ⟨mx, dx⟩ := ih hx.1
    obtain ⟨my, dy⟩ := ih' hx.2
    refine ⟨⟨mx.1.trans le_sup_left, sup_le mx.2 my.2⟩, ?_⟩
    have h₁ := d1_map_sup inf len mx my
    have h₂ := d1_sup_sup (f (x.eval s)) (x.eval b) (f (y.eval s)) (y.eval b)
    have h₃ := ValLat.d1_triangle (f (x.eval s ⊔ y.eval s)) (f (x.eval s) ⊔ f (y.eval s)) (x.eval b ⊔ y.eval b)
    simp only [LatticeWord.eval, wordSize₂]
    push_cast
    linarith
  | inf x y ih ih' =>
    obtain ⟨mx, dx⟩ := ih hx.1
    obtain ⟨my, dy⟩ := ih' hx.2
    refine ⟨⟨le_inf mx.1 my.1, inf_le_left.trans mx.2⟩, ?_⟩
    have h₂ := d1_inf_inf (f (x.eval s)) (x.eval b) (f (y.eval s)) (y.eval b)
    simp only [LatticeWord.eval, wordSize₂, inf _ _ my.1]
    push_cast
    linarith

theorem rel_near (inf : ∀ S S', O ≤ S' → f (S ⊓ S') = f S ⊓ f S')
    (len : ∀ S, O ≤ S → S ≤ M → |val (f S) - (val S - c)| ≤ e) {x y : LatticeWord α}
    (hx : x.All fun a => (O ≤ s a ∧ s a ≤ M) ∧ ValLat.d1 (f (s a)) (b a) ≤ e)
    (hy : y.All fun a => (O ≤ s a ∧ s a ≤ M) ∧ ValLat.d1 (f (s a)) (b a) ≤ e) :
    |ValLat.rel (x.eval s) (y.eval s) - ValLat.rel (x.eval b) (y.eval b)| ≤ 5 * (wordSize₂ x + wordSize₂ y) * e := by
  have he : 0 ≤ e := by
    obtain ⟨a, -, ha⟩ := exists_atom hx
    exact (ValLat.d1_nonneg ..).trans ha
  obtain ⟨mx, dx⟩ := word_near inf len hx
  obtain ⟨my, dy⟩ := word_near inf len hy
  have e₁ := abs_le.1 (len _ mx.1 mx.2)
  have e₂ := abs_le.1 (len _ (le_inf mx.1 my.1) (inf_le_left.trans mx.2))
  have e₃ := abs_le.1 (abs_rel_sub_le (f (x.eval s)) (x.eval b) (f (y.eval s)) (y.eval b))
  rw [inf _ _ my.1] at e₂
  simp only [ValLat.rel] at e₃ ⊢
  rw [abs_le]
  constructor <;> linarith

end AbcFoundations.WittJets.AutomorphicFormDictionary
