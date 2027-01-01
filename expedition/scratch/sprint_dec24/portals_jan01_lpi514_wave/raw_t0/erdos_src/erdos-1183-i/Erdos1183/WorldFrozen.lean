import Erdos1183.WorldView
import Erdos1183.WorldPanel

/-! Frozen observations for the retained remote kernels. Only the
assignment regions through the requested sites at cutoff B are kept.
Later assignments are read just at the exact sites themselves. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
open Near Law
variable {L : Finset ℕ} {ι Y : Type*} {x y : ℕ}
variable {A B : ℕ} {α β : Type*} [Fintype α] {R : α → Record} {μ ν ρ : Law α} {c : ℝ}

def zone (P : World) (b x : ℕ) := P.book.key P.top b 0 0 (P.atPos x)

theorem coarsen (hb : b ≤ d) (he : P.zone b x = P.zone b y) :
    P.zone d x = P.zone d y :=
  Layout.key_eq.mpr ((Layout.key_eq.mp he).mono hb le_rfl le_rfl)

def around (P : World) (S : Finset ℕ) (b : ℕ) (T : Finset ℕ) :=
  S.filter fun x => ∃ y ∈ T, P.zone b x = P.zone b y

def Record.before (r : Record) (A B : ℕ) : Record where
  base := r.base
  signBit i x := if i < A then r.signBit i x else false
  super t x := if t < B then r.super t x else false
  trial t l x := if t < B then r.trial t l x else false

def peek (P : World) (S : Finset ℕ) (A B : ℕ) (T : Finset ℕ) (r : Record) :=
  (Record.view T r,Record.view (P.around S (slab B) T) (r.before A B))

def Against (P : World) (S : Finset ℕ) (A B : ℕ) (R : α → Record) (μ ν : Law α) (c : ℝ) :=
  ∀ T ⊆ S, Dominates μ ν Set.univ (fun x => P.peek S A B T (R x)) (Real.exp (c * T.card))

theorem Against.sites (h : P.Against S A B R μ ν c) (ht : T ⊆ S) :
    Dominates μ ν Set.univ (fun x => Record.view T (R x)) (Real.exp (c * T.card)) :=
  fun f hf => h _ ht f (fun x y he => hf x y (congrArg Prod.fst he))

theorem Against.add (h : P.Against S A B R μ ν c) {d : ℝ} (hc : c ≤ d) :
    P.Against S A B R μ ν d :=
  fun T ht => (h _ ht).bound (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)))

theorem against_id (P : World) (S : Finset ℕ) (A B : ℕ) (R : α → Record) (μ : Law α) :
    P.Against S A B R μ μ 0 := by
  intro T _
  simp only [zero_mul,Real.exp_zero]
  exact dominates_refl _ _ _

theorem against_nonempty (h : ∀ T ⊆ S, T.Nonempty →
    Dominates μ ν Set.univ (fun x => P.peek S A B T (R x)) (Real.exp (c * T.card))) :
    P.Against S A B R μ ν c := by
  intro T ht
  rcases T.eq_empty_or_nonempty with rfl|he
  · intro f hf _
    obtain ⟨x,_⟩ := Near.supported μ
    have he : f = fun _ => f x := by
      funext y
      apply hf
      simp [peek,around,Record.view_iff]
    rw [cut_univ,he,E_const,E_const]
    simp
  exact h T ht he

end World
end
end Erdos1183
