import Erdos1183.Ideal
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

/-! Sparse difference neighbourhoods for horizontal rank fibres.
The sets need not consist of all sums from level one. They only
have to contain these sums with the indicated radius. -/

namespace Erdos1183.Terminal

open Finset
open scoped Classical

structure Neighbourhood where
  sets : ℕ → Finset ℤ
  zero : ∀ i, 0 ∈ sets i
  mono : Monotone sets
  neg : ∀ {i x}, x ∈ sets i → -x ∈ sets i
  add : ∀ {i j x y}, x ∈ sets i → y ∈ sets j → x+y ∈ sets (i+j)

namespace Neighbourhood

variable {D : Neighbourhood} {i j q P : ℕ} {x y : ℤ}

def Near (D : Neighbourhood) (q i : ℕ) (x : ℤ) : Prop :=
  (q : ℤ)*x ∈ D.sets (q*i)

def Small (D : Neighbourhood) (P x : ℕ) : Prop :=
  ∃ a, 0 < a ∧ a ≤ P ∧ (a : ℤ)*x ∈ D.sets (2*a)

theorem mul (h : x ∈ D.sets i) (n : ℕ) : (n : ℤ)*x ∈ D.sets (n*i) := by
  induction n with
  | zero => simpa using D.zero 0
  | succ n ih =>
    rw [Nat.succ_mul,Nat.cast_succ,add_mul,one_mul]
    exact D.add ih h

theorem near_zero (D : Neighbourhood) (q i : ℕ) : D.Near q i 0 := by
  simpa [Near] using D.zero (q*i)

theorem near (h : x ∈ D.sets i) (q : ℕ) : D.Near q i x := D.mul h q

theorem Near.mono (h : D.Near q i x) (hle : i ≤ j) : D.Near q j x :=
  D.mono (Nat.mul_le_mul_left _ hle) h

theorem Near.neg (h : D.Near q i x) : D.Near q i (-x) := by
  rw [Near,mul_neg]
  exact D.neg h

theorem Near.add (hx : D.Near q i x) (hy : D.Near q j y) : D.Near q (i+j) (x+y) := by
  rw [Near,Nat.mul_add,mul_add]
  exact D.add hx hy

theorem Near.sub (hx : D.Near q i x) (hy : D.Near q j y) : D.Near q (i+j) (x-y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem Small.near {u : ℕ} (h : D.Small P u) (hq : ∀ a, 0 < a → a ≤ P → a ∣ q) :
    D.Near q 2 u := by
  obtain ⟨a,ha,hP,hm⟩ := h
  obtain ⟨n,rfl⟩ := hq a ha hP
  unfold Near
  rw [Nat.mul_comm a n,Nat.mul_assoc,Nat.mul_comm a 2,Nat.cast_mul,mul_assoc]
  exact D.mul hm n

variable {α : Type*} {X : Finset α} {wt : α → ℕ} {N : ℕ}

theorem small_weight (hq : ∀ a, 0 < a → a ≤ P → a ∣ q)
    (hs : ∀ x ∈ X, D.Small P (wt x)) (hx : X.card ≤ N) :
    D.Near q (2*N) (weight wt X) := by
  classical
  refine Near.mono (i := 2*X.card) ?_ (Nat.mul_le_mul_left _ hx)
  clear hx
  induction X using Finset.induction with
  | empty => simpa [weight] using D.near_zero q 0
  | @insert x X hx ih =>
    have h1 := (hs x (mem_insert_self _ _)).near hq
    have h2 := ih (fun _ hm => hs _ (mem_insert_of_mem hm))
    rw [card_insert_of_notMem hx,Nat.mul_succ,Nat.add_comm (2 * X.card)]
    simpa [weight,sum_insert hx] using h1.add h2

end Neighbourhood
end Erdos1183.Terminal
