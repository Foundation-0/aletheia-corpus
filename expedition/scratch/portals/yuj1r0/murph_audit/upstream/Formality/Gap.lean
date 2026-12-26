import Std

/-!
# Simultaneous lower bounds

This file concerns actual finite witnesses in the metatheory. It makes no
assumption about a machine model, proof search, or the truth of a conjecture.
A pair is indexed by the participant it omits. The pair may depend on the goal.
-/
namespace Formality.Length

abbrev Bits := List Bool
abbrev Pair := Fin 3

/-- A fixed formula syntax. Variable n has prefix 0, n ones, then a zero.
    Negation and conjunction have prefixes 10 and 11 respectively. -/
inductive Formula where
  | var : Nat → Formula
  | neg : Formula → Formula
  | conj : Formula → Formula → Formula
  deriving DecidableEq, Repr

def Formula.size : Formula → Nat
  | .var n => n + 2
  | .neg f => f.size + 2
  | .conj f g => f.size + g.size + 2

def Formula.eval (v : Nat → Bool) : Formula → Bool
  | .var n => v n
  | .neg f => !(f.eval v)
  | .conj f g => f.eval v && g.eval v

def Taut (A : Formula) : Prop := ∀ v, A.eval v = true

abbrev Verifier := Formula → Bits → Bool

def Sound (V : Verifier) : Prop := ∀ A p, V A p = true → Taut A

def Complete (V : Verifier) : Prop := ∀ A, Taut A → ∃ p, V A p = true

def size (A : Formula) (p : Bits) := A.size + p.length

/-- Assumptions about the admissible programs and their clocks are separate
    from the mathematical relation they compute. -/
structure Instance where
  public : Verifier
  pair : Pair → Verifier
  joint : Verifier

def Short (s : Instance) (A : Formula) (b : Nat) : Prop :=
  ∃ i p, s.pair i A p = true ∧ size A p ≤ b

/-- A fixed exponent must work for every accepted certificate of a true goal. -/
def Match (s : Instance) : Prop :=
  ∃ k : Nat, 0 < k ∧ ∀ A w, Taut A → s.joint A w = true →
    Short s A ((size A w + 2) ^ k)

/-- The same certificate must defeat all pairs, including alternative proofs. -/
def Gap (s : Instance) : Prop :=
  ∀ k : Nat, 0 < k → ∃ A w, Taut A ∧ s.joint A w = true ∧
    ∀ i p, s.pair i A p = true → (size A w + 2) ^ k < size A p

theorem gap_iff_not_match (s : Instance) : Gap s ↔ ¬ Match s := by
  constructor
  · intro h g
    obtain ⟨k,hk,u⟩ := g
    obtain ⟨A,w,t,j,r⟩ := h k hk
    obtain ⟨i,p,a,b⟩ := u A w t j
    exact Nat.not_le_of_gt (r i p a) b
  · intro h k hk
    apply Classical.byContradiction
    intro bad
    apply h
    refine ⟨k,hk,?_⟩
    intro A w t j
    apply Classical.byContradiction
    intro none
    apply bad
    refine ⟨A,w,t,j,?_⟩
    intro i p a
    exact Nat.lt_of_not_ge (fun b => none ⟨i,p,a,b⟩)

/-- Composition of two bounds, including the additive shifts. -/
theorem compose_bound {a b c d e : Nat}
    (ab : a ≤ (b + 2)^e) (bc : b ≤ (c + 2)^d) :
    a ≤ (c + 2)^((d+2)*e) := by
  rw [Nat.pow_mul]
  apply Nat.le_trans ab
  apply Nat.pow_le_pow_left
  rw [Nat.pow_add]
  have u : 0 < (c + 2)^d := Nat.pow_pos (by omega)
  have v : 4 ≤ (c + 2)^2 := Nat.pow_le_pow_left (show 2 ≤ c+2 by omega) 2
  have h := Nat.mul_le_mul_left ((c+2)^d) v
  omega

/-- Simulation by length alone. There is no algorithm for selecting q here. -/
def Sim (target source : Verifier) : Prop :=
  ∃ d : Nat, 0 < d ∧ ∀ A p, source A p = true →
    ∃ q, target A q = true ∧ size A q ≤ (size A p + 2)^d

theorem sim_trans {u v w : Verifier} (uv : Sim u v) (vw : Sim v w) : Sim u w := by
  obtain ⟨e,he,h⟩ := uv
  obtain ⟨d,_,f⟩ := vw
  refine ⟨(d+2)*e,Nat.mul_pos (by omega) he,?_⟩
  intro A p ok
  obtain ⟨q,qok,lq⟩ := f A p ok
  obtain ⟨r,rok,lr⟩ := h A q qok
  exact ⟨r,rok,compose_bound lr lq⟩

theorem match_of_sim (s : Instance) (i : Pair) (h : Sim (s.pair i) s.joint) :
    Match s := by
  obtain ⟨k,hk,r⟩ := h
  refine ⟨k,hk,?_⟩
  intro A w _ jw
  obtain ⟨p,hp,lp⟩ := r A w jw
  exact ⟨i,p,hp,lp⟩

/-- For one fixed pair a uniform bound on all true formulas already suffices. -/
theorem match_of_bounded_pair (s : Instance) (i : Pair) (k : Nat) (hk : 0 < k)
    (bound : ∀ A, Taut A → ∃ p, s.pair i A p = true ∧ size A p ≤ (A.size + 2)^k) :
    Match s := by
  refine ⟨k,hk,?_⟩
  intro A w t _
  obtain ⟨p,hp,lp⟩ := bound A t
  refine ⟨i,p,hp,Nat.le_trans lp (Nat.pow_le_pow_left ?_ k)⟩
  unfold size
  omega

/-- Fixed contradiction proofs may add an arbitrarily large constant.
    This lemma absorbs it rather than taking the exponent as a hypothesis. -/
theorem absorb (n c r : Nat) : (n+c+2)^r ≤ (n+2)^((c+1)*r) := by
  rw [Nat.pow_mul]
  apply Nat.pow_le_pow_left
  rw [Nat.pow_succ]
  have h : c < (n+2)^c :=
    Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by omega) c)
  have h' := Nat.mul_le_mul_right (n+2) (show c+1 ≤ (n+2)^c by omega)
  rw [Nat.succ_mul, Nat.mul_add] at h'
  omega

theorem gap_excludes_contradiction (s : Instance) (i : Pair) (Contra : Bits → Prop)
    (explode : ∀ d, Contra d → ∃ c r : Nat, 0 < r ∧
      ∀ A, ∃ p, s.pair i A p = true ∧ size A p ≤ (A.size + c + 2)^r)
    (h : Gap s) : ¬ ∃ d, Contra d := by
  rintro ⟨d,hd⟩
  obtain ⟨c,r,hr,f⟩ := explode d hd
  apply (gap_iff_not_match s).mp h
  apply match_of_bounded_pair s i ((c+1)*r) (Nat.mul_pos (by omega) hr)
  intro A _
  obtain ⟨p,hp,lp⟩ := f A
  exact ⟨p,hp,Nat.le_trans lp (absorb A.size c r)⟩

end Formality.Length
