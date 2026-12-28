import ContextualityWignerMagic.Core

/-!
# Parity contextuality

* the parity obstruction theorem and its converse (a Fredholm alternative over
  the two-element field);
* the Peres-Mermin square and the three-qubit GHZ paradox, computed from exact
  Pauli arithmetic.
-/

namespace ContextualityWignerMagic

/-! ## Parity scenarios -/

/-- A deterministic assignment satisfying every context. -/
def Solvable {m n : Nat} (A : BMat m n) (b : Bits m) : Prop := ∃ x, mulVec A x = b

/-- `y` is a dual witness: `yᵀ A = 0` and `y · b = 1`. -/
def DualWitness {m n : Nat} (A : BMat m n) (b y : Bits m) : Prop :=
  vecMul y A = zeros n ∧ dot y b = true

/-- Obstruction soundness. -/
theorem obstruction_sound {m n : Nat} {A : BMat m n} {b y : Bits m}
    (h : DualWitness A b y) : ¬ Solvable A b := by
  rintro ⟨x, hx⟩
  have h1 := dot_mulVec y A x
  rw [hx, h.1, h.2, dot_zeros_left] at h1
  exact absurd h1 (by decide)

private theorem vecMul_xadd {m n : Nat} (x y : Bits m) (A : BMat m n) :
    vecMul (xadd x y) A = xadd (vecMul x A) (vecMul y A) := by
  funext j
  exact dot_xadd_left x y (fun i => A i j)

private theorem dot_single {m : Nat} (r : Fin m) (b : Bits m) : dot (single r) b = b r :=
  xsum_single r b

private theorem dot_scaled_single {m : Nat} (t : Bool) (r : Fin m) (b : Bits m) :
    dot (fun i => t && single r i) b = (t && b r) := by
  have : (fun i => (t && single r i) && b i) = fun i => t && (single r i && b i) := by
    funext i; exact Bool.and_assoc _ _ _
  unfold dot
  rw [this, xsum_and_left, xsum_single]

private theorem bool_split : ∀ y a c d : Bool,
    (y && (a ^^ (c && d))) = ((y && a) ^^ ((y && c) && d)) := by decide

/-- Obstruction completeness: an unsolvable parity system has a dual witness. -/
theorem obstruction_complete : {m n : Nat} → (A : BMat m n) → (b : Bits m) →
    Solvable A b ∨ ∃ y, DualWitness A b y
  | m, 0, A, b => by
    by_cases h : ∃ r, b r = true
    · obtain ⟨r, hr⟩ := h
      exact Or.inr ⟨single r, by funext j; exact j.elim0, by rw [dot_single]; exact hr⟩
    · refine Or.inl ⟨fun i => i.elim0, ?_⟩
      funext i
      have : b i ≠ true := fun e => h ⟨i, e⟩
      simp only [mulVec, dot, xsum]
      cases hb : b i
      · rfl
      · exact absurd hb this
  | m, n + 1, A, b => by
    by_cases h : ∃ r, A r 0 = true
    · obtain ⟨r, hr⟩ := h
      rcases obstruction_complete (fun i j => A i j.succ ^^ (A i 0 && A r j.succ))
        (fun i => b i ^^ (A i 0 && b r)) with ⟨x, hx⟩ | ⟨y, hy1, hy2⟩
      · refine Or.inl ⟨bcons (b r ^^ dot (fun j => A r j.succ) x) x, ?_⟩
        funext i
        have hi := congrFun hx i
        have e1 : dot (fun j => A i j.succ ^^ (A i 0 && A r j.succ)) x
            = (dot (fun j => A i j.succ) x ^^ (A i 0 && dot (fun j => A r j.succ) x)) := by
          have := dot_xadd_left (fun j => A i j.succ) (fun j => A i 0 && A r j.succ) x
          unfold xadd at this
          rw [this]
          congr 1
          unfold dot
          rw [← xsum_and_left]
          congr 1; funext j; exact Bool.and_assoc _ _ _
        simp only [mulVec] at hi ⊢
        rw [e1] at hi
        have e2 : dot (A i) (bcons (b r ^^ dot (fun j => A r j.succ) x) x)
            = ((A i 0 && (b r ^^ dot (fun j => A r j.succ) x))
                ^^ dot (fun j => A i j.succ) x) := rfl
        rw [e2]
        revert hi
        cases A i 0 <;> cases b i <;> cases b r <;> cases dot (fun j => A i j.succ) x <;>
          cases dot (fun j => A r j.succ) x <;> decide
      · refine Or.inr ⟨xadd y (fun i => dot y (fun k => A k 0) && single r i), ?_, ?_⟩
        · rw [vecMul_xadd]
          funext j
          have e3 : vecMul (fun i => dot y (fun k => A k 0) && single r i) A j
              = (dot y (fun k => A k 0) && A r j) :=
            dot_scaled_single _ r (fun i => A i j)
          simp only [xadd, e3]
          refine Fin.cases ?_ (fun j => ?_) j
          · have : vecMul y A 0 = dot y (fun k => A k 0) := rfl
            rw [this, hr]; cases dot y (fun k => A k 0) <;> rfl
          · have hj := congrFun hy1 j
            have e4 : vecMul y (fun i j => A i j.succ ^^ (A i 0 && A r j.succ)) j
                = (vecMul y A j.succ ^^ (dot y (fun k => A k 0) && A r j.succ)) := by
              unfold vecMul dot
              rw [← xsum_and_right, ← xsum_xor]
              congr 1; funext i
              exact bool_split _ _ _ _
            rw [e4] at hj
            exact hj
        · rw [dot_xadd_left, dot_scaled_single]
          have e5 : dot y (fun i => b i ^^ (A i 0 && b r))
              = (dot y b ^^ (dot y (fun k => A k 0) && b r)) := by
            unfold dot
            rw [← xsum_and_right, ← xsum_xor]
            congr 1; funext i
            exact bool_split _ _ _ _
          rw [e5] at hy2
          exact hy2
    · have hz : ∀ r, A r 0 = false := by
        intro r
        cases hA : A r 0
        · rfl
        · exact absurd ⟨r, hA⟩ h
      rcases obstruction_complete (fun i j => A i j.succ) b with ⟨x, hx⟩ | ⟨y, hy1, hy2⟩
      · refine Or.inl ⟨bcons false x, ?_⟩
        funext i
        have hi := congrFun hx i
        have e : mulVec A (bcons false x) i
            = ((A i 0 && false) ^^ dot (fun j => A i j.succ) x) := rfl
        rw [e, Bool.and_false, Bool.false_xor]
        exact hi
      · refine Or.inr ⟨y, ?_, hy2⟩
        funext j
        refine Fin.cases ?_ (fun j => congrFun hy1 j) j
        have : vecMul y A 0 = xsum (fun i => y i && A i 0) := rfl
        rw [this]
        simp only [hz, Bool.and_false]
        exact xsum_zeros

/-- Exact duality: contextuality is equivalent to a finite certificate. -/
theorem unsolvable_iff_dual {m n : Nat} (A : BMat m n) (b : Bits m) :
    ¬ Solvable A b ↔ ∃ y, DualWitness A b y := by
  constructor
  · intro h
    rcases obstruction_complete A b with h1 | h1
    · exact absurd h1 h
    · exact h1
  · rintro ⟨y, hy⟩
    exact obstruction_sound hy

/-- Number of satisfied contexts. -/
def satisfied {m n : Nat} (A : BMat m n) (b : Bits m) (x : Bits n) : Nat :=
  wt (fun i => mulVec A x i == b i)

private theorem wt_le : {n : Nat} → (x : Bits n) → wt x ≤ n
  | 0, _ => Nat.le_refl 0
  | n + 1, x => by
    have h := wt_le (n := n) (fun i => x i.succ)
    have : (x 0).toNat ≤ 1 := Bool.toNat_le _
    simp only [wt]; omega

private theorem all_of_wt : {n : Nat} → (x : Bits n) → wt x = n → ∀ i, x i = true
  | 0, _, _, i => i.elim0
  | n + 1, x, h, i => by
    have h1 := wt_le (n := n) (fun i => x i.succ)
    have h2 : (x 0).toNat ≤ 1 := Bool.toNat_le _
    simp only [wt] at h
    have h3 : wt (fun i => x i.succ) = n := by omega
    have h4 : (x 0).toNat = 1 := by omega
    refine Fin.cases ?_ (fun i => all_of_wt _ h3 i) i
    cases hx : x 0
    · rw [hx] at h4; exact absurd h4 (by decide)
    · rfl

/-- A dual witness forces at least one violated context. -/
theorem satisfied_lt {m n : Nat} {A : BMat m n} {b y : Bits m}
    (h : DualWitness A b y) (x : Bits n) : satisfied A b x < m := by
  rcases Nat.lt_or_ge (satisfied A b x) m with h1 | h1
  · exact h1
  · exfalso
    have h2 : wt (fun i => mulVec A x i == b i) = m := Nat.le_antisymm (wt_le _) h1
    refine obstruction_sound h ⟨x, ?_⟩
    funext i
    simpa using all_of_wt _ h2 i

/-! ## Pauli strings with an exact fourth-root phase -/

/-- Single-qubit Pauli labels. -/
inductive Pauli where
  | I | X | Y | Z
deriving DecidableEq, Repr

namespace Pauli
/-- `P Q = i^k R`, returned as `(k, R)`. -/
def mul : Pauli → Pauli → Nat × Pauli
  | I, Q => (0, Q)
  | P, I => (0, P)
  | X, X => (0, I) | Y, Y => (0, I) | Z, Z => (0, I)
  | X, Y => (1, Z) | Y, Z => (1, X) | Z, X => (1, Y)
  | Y, X => (3, Z) | Z, Y => (3, X) | X, Z => (3, Y)

/-- The `2×2` matrix of a Pauli label over the Gaussian integers. -/
def mat (P : Pauli) (r c : Bool) : GInt :=
  match P with
  | I => bif r == c then ⟨1, 0⟩ else ⟨0, 0⟩
  | X => bif r == c then ⟨0, 0⟩ else ⟨1, 0⟩
  | Y => bif r == c then ⟨0, 0⟩ else bif r then ⟨0, 1⟩ else ⟨0, -1⟩
  | Z => bif r == c then (bif r then ⟨-1, 0⟩ else ⟨1, 0⟩) else ⟨0, 0⟩

/-- The symbolic product agrees with matrix multiplication. -/
theorem mul_correct (P Q : Pauli) (r c : Bool) :
    P.mat r false * Q.mat false c + P.mat r true * Q.mat true c
      = GInt.ipow (P.mul Q).1 * (P.mul Q).2.mat r c := by
  cases P <;> cases Q <;> cases r <;> cases c <;> decide
end Pauli

/-- A phase `i^ph` times a tensor product of Pauli matrices. -/
structure PStr where
  ph : Nat
  ops : List Pauli
deriving DecidableEq, Repr

namespace PStr
/-- Product of Pauli strings, with phase reduced modulo four. -/
def mul (s t : PStr) : PStr :=
  ⟨(s.ph + t.ph + ((s.ops.zipWith Pauli.mul t.ops).map Prod.fst).sum) % 4,
    (s.ops.zipWith Pauli.mul t.ops).map Prod.snd⟩
/-- Exact commutation, phases included. -/
def commutes (s t : PStr) : Bool := s.mul t = t.mul s
/-- Matrix entry of the string, with rows and columns labelled by bit lists. -/
def entry (s : PStr) (r c : List Bool) : GInt :=
  GInt.ipow s.ph * ((s.ops.zipWith (fun P rc => P.mat rc.1 rc.2) (r.zip c)).foldr (· * ·) 1)
end PStr

/-- Bit lists of length `n`, in increasing binary order. -/
def bitLists : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (bitLists n).map (false :: ·) ++ (bitLists n).map (true :: ·)

/-! ## The Peres-Mermin square -/

section PeresMermin
open Pauli

/-- The nine observables, row by row. -/
def pmGrid (r c : Fin 3) : PStr :=
  ⟨0, rowAt [[X, I], [I, X], [X, X], [I, Z], [Z, I], [Z, Z], [X, Z], [Z, X], [Y, Y]]
    (3 * r.val + c.val)⟩

theorem pm_rows_commute : ∀ r c d : Fin 3, (pmGrid r c).commutes (pmGrid r d) = true := by decide
theorem pm_cols_commute : ∀ c r s : Fin 3, (pmGrid r c).commutes (pmGrid s c) = true := by decide

/-- Every row multiplies to `+II`. -/
theorem pm_row_products : ∀ r : Fin 3,
    ((pmGrid r 0).mul (pmGrid r 1)).mul (pmGrid r 2) = ⟨0, [I, I]⟩ := by decide

/-- The first two columns multiply to `+II`; the third multiplies to `-II`. -/
theorem pm_col_products : ∀ c : Fin 3,
    ((pmGrid 0 c).mul (pmGrid 1 c)).mul (pmGrid 2 c)
      = ⟨if c = 2 then 2 else 0, [I, I]⟩ := by decide

/-- Every observable squares to the identity. -/
theorem pm_involutions : ∀ r c : Fin 3, (pmGrid r c).mul (pmGrid r c) = ⟨0, [I, I]⟩ := by decide

/-- `4×4` matrix check of the exceptional column. -/
theorem pm_third_column_matrix :
    ∀ r ∈ bitLists 2, ∀ c ∈ bitLists 2,
      ((bitLists 2).map fun k => ((bitLists 2).map fun l =>
          (pmGrid 0 2).entry r k * (pmGrid 1 2).entry k l * (pmGrid 2 2).entry l c).foldr
            (· + ·) 0).foldr (· + ·) 0
        = if r = c then ⟨-1, 0⟩ else 0 := by decide +kernel

/-- Contexts `0,1,2` are rows and `3,4,5` are columns; variable `3r+c` is cell `(r,c)`. -/
def pmA : BMat 6 9 := fun i j =>
  if i.val < 3 then j.val / 3 == i.val else j.val % 3 == i.val - 3

/-- Product of the three observables in context `i`. -/
def pmContext (i : Fin 6) : PStr :=
  match i.val with
  | 0 => ((pmGrid 0 0).mul (pmGrid 0 1)).mul (pmGrid 0 2)
  | 1 => ((pmGrid 1 0).mul (pmGrid 1 1)).mul (pmGrid 1 2)
  | 2 => ((pmGrid 2 0).mul (pmGrid 2 1)).mul (pmGrid 2 2)
  | 3 => ((pmGrid 0 0).mul (pmGrid 1 0)).mul (pmGrid 2 0)
  | 4 => ((pmGrid 0 1).mul (pmGrid 1 1)).mul (pmGrid 2 1)
  | _ => ((pmGrid 0 2).mul (pmGrid 1 2)).mul (pmGrid 2 2)

/-- Context signs, read off from the Pauli products. -/
def pmSign (i : Fin 6) : Bool := (pmContext i).ph == 2

theorem pmSign_eq : ∀ i, pmSign i = decide (i = 5) := by decide

theorem pm_dual : DualWitness pmA pmSign (ones 6) := by
  constructor
  · funext j; revert j; decide
  · decide

/-- No noncontextual value assignment exists. -/
theorem pm_contextual : ¬ Solvable pmA pmSign := obstruction_sound pm_dual

/-- At most five of the six contexts can be satisfied. -/
theorem pm_ceiling (x : Bits 9) : satisfied pmA pmSign x ≤ 5 := by
  have := satisfied_lt pm_dual x; omega

/-- The constant assignment `+1` attains five. -/
theorem pm_ceiling_tight : satisfied pmA pmSign (zeros 9) = 5 := by decide

end PeresMermin

/-! ## The three-qubit GHZ paradox -/

section GHZ
open Pauli

/-- Unnormalised `e_000 + e_111`. -/
def ghz : List Bool → GInt := fun x =>
  if x = [false, false, false] ∨ x = [true, true, true] then ⟨1, 0⟩ else 0

/-- Action of a Pauli string on a three-qubit vector. -/
def act (s : PStr) (v : List Bool → GInt) : List Bool → GInt := fun r =>
  ((bitLists 3).map fun c => s.entry r c * v c).foldr (· + ·) 0

theorem ghz_XXX : ∀ r ∈ bitLists 3, act ⟨0, [X, X, X]⟩ ghz r = ghz r := by decide +kernel
theorem ghz_XYY : ∀ r ∈ bitLists 3, act ⟨0, [X, Y, Y]⟩ ghz r = -ghz r := by decide +kernel
theorem ghz_YXY : ∀ r ∈ bitLists 3, act ⟨0, [Y, X, Y]⟩ ghz r = -ghz r := by decide +kernel
theorem ghz_YYX : ∀ r ∈ bitLists 3, act ⟨0, [Y, Y, X]⟩ ghz r = -ghz r := by decide +kernel

/-- Unnormalised expectation `⟨ghz| s |ghz⟩`. -/
def ghzExp (s : PStr) : GInt :=
  ((bitLists 3).map fun r => (ghz r).conj * act s ghz r).foldr (· + ·) 0

/-- The Mermin combination has value `8 = 4 ⟨ghz|ghz⟩`. -/
theorem ghz_mermin_value :
    ghzExp ⟨0, [X, X, X]⟩ + -ghzExp ⟨0, [X, Y, Y]⟩ + -ghzExp ⟨0, [Y, X, Y]⟩
      + -ghzExp ⟨0, [Y, Y, X]⟩ = ⟨8, 0⟩ ∧ ghzExp ⟨0, [I, I, I]⟩ = ⟨2, 0⟩ := by decide +kernel

/-- Variables `x₁ x₂ x₃ y₁ y₂ y₃`; contexts `XXX, XYY, YXY, YYX`. -/
def ghzA : BMat 4 6 := fun i j =>
  match i with
  | 0 => decide (j.val = 0 ∨ j.val = 1 ∨ j.val = 2)
  | 1 => decide (j.val = 0 ∨ j.val = 4 ∨ j.val = 5)
  | 2 => decide (j.val = 3 ∨ j.val = 1 ∨ j.val = 5)
  | 3 => decide (j.val = 3 ∨ j.val = 4 ∨ j.val = 2)

/-- Signs: `+` for `XXX` and `-` for the other three. -/
def ghzSign : Bits 4 := fun i => decide (i ≠ 0)

theorem ghz_dual : DualWitness ghzA ghzSign (ones 4) := by
  constructor
  · funext j; revert j; decide
  · decide

theorem ghz_contextual : ¬ Solvable ghzA ghzSign := obstruction_sound ghz_dual

theorem ghz_ceiling (x : Bits 6) : satisfied ghzA ghzSign x ≤ 3 := by
  have := satisfied_lt ghz_dual x; omega

/-- The sign `(-1)^b`. -/
def sgn (b : Bool) : Int := if b then -1 else 1

/-- Classical Mermin value at `x`. -/
def merminValue (x : Bits 6) : Int :=
  sgn (x 0) * sgn (x 1) * sgn (x 2) - sgn (x 0) * sgn (x 4) * sgn (x 5)
    - sgn (x 3) * sgn (x 1) * sgn (x 5) - sgn (x 3) * sgn (x 4) * sgn (x 2)

/-- Every deterministic assignment has `|M| ≤ 2`; in fact `M = ±2`. -/
theorem mermin_classical (x : Bits 6) : merminValue x = 2 ∨ merminValue x = -2 := by
  unfold merminValue
  cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;> cases x 4 <;> cases x 5 <;> decide

/-- One assignment attains three of four contexts and `M = 2`. -/
theorem ghz_ceiling_tight :
    satisfied ghzA ghzSign (zeros 6) = 1 ∧
    satisfied ghzA ghzSign (fun i => decide (i.val = 3)) = 3 ∧
    merminValue (fun i => decide (i.val = 3)) = 2 := by decide

end GHZ

end ContextualityWignerMagic
