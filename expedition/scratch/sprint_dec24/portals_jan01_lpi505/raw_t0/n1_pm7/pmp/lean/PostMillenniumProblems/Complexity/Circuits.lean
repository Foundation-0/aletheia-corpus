import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Fin.VecNotation

namespace PostMillenniumProblems.Complexity

namespace Circuits

/-- A gate in a Boolean circuit with `n` inputs and `m` previously computed wires. -/
inductive Gate (n m : ℕ) : Type
  | input : Fin n → Gate n m
  | const : Bool → Gate n m
  | not : Fin m → Gate n m
  | and : Fin m → Fin m → Gate n m
  | or : Fin m → Fin m → Gate n m

/-- Evaluate a single gate given the `n` inputs and `m` prior wire values. -/
def Gate.eval {n m : ℕ} (inp : Fin n → Bool) (wires : Fin m → Bool) : Gate n m → Bool
  | .input i => inp i
  | .const b => b
  | .not i => !(wires i)
  | .and i j => wires i && wires j
  | .or i j => wires i || wires j

/-- A Boolean circuit on `n` input bits, represented as a straight-line sequence of gates.
The output is the value of the final wire (or `false` if empty). -/
inductive Circuit (n : ℕ) : ℕ → Type
  | nil : Circuit n 0
  | cons {m : ℕ} : Gate n m → Circuit n m → Circuit n (m + 1)

/-- Number of gates in a circuit. -/
def Circuit.size {n m : ℕ} (_ : Circuit n m) : ℕ := m

/-- Evaluate all wires of a circuit on input `inp : Fin n → Bool`. -/
def Circuit.evalWires {n : ℕ} : {m : ℕ} → Circuit n m → (Fin n → Bool) → (Fin m → Bool)
  | 0, .nil, _ => Fin.elim0
  | _ + 1, .cons g rest, inp =>
    let wires := rest.evalWires inp
    Fin.snoc wires (g.eval inp wires)

/-- Output bit of a circuit on input `inp : Fin n → Bool` (the last wire, or `false` if empty). -/
def Circuit.eval {n : ℕ} : {m : ℕ} → Circuit n m → (Fin n → Bool) → Bool
  | 0, .nil, _ => false
  | m + 1, c, inp => c.evalWires inp ⟨m, Nat.lt_succ_self m⟩

/-- Remap wire references in a gate along `f : Fin m → Fin m'`. -/
def Gate.weaken {n m m' : ℕ} (f : Fin m → Fin m') : Gate n m → Gate n m'
  | .input i => .input i
  | .const b => .const b
  | .not i => .not (f i)
  | .and i j => .and (f i) (f j)
  | .or i j => .or (f i) (f j)

/-- Evaluating a weakened gate agrees with evaluating the original gate on pulled-back wires. -/
theorem Gate.eval_weaken {n m m' : ℕ} (f : Fin m → Fin m') (g : Gate n m)
    (inp : Fin n → Bool) (wires' : Fin m' → Bool) :
    (g.weaken f).eval inp wires' = g.eval inp (fun i => wires' (f i)) := by
  cases g <;> rfl

/-- Concatenate two circuits: `c₁` followed by `c₂` (with `c₂`'s wires shifted by `a`). -/
def Circuit.append {n a : ℕ} (c₁ : Circuit n a) : {b : ℕ} → Circuit n b → Circuit n (a + b)
  | 0, .nil => c₁
  | _ + 1, .cons g rest => .cons (g.weaken (Fin.natAdd a)) (c₁.append rest)

/-- `Circuit.append` preserves the wires of `c₁` on `Fin.castAdd b i`. -/
theorem Circuit.evalWires_append_castAdd {n a : ℕ} (c₁ : Circuit n a) :
    ∀ {b : ℕ} (c₂ : Circuit n b) (inp : Fin n → Bool) (i : Fin a),
      (c₁.append c₂).evalWires inp (Fin.castAdd b i) = c₁.evalWires inp i
  | 0, .nil, _, _ => rfl
  | b + 1, .cons g rest, inp, i => by
    simp only [Circuit.append, Circuit.evalWires]
    have hlt : (Fin.castAdd (b + 1) i).1 < a + b := by simp; omega
    have hcast : Fin.castAdd (b + 1) i = Fin.castSucc (Fin.castAdd b i) := by
      ext; simp
    rw [hcast, Fin.snoc_castSucc]
    exact Circuit.evalWires_append_castAdd c₁ rest inp i

/-- `Circuit.append` evaluates `c₂`'s wires at `Fin.natAdd a j`. -/
theorem Circuit.evalWires_append_natAdd {n a : ℕ} (c₁ : Circuit n a) :
    ∀ {b : ℕ} (c₂ : Circuit n b) (inp : Fin n → Bool) (j : Fin b),
      (c₁.append c₂).evalWires inp (Fin.natAdd a j) = c₂.evalWires inp j
  | 0, .nil, _, j => Fin.elim0 j
  | b + 1, .cons g rest, inp, j => by
    simp only [Circuit.append, Circuit.evalWires]
    refine Fin.lastCases ?_ ?_ j
    · have hlast : Fin.natAdd a (Fin.last b) = Fin.last (a + b) := by ext; simp
      rw [hlast]
      erw [Fin.snoc_last, Fin.snoc_last]
      rw [Gate.eval_weaken]
      congr 1
      funext i
      exact Circuit.evalWires_append_natAdd c₁ rest inp i
    · intro j'
      have hcast : Fin.natAdd a (Fin.castSucc j') = Fin.castSucc (Fin.natAdd a j') := by
        ext; simp
      rw [hcast, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact Circuit.evalWires_append_natAdd c₁ rest inp j'

/-- Build a circuit of size `M` from a family of gates `∀ i : Fin M, Gate n i`. -/
def Circuit.ofFn {n : ℕ} : {M : ℕ} → (∀ i : Fin M, Gate n i) → Circuit n M
  | 0, _ => .nil
  | M + 1, f =>
    .cons (f ⟨M, Nat.lt_succ_self M⟩) (Circuit.ofFn fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)

/-- Prefix characterization of `Circuit.ofFn`: wire `j < k ≤ M` depends only on the prefix `Fin k`. -/
theorem Circuit.evalWires_ofFn_take {n : ℕ} :
    ∀ {M : ℕ} (f : ∀ i : Fin M, Gate n i) (inp : Fin n → Bool)
      {k : ℕ} (hk : k ≤ M) (j : Fin k),
      (Circuit.ofFn f).evalWires inp ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩ =
        (Circuit.ofFn (fun i : Fin k => f ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩)).evalWires inp j
  | 0, _, _, k, hk, j => by
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0; exact Fin.elim0 j
  | M + 1, f, inp, k, hk, j => by
    by_cases hkm : k = M + 1
    · subst hkm; rfl
    · have hk' : k ≤ M := Nat.lt_succ_iff.mp (lt_of_le_of_ne hk hkm)
      have hcast : (⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩ : Fin (M + 1)) =
          Fin.castSucc ⟨j.1, Nat.lt_of_lt_of_le j.2 hk'⟩ := by ext; rfl
      simp only [Circuit.ofFn, Circuit.evalWires]
      rw [hcast, Fin.snoc_castSucc]
      exact Circuit.evalWires_ofFn_take (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) inp hk' j

/-- Wire `i` of `Circuit.ofFn f` evaluates `f i` on the earlier wires of `Circuit.ofFn f`. -/
theorem Circuit.evalWires_ofFn {n M : ℕ} (f : ∀ i : Fin M, Gate n i)
    (inp : Fin n → Bool) (i : Fin M) :
    (Circuit.ofFn f).evalWires inp i =
      (f i).eval inp (fun j => (Circuit.ofFn f).evalWires inp ⟨j.1, lt_trans j.2 i.2⟩) := by
  have hk : i.1 + 1 ≤ M := i.2
  have htake := Circuit.evalWires_ofFn_take f inp hk ⟨i.1, Nat.lt_succ_self i.1⟩
  rw [htake]
  simp only [Circuit.ofFn, Circuit.evalWires]
  erw [Fin.snoc_last]
  congr 1
  funext j
  exact (Circuit.evalWires_ofFn_take f inp (Nat.le_of_lt hk) j).symm

/-- Single-gate `const` circuit of size `1`. -/
def Circuit.const1 (n : ℕ) (b : Bool) : Circuit n 1 :=
  .cons (.const b) .nil

/-- Single-gate `input` circuit of size `1`. -/
def Circuit.input1 {n : ℕ} (i : Fin n) : Circuit n 1 :=
  .cons (.input i) .nil

end Circuits

/-- Non-uniform polynomial-size circuit family on `n` inputs. -/
structure PolyCircuitFamily (L : List Bool → Bool) : Type where
  sizeBound : Polynomial ℕ
  size : ℕ → ℕ
  circuit : ∀ n : ℕ, Circuits.Circuit n (size n)
  size_le : ∀ n : ℕ, size n ≤ sizeBound.eval n
  correct : ∀ (n : ℕ) (x : Fin n → Bool), (circuit n).eval x = L (List.ofFn x)

/-- A language `L : List Bool → Bool` is in `P/poly` if it is decided by a non-uniform
family of polynomial-size Boolean circuits. -/
def InPPoly (L : List Bool → Bool) : Prop :=
  Nonempty (PolyCircuitFamily L)

end PostMillenniumProblems.Complexity
