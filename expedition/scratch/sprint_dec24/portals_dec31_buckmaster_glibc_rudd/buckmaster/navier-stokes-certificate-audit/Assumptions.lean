import Audit.Common.Prog
import Audit.Common.Sum
import NSOrbit.Proofs.ArithWitnessMain

/-!
# The standing assumptions

What the audit takes from documents and does not prove. In plain words, with the sources: `Assumptions.md`.
Nothing here is an axiom. The rounded arithmetic is the variable `M : ArithModel` of every theorem. A library
function is the set of all results that its document allows (`Prog`), with a lemma that a result exists.
So a theorem about a caller holds for every library that keeps to the document.

A function that is not yet listed is added here together with its section in `Assumptions.md` and its lemma.
-/

open NSOrbit NSOrbit.KitFloat Common

/-- There is an arithmetic with all properties that `ArithModel` demands: IEEE 754 itself. -/
theorem arith_exists : Nonempty ArithModel := arith_model_nonempty

/-- A complex number as the program stores it: real part, imaginary part. -/
abbrev ComplexF := Float64Val × Float64Val

namespace ComplexF

/-- Both parts are finite. -/
def IsFin (z : ComplexF) : Prop := z.1.IsFin ∧ z.2.IsFin

/-- The exact value of a stored complex number; a part that is not finite counts as 0. -/
noncomputable def val (z : ComplexF) : ℂ := ⟨z.1.val, z.2.val⟩

end ComplexF

namespace Assume

/-! ### The card -/

namespace cuda

/-- Exchange between the 32 threads of a warp, all taking part: thread `i` gets the word of thread `i xor k`. -/
def shfl_xor {α : Type} (s : Fin 32 → α) (k : Fin 32) : Fin 32 → α := fun i => s (i ^^^ k)

/-- The threads of a block are numbered from 0, and the threads `32 w, ..., 32 w + 31` are warp `w`. The block has `B`
threads, and 32 divides `B`. Every warp calls `f` with the words of its threads; thread `τ` gets what `f` returns for its
place `τ mod 32`. -/
def by_warp {α : Type} {B : ℕ} (full : 32 ∣ B) (f : (Fin 32 → α) → Fin 32 → α) (s : Fin B → α) : Fin B → α :=
  fun τ => f (fun k => s ⟨τ.val / 32 * 32 + k.val, by have := τ.isLt; have := k.isLt; omega⟩)
    ⟨τ.val % 32, by omega⟩

/-- Writes to a shared array with `P` places between two barriers. `w τ = some (j, v)`: thread `τ` writes `v` into place
`j`; `none`: it does not write. After the second barrier every thread sees the same array: a place holds a word that
one of the threads wrote there, or its old word if none did. If a thread writes outside of the array, nothing is
known about the result. -/
def write_shared {α : Type} {B P : ℕ} (old : Fin P → α) (w : Fin B → Option (ℕ × α)) : Prog (Fin P → α) :=
  Prog.any fun new => (∀ τ j v, w τ = some (j, v) → j < P) →
    ∀ j : Fin P, (∃ τ, w τ = some (j.val, new j)) ∨ ((∀ τ v, w τ ≠ some (j.val, v)) ∧ new j = old j)

/-- One thread reads place `j` of a shared array. Outside of the array it may get any word. -/
def read_shared {α : Type} {P : ℕ} (array : Fin P → α) (j : ℕ) : Prog α :=
  Prog.any fun v => ∀ h : j < P, v = array ⟨j, h⟩

theorem exists_write_shared {α : Type} {B P : ℕ} (old : Fin P → α) (w : Fin B → Option (ℕ × α)) :
    ∃ new, new ∈ write_shared old w := by
  classical
  refine ⟨fun j => if h : ∃ τ v, w τ = some (j.val, v) then h.choose_spec.choose else old j, fun _ j => ?_⟩
  by_cases h : ∃ τ v, w τ = some (j.val, v)
  · left; exact ⟨h.choose, by simp only [dif_pos h]; exact h.choose_spec.choose_spec⟩
  · right; exact ⟨fun τ v e => h ⟨τ, v, e⟩, by simp only [dif_neg h]⟩

theorem exists_read_shared {α : Type} [Nonempty α] {P : ℕ} (array : Fin P → α) (j : ℕ) :
    ∃ v, v ∈ read_shared array j := by
  by_cases h : j < P
  · exact ⟨array ⟨j, h⟩, fun _ => rfl⟩
  · exact ⟨Classical.arbitrary α, fun h' => absurd h' h⟩

/-- Modulus of a complex number (`hypot`). NVIDIA's table: at most 2 units in the last place away from the
correctly rounded value `M.rn ‖z‖`. One unit is at most `2 u |M.rn ‖z‖|`; the term `2^-1000` covers results below
the normal range. A finite result has finite parts. -/
def abs (M : ArithModel) (z : ComplexF) : Prog Float64Val := Prog.any fun r => NonNegOrInf r ∧
  (r.IsFin → z.IsFin ∧ |r.val - M.rn ‖z.val‖| ≤ 4 * u * M.rn ‖z.val‖ + 2 ^ (-1000 : ℤ))

theorem exists_abs (M : ArithModel) (z : ComplexF) : ∃ r, r ∈ abs M z := by
  have notFin : ∀ r : Float64Val, r = .posInf → r ∈ abs M z := by
    rintro r rfl; exact ⟨⟨by simp, fun h => h.elim⟩, fun h => h.elim⟩
  by_cases hz : z.IsFin
  · by_cases hr : |M.rn ‖z.val‖| ≤ omegaMax
    · refine ⟨.finite _ ⟨M.rn_mem _, hr⟩, nonNegOrInf_of_fin trivial (rn_nonneg M (norm_nonneg _)), fun _ => ⟨hz, ?_⟩⟩
      simp only [Float64Val.val, sub_self, abs_zero]
      have := rn_nonneg M (norm_nonneg z.val)
      have := u_nonneg
      positivity
    · exact ⟨_, notFin _ rfl⟩
  · exact ⟨_, notFin _ rfl⟩

end cuda

/-! ### PyTorch -/

namespace torch

/-- `sum` over one axis with `n` entries: rounded additions in an unknown order; 0 if there is no entry. -/
def sum (M : ArithModel) {n : ℕ} (x : Fin n → Float64Val) : Prog Float64Val :=
  Prog.any fun r => OutsideFactsV3.IsSumTreeResult M x r ∨ (n = 0 ∧ r = float64Zero)

theorem exists_sum (M : ArithModel) {n : ℕ} (x : Fin n → Float64Val) : ∃ r, r ∈ sum M x := by
  rcases Nat.eq_zero_or_pos n with h | h
  · exact ⟨_, Or.inr ⟨h, rfl⟩⟩
  · obtain ⟨r, hr⟩ := Common.exists_sum M h x
    exact ⟨r, Or.inl hr⟩

/-- A sum of terms `≥ 0` is `≥ 0`; if it is finite, all terms are, and it is at least `(1-u)^(n-1)` times the exact sum. -/
theorem sum_lower (M : ArithModel) {n : ℕ} {x : Fin n → Float64Val} {r : Float64Val} (h : r ∈ sum M x)
    (hx : ∀ i, NonNegOrInf (x i)) :
    NonNegOrInf r ∧ (r.IsFin → (∀ i, (x i).IsFin) ∧ (1 - u) ^ (n - 1) * ∑ i, (x i).val ≤ r.val) := by
  rcases h with h | ⟨rfl, rfl⟩
  · exact Common.sum_lower M h hx
  · exact ⟨nonNegOrInf_zero, fun _ => ⟨fun i => i.elim0, by simp [float64Zero, Float64Val.val]⟩⟩

/-- A sum of terms `≥ 0` whose result is below `2^-1022` is exact. -/
theorem sum_small (M : ArithModel) {n : ℕ} {x : Fin n → Float64Val} {r : Float64Val} (h : r ∈ sum M x)
    (hx : ∀ i, NonNegOrInf (x i)) (hf : r.IsFin) (small : r.val < 2 ^ (-1022 : ℤ)) : ∑ i, (x i).val = r.val := by
  rcases h with h | ⟨rfl, rfl⟩
  · exact Common.sum_small M h hx hf small
  · simp [float64Zero, Float64Val.val]

/-- `max` over all entries: one of the entries and not below any other. If an entry is not a number, neither is
the result. Without entries the call stops, so there is no result. -/
def max {n : ℕ} (x : Fin n → Float64Val) : Prog Float64Val :=
  Prog.any fun r => (∃ i, r = x i) ∧ (r = .nan ∨ ∀ i, (x i).le r)

theorem exists_max {n : ℕ} (hn : 0 < n) (x : Fin n → Float64Val) : ∃ r, r ∈ max x := by
  by_cases hnan : ∃ i, x i = .nan
  · obtain ⟨i, hi⟩ := hnan
    exact ⟨x i, ⟨i, rfl⟩, Or.inl hi⟩
  · -- without "not a number" the comparison is that of the extended real numbers
    let e : Float64Val → EReal := fun | .finite v _ => (v : EReal) | .posInf => ⊤ | .negInf => ⊥ | .nan => ⊥
    have he : ∀ a b : Float64Val, a ≠ .nan → b ≠ .nan → e a ≤ e b → a.le b := by
      intro a b ha hb h
      rcases a with ⟨v, hv⟩ | _ | _ | _ <;> rcases b with ⟨w, hw⟩ | _ | _ | _ <;>
        simp_all [e, Float64Val.le]
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨i, hi⟩ := Finite.exists_max fun i => e (x i)
    exact ⟨x i, ⟨i, rfl⟩, Or.inr fun j => he _ _ (fun h => hnan ⟨j, h⟩) (fun h => hnan ⟨i, h⟩) (hi j)⟩

/-- `maximum` of two numbers, entry by entry; "not a number" is handed on. -/
def maximum (a b : Float64Val) : Prog Float64Val := max ![a, b]

theorem exists_maximum (a b : Float64Val) : ∃ r, r ∈ maximum a b := exists_max (by norm_num) _

/-- `linalg.cholesky`: nothing is assumed about the numbers returned. `α` is the type of the entries, real or complex. -/
def cholesky {α : Type} {n : ℕ} (_ : Fin n → Fin n → α) : Prog (Fin n → Fin n → α) := Prog.any fun _ => True

/-- `linalg.solve_triangular` with the identity on the right: nothing is assumed about the numbers returned. -/
def solve_triangular {α : Type} {n : ℕ} (_ : Fin n → Fin n → α) : Prog (Fin n → Fin n → α) := Prog.any fun _ => True

theorem exists_cholesky {α : Type} {n : ℕ} (A : Fin n → Fin n → α) : ∃ C, C ∈ cholesky A := ⟨A, trivial⟩
theorem exists_solve_triangular {α : Type} {n : ℕ} (C : Fin n → Fin n → α) : ∃ L, L ∈ solve_triangular C := ⟨C, trivial⟩

end torch

end Assume

#print axioms arith_exists
#print axioms Assume.torch.exists_max
#print axioms Assume.torch.sum_lower
#print axioms Assume.cuda.exists_abs
#print axioms Assume.cuda.exists_write_shared
#print axioms Assume.cuda.exists_read_shared
