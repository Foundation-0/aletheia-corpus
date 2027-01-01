import Ising.PaperII.MagneticField.Activity.Machine
import Ising.PaperII.MagneticField.Activity.RatBound

/-!
# Stage ExAO, third run: the rational-activity statement

Paper `manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex`, tex 4106-4111
(inventory J129, corrected text): "For a rational physical activity `y = a/b ∈ (0,1)` with
`b > 0` odd, this gives a direct one-input residue machine for the integer
`I_n = b^{2n} B_n(a/b)`. Since `0 ≤ M_n ≤ 1`,
`0 ≤ I_n ≤ ½ (4b³/(b-a))^n`, `M_n = 2 (b-a)^n I_n/(4^n b^{3n})`.
Exact reconstruction therefore requires precision linear in `n` for fixed `a, b`. [...] At
`K = 0` (`y = 1`) all positive moments vanish."

* **`exAO_rational_activity`** (plan name): the six assertions in one statement;
* `exAO_rational_factor`: `I_n ≡ b^{2n} B_n(t) (mod 2^p)` with `t ≡ a/b`, the product of the
  periodic multiplier and a 2-adic specialisation;
* `exAO_rational_precision`: precision linear in `n` suffices for the exact reconstruction of
  `I_n` from its residue.

The pieces are proved in `ExAORatDefs.lean` (the integer `I_n`), `ExAORatBound.lean` (size,
moments), `ExAOEval.lean` and `ExAOMachine.lean` (the explicit system).
-/

set_option autoImplicit false

open Polynomial

namespace Ising3D

/-- **The rational-activity statement** (paper tex 4106-4111, inventory J129; plan name). Let
`y = a/b ∈ (0,1)` be a rational activity with `b > 0` odd, i.e. `0 < a < b` and `b` odd, and
let `I_n = exAO_I a b n`. Then:
1. `I_n` is the integer `b^{2n} B_n(a/b)`;
2. for `n ≥ 1`, `0 ≤ I_n ≤ ½ (4b³/(b-a))^n`;
3. the activity is physical: `a/b = e^{-4K}` for some coupling `K > 0`;
4. whenever `e^{-4K} = a/b`, the moments of the thermodynamic measure are
   `M_n(K) = 2 (b-a)^n I_n/(4^n b^{3n})` for `n ≥ 1`;
5. for every `p` there is an explicit one-input residue system for `n ↦ I_n mod 2^p`: the
   system `exAO_ISys a b p` on the state set `exAO_IState p` (which depends on `p` only),
   started in `exAO_IInit p`, outputs `I_n mod 2^p` after reading the binary digits of `n`
   least significant first (`cubAL_Gen`), is invariant under zero-digit padding
   (`cubAL_PadInv`), and has at most `exAO_IBound p` states; hence the sequence is
   2-automatic (`cubAL_IsAuto`), with at most `exAO_IBound p` kernel elements;
6. the multiplier `b^{2n}` is periodic modulo `2^p`, with period dividing `2^p`.
Clause 5 and 6 use only that `b` is odd; clauses 1 and 4 only `b ≠ 0`. -/
theorem exAO_rational_activity (a b : ℤ) (ha : 0 < a) (hab : a < b) (hb : Odd b) :
    (∀ n : ℕ, ((exAO_I a b n : ℤ) : ℚ) =
      (b : ℚ) ^ (2 * n) * aeval ((a : ℚ) / (b : ℚ)) (exAE_B n)) ∧
    (∀ n : ℕ, 1 ≤ n → 0 ≤ exAO_I a b n ∧
      (exAO_I a b n : ℝ) ≤ 1 / 2 * (4 * (b : ℝ) ^ 3 / ((b : ℝ) - (a : ℝ))) ^ n) ∧
    (∃ K : ℝ, 0 < K ∧ Real.exp (-4 * K) = (a : ℝ) / (b : ℝ)) ∧
    (∀ K : ℝ, Real.exp (-4 * K) = (a : ℝ) / (b : ℝ) → ∀ n : ℕ, 1 ≤ n →
      exAE_M n K =
        2 * ((b : ℝ) - (a : ℝ)) ^ n * (exAO_I a b n : ℝ) / (4 ^ n * (b : ℝ) ^ (3 * n))) ∧
    (∀ p : ℕ,
      cubAL_Gen (exAO_ISys a b p) (exAO_IInit p)
        (cubAL_ofSeq fun n : ℕ ↦ ((exAO_I a b n : ℤ) : ZMod (2 ^ p))) ∧
      cubAL_PadInv (exAO_ISys a b p) ∧ Nat.card (exAO_IState p) ≤ exAO_IBound p ∧
      cubAL_IsAuto (cubAL_ofSeq fun n : ℕ ↦ ((exAO_I a b n : ℤ) : ZMod (2 ^ p))) ∧
      (cubAL_kernel (cubAL_ofSeq fun n : ℕ ↦ ((exAO_I a b n : ℤ) : ZMod (2 ^ p)))).ncard ≤
        exAO_IBound p) ∧
    (∀ p n : ℕ,
      ((b : ℤ) : ZMod (2 ^ p)) ^ (2 * (n + 2 ^ p)) = ((b : ℤ) : ZMod (2 ^ p)) ^ (2 * n)) := by
  have hb0 : b ≠ 0 := by omega
  exact ⟨fun n ↦ exAO_I_rat a b hb0 n,
    fun n hn ↦ ⟨(exAO_I_bounds a b ha hab n hn).1, (exAO_I_bounds a b ha hab n hn).2.1⟩,
    exAO_activity_coupling a b ha hab,
    fun K hK n hn ↦ exAO_I_moment a b hb0 K hK n hn,
    fun p ↦ exAO_ISys_spec a b hb p,
    fun p n ↦ exAO_odd_sq_pow_periodic b hb p n⟩

/-- **`I_n mod 2^p` is the periodic multiplier times a 2-adic specialisation** (paper tex
4106: "this gives a direct one-input residue machine", "this" being the specialisation
statement of Theorem field:affine-dichotomy): for odd `b` and every `p`, the integer
`t = exAO_tRep a b p` satisfies `b t ≡ a (mod 2^p)` (it is the residue of the 2-adic integer
`a/b`), and `I_n ≡ b^{2n} B_n(t) (mod 2^p)` for every `n`. -/
theorem exAO_rational_factor (a b : ℤ) (hb : Odd b) (p : ℕ) :
    ((b : ℤ) : ZMod (2 ^ p)) * ((exAO_tRep a b p : ℤ) : ZMod (2 ^ p)) =
      ((a : ℤ) : ZMod (2 ^ p)) ∧
    ∀ n : ℕ, ((exAO_I a b n : ℤ) : ZMod (2 ^ p)) = ((b : ℤ) : ZMod (2 ^ p)) ^ (2 * n) *
      ((aeval (exAO_tRep a b p) (exAE_B n) : ℤ) : ZMod (2 ^ p)) :=
  ⟨exAO_tRep_spec a b hb p, fun n ↦ exAO_I_zmod_tRep a b hb p n⟩

/-- **Precision linear in `n`** (paper tex 4110: "Exact reconstruction therefore requires
precision linear in `n` for fixed `a, b`"): for `0 < a < b` there is a `c` with
`4b³ ≤ 2^c (b-a)`, and for every such `c` and every `n ≥ 1` the integer `I_n` is the least
nonnegative representative of its residue modulo `2^{cn}`: the residue machine at precision
`cn` reconstructs `I_n` exactly. (That a precision linear in `n` is sufficient is what is
proved; the paper's "requires" is not a lower bound.) -/
theorem exAO_rational_precision (a b : ℤ) (ha : 0 < a) (hab : a < b) :
    (∃ c : ℕ, 4 * b ^ 3 ≤ 2 ^ c * (b - a)) ∧
    ∀ c : ℕ, 4 * b ^ 3 ≤ 2 ^ c * (b - a) → ∀ n : ℕ, 1 ≤ n →
      exAO_I a b n = ((((exAO_I a b n : ℤ) : ZMod (2 ^ (c * n))).val : ℕ) : ℤ) := by
  refine ⟨?_, fun c hc n hn ↦ exAO_I_precision a b ha hab c hc n hn⟩
  refine ⟨(4 * b ^ 3).toNat, ?_⟩
  have hbpos : 0 < b := by omega
  have h0 : 0 ≤ 4 * b ^ 3 := by positivity
  have h1 : (((4 * b ^ 3).toNat : ℕ) : ℤ) < 2 ^ (4 * b ^ 3).toNat := by
    exact_mod_cast Nat.lt_two_pow_self (n := (4 * b ^ 3).toNat)
  rw [Int.toNat_of_nonneg h0] at h1
  have h2 : (1 : ℤ) ≤ b - a := by omega
  have h3 : (0 : ℤ) ≤ 2 ^ (4 * b ^ 3).toNat := by positivity
  exact h1.le.trans (le_mul_of_one_le_right h3 h2)

end Ising3D
