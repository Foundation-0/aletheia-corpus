import Ising.PaperII.MagneticField.CartierSystems.Arrays
import Ising.PaperII.MagneticField.CartierSystems.Binom
import Ising.PaperII.MagneticField.CartierSystems.Galois
import Ising.PaperII.MagneticField.ModularRecovery.Transform
import Ising.PaperII.MagneticField.Activity.NegPoly
import Ising.PaperII.MagneticField.Activity.NegTools

/-!
# Stage ExAN, part 5: the finite state system of the scaled array `b*` modulo `2^p`

Paper: `manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex`, Theorem
`field:transform`, clause (d) (tex l.855-856: "The array `b*_{n,j}` (extended by zero at `n = 0`
and `j > 2n`) has an effectively constructible finite joint binary kernel modulo every fixed
`2^p`"), with the proof of tex l.866-867: "The array of binomial coefficients has rational
generating function `1/(1 - U(1 + V))`, and `C_{M,m}` is a difference of its affine pullbacks.
The constraints on the summation indices `m, k` are affine, with both bounded by `n + j`. Hence
the multi-input affine summation argument [...], applied to (field:magnetic-transform), proves
the stated automaticity of `b*`."

* `exAN_bstarArr p`: the residues modulo `2^p` of stage ExAJ's array `exAJ_bstarExt`, i.e. of
  `b*_{n,j} = [d^j] B_n(1 - 4d)` extended by zero at `n = 0` and `j > 2n`.
* The division-free magnetic transform `field:magnetic-transform` is stage ExAJ's
  `exAJ_magnetic`; it enters here only through `exAN_bstarSum_eq`.
* `exAN_bstarSum p`: the right-hand side of the magnetic transform modulo `2^p` as a bounded
  affine sum (stage ExAD) over `(m, k)` with `1 ≤ n`, `j ≤ 2n`, `n ≤ m ≤ n + j`, `n ≤ k ≤ m`, of
  the sign `(-1)^{n+1}` times the product of the difference array of the binomial coefficients
  at `(2(n+j) - 1, n + j - m)` (this is `C_{n+j,m}`), the binomial array at `(k - 1, n - 1)` and
  the array `a` at `(m, k)`.
* `exAN_bstarSys p`: the reachable part of stage ExAD's explicit system for this sum, built
  from the parity system of the sign, two copies of the Cartier system of `1 - U(1 + V)`, the
  system of `a_{m,k} mod 2^p` and the carry recognizer of the extended affine relation (fibre
  bound `1`, argument bound `2`, padding `a = 3`). It produces `exAN_bstarSum p`, is
  padding-invariant and has at most `exAN_bstarBound p` states (`exAN_bstarSys_spec`).
* `exAN_bstar_auto`: Theorem `field:transform`, clause (d).
* `exAN_col_div_isAuto`: a column `n ↦ β_n mod 2^p` is automatic if `(n, j) ↦ 4^j β_n` is the
  column `j` of an array automatic modulo `2^{p + 2j}` (division by `4^j` with the corresponding
  precision loss); `exAN_beta_col_isAuto`: the columns `n ↦ β_{n,j} mod 2^p` of the unscaled
  coefficients `B_n(y) = ∑_j β_{n,j} (1 - y)^j` are automatic (input of stage ExAO).
* `exAN_bstarDigitSys p i`, `exAN_bstar_digitSeries`: the digit systems of the machine for
  `b*` and their coefficient series (tex l.880, l.4091-4096).
-/

set_option autoImplicit false

namespace Ising3D

/-! ### The array `b*` -/

/-- The joint array `(n, j) ↦ b*_{n,j} mod 2^p`, "extended by zero at `n = 0` and `j > 2n`"
(tex l.855): the residues of stage ExAJ's extended array `exAJ_bstarExt`, where
`b*_{n,j} = [d^j] B_n(1 - 4d) = exAJ_bstar n j`. Index `0` is `n`, index `1` is `j`. -/
noncomputable def exAN_bstarArr (p : ℕ) (nj : Fin 2 → ℕ) : ZMod (2 ^ p) :=
  ((exAJ_bstarExt (nj 0) (nj 1) : ℤ) : ZMod (2 ^ p))

/-- The array `exAN_bstarArr p` in the form of the plan: zero for `n = 0` or `j > 2n`, and the
residue of `b*_{n,j}` otherwise. -/
theorem exAN_bstarArr_eq_ite (p : ℕ) (nj : Fin 2 → ℕ) :
    exAN_bstarArr p nj =
      if nj 0 = 0 ∨ 2 * nj 0 < nj 1 then 0
      else ((exAJ_bstar (nj 0) (nj 1) : ℤ) : ZMod (2 ^ p)) :=
  exAJ_bstarExt_cast _ _ _

/-- For `n ≥ 1` the array is the residue of `b*_{n,j}` for every `j` (the coefficients with
`j > 2n` vanish by themselves, stage ExAJ). -/
theorem exAN_bstarArr_of_pos (p : ℕ) (nj : Fin 2 → ℕ) (hn : 1 ≤ nj 0) :
    exAN_bstarArr p nj = ((exAJ_bstar (nj 0) (nj 1) : ℤ) : ZMod (2 ^ p)) := by
  rw [exAN_bstarArr, exAJ_bstarExt_of_pos _ hn]

/-! ### The affine relation, the arguments and the weight -/

/-- The affine relation of the magnetic transform on `(n, j, m, k)`:
`1 ≤ n`, `j ≤ 2n`, `n ≤ m ≤ n + j`, `n ≤ k ≤ m`. -/
def exAN_bstarRel : cubAM_AffRel (2 + 2) :=
  .inter (.nonneg (exAN_form (-1) 1 0 0 0))
    (.inter (.nonneg (exAN_form 0 2 (-1) 0 0))
      (.inter (.nonneg (exAN_form 0 (-1) 0 1 0))
        (.inter (.nonneg (exAN_form 0 1 1 (-1) 0))
          (.inter (.nonneg (exAN_form 0 (-1) 0 0 1)) (.nonneg (exAN_form 0 0 0 1 (-1)))))))

/-- The relation of the magnetic transform in terms of the indices. -/
theorem exAN_holds_bstarRel (n x : Fin 2 → ℕ) :
    cubAM_Holds exAN_bstarRel (Fin.append n x) ↔
      1 ≤ n 0 ∧ n 1 ≤ 2 * n 0 ∧ n 0 ≤ x 0 ∧ x 0 ≤ n 0 + n 1 ∧ n 0 ≤ x 1 ∧ x 1 ≤ x 0 := by
  simp only [exAN_bstarRel, cubAM_Holds, exAN_formEval]
  omega

/-- The affine arguments of the three arrays of the magnetic transform at `(n, j, m, k)`:
`(2(n + j) - 1, n + j - m)`, `(k - 1, n - 1)` and `(m, k)`. -/
def exAN_bstarForms : Fin 6 → cubAM_AffForm (2 + 2) :=
  ![exAN_form (-1) 2 2 0 0, exAN_form 0 1 1 (-1) 0, exAN_form (-1) 0 0 0 1,
    exAN_form (-1) 1 0 0 0, exAN_form 0 0 0 1 0, exAN_form 0 0 0 0 1]

/-- The product of the three arrays of the magnetic transform on integer arguments
`y = (y₀, …, y₅)`: the difference array of the binomial coefficients at `(y₀, y₁)`, the
binomial array at `(y₂, y₃)` and the array `a mod 2^p` at `(y₄, y₅)` (negative arguments are
read as `0`; they do not occur on the relation). -/
noncomputable def exAN_bstarW (p : ℕ) (y : Fin 6 → ℤ) : ZMod (2 ^ p) :=
  ((exAN_ballot (y 0).toNat (y 1).toNat : ℤ) : ZMod (2 ^ p)) *
    (Nat.choose (y 2).toNat (y 3).toNat : ZMod (2 ^ p)) *
      exAN_aArr p ![(y 4).toNat, (y 5).toNat]

/-- **The right-hand side of the magnetic transform modulo `2^p`** as a bounded affine sum with
two retained indices `(n, j)` and two summed indices `(m, k)` (it vanishes for `n = 0` and for
`j > 2n`, where the relation has empty fibres). -/
noncomputable def exAN_bstarSum (p : ℕ) : (Fin 2 → ℕ) → ZMod (2 ^ p) :=
  exAD_affSum (b := 2) (d := 2) exAN_bstarRel fun z ↦
    (-1) ^ (z 0 + 1) * exAN_bstarW p fun t ↦ cubAM_formEval (exAN_bstarForms t) z

/-- On the relation, the arguments of the arrays are nonnegative and at most
`2 (1 + n + j)`. -/
theorem exAN_bstarForms_bound (n x : Fin 2 → ℕ)
    (h : cubAM_Holds exAN_bstarRel (Fin.append n x)) (t : Fin 6) :
    0 ≤ cubAM_formEval (exAN_bstarForms t) (Fin.append n x) ∧
      cubAM_formEval (exAN_bstarForms t) (Fin.append n x) ≤
        ((2 : ℕ) : ℤ) * (1 + ∑ j, (n j : ℤ)) := by
  rw [exAN_holds_bstarRel] at h
  rw [Fin.sum_univ_two]
  fin_cases t
  · change 0 ≤ cubAM_formEval (exAN_form (-1) 2 2 0 0) _ ∧
      cubAM_formEval (exAN_form (-1) 2 2 0 0) _ ≤ _
    rw [exAN_formEval]
    constructor <;> push_cast <;> omega
  · change 0 ≤ cubAM_formEval (exAN_form 0 1 1 (-1) 0) _ ∧
      cubAM_formEval (exAN_form 0 1 1 (-1) 0) _ ≤ _
    rw [exAN_formEval]
    constructor <;> push_cast <;> omega
  · change 0 ≤ cubAM_formEval (exAN_form (-1) 0 0 0 1) _ ∧
      cubAM_formEval (exAN_form (-1) 0 0 0 1) _ ≤ _
    rw [exAN_formEval]
    constructor <;> push_cast <;> omega
  · change 0 ≤ cubAM_formEval (exAN_form (-1) 1 0 0 0) _ ∧
      cubAM_formEval (exAN_form (-1) 1 0 0 0) _ ≤ _
    rw [exAN_formEval]
    constructor <;> push_cast <;> omega
  · change 0 ≤ cubAM_formEval (exAN_form 0 0 0 1 0) _ ∧
      cubAM_formEval (exAN_form 0 0 0 1 0) _ ≤ _
    rw [exAN_formEval]
    constructor <;> push_cast <;> omega
  · change 0 ≤ cubAM_formEval (exAN_form 0 0 0 0 1) _ ∧
      cubAM_formEval (exAN_form 0 0 0 0 1) _ ≤ _
    rw [exAN_formEval]
    constructor <;> push_cast <;> omega

/-- On the relation, the product of the three arrays at the affine arguments is
`C_{n+j,m} · binom(k-1, n-1) · a_{m,k}` modulo `2^p`. -/
theorem exAN_bstarW_eval (p : ℕ) (n x : Fin 2 → ℕ)
    (h : cubAM_Holds exAN_bstarRel (Fin.append n x)) :
    exAN_bstarW p (fun t ↦ cubAM_formEval (exAN_bstarForms t) (Fin.append n x)) =
      ((exAA_CMm (n 0 + n 1) (x 0) : ℤ) : ZMod (2 ^ p)) *
        (Nat.choose (x 1 - 1) (n 0 - 1) : ZMod (2 ^ p)) *
          ((exAI_a (x 0) (x 1) : ℤ) : ZMod (2 ^ p)) := by
  rw [exAN_holds_bstarRel] at h
  have e0 : (cubAM_formEval (exAN_bstarForms 0) (Fin.append n x)).toNat =
      2 * (n 0 + n 1) - 1 := by
    change (cubAM_formEval (exAN_form (-1) 2 2 0 0) _).toNat = _
    rw [exAN_formEval]
    omega
  have e1 : (cubAM_formEval (exAN_bstarForms 1) (Fin.append n x)).toNat =
      n 0 + n 1 - x 0 := by
    change (cubAM_formEval (exAN_form 0 1 1 (-1) 0) _).toNat = _
    rw [exAN_formEval]
    omega
  have e2 : (cubAM_formEval (exAN_bstarForms 2) (Fin.append n x)).toNat = x 1 - 1 := by
    change (cubAM_formEval (exAN_form (-1) 0 0 0 1) _).toNat = _
    rw [exAN_formEval]
    omega
  have e3 : (cubAM_formEval (exAN_bstarForms 3) (Fin.append n x)).toNat = n 0 - 1 := by
    change (cubAM_formEval (exAN_form (-1) 1 0 0 0) _).toNat = _
    rw [exAN_formEval]
    omega
  have e4 : (cubAM_formEval (exAN_bstarForms 4) (Fin.append n x)).toNat = x 0 := by
    change (cubAM_formEval (exAN_form 0 0 0 1 0) _).toNat = _
    rw [exAN_formEval]
    omega
  have e5 : (cubAM_formEval (exAN_bstarForms 5) (Fin.append n x)).toNat = x 1 := by
    change (cubAM_formEval (exAN_form 0 0 0 0 1) _).toNat = _
    rw [exAN_formEval]
    omega
  simp only [exAN_bstarW, e0, e1, e2, e3, e4, e5]
  rw [exAN_CMm_eq_ballot (n 0 + n 1) (x 0) h.2.2.2.1]
  rfl

/-- **The magnetic transform identifies the sum with `b*`**: by equation
`field:magnetic-transform` (stage ExAJ, `exAJ_magnetic`), the bounded affine sum
`exAN_bstarSum p` is the array `(n, j) ↦ b*_{n,j} mod 2^p` extended by zero. -/
theorem exAN_bstarSum_eq (p : ℕ) : exAN_bstarSum p = exAN_bstarArr p := by
  funext nj
  rw [exAN_bstarArr_eq_ite]
  by_cases hn : 1 ≤ nj 0 ∧ nj 1 ≤ 2 * nj 0
  · have hne : ¬ (nj 0 = 0 ∨ 2 * nj 0 < nj 1) := by omega
    rw [exAN_bstarSum, exAN_affSum_two _ _ nj (Finset.Icc (nj 0) (nj 0 + nj 1))
      (fun m ↦ Finset.Icc (nj 0) m) (fun x ↦ by
        rw [exAN_holds_bstarRel]
        simp only [Finset.mem_Icc]
        omega)]
    simp only [hne, ↓reduceIte]
    rw [exAJ_magnetic _ hn.1 _]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hm hk
    have hS : cubAM_Holds exAN_bstarRel (Fin.append nj ![m, k]) := by
      rw [exAN_holds_bstarRel]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      omega
    rw [exAN_bstarW_eval p nj ![m, k] hS, exAN_append_two_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · have hne : nj 0 = 0 ∨ 2 * nj 0 < nj 1 := by omega
    rw [exAN_bstarSum, exAN_affSum_two _ _ nj ∅ (fun _ ↦ ∅) (fun x ↦ by
      rw [exAN_holds_bstarRel]
      simp only [Finset.notMem_empty, and_self, iff_false]
      omega)]
    simp only [hne, ↓reduceIte, Finset.sum_empty]

/-! ### The explicit system -/

/-- The states of the product of the three array systems of the magnetic transform: two
numerator states of the Cartier system of `1 - U(1 + V)` and a state of the system of
`a_{m,k} mod 2^p`. -/
def exAN_bstarWState (p : ℕ) : Type :=
  (cubAL_numState p (exAN_binBound p) × cubAL_numState p (exAN_binBound p)) × exAN_aState p

set_option synthInstance.maxSize 2000 in
/-- Equality of states of the product of the three array systems is decidable. -/
noncomputable instance exAN_bstarWState_decEq (p : ℕ) : DecidableEq (exAN_bstarWState p) :=
  inferInstanceAs (DecidableEq ((cubAL_numState p (exAN_binBound p) ×
    cubAL_numState p (exAN_binBound p)) × exAN_aState p))

/-- The product of the three array systems has finitely many states. -/
noncomputable instance exAN_bstarWState_fintype (p : ℕ) : Fintype (exAN_bstarWState p) :=
  inferInstanceAs (Fintype ((cubAL_numState p (exAN_binBound p) ×
    cubAL_numState p (exAN_binBound p)) × exAN_aState p))

/-- The product of the three array systems on the six packed arguments: the difference array
reads the arguments `0, 1`, the binomial array the arguments `2, 3` and the system of `a` the
arguments `4, 5`; the outputs are multiplied (Lemma `mod:lem-kernel-operations`). -/
noncomputable def exAN_bstarWSys (p : ℕ) :
    cubAL_StateSys 6 (exAN_bstarWState p) (ZMod (2 ^ p)) :=
  cubAL_pairSys
    (cubAL_pairSys (cubAL_projSys (![0, 1] : Fin 2 → Fin 6) (exAN_binSys p))
      (cubAL_projSys (![2, 3] : Fin 2 → Fin 6) (exAN_binSys p)) fun a b ↦ a * b)
    (cubAL_projSys (![4, 5] : Fin 2 → Fin 6) (exAN_aSys p)) fun a b ↦ a * b

/-- The initial state of the product of the three array systems. -/
noncomputable def exAN_bstarWInit (p : ℕ) : exAN_bstarWState p :=
  ((exAN_balInit p, exAN_binInit p), exAN_aInit p)

/-- The product system produces the product of the three arrays on `ℕ⁶`. -/
theorem exAN_bstarWSys_gen (p : ℕ) :
    cubAL_Gen (exAN_bstarWSys p) (exAN_bstarWInit p)
      (fun y ↦ exAN_bstarW p fun t ↦ (y t : ℤ)) := by
  have h := cubAL_pairSys_gen _ _ (fun a b : ZMod (2 ^ p) ↦ a * b) _ _
    (cubAL_pairSys_gen _ _ (fun a b : ZMod (2 ^ p) ↦ a * b) _ _
      (cubAL_projSys_gen (![0, 1] : Fin 2 → Fin 6) _ _ (exAN_balSys_gen p))
      (cubAL_projSys_gen (![2, 3] : Fin 2 → Fin 6) _ _ (exAN_binSys_gen p)))
    (cubAL_projSys_gen (![4, 5] : Fin 2 → Fin 6) _ _ (exAN_aSys_spec p).1)
  have e : (fun y : Fin 6 → ℕ ↦ exAN_bstarW p fun t ↦ (y t : ℤ)) = fun n : Fin 6 → ℕ ↦
      ((exAN_ballot (n ((![0, 1] : Fin 2 → Fin 6) 0)) (n ((![0, 1] : Fin 2 → Fin 6) 1)) : ℤ) :
          ZMod (2 ^ p)) *
        (Nat.choose (n ((![2, 3] : Fin 2 → Fin 6) 0)) (n ((![2, 3] : Fin 2 → Fin 6) 1)) :
          ZMod (2 ^ p)) *
        exAN_aArr p fun j ↦ n ((![4, 5] : Fin 2 → Fin 6) j) := by
    funext y
    simp [exAN_bstarW, exAN_aArr]
  rw [e]
  exact h

/-- The weight system of the sign `(-1)^{n+1}` on `(n, j, m, k)`. -/
def exAN_bstarSgnSys (p : ℕ) : cubAL_StateSys (2 + 2) (Option (Fin 2)) (ZMod (2 ^ p)) :=
  exAN_paritySys (0 : Fin (2 + 2)) (exAN_sgn (ZMod (2 ^ p)))

/-- The weight system produces the sign `(-1)^{n+1}`. -/
theorem exAN_bstarSgnSys_gen (p : ℕ) :
    cubAL_Gen (exAN_bstarSgnSys p) none (fun z ↦ (-1 : ZMod (2 ^ p)) ^ (z 0 + 1)) := by
  have h := exAN_paritySys_gen (0 : Fin (2 + 2)) (exAN_sgn (ZMod (2 ^ p)))
  have e : (fun z : Fin (2 + 2) → ℕ ↦ (-1 : ZMod (2 ^ p)) ^ (z 0 + 1)) =
      fun z ↦ exAN_sgn (ZMod (2 ^ p)) ⟨z 0 % 2, Nat.mod_lt _ (by norm_num)⟩ :=
    funext fun z ↦ (exAN_sgn_mod (ZMod (2 ^ p)) (z 0)).symm
  rw [e]
  exact h

/-- The states of the summation system of `b*`: row vectors over the joint states of the sign
system, the three array systems and the recognizer of the extended affine relation (stage
ExAD, argument bound `2`). -/
abbrev exAN_bstarRawState (p : ℕ) : Type :=
  (Option (Fin 2) × exAN_bstarWState p) ×
    cubAM_RelState (exAD_argRel (b := 2) (d := 2) exAN_bstarRel exAN_bstarForms 2) →
      ZMod (2 ^ p)

/-- The bounded affine summation system of the magnetic transform (stage ExAD's system for a
sum of a weight times arrays at affine arguments, two retained indices `(n, j)`, fibre bound
`1`, argument bound `2`, padding `a = 3`, since `max(1, 2) · 3 < 2^3`). -/
noncomputable def exAN_bstarRawSys (p : ℕ) :
    cubAL_StateSys 2 (exAN_bstarRawState p) (ZMod (2 ^ p)) :=
  exAD_argSys (b := 2) (d := 2) (exAN_bstarSgnSys p) (exAN_bstarWSys p) exAN_bstarRel
    exAN_bstarForms 2 3

/-- The initial row vector of the summation system of `b*`. -/
noncomputable def exAN_bstarRawInit (p : ℕ) : exAN_bstarRawState p :=
  exAD_argInit (b := 2) (d := 2) none (exAN_bstarWInit p) exAN_bstarRel exAN_bstarForms 2

/-- The summation system produces the right-hand side of the magnetic transform modulo
`2^p`. -/
theorem exAN_bstarRawSys_gen (p : ℕ) :
    cubAL_Gen (exAN_bstarRawSys p) (exAN_bstarRawInit p) (exAN_bstarSum p) := by
  refine exAD_argSys_gen (b := 2) (d := 2) (exAN_bstarSgnSys p) none (exAN_bstarSgnSys_gen p)
    (exAN_bstarWSys p) (exAN_bstarWInit p) (exAN_bstarWSys_gen p) exAN_bstarRel 1 ?_
    exAN_bstarForms 2 (fun n x hS _ t ↦ exAN_bstarForms_bound n x hS t) 3 (by norm_num)
  intro n x hS i
  rw [exAN_holds_bstarRel] at hS
  rw [Fin.sum_univ_two]
  fin_cases i
  · change x 0 ≤ _
    omega
  · change x 1 ≤ _
    omega

/-- The state set of the system of `b*_{n,j} mod 2^p`: the reachable row vectors. It depends
only on `p`. -/
abbrev exAN_bstarState (p : ℕ) : Type :=
  cubAO_Reach (exAN_bstarRawSys p) (exAN_bstarRawInit p)

/-- **The finite state system of `b*_{n,j} mod 2^p`** (Theorem `field:transform` (d)): the
reachable part of the summation system of the magnetic transform. It reads the paired binary
digits of `(n, j)`. -/
noncomputable def exAN_bstarSys (p : ℕ) :
    cubAL_StateSys 2 (exAN_bstarState p) (ZMod (2 ^ p)) :=
  cubAO_reachSys (exAN_bstarRawSys p) (exAN_bstarRawInit p)

/-- The distinguished state of the system of `b*_{n,j} mod 2^p`. -/
noncomputable def exAN_bstarInit (p : ℕ) : exAN_bstarState p :=
  cubAO_reachInit (exAN_bstarRawSys p) (exAN_bstarRawInit p)

/-- The bound on the number of states of the system of `b*_{n,j} mod 2^p`:
`(2^p)^{3 · binCard² · aBound · relCard}` (stage ExAD's count, with `3` states of the sign
system, `binCard = (2^p)^{(μ_p+1)^2}` and the bound `exAN_aBound p` of the system of `a`). -/
noncomputable def exAN_bstarBound (p : ℕ) : ℕ :=
  (2 ^ p) ^ (3 * (exAN_binCard p * exAN_binCard p * exAN_aBound p) *
    cubAM_relCard (exAD_argRel (b := 2) (d := 2) exAN_bstarRel exAN_bstarForms 2))

/-- The product of the three array systems has at most `binCard² · aBound` states. -/
theorem exAN_bstarWState_card_le (p : ℕ) :
    Fintype.card (exAN_bstarWState p) ≤ exAN_binCard p * exAN_binCard p * exAN_aBound p := by
  rw [← Nat.card_eq_fintype_card, exAN_bstarWState, Nat.card_prod, Nat.card_prod]
  exact Nat.mul_le_mul (Nat.mul_le_mul (exAN_binState_card_le p) (exAN_binState_card_le p))
    (exAN_aSys_spec p).2.2

/-- The summation system of `b*` has at most `exAN_bstarBound p` states. -/
theorem exAN_bstarRawState_card_le (p : ℕ) :
    Nat.card (exAN_bstarRawState p) ≤ exAN_bstarBound p := by
  rw [Nat.card_eq_fintype_card, exAD_argSys_card, ZMod.card, exAN_bstarBound,
    Fintype.card_option, Fintype.card_fin]
  exact Nat.pow_le_pow_right (by positivity) (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ (exAN_bstarWState_card_le p)))

/-- The system `exAN_bstarSys p` produces the right-hand side of the magnetic transform modulo
`2^p`, is padding-invariant, and has at most `exAN_bstarBound p` states. -/
theorem exAN_bstarSys_spec (p : ℕ) :
    cubAL_Gen (exAN_bstarSys p) (exAN_bstarInit p) (exAN_bstarSum p) ∧
      cubAL_PadInv (exAN_bstarSys p) ∧ Nat.card (exAN_bstarState p) ≤ exAN_bstarBound p := by
  obtain ⟨h1, h2, h3⟩ := exAD_reachSys_spec _ _ (exAN_bstarRawSys_gen p)
  exact ⟨h1, h2, h3.trans (exAN_bstarRawState_card_le p)⟩

/-- **Theorem `field:transform`, clause (d) (tex l.855-856; proof tex l.866-867): "the array
`b*_{n,j}` (extended by zero at `n = 0` and `j > 2n`) has an effectively constructible finite
joint binary kernel modulo every fixed `2^p`".** For every `p` the array
`(n, j) ↦ b*_{n,j} mod 2^p`, extended by zero, is produced by the explicit finite system
`exAN_bstarSys p` reading the paired binary digits of `(n, j)`, least significant first, whose
state set depends on `p` only; the system is padding-invariant and has at most
`exAN_bstarBound p` states; hence the array is jointly `2`-automatic, with at most that many
kernel elements. -/
theorem exAN_bstar_auto (p : ℕ) :
    cubAL_Gen (exAN_bstarSys p) (exAN_bstarInit p) (exAN_bstarArr p) ∧
      cubAL_PadInv (exAN_bstarSys p) ∧ Nat.card (exAN_bstarState p) ≤ exAN_bstarBound p ∧
      cubAL_IsAuto (exAN_bstarArr p) ∧
      (cubAL_kernel (exAN_bstarArr p)).ncard ≤ exAN_bstarBound p := by
  obtain ⟨h1, h2, h3⟩ := exAN_bstarSys_spec p
  rw [exAN_bstarSum_eq] at h1
  exact ⟨h1, h2, h3, cubAL_isAuto_of_gen _ _ h1, (cubAL_kernel_ncard_le _ _ h1).trans h3⟩

/-! ### Division by `4^j`: the columns of the unscaled coefficients -/

/-- The value of the residue of `4^j β` modulo `2^{p + 2j}`, divided by `4^j`, is the residue
of `β` modulo `2^p` ("divide by `4^j` with the corresponding precision loss", tex l.856). -/
theorem exAN_div_four_pow (p j : ℕ) (β : ℤ) :
    ((((4 ^ j * β : ℤ) : ZMod (2 ^ (p + 2 * j))).val / 4 ^ j : ℕ) : ZMod (2 ^ p)) =
      ((β : ℤ) : ZMod (2 ^ p)) := by
  have h4 : (4 : ℤ) ^ j = 2 ^ (2 * j) := by
    rw [pow_mul]
    norm_num
  have hpos : (0 : ℤ) < 4 ^ j := by positivity
  have hval : ((((4 ^ j * β : ℤ) : ZMod (2 ^ (p + 2 * j))).val : ℕ) : ℤ) =
      4 ^ j * (β % 2 ^ p) := by
    rw [ZMod.val_intCast]
    push_cast
    rw [pow_add, ← h4, mul_comm ((2 : ℤ) ^ p) (4 ^ j), Int.mul_emod_mul_of_pos _ _ hpos]
  have hnn : (0 : ℤ) ≤ β % 2 ^ p := Int.emod_nonneg _ (by positivity)
  have hnat : ((4 ^ j * β : ℤ) : ZMod (2 ^ (p + 2 * j))).val = 4 ^ j * (β % 2 ^ p).toNat := by
    have : ((((4 ^ j * β : ℤ) : ZMod (2 ^ (p + 2 * j))).val : ℕ) : ℤ) =
        ((4 ^ j * (β % 2 ^ p).toNat : ℕ) : ℤ) := by
      rw [hval]
      push_cast
      rw [Int.toNat_of_nonneg hnn]
    exact_mod_cast this
  rw [hnat, Nat.mul_div_cancel_left _ (by positivity)]
  have h2 : (((β % 2 ^ p).toNat : ℕ) : ZMod (2 ^ p)) = (((β % 2 ^ p : ℤ)) : ZMod (2 ^ p)) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn]
  rw [h2]
  have h3 : ((2 : ℤ) ^ p) = ((2 ^ p : ℕ) : ℤ) := by push_cast; rfl
  rw [h3, ZMod.intCast_mod]

/-- **Columns after division by `4^j`**: if an array `f` is jointly automatic modulo
`2^{p + 2j}` and its column `j` is `n ↦ 4^j β_n`, then `n ↦ β_n mod 2^p` is automatic. -/
theorem exAN_col_div_isAuto (p j : ℕ) (β : ℕ → ℤ) (f : (Fin 2 → ℕ) → ZMod (2 ^ (p + 2 * j)))
    (hf : cubAL_IsAuto f)
    (h : ∀ n, f ![n, j] = ((4 ^ j * β n : ℤ) : ZMod (2 ^ (p + 2 * j)))) :
    cubAL_IsAuto (cubAL_ofSeq fun n ↦ ((β n : ℤ) : ZMod (2 ^ p))) := by
  have h1 := cubAL_isAuto_comp
    (fun r : ZMod (2 ^ (p + 2 * j)) ↦ ((r.val / 4 ^ j : ℕ) : ZMod (2 ^ p)))
    (exAO_col_isAuto f hf j)
  have e : (fun n : Fin 1 → ℕ ↦ (((cubAL_ofSeq (fun n ↦ f ![n, j]) n).val / 4 ^ j : ℕ) :
      ZMod (2 ^ p))) = cubAL_ofSeq fun n ↦ ((β n : ℤ) : ZMod (2 ^ p)) := by
    funext n
    simp only [cubAL_ofSeq]
    rw [h, exAN_div_four_pow]
  rw [e] at h1
  exact h1

/-- **The columns of the unscaled coefficients are automatic** (tex l.4139; the statement
required by stage ExAO for the affine-coordinate criterion): for all `p` and `j`, the sequence
`n ↦ β_{n,j} mod 2^p`, `β_{n,j} = [X^j] B_n(1 - X)` (so `B_n(y) = ∑_j β_{n,j} (1 - y)^j`), has a
finite binary kernel. It is the column `j` of the array `b* = 4^j β` at precision `p + 2j`,
divided by `4^j`. -/
theorem exAN_beta_col_isAuto (p j : ℕ) :
    cubAL_IsAuto (cubAL_ofSeq fun n : ℕ ↦
      ((((exAE_B n).comp (1 - Polynomial.X)).coeff j : ℤ) : ZMod (2 ^ p))) := by
  refine exAN_col_div_isAuto p j (fun n ↦ ((exAE_B n).comp (1 - Polynomial.X)).coeff j)
    (exAN_bstarArr (p + 2 * j)) (exAN_bstar_auto (p + 2 * j)).2.2.2.1 fun n ↦ ?_
  simp only [exAN_bstarArr, Matrix.cons_val_zero, Matrix.cons_val_one]
  congr 1
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [exAJ_bstarExt_zero_left, exAO_B_zero, Polynomial.zero_comp, Polynomial.coeff_zero,
      mul_zero]
  · rw [exAJ_bstarExt_of_pos n hn, exAJ_bstar_eq]
    rfl

/-! ### The digit systems of the machine for `b*` and their Frobenius systems -/

/-- The digit system of the machine for `b*` (tex l.4092: "for a state `s` and a specified
binary digit of the output of the machine for `b*`"): the system `exAN_bstarSys p` with the
output replaced by its binary digit `ε_{p,i}` (stage AP's digit map). -/
noncomputable def exAN_bstarDigitSys (p i : ℕ) : cubAL_StateSys 2 (exAN_bstarState p) (ZMod 2) :=
  cubAL_mapSys (cubAP_digit p i) (exAN_bstarSys p)

/-- The digit systems of the machine for `b*` are padding-invariant. -/
theorem exAN_bstarDigitSys_padInv (p i : ℕ) : cubAL_PadInv (exAN_bstarDigitSys p i) :=
  cubAL_mapSys_padInv _ _ (exAN_bstarSys_spec p).2.1

/-- The matrix `M = ∑_{i,j} U^i V^j T_{ij}` of the Frobenius system of the machine for `b*`
depends on the precision `p` only, not on the digit: all digit systems have the same
transitions, hence the same solution field. -/
theorem exAN_bstar_frobMat_eq (p i j : ℕ) :
    exAN_frobMat (exAN_bstarDigitSys p i) = exAN_frobMat (exAN_bstarDigitSys p j) :=
  rfl

/-- The coefficient series of the distinguished state of the digit system is the digit series
of `b*`: `∑_{n,j} ε_{p,i}(b*_{n,j} mod 2^p) U^n V^j` (the array extended by zero). -/
theorem exAN_bstar_digitSeries (p i : ℕ) (n : Fin 2 → ℕ) :
    MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm n)
        (exAN_stateSeries (exAN_bstarDigitSys p i) (exAN_bstarInit p)) =
      cubAP_digit p i (exAN_bstarArr p n) :=
  exAN_stateSeries_gen _ _ (cubAL_mapSys_gen (cubAP_digit p i) _ _ (exAN_bstar_auto p).1) n

end Ising3D
