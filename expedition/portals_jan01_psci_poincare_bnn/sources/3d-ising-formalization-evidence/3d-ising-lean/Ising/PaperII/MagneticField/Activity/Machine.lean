import Ising.PaperII.MagneticField.Activity.Eval
import Ising.PaperII.MagneticField.Activity.Pull

/-!
# Stage ExAO, third run: the one-input residue system of the rational-activity evaluator

Paper `manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex`, tex 4106-4111
(inventory J129): "For a rational physical activity `y = a/b ∈ (0,1)` with `b > 0` odd, this
gives a direct one-input residue machine for the integer `I_n = b^{2n} B_n(a/b)`", and tex
4141, last sentence: "For the rational-activity evaluator the multiplier `b^{2n}` is periodic
with period dividing a power of two".

The system is explicit (convention E8 of the stage plan): for every `p` there is ONE finite
transition system `exAO_compSys p`, reading the binary digits of `n` least significant first,
whose state set `exAO_IState p` depends on `p` only. It runs side by side

* the residue register of `n mod 2^p` (stage AO's `cubAO_linSys`), which carries the periodic
  multipliers `b^{2n}` and `(1 - t)^{-n}`;
* for every `j < p` the system `exAO_betaSys p j` of the column `n ↦ β_{n,j} mod 2^p`: the
  column `j` of the system of the scaled array `b*` at precision `p + 2j` (Theorem
  field:transform (d), stage ExAN), followed by the exact division by `4^j`;
* the system `exAO_halfSys p` of `n ↦ ½ binom(2n, n) mod 2^p` and, for `1 ≤ m ≤ p²`, the
  system `exAO_binSeqSys p m` of `n ↦ binom(2n, n+m) mod 2^p` (affine pullbacks of the Cartier
  system of the binomial array `1/(1 - U(1 + V))`).

The integers `a, b` enter only through the output map `exAO_IOut a b p`: with `t` the residue
of `a/b` modulo `2^p` (`exAO_tRep a b p`), the output is `b^{2n}` times
`Σ_{j<p} β_{n,j} (1-t)^j` if `t` is odd, and `b^{2n} (1-t)^{-n}` times
`½ binom(2n, n) + Σ_{m=1}^{p²} binom(2n, n+m) q_m(t)` if `t` is even (`ExAOEval.lean`).

* `exAO_ISys a b p := cubAL_mapSys (exAO_IOut a b p) (exAO_compSys p)`, `exAO_IInit p`;
* **`exAO_ISys_spec`**: for odd `b` (and every integer `a`) the system produces
  `n ↦ I_n mod 2^p`, is padding-invariant, has at most `exAO_IBound p` states, and the
  sequence is automatic with at most `exAO_IBound p` kernel elements.

No system is instantiated at a concrete `p`; nothing is evaluated.
-/

set_option autoImplicit false

open Polynomial

namespace Ising3D

/-! ### The columns `n ↦ β_{n,j} mod 2^p` -/

/-- The state set of the system of the column `n ↦ β_{n,j} mod 2^p`: the reachable row
vectors of the substitution system `n ↦ (n, j)` over the system of `b*` at precision
`p + 2j`. -/
abbrev exAO_BetaState (p j : ℕ) : Type :=
  exAO_PullState (exAN_bstarSys (p + 2 * j)) (exAN_bstarInit (p + 2 * j)) 1 0 0 j

/-- **The system of the column `n ↦ β_{n,j} mod 2^p`** (paper tex 4139: "theorem
field:transform at precision `p + 2j` followed by the fixed exact division by `4^j`"): the
column `j` of the system of `b*_{n,j} mod 2^{p+2j}`, with the output residue divided by
`4^j`. -/
noncomputable def exAO_betaSys (p j : ℕ) : cubAL_StateSys 1 (exAO_BetaState p j) (ZMod (2 ^ p)) :=
  cubAL_mapSys (fun r : ZMod (2 ^ (p + 2 * j)) ↦ ((r.val / 4 ^ j : ℕ) : ZMod (2 ^ p)))
    (exAO_pullSys (exAN_bstarSys (p + 2 * j)) (exAN_bstarInit (p + 2 * j)) 1 0 0 j)

/-- The distinguished state of the system of the column `n ↦ β_{n,j} mod 2^p`. -/
noncomputable def exAO_betaInit (p j : ℕ) : exAO_BetaState p j :=
  exAO_pullInit (exAN_bstarSys (p + 2 * j)) (exAN_bstarInit (p + 2 * j)) 1 0 0 j

/-- The bound on the number of states of the system of the column `n ↦ β_{n,j} mod 2^p`:
`(2^{p+2j})^{N · relCard}` with `N = exAN_bstarBound (p + 2j)`. -/
noncomputable def exAO_betaBound (p j : ℕ) : ℕ :=
  exAO_pullBound (2 ^ (p + 2 * j)) (exAN_bstarBound (p + 2 * j)) 1 0 0 j

/-- The system `exAO_betaSys p j` produces `n ↦ β_{n,j} mod 2^p`
(`β_{n,j} = [X^j] B_n(1 - X)`), is padding-invariant, and has at most `exAO_betaBound p j`
states. -/
theorem exAO_betaSys_spec (p j : ℕ) :
    cubAL_Gen (exAO_betaSys p j) (exAO_betaInit p j)
      (cubAL_ofSeq fun n : ℕ ↦ ((exAJ_beta n j : ℤ) : ZMod (2 ^ p))) ∧
    cubAL_PadInv (exAO_betaSys p j) ∧ Nat.card (exAO_BetaState p j) ≤ exAO_betaBound p j := by
  obtain ⟨h1, h2, h3⟩ := exAO_pullSys_spec (exAN_bstarSys (p + 2 * j))
    (exAN_bstarInit (p + 2 * j)) (exAN_bstarArr (p + 2 * j)) (exAN_bstar_auto (p + 2 * j)).1
    1 0 0 j (exAN_bstarBound (p + 2 * j)) (exAN_bstar_auto (p + 2 * j)).2.2.1
  refine ⟨?_, cubAL_mapSys_padInv _ _ h2, ?_⟩
  · have h := cubAL_mapSys_gen
      (fun r : ZMod (2 ^ (p + 2 * j)) ↦ ((r.val / 4 ^ j : ℕ) : ZMod (2 ^ p))) _ _ h1
    have e : (fun n : Fin 1 → ℕ ↦
        ((((cubAL_ofSeq fun n : ℕ ↦ exAN_bstarArr (p + 2 * j) ![1 * n + 0, 0 * n + j]) n).val /
          4 ^ j : ℕ) : ZMod (2 ^ p))) =
        cubAL_ofSeq fun n : ℕ ↦ ((exAJ_beta n j : ℤ) : ZMod (2 ^ p)) := by
      funext n
      simp only [cubAL_ofSeq]
      rw [one_mul, add_zero, zero_mul, zero_add]
      exact (exAO_beta_div p (n 0) j).2.symm
    rw [e] at h
    exact h
  · rw [Nat.card_zmod] at h3
    exact h3

/-! ### The binomial sequences `n ↦ binom(2n, n+m) mod 2^q` -/

/-- The state set of the system of the binomial sequence `n ↦ binom(2n, n+m) mod 2^q`: the
reachable row vectors of the substitution system `n ↦ (2n, n+m)` over the Cartier system of
the binomial array. -/
abbrev exAO_BinState (q m : ℕ) : Type :=
  exAO_PullState (exAN_binSys q) (exAN_binInit q) 2 0 1 m

/-- **The system of the binomial sequence `n ↦ binom(2n, n+m) mod 2^q`**: the affine pullback
`n ↦ (2n, n+m)` of the Cartier system of the binomial array `1/(1 - U(1 + V))` (paper tex
4141: "the rational-array and affine summation theorems apply"). -/
noncomputable def exAO_binSeqSys (q m : ℕ) : cubAL_StateSys 1 (exAO_BinState q m) (ZMod (2 ^ q)) :=
  exAO_pullSys (exAN_binSys q) (exAN_binInit q) 2 0 1 m

/-- The distinguished state of the system of `n ↦ binom(2n, n+m) mod 2^q`. -/
noncomputable def exAO_binSeqInit (q m : ℕ) : exAO_BinState q m :=
  exAO_pullInit (exAN_binSys q) (exAN_binInit q) 2 0 1 m

/-- The bound on the number of states of the system of `n ↦ binom(2n, n+m) mod 2^q`:
`(2^q)^{N · relCard}` with `N = exAN_binCard q = (2^q)^{(μ_q+1)²}`. -/
def exAO_binSeqBound (q m : ℕ) : ℕ :=
  exAO_pullBound (2 ^ q) (exAN_binCard q) 2 0 1 m

/-- The system `exAO_binSeqSys q m` produces `n ↦ binom(2n, n+m) mod 2^q`, is
padding-invariant, and has at most `exAO_binSeqBound q m` states. -/
theorem exAO_binSeqSys_spec (q m : ℕ) :
    cubAL_Gen (exAO_binSeqSys q m) (exAO_binSeqInit q m)
      (cubAL_ofSeq fun n : ℕ ↦ (Nat.choose (2 * n) (n + m) : ZMod (2 ^ q))) ∧
    cubAL_PadInv (exAO_binSeqSys q m) ∧ Nat.card (exAO_BinState q m) ≤ exAO_binSeqBound q m := by
  obtain ⟨h1, h2, h3⟩ := exAO_pullSys_spec (exAN_binSys q) (exAN_binInit q)
    (fun y ↦ (Nat.choose (y 0) (y 1) : ZMod (2 ^ q))) (exAN_binSys_gen q) 2 0 1 m
    (exAN_binCard q) (exAN_binState_card_le q)
  refine ⟨?_, h2, ?_⟩
  · have e : (cubAL_ofSeq fun n : ℕ ↦ (fun y : Fin 2 → ℕ ↦ (Nat.choose (y 0) (y 1) :
        ZMod (2 ^ q))) ![2 * n + 0, 1 * n + m]) =
        cubAL_ofSeq fun n : ℕ ↦ (Nat.choose (2 * n) (n + m) : ZMod (2 ^ q)) := by
      funext n
      simp only [cubAL_ofSeq, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero, one_mul]
    rw [e] at h1
    exact h1
  · rw [Nat.card_zmod] at h3
    exact h3

/-- **The system of `n ↦ ½ binom(2n, n) mod 2^p`**: the system of the central binomial
coefficients `binom(2n, n)` at precision `p + 1`, with the output residue halved. -/
noncomputable def exAO_halfSys (p : ℕ) :
    cubAL_StateSys 1 (exAO_BinState (p + 1) 0) (ZMod (2 ^ p)) :=
  cubAL_mapSys (fun r : ZMod (2 ^ (p + 1)) ↦ ((r.val / 2 : ℕ) : ZMod (2 ^ p)))
    (exAO_binSeqSys (p + 1) 0)

/-- The system `exAO_halfSys p` produces `n ↦ ⌊binom(2n, n)/2⌋ mod 2^p` (the constant term of
`C_n`; the value `0` at `n = 0`), is padding-invariant, and has at most
`exAO_binSeqBound (p + 1) 0` states. -/
theorem exAO_halfSys_spec (p : ℕ) :
    cubAL_Gen (exAO_halfSys p) (exAO_binSeqInit (p + 1) 0)
      (cubAL_ofSeq fun n : ℕ ↦ ((n.centralBinom / 2 : ℕ) : ZMod (2 ^ p))) ∧
    cubAL_PadInv (exAO_halfSys p) ∧
    Nat.card (exAO_BinState (p + 1) 0) ≤ exAO_binSeqBound (p + 1) 0 := by
  obtain ⟨h1, h2, h3⟩ := exAO_binSeqSys_spec (p + 1) 0
  refine ⟨?_, cubAL_mapSys_padInv _ _ h2, h3⟩
  have h := cubAL_mapSys_gen
    (fun r : ZMod (2 ^ (p + 1)) ↦ ((r.val / 2 : ℕ) : ZMod (2 ^ p))) _ _ h1
  have e : (fun n : Fin 1 → ℕ ↦
      ((((cubAL_ofSeq fun n : ℕ ↦ (Nat.choose (2 * n) (n + 0) : ZMod (2 ^ (p + 1)))) n).val / 2 :
        ℕ) : ZMod (2 ^ p))) =
      cubAL_ofSeq fun n : ℕ ↦ ((n.centralBinom / 2 : ℕ) : ZMod (2 ^ p)) := by
    funext n
    simp only [cubAL_ofSeq]
    rw [add_zero, exAO_half_residue, Nat.centralBinom_eq_two_mul_choose]
  rw [e] at h
  exact h

/-! ### The component system: its state set depends on `p` only -/

/-- **The state set of the residue system of the rational-activity evaluator.** It depends on
`p` only: the residue register `(ℤ/2^p)²`, the states of the `p` column systems of `β`, the
states of the system of `½ binom(2n, n)` and of the `p²` binomial sequences. -/
abbrev exAO_IState (p : ℕ) : Type :=
  (ZMod (2 ^ p) × ZMod (2 ^ p)) ×
    ((∀ j : Fin p, exAO_BetaState p j) ×
      (exAO_BinState (p + 1) 0 × (∀ m : Fin (p ^ 2), exAO_BinState p (m + 1))))

/-- The output set of the component system: the residue of `n`, the residues of
`β_{n,j}` (`j < p`), of `½ binom(2n, n)` and of `binom(2n, n+m)` (`1 ≤ m ≤ p²`). -/
abbrev exAO_IData (p : ℕ) : Type :=
  ZMod (2 ^ p) × ((Fin p → ZMod (2 ^ p)) × (ZMod (2 ^ p) × (Fin (p ^ 2) → ZMod (2 ^ p))))

/-- **The component system** (it does not depend on `a, b`): the residue register of
`n mod 2^p`, the `p` column systems of `β`, the system of `½ binom(2n, n)` and the `p²`
binomial systems, all reading the same binary digit of `n`. -/
noncomputable def exAO_compSys (p : ℕ) : cubAL_StateSys 1 (exAO_IState p) (exAO_IData p) :=
  cubAL_pairSys (cubAO_linSys p (fun _ : Fin 1 ↦ (1 : ℤ)) id)
    (cubAL_pairSys (cubAL_combSys (fun j : Fin p ↦ exAO_betaSys p j) id)
      (cubAL_pairSys (exAO_halfSys p)
        (cubAL_combSys (fun m : Fin (p ^ 2) ↦ exAO_binSeqSys p (m + 1)) id) Prod.mk) Prod.mk)
    Prod.mk

/-- The distinguished state of the residue system. -/
noncomputable def exAO_IInit (p : ℕ) : exAO_IState p :=
  (cubAO_linInit p, ((fun j : Fin p ↦ exAO_betaInit p j),
    (exAO_binSeqInit (p + 1) 0, fun m : Fin (p ^ 2) ↦ exAO_binSeqInit p (m + 1))))

/-- The component system produces, at `n`, the residue of `n`, the residues of `β_{n,j}`
(`j < p`), of `½ binom(2n, n)` and of `binom(2n, n+m)` (`1 ≤ m ≤ p²`). -/
theorem exAO_compSys_gen (p : ℕ) :
    cubAL_Gen (exAO_compSys p) (exAO_IInit p) (fun n : Fin 1 → ℕ ↦
      (((n 0 : ℕ) : ZMod (2 ^ p)),
        ((fun j : Fin p ↦ ((exAJ_beta (n 0) j : ℤ) : ZMod (2 ^ p))),
          ((((n 0).centralBinom / 2 : ℕ) : ZMod (2 ^ p)),
            fun m : Fin (p ^ 2) ↦
              (Nat.choose (2 * n 0) (n 0 + ((m : ℕ) + 1)) : ZMod (2 ^ p)))))) := by
  have hreg := cubAO_linSys_gen (d := 1) p (fun _ : Fin 1 ↦ (1 : ℤ))
    (id : ZMod (2 ^ p) → ZMod (2 ^ p))
  have hbeta := cubAL_combSys_gen (fun j : Fin p ↦ exAO_betaSys p j)
    (id : (Fin p → ZMod (2 ^ p)) → (Fin p → ZMod (2 ^ p))) (fun j ↦ exAO_betaInit p j)
    (fun j : Fin p ↦ cubAL_ofSeq fun n : ℕ ↦ ((exAJ_beta n j : ℤ) : ZMod (2 ^ p)))
    (fun j ↦ (exAO_betaSys_spec p j).1)
  have hbin := cubAL_combSys_gen (fun m : Fin (p ^ 2) ↦ exAO_binSeqSys p (m + 1))
    (id : (Fin (p ^ 2) → ZMod (2 ^ p)) → (Fin (p ^ 2) → ZMod (2 ^ p)))
    (fun m ↦ exAO_binSeqInit p (m + 1))
    (fun m : Fin (p ^ 2) ↦ cubAL_ofSeq fun n : ℕ ↦
      (Nat.choose (2 * n) (n + ((m : ℕ) + 1)) : ZMod (2 ^ p)))
    (fun m ↦ (exAO_binSeqSys_spec p (m + 1)).1)
  have h := cubAL_pairSys_gen _ _ Prod.mk _ _ hreg
    (cubAL_pairSys_gen _ _ Prod.mk _ _ hbeta
      (cubAL_pairSys_gen _ _ Prod.mk _ _ (exAO_halfSys_spec p).1 hbin))
  have e : (fun n : Fin 1 → ℕ ↦
      (((n 0 : ℕ) : ZMod (2 ^ p)),
        ((fun j : Fin p ↦ ((exAJ_beta (n 0) j : ℤ) : ZMod (2 ^ p))),
          ((((n 0).centralBinom / 2 : ℕ) : ZMod (2 ^ p)),
            fun m : Fin (p ^ 2) ↦
              (Nat.choose (2 * n 0) (n 0 + ((m : ℕ) + 1)) : ZMod (2 ^ p)))))) =
      fun n : Fin 1 → ℕ ↦
        (id (∑ i : Fin 1, (((1 : ℤ) : ℤ) : ZMod (2 ^ p)) * ((n i : ℕ) : ZMod (2 ^ p))),
          (id (fun j : Fin p ↦
              (cubAL_ofSeq fun n : ℕ ↦ ((exAJ_beta n j : ℤ) : ZMod (2 ^ p))) n),
            ((cubAL_ofSeq fun n : ℕ ↦ ((n.centralBinom / 2 : ℕ) : ZMod (2 ^ p))) n,
              id (fun m : Fin (p ^ 2) ↦ (cubAL_ofSeq fun n : ℕ ↦
                (Nat.choose (2 * n) (n + ((m : ℕ) + 1)) : ZMod (2 ^ p))) n)))) := by
    funext n
    simp only [cubAL_ofSeq, id, Fin.sum_univ_one, Int.cast_one, one_mul]
  rw [e]
  exact h

/-- The component system is padding-invariant. -/
theorem exAO_compSys_padInv (p : ℕ) : cubAL_PadInv (exAO_compSys p) :=
  cubAL_pairSys_padInv _ _ _ (cubAO_linSys_padInv p _ _)
    (cubAL_pairSys_padInv _ _ _
      (cubAL_combSys_padInv _ _ fun j ↦ (exAO_betaSys_spec p j).2.1)
      (cubAL_pairSys_padInv _ _ _ (exAO_halfSys_spec p).2.1
        (cubAL_combSys_padInv _ _ fun m ↦ (exAO_binSeqSys_spec p (m + 1)).2.1)))

/-- **The bound on the number of states of the residue system**, a function of `p` only:
`(2^p)² · ∏_{j<p} exAO_betaBound p j · exAO_binSeqBound (p+1) 0 ·
∏_{m=1}^{p²} exAO_binSeqBound p m`. -/
noncomputable def exAO_IBound (p : ℕ) : ℕ :=
  (2 ^ p) ^ 2 * ((∏ j : Fin p, exAO_betaBound p j) *
    (exAO_binSeqBound (p + 1) 0 * ∏ m : Fin (p ^ 2), exAO_binSeqBound p (m + 1)))

/-- The residue system has at most `exAO_IBound p` states. -/
theorem exAO_IState_card_le (p : ℕ) : Nat.card (exAO_IState p) ≤ exAO_IBound p := by
  have e : (2 ^ p) ^ 2 = 2 ^ p * 2 ^ p := sq _
  rw [Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_pi, Nat.card_pi,
    Nat.card_zmod, exAO_IBound, e]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul
    (Finset.prod_le_prod fun j _ ↦ (exAO_betaSys_spec p j).2.2)
    (Nat.mul_le_mul (exAO_halfSys_spec p).2.2
      (Finset.prod_le_prod fun m _ ↦ (exAO_binSeqSys_spec p (m + 1)).2.2)))

/-- The state set of the residue system is finite. (Stated as a fact and not as a global
instance: the search through the nested products is too deep for instance resolution.) -/
theorem exAO_IState_finite (p : ℕ) : Finite (exAO_IState p) := by
  have h1 : Finite (exAO_BinState (p + 1) 0 × (∀ m : Fin (p ^ 2), exAO_BinState p (m + 1))) :=
    inferInstance
  have h2 : Finite ((∀ j : Fin p, exAO_BetaState p j) ×
      (exAO_BinState (p + 1) 0 × (∀ m : Fin (p ^ 2), exAO_BinState p (m + 1)))) :=
    inferInstance
  exact inferInstance

/-! ### The output map and the residue system of `I_n` -/

/-- **The output map of the rational-activity evaluator** (the only place where `a, b`
enter). With `t = exAO_tRep a b p` the residue of `a/b` modulo `2^p`, and the data
`(r, β, h, c)` (the residue of `n`, the residues of `β_{n,j}`, of `½ binom(2n, n)` and of
`binom(2n, n+m)`): the output is `b^{2r}` times `Σ_{j<p} β_j (1-t)^j` if `t` is odd, and
`b^{2r} (1-t)^{-r}` times `h + Σ_{m=1}^{p²} c_m q_m(t)` if `t` is even. -/
noncomputable def exAO_IOut (a b : ℤ) (p : ℕ) (x : exAO_IData p) : ZMod (2 ^ p) :=
  ((b : ℤ) : ZMod (2 ^ p)) ^ (2 * x.1.val) *
    (if Even (exAO_tRep a b p) then
      (((1 - exAO_tRep a b p : ℤ) : ZMod (2 ^ p))⁻¹) ^ x.1.val *
        (x.2.2.1 + ∑ m : Fin (p ^ 2), x.2.2.2 m *
          ((aeval (exAO_tRep a b p) (exAE_q ((m : ℕ) + 1)) : ℤ) : ZMod (2 ^ p)))
    else ∑ j : Fin p, x.2.1 j * ((1 - exAO_tRep a b p : ℤ) : ZMod (2 ^ p)) ^ (j : ℕ))

/-- **The one-input residue system of `n ↦ I_n mod 2^p`** (paper tex 4106): the component
system `exAO_compSys p`, whose state set depends on `p` only, with the output map
`exAO_IOut a b p`. -/
noncomputable def exAO_ISys (a b : ℤ) (p : ℕ) : cubAL_StateSys 1 (exAO_IState p) (ZMod (2 ^ p)) :=
  cubAL_mapSys (exAO_IOut a b p) (exAO_compSys p)

/-- The output map at the data of `n` is the residue of `I_n`, for odd `b`. -/
theorem exAO_IOut_eq (a b : ℤ) (hb : Odd b) (p n : ℕ) :
    exAO_IOut a b p (((n : ℕ) : ZMod (2 ^ p)),
        ((fun j : Fin p ↦ ((exAJ_beta n j : ℤ) : ZMod (2 ^ p))),
          (((n.centralBinom / 2 : ℕ) : ZMod (2 ^ p)),
            fun m : Fin (p ^ 2) ↦ (Nat.choose (2 * n) (n + ((m : ℕ) + 1)) : ZMod (2 ^ p))))) =
      ((exAO_I a b n : ℤ) : ZMod (2 ^ p)) := by
  have hmul : ((b : ℤ) : ZMod (2 ^ p)) ^ (2 * ((n : ℕ) : ZMod (2 ^ p)).val) =
      ((b : ℤ) : ZMod (2 ^ p)) ^ (2 * n) := by
    rw [ZMod.val_natCast, pow_mul, pow_mul,
      exAO_pow_mod_two_pow _ p (by
        rw [← pow_mul, mul_comm, pow_mul, exAO_odd_pow_two_pow b hb p, one_pow]) n]
  rw [exAO_I_zmod_tRep a b hb p n]
  simp only [exAO_IOut]
  rw [hmul]
  congr 1
  by_cases ht : Even (exAO_tRep a b p)
  · simp only [ht, ↓reduceIte]
    rw [exAO_spec_even _ ht p n, ZMod.val_natCast,
      exAO_pow_mod_two_pow _ p (exAO_odd_inv_pow_two_pow _ (Odd.sub_even odd_one ht) p) n,
      Fin.sum_univ_eq_sum_range (fun m ↦ (Nat.choose (2 * n) (n + (m + 1)) : ZMod (2 ^ p)) *
        ((aeval (exAO_tRep a b p) (exAE_q (m + 1)) : ℤ) : ZMod (2 ^ p))) (p ^ 2)]
  · simp only [ht, ↓reduceIte]
    rw [exAO_spec_odd _ (Int.not_even_iff_odd.1 ht) p n,
      Fin.sum_univ_eq_sum_range (fun j ↦ ((exAJ_beta n j : ℤ) : ZMod (2 ^ p)) *
        ((1 - exAO_tRep a b p : ℤ) : ZMod (2 ^ p)) ^ j) p]

/-- **The one-input residue system of the rational-activity evaluator** (paper tex 4106-4111,
inventory J129: "For a rational physical activity `y = a/b ∈ (0,1)` with `b > 0` odd, this
gives a direct one-input residue machine for the integer `I_n = b^{2n} B_n(a/b)`"). For every
odd integer `b`, every integer `a` and every `p`:
* started in `exAO_IInit p`, the system `exAO_ISys a b p` outputs `I_n mod 2^p` after reading
  the binary digits of `n`, least significant first, for every word length containing the
  binary expansion of `n` (`cubAL_Gen`);
* its outputs are invariant under zero-digit padding (`cubAL_PadInv`);
* its state set `exAO_IState p` depends on `p` only and has at most `exAO_IBound p` elements;
* the sequence `n ↦ I_n mod 2^p` is 2-automatic, with at most `exAO_IBound p` kernel
  elements.
The hypotheses `0 < a < b` of the paper are not needed here. -/
theorem exAO_ISys_spec (a b : ℤ) (hb : Odd b) (p : ℕ) :
    cubAL_Gen (exAO_ISys a b p) (exAO_IInit p)
      (cubAL_ofSeq fun n : ℕ ↦ ((exAO_I a b n : ℤ) : ZMod (2 ^ p))) ∧
    cubAL_PadInv (exAO_ISys a b p) ∧ Nat.card (exAO_IState p) ≤ exAO_IBound p ∧
    cubAL_IsAuto (cubAL_ofSeq fun n : ℕ ↦ ((exAO_I a b n : ℤ) : ZMod (2 ^ p))) ∧
    (cubAL_kernel (cubAL_ofSeq fun n : ℕ ↦ ((exAO_I a b n : ℤ) : ZMod (2 ^ p)))).ncard ≤
      exAO_IBound p := by
  have hgen : cubAL_Gen (exAO_ISys a b p) (exAO_IInit p)
      (cubAL_ofSeq fun n : ℕ ↦ ((exAO_I a b n : ℤ) : ZMod (2 ^ p))) := by
    have h := cubAL_mapSys_gen (exAO_IOut a b p) _ _ (exAO_compSys_gen p)
    have e : (fun n : Fin 1 → ℕ ↦ exAO_IOut a b p
        (((n 0 : ℕ) : ZMod (2 ^ p)),
          ((fun j : Fin p ↦ ((exAJ_beta (n 0) j : ℤ) : ZMod (2 ^ p))),
            ((((n 0).centralBinom / 2 : ℕ) : ZMod (2 ^ p)),
              fun m : Fin (p ^ 2) ↦
                (Nat.choose (2 * n 0) (n 0 + ((m : ℕ) + 1)) : ZMod (2 ^ p)))))) =
        cubAL_ofSeq fun n : ℕ ↦ ((exAO_I a b n : ℤ) : ZMod (2 ^ p)) :=
      funext fun n ↦ exAO_IOut_eq a b hb p (n 0)
    rw [e] at h
    exact h
  have hcard := exAO_IState_card_le p
  have hfin : Finite (exAO_IState p) := exAO_IState_finite p
  exact ⟨hgen, cubAL_mapSys_padInv _ _ (exAO_compSys_padInv p), hcard,
    cubAL_isAuto_of_gen _ _ hgen, (cubAL_kernel_ncard_le _ _ hgen).trans hcard⟩

end Ising3D
