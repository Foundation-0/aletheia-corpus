import Ising.PaperII.Automata.AffineSums.Main

/-!
# Stage ExAO, third run: sequences read off a two-index system along affine arguments

A generic tool for the explicit residue system of the rational-activity evaluator (paper
`manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex`, tex 4106-4111 and
4139-4141, inventory J129): the columns `n ↦ b*_{n,j}` of the scaled array and the binomial
sequences `n ↦ binom(2n, n+m)` are sequences `n ↦ F(a₁ n + c₁, a₂ n + c₂)` read off a
two-index array `F` that is produced by an explicit finite system.

Given a finite system `sys` reading the paired binary digits of two indices and producing `F`
from the state `s`, and natural numbers `a₁, c₁, a₂, c₂`:

* `exAO_pullRawSys sys a₁ c₁ a₂ c₂`, `exAO_pullRawInit s a₁ c₁ a₂ c₂`: stage ExAD's system for
  bounded affine substitutions of the indices (`exAD_prodArgSys` with one retained index, no
  summed index, the two affine arguments `a₁ n + c₁`, `a₂ n + c₂`, argument bound
  `B = a₁ + c₁ + a₂ + c₂` and padding `B + 1`);
* `exAO_pullSys`, `exAO_pullInit`: its reachable part, a one-input system on the state set
  `exAO_PullState sys s a₁ c₁ a₂ c₂`;
* `exAO_pullSys_spec`: it produces the sequence `n ↦ F(a₁ n + c₁, a₂ n + c₂)`, it is
  padding-invariant, and it has at most `exAO_pullBound |R| N a₁ c₁ a₂ c₂ =
  |R|^{N · relCard}` states when `sys` has at most `N` states.
-/

set_option autoImplicit false

namespace Ising3D

universe u v

/-- The two affine arguments `n ↦ a₁ n + c₁` and `n ↦ a₂ n + c₂` of a sequence read off a
two-index array (a family indexed by the single array). -/
def exAO_pullForms (a1 c1 a2 c2 : ℕ) : ∀ _ : Fin 1, Fin 2 → cubAM_AffForm 1 :=
  fun _ ↦ ![⟨(c1 : ℤ), fun _ ↦ (a1 : ℤ)⟩, ⟨(c2 : ℤ), fun _ ↦ (a2 : ℤ)⟩]

/-- The first affine argument at `n` is `a₁ n + c₁`. -/
theorem exAO_pullForms_eval_zero (a1 c1 a2 c2 : ℕ) (j : Fin 1) (n : Fin 1 → ℕ) :
    cubAM_formEval (exAO_pullForms a1 c1 a2 c2 j 0) n = ((a1 * n 0 + c1 : ℕ) : ℤ) := by
  simp only [exAO_pullForms, cubAM_formEval, Matrix.cons_val_zero, Fin.sum_univ_one]
  push_cast
  ring

/-- The second affine argument at `n` is `a₂ n + c₂`. -/
theorem exAO_pullForms_eval_one (a1 c1 a2 c2 : ℕ) (j : Fin 1) (n : Fin 1 → ℕ) :
    cubAM_formEval (exAO_pullForms a1 c1 a2 c2 j 1) n = ((a2 * n 0 + c2 : ℕ) : ℤ) := by
  simp only [exAO_pullForms, cubAM_formEval, Matrix.cons_val_one, Matrix.cons_val_zero,
    Fin.sum_univ_one]
  push_cast
  ring

/-- The argument bound `B = a₁ + c₁ + a₂ + c₂`: both arguments are at most `B (1 + n)`. -/
def exAO_pullB (a1 c1 a2 c2 : ℕ) : ℕ :=
  a1 + c1 + a2 + c2

/-- The number of states of the recognizer of the extended affine relation
`y₁ = a₁ n + c₁, y₂ = a₂ n + c₂` (with the bound `y_t ≤ B (1 + n)`) of stage ExAD. -/
def exAO_pullRelCard (a1 c1 a2 c2 : ℕ) : ℕ :=
  cubAM_relCard (exAD_argRel (b := 1) (d := 0) (cubAM_relTrue 1)
    (exAD_prodForms (exAO_pullForms a1 c1 a2 c2)) (exAO_pullB a1 c1 a2 c2))

/-- The states of the substitution system: row vectors over the joint states of the two-index
system and of the recognizer of the extended affine relation (stage ExAD). -/
abbrev exAO_PullRaw (S : Type u) (R : Type v) (a1 c1 a2 c2 : ℕ) : Type (max u v) :=
  (Unit × ((_ : Fin 1) → S)) ×
    cubAM_RelState (exAD_argRel (b := 1) (d := 0) (cubAM_relTrue 1)
      (exAD_prodForms (exAO_pullForms a1 c1 a2 c2)) (exAO_pullB a1 c1 a2 c2)) → R

/-- The bounded affine substitution system of the sequence `n ↦ F(a₁ n + c₁, a₂ n + c₂)`
(stage ExAD, one retained index, no summed index). -/
def exAO_pullRawSys {S : Type u} [Fintype S] [DecidableEq S] {R : Type v} [CommSemiring R]
    (sys : cubAL_StateSys 2 S R) (a1 c1 a2 c2 : ℕ) :
    cubAL_StateSys 1 (exAO_PullRaw S R a1 c1 a2 c2) R :=
  exAD_prodArgSys (b := 1) (d := 0) (fun _ : Fin 1 ↦ sys) (cubAM_relTrue 1)
    (exAO_pullForms a1 c1 a2 c2) (exAO_pullB a1 c1 a2 c2) (exAO_pullB a1 c1 a2 c2 + 1)

/-- The initial row vector of the substitution system. -/
def exAO_pullRawInit {S : Type u} [DecidableEq S] {R : Type v} [CommSemiring R] (s : S)
    (a1 c1 a2 c2 : ℕ) : exAO_PullRaw S R a1 c1 a2 c2 :=
  exAD_prodArgInit (b := 1) (d := 0) (fun _ : Fin 1 ↦ s) (cubAM_relTrue 1)
    (exAO_pullForms a1 c1 a2 c2) (exAO_pullB a1 c1 a2 c2)

/-- If `sys` produces the two-index array `F` from `s`, the substitution system produces the
sequence `n ↦ F(a₁ n + c₁, a₂ n + c₂)`. -/
theorem exAO_pullRawSys_gen {S : Type u} [Fintype S] [DecidableEq S] {R : Type v}
    [CommSemiring R] (sys : cubAL_StateSys 2 S R) (s : S) (F : (Fin 2 → ℕ) → R)
    (hF : cubAL_Gen sys s F) (a1 c1 a2 c2 : ℕ) :
    cubAL_Gen (exAO_pullRawSys sys a1 c1 a2 c2) (exAO_pullRawInit s a1 c1 a2 c2)
      (cubAL_ofSeq fun n : ℕ ↦ F ![a1 * n + c1, a2 * n + c2]) := by
  have hG : ∀ _ : Fin 1, cubAL_Gen sys s
      fun y : Fin 2 → ℕ ↦ (fun z : Fin 2 → ℤ ↦ F fun t ↦ (z t).toNat) fun t ↦ (y t : ℤ) := by
    intro _
    have e : (fun y : Fin 2 → ℕ ↦
        (fun z : Fin 2 → ℤ ↦ F fun t ↦ (z t).toNat) fun t ↦ (y t : ℤ)) = F := by
      funext y
      simp
    rw [e]
    exact hF
  have hB : exAO_pullB a1 c1 a2 c2 * (1 + 1) < 2 ^ (exAO_pullB a1 c1 a2 c2 + 1) := by
    have h := Nat.lt_two_pow_self (n := exAO_pullB a1 c1 a2 c2)
    rw [pow_succ]
    omega
  have h := exAD_subst_gen (b := 1) (fun _ : Fin 1 ↦ sys) (fun _ ↦ s)
    (fun _ ↦ fun z : Fin 2 → ℤ ↦ F fun t ↦ (z t).toNat) hG (exAO_pullForms a1 c1 a2 c2)
    (exAO_pullB a1 c1 a2 c2)
    (fun n _ j t ↦ by
      rw [Fin.sum_univ_one]
      fin_cases t
      · rw [Fin.zero_eta, exAO_pullForms_eval_zero]
        simp only [exAO_pullB]
        constructor
        · positivity
        · push_cast
          nlinarith [(Nat.cast_nonneg (n 0) : (0 : ℤ) ≤ (n 0 : ℤ)),
            (Nat.cast_nonneg a1 : (0 : ℤ) ≤ (a1 : ℤ)), (Nat.cast_nonneg c1 : (0 : ℤ) ≤ (c1 : ℤ)),
            (Nat.cast_nonneg a2 : (0 : ℤ) ≤ (a2 : ℤ)), (Nat.cast_nonneg c2 : (0 : ℤ) ≤ (c2 : ℤ)),
            mul_nonneg (Nat.cast_nonneg c1 : (0 : ℤ) ≤ (c1 : ℤ))
              (Nat.cast_nonneg (n 0) : (0 : ℤ) ≤ (n 0 : ℤ)),
            mul_nonneg (Nat.cast_nonneg a2 : (0 : ℤ) ≤ (a2 : ℤ))
              (Nat.cast_nonneg (n 0) : (0 : ℤ) ≤ (n 0 : ℤ)),
            mul_nonneg (Nat.cast_nonneg c2 : (0 : ℤ) ≤ (c2 : ℤ))
              (Nat.cast_nonneg (n 0) : (0 : ℤ) ≤ (n 0 : ℤ))]
      · rw [Fin.mk_one, exAO_pullForms_eval_one]
        simp only [exAO_pullB]
        constructor
        · positivity
        · push_cast
          nlinarith [(Nat.cast_nonneg (n 0) : (0 : ℤ) ≤ (n 0 : ℤ)),
            (Nat.cast_nonneg a1 : (0 : ℤ) ≤ (a1 : ℤ)), (Nat.cast_nonneg c1 : (0 : ℤ) ≤ (c1 : ℤ)),
            (Nat.cast_nonneg a2 : (0 : ℤ) ≤ (a2 : ℤ)), (Nat.cast_nonneg c2 : (0 : ℤ) ≤ (c2 : ℤ)),
            mul_nonneg (Nat.cast_nonneg a1 : (0 : ℤ) ≤ (a1 : ℤ))
              (Nat.cast_nonneg (n 0) : (0 : ℤ) ≤ (n 0 : ℤ)),
            mul_nonneg (Nat.cast_nonneg c1 : (0 : ℤ) ≤ (c1 : ℤ))
              (Nat.cast_nonneg (n 0) : (0 : ℤ) ≤ (n 0 : ℤ)),
            mul_nonneg (Nat.cast_nonneg c2 : (0 : ℤ) ≤ (c2 : ℤ))
              (Nat.cast_nonneg (n 0) : (0 : ℤ) ≤ (n 0 : ℤ))])
    (exAO_pullB a1 c1 a2 c2 + 1) hB
  have e : (fun n : Fin 1 → ℕ ↦ ∏ j : Fin 1,
      (fun z : Fin 2 → ℤ ↦ F fun t ↦ (z t).toNat)
        fun t ↦ cubAM_formEval (exAO_pullForms a1 c1 a2 c2 j t) n) =
      cubAL_ofSeq fun n : ℕ ↦ F ![a1 * n + c1, a2 * n + c2] := by
    funext n
    rw [Fin.prod_univ_one]
    simp only [cubAL_ofSeq]
    congr 1
    funext t
    fin_cases t
    · rw [Fin.zero_eta, exAO_pullForms_eval_zero, Int.toNat_natCast, Matrix.cons_val_zero]
    · rw [Fin.mk_one, exAO_pullForms_eval_one, Int.toNat_natCast, Matrix.cons_val_one,
        Matrix.cons_val_zero]
  rw [e] at h
  exact h

/-- The state set of the system of the sequence `n ↦ F(a₁ n + c₁, a₂ n + c₂)`: the row
vectors reachable from the initial one. -/
abbrev exAO_PullState {S : Type u} [Fintype S] [DecidableEq S] {R : Type v} [CommSemiring R]
    (sys : cubAL_StateSys 2 S R) (s : S) (a1 c1 a2 c2 : ℕ) : Type (max u v) :=
  cubAO_Reach (exAO_pullRawSys sys a1 c1 a2 c2) (exAO_pullRawInit s a1 c1 a2 c2)

/-- **The system of the sequence `n ↦ F(a₁ n + c₁, a₂ n + c₂)`**: the reachable part of the
substitution system. It reads the binary digits of `n`, least significant first. -/
def exAO_pullSys {S : Type u} [Fintype S] [DecidableEq S] {R : Type v} [CommSemiring R]
    (sys : cubAL_StateSys 2 S R) (s : S) (a1 c1 a2 c2 : ℕ) :
    cubAL_StateSys 1 (exAO_PullState sys s a1 c1 a2 c2) R :=
  cubAO_reachSys (exAO_pullRawSys sys a1 c1 a2 c2) (exAO_pullRawInit s a1 c1 a2 c2)

/-- The distinguished state of the system of `n ↦ F(a₁ n + c₁, a₂ n + c₂)`. -/
def exAO_pullInit {S : Type u} [Fintype S] [DecidableEq S] {R : Type v} [CommSemiring R]
    (sys : cubAL_StateSys 2 S R) (s : S) (a1 c1 a2 c2 : ℕ) :
    exAO_PullState sys s a1 c1 a2 c2 :=
  cubAO_reachInit (exAO_pullRawSys sys a1 c1 a2 c2) (exAO_pullRawInit s a1 c1 a2 c2)

/-- The bound `r^{N · relCard}` on the number of states of the system of
`n ↦ F(a₁ n + c₁, a₂ n + c₂)`, for an output ring with `r` elements and a two-index system
with at most `N` states (stage ExAD's count for the substitution system). -/
def exAO_pullBound (r N a1 c1 a2 c2 : ℕ) : ℕ :=
  r ^ (N * exAO_pullRelCard a1 c1 a2 c2)

/-- **Sequences read off a two-index system along affine arguments.** If the finite system
`sys` produces the two-index array `F` from `s` and has at most `N` states, then the system
`exAO_pullSys sys s a₁ c₁ a₂ c₂` produces the sequence `n ↦ F(a₁ n + c₁, a₂ n + c₂)` from
its distinguished state, is padding-invariant, and has at most `|R|^{N · relCard}` states. -/
theorem exAO_pullSys_spec {S : Type u} [Fintype S] [DecidableEq S] {R : Type v}
    [CommSemiring R] [Fintype R] (sys : cubAL_StateSys 2 S R) (s : S) (F : (Fin 2 → ℕ) → R)
    (hF : cubAL_Gen sys s F) (a1 c1 a2 c2 N : ℕ) (hN : Nat.card S ≤ N) :
    cubAL_Gen (exAO_pullSys sys s a1 c1 a2 c2) (exAO_pullInit sys s a1 c1 a2 c2)
      (cubAL_ofSeq fun n : ℕ ↦ F ![a1 * n + c1, a2 * n + c2]) ∧
    cubAL_PadInv (exAO_pullSys sys s a1 c1 a2 c2) ∧
    Nat.card (exAO_PullState sys s a1 c1 a2 c2) ≤
      exAO_pullBound (Nat.card R) N a1 c1 a2 c2 := by
  obtain ⟨h1, h2, h3⟩ := exAD_reachSys_spec _ _ (exAO_pullRawSys_gen sys s F hF a1 c1 a2 c2)
  refine ⟨h1, h2, h3.trans ?_⟩
  rw [Nat.card_eq_fintype_card, exAD_prodArgSys_card, Fin.prod_univ_one, exAO_pullBound,
    exAO_pullRelCard, Nat.card_eq_fintype_card]
  refine Nat.pow_le_pow_right Fintype.card_pos (Nat.mul_le_mul_right _ ?_)
  rwa [← Nat.card_eq_fintype_card]

end Ising3D
