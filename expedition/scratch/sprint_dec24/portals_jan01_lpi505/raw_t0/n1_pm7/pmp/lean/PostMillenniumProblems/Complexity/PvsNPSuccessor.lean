/-
Copyright (c) 2026 Stratum Research Group. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Charles Mynhardt
-/
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/-!
# P vs NP Successor: Non-Uniform Circuit Lower Bounds (Post-Millennium Problem 7)

Formalizes the non-uniform circuit-complexity frontier (`NP ⊈ P/poly`),
proving (`sorry`-free):
1. `np_not_in_ppoly_implies_p_ne_np`: if `NP` is not contained in `P/poly`, then `P ≠ NP`.
2. `exists_hard_boolean_function`: by counting, if the number of circuits of size $\le S$
   is strictly less than $2^{2^n}$, there exists a Boolean function on $n$ bits not
   computed by any circuit of size $\le S$.
-/

namespace PostMillenniumProblems.Complexity

/-- Boolean functions on $n$ bits. -/
abbrev BooleanFunction (n : ℕ) : Type := (Fin n → Bool) → Bool

/-- Counting argument: if `C` is a finite type of circuits with `Fintype.card C < 2 ^ (2 ^ n)`,
then for any evaluation map `eval : C → BooleanFunction n`, there exists a Boolean function
on $n$ bits not computed by any circuit in `C`. -/
theorem exists_hard_boolean_function {n : ℕ} {C : Type*} [Fintype C]
    (eval : C → BooleanFunction n)
    (h_card : Fintype.card C < 2 ^ (2 ^ n)) :
    ∃ f : BooleanFunction n, ∀ c : C, eval c ≠ f := by
  by_contra h_all
  push Not at h_all
  have h_surj : Function.Surjective eval := h_all
  have h_le : Fintype.card (BooleanFunction n) ≤ Fintype.card C :=
    Fintype.card_le_of_surjective eval h_surj
  have h_bf : Fintype.card (BooleanFunction n) = 2 ^ (2 ^ n) := by
    simp [BooleanFunction]
  omega

/-- Abstract complexity-class model containing `P`, `NP`, and `P/poly`. -/
structure ComplexityModel where
  /-- Type of decision problems (languages). -/
  Language : Type*
  /-- Membership in `P`. -/
  inP : Language → Prop
  /-- Membership in `NP`. -/
  inNP : Language → Prop
  /-- Membership in `P/poly`. -/
  inPPoly : Language → Prop
  /-- Every language in `P` is in `P/poly`. -/
  p_subset_ppoly : ∀ L : Language, inP L → inPPoly L

/-- `NP ⊈ P/poly`. -/
def NPNotInPPoly (M : ComplexityModel) : Prop :=
  ∃ L : M.Language, M.inNP L ∧ ¬ M.inPPoly L

/-- `P ≠ NP`. -/
def PNeNP (M : ComplexityModel) : Prop :=
  ∃ L : M.Language, M.inNP L ∧ ¬ M.inP L

/-- **Circuit lower bounds imply `P ≠ NP`:** if `NP ⊈ P/poly`, then `P ≠ NP`. -/
theorem np_not_in_ppoly_implies_p_ne_np (M : ComplexityModel)
    (h : NPNotInPPoly M) : PNeNP M := by
  obtain ⟨L, hNP, hnPPoly⟩ := h
  exact ⟨L, hNP, fun hP => hnPPoly (M.p_subset_ppoly L hP)⟩

/-- Concrete Boolean circuits over `n` input variables. -/
inductive Circuit (n : ℕ) : Type
  | input : Fin n → Circuit n
  | const : Bool → Circuit n
  | not : Circuit n → Circuit n
  | and : Circuit n → Circuit n → Circuit n
  | or : Circuit n → Circuit n → Circuit n
  deriving DecidableEq

namespace Circuit

/-- Number of gates/leaves in a circuit. -/
def size {n : ℕ} : Circuit n → ℕ
  | input _ => 1
  | const _ => 1
  | not c => c.size + 1
  | and c₁ c₂ => c₁.size + c₂.size + 1
  | or c₁ c₂ => c₁.size + c₂.size + 1

/-- Every circuit has positive size. -/
theorem size_pos {n : ℕ} (c : Circuit n) : 0 < c.size := by
  cases c <;> simp [size] <;> omega

/-- Semantics of a Boolean circuit on `n` input bits. -/
def eval {n : ℕ} : Circuit n → BooleanFunction n
  | input i => fun x => x i
  | const b => fun _ => b
  | not c => fun x => !(c.eval x)
  | and c₁ c₂ => fun x => c₁.eval x && c₂.eval x
  | or c₁ c₂ => fun x => c₁.eval x || c₂.eval x

/-- Prefix-free encoding of `Circuit n` into `List (Fin (n + 5))`. -/
def encode {n : ℕ} : Circuit n → List (Fin (n + 5))
  | input i => [⟨i.1, by omega⟩]
  | const false => [⟨n, by omega⟩]
  | const true => [⟨n + 1, by omega⟩]
  | not c => ⟨n + 2, by omega⟩ :: encode c
  | and c₁ c₂ => ⟨n + 3, by omega⟩ :: (encode c₁ ++ encode c₂)
  | or c₁ c₂ => ⟨n + 4, by omega⟩ :: (encode c₁ ++ encode c₂)

theorem encode_length {n : ℕ} (c : Circuit n) : (encode c).length = c.size := by
  induction c with
  | input _ => simp [encode, size]
  | const b => cases b <;> simp [encode, size]
  | not c ih => simp [encode, size, ih]
  | and c₁ c₂ ih₁ ih₂ => simp [encode, size, ih₁, ih₂]
  | or c₁ c₂ ih₁ ih₂ => simp [encode, size, ih₁, ih₂]

theorem encode_append_inj {n : ℕ} :
    ∀ (c₁ c₂ : Circuit n) (r₁ r₂ : List (Fin (n + 5))),
      encode c₁ ++ r₁ = encode c₂ ++ r₂ → c₁ = c₂ ∧ r₁ = r₂
  | input i, input j, r₁, r₂, h => by
    simp [encode, Fin.ext_iff] at h
    exact ⟨congrArg input (Fin.ext h.1), h.2⟩
  | const b₁, const b₂, r₁, r₂, h => by
    cases b₁ <;> cases b₂ <;> simp [encode] at h <;> exact ⟨rfl, h⟩
  | not c₁, not c₂, r₁, r₂, h => by
    simp [encode] at h
    obtain ⟨hc, hr⟩ := encode_append_inj c₁ c₂ r₁ r₂ h
    exact ⟨congrArg not hc, hr⟩
  | and c₁ c₂, and d₁ d₂, r₁, r₂, h => by
    simp [encode, List.append_assoc] at h
    obtain ⟨h1, hrest⟩ := encode_append_inj c₁ d₁ (encode c₂ ++ r₁) (encode d₂ ++ r₂) h
    obtain ⟨h2, hr⟩ := encode_append_inj c₂ d₂ r₁ r₂ hrest
    exact ⟨congrArg₂ and h1 h2, hr⟩
  | or c₁ c₂, or d₁ d₂, r₁, r₂, h => by
    simp [encode, List.append_assoc] at h
    obtain ⟨h1, hrest⟩ := encode_append_inj c₁ d₁ (encode c₂ ++ r₁) (encode d₂ ++ r₂) h
    obtain ⟨h2, hr⟩ := encode_append_inj c₂ d₂ r₁ r₂ hrest
    exact ⟨congrArg₂ or h1 h2, hr⟩
  | input _, const b, _, _, h => by cases b <;> simp [encode, Fin.ext_iff] at h <;> omega
  | input _, not _, _, _, h => by simp [encode, Fin.ext_iff] at h; omega
  | input _, and _ _, _, _, h => by simp [encode, Fin.ext_iff] at h; omega
  | input _, or _ _, _, _, h => by simp [encode, Fin.ext_iff] at h; omega
  | const b, input _, _, _, h => by cases b <;> simp [encode, Fin.ext_iff] at h <;> omega
  | const b, not _, _, _, h => by cases b <;> simp [encode] at h
  | const b, and _ _, _, _, h => by cases b <;> simp [encode] at h
  | const b, or _ _, _, _, h => by cases b <;> simp [encode] at h
  | not _, input _, _, _, h => by simp [encode, Fin.ext_iff] at h; omega
  | not _, const b, _, _, h => by cases b <;> simp [encode] at h
  | not _, and _ _, _, _, h => by simp [encode] at h
  | not _, or _ _, _, _, h => by simp [encode] at h
  | and _ _, input _, _, _, h => by simp [encode, Fin.ext_iff] at h; omega
  | and _ _, const b, _, _, h => by cases b <;> simp [encode] at h
  | and _ _, not _, _, _, h => by simp [encode] at h
  | and _ _, or _ _, _, _, h => by simp [encode] at h
  | or _ _, input _, _, _, h => by simp [encode, Fin.ext_iff] at h; omega
  | or _ _, const b, _, _, h => by cases b <;> simp [encode] at h
  | or _ _, not _, _, _, h => by simp [encode] at h
  | or _ _, and _ _, _, _, h => by simp [encode] at h

theorem encode_injective {n : ℕ} : Function.Injective (@encode n) := by
  intro c₁ c₂ h
  have h' : encode c₁ ++ [] = encode c₂ ++ [] := by simpa using h
  exact (encode_append_inj c₁ c₂ [] [] h').1

/-- Fixed-length encoding of circuits of size `≤ S`. -/
def encodeBounded {n S : ℕ} (c : {c : Circuit n // c.size ≤ S}) :
    Fin (S + 1) × (Fin S → Fin (n + 5)) :=
  (⟨c.1.size, Nat.lt_succ_of_le c.2⟩,
   fun i => if h : i.1 < (encode c.1).length then (encode c.1)[i.1] else ⟨0, by omega⟩)

theorem encodeBounded_injective {n S : ℕ} :
    Function.Injective (@encodeBounded n S) := by
  intro ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ h
  have h_len : c₁.size = c₂.size := by
    have := congrArg Prod.fst h
    simpa [encodeBounded] using congrArg Fin.val this
  have h_fun := congrArg Prod.snd h
  have h_enc : encode c₁ = encode c₂ := by
    apply List.ext_getElem
    · rw [encode_length, encode_length, h_len]
    · intro i hi₁ hi₂
      have hiS : i < S := Nat.lt_of_lt_of_le (by simpa [encode_length] using hi₁) hc₁
      have h_at := congrFun h_fun ⟨i, hiS⟩
      simpa [encodeBounded, hi₁, hi₂] using h_at
  exact Subtype.ext (encode_injective h_enc)

/-- **Shannon's counting theorem for concrete circuits:**
if `(S + 1) * (n + 5) ^ S < 2 ^ (2 ^ n)`, then there exists a Boolean function on `n`
variables not computed by any `Circuit n` of size `≤ S`. -/
theorem shannon_circuit_lower_bound {n S : ℕ}
    (h_bound : (S + 1) * (n + 5) ^ S < 2 ^ (2 ^ n)) :
    ∃ f : BooleanFunction n, ∀ c : Circuit n, c.size ≤ S → c.eval ≠ f := by
  letI : Fintype {c : Circuit n // c.size ≤ S} :=
    Fintype.ofInjective encodeBounded encodeBounded_injective
  have h_card : Fintype.card {c : Circuit n // c.size ≤ S} < 2 ^ (2 ^ n) := by
    have h_le : Fintype.card {c : Circuit n // c.size ≤ S} ≤
        Fintype.card (Fin (S + 1) × (Fin S → Fin (n + 5))) :=
      Fintype.card_le_of_injective encodeBounded encodeBounded_injective
    have h_prod : Fintype.card (Fin (S + 1) × (Fin S → Fin (n + 5))) =
        (S + 1) * (n + 5) ^ S := by
      simp [Fintype.card_prod, Fintype.card_fun]
    omega
  obtain ⟨f, hf⟩ := exists_hard_boolean_function
    (fun c : {c : Circuit n // c.size ≤ S} => c.1.eval) h_card
  exact ⟨f, fun c hc => hf ⟨c, hc⟩⟩

/-- Depth of a Boolean circuit (longest path from an input/constant leaf to the root). -/
def depth {n : ℕ} : Circuit n → ℕ
  | input _ => 0
  | const _ => 0
  | not c => c.depth + 1
  | and c₁ c₂ => max c₁.depth c₂.depth + 1
  | or c₁ c₂ => max c₁.depth c₂.depth + 1

/-- Every circuit of depth `d` has size strictly less than `2 ^ (d + 1)`. -/
theorem size_lt_two_pow_depth_succ {n : ℕ} (c : Circuit n) :
    c.size < 2 ^ (c.depth + 1) := by
  induction c with
  | input _ => simp [size, depth]
  | const _ => simp [size, depth]
  | not c ih =>
    simp only [size, depth]
    have hpow : 2 ^ (c.depth + 1) ≤ 2 ^ (c.depth + 1 + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega
  | and c₁ c₂ ih₁ ih₂ =>
    simp only [size, depth]
    have h1 : c₁.depth + 1 ≤ max c₁.depth c₂.depth + 1 := by omega
    have h2 : c₂.depth + 1 ≤ max c₁.depth c₂.depth + 1 := by omega
    have hp1 : 2 ^ (c₁.depth + 1) ≤ 2 ^ (max c₁.depth c₂.depth + 1) :=
      Nat.pow_le_pow_right (by omega) h1
    have hp2 : 2 ^ (c₂.depth + 1) ≤ 2 ^ (max c₁.depth c₂.depth + 1) :=
      Nat.pow_le_pow_right (by omega) h2
    have hsplit : 2 ^ (max c₁.depth c₂.depth + 1 + 1) =
        2 ^ (max c₁.depth c₂.depth + 1) + 2 ^ (max c₁.depth c₂.depth + 1) := by
      rw [Nat.pow_succ]; omega
    omega
  | or c₁ c₂ ih₁ ih₂ =>
    simp only [size, depth]
    have h1 : c₁.depth + 1 ≤ max c₁.depth c₂.depth + 1 := by omega
    have h2 : c₂.depth + 1 ≤ max c₁.depth c₂.depth + 1 := by omega
    have hp1 : 2 ^ (c₁.depth + 1) ≤ 2 ^ (max c₁.depth c₂.depth + 1) :=
      Nat.pow_le_pow_right (by omega) h1
    have hp2 : 2 ^ (c₂.depth + 1) ≤ 2 ^ (max c₁.depth c₂.depth + 1) :=
      Nat.pow_le_pow_right (by omega) h2
    have hsplit : 2 ^ (max c₁.depth c₂.depth + 1 + 1) =
        2 ^ (max c₁.depth c₂.depth + 1) + 2 ^ (max c₁.depth c₂.depth + 1) := by
      rw [Nat.pow_succ]; omega
    omega

/-- **Shannon's depth lower bound:** if `(S + 1) * (n + 5) ^ S < 2 ^ (2 ^ n)` and
`2 ^ (d + 1) ≤ S + 1`, then there exists a Boolean function on `n` variables not computed
by any `Circuit n` of depth `≤ d`. -/
theorem shannon_depth_lower_bound {n S d : ℕ}
    (h_bound : (S + 1) * (n + 5) ^ S < 2 ^ (2 ^ n))
    (h_depth : 2 ^ (d + 1) ≤ S + 1) :
    ∃ f : BooleanFunction n, ∀ c : Circuit n, c.depth ≤ d → c.eval ≠ f := by
  obtain ⟨f, hf⟩ := shannon_circuit_lower_bound h_bound
  refine ⟨f, fun c hc => hf c ?_⟩
  have h_size : c.size < 2 ^ (c.depth + 1) := size_lt_two_pow_depth_succ c
  have h_pow : 2 ^ (c.depth + 1) ≤ 2 ^ (d + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- Concrete non-vacuity check: for `n = 4` and `S = 3`, `(3 + 1) * (4 + 5) ^ 3 = 2916 < 2 ^ 16`,
so there exists a 4-bit Boolean function not computed by any circuit of size `≤ 3`. -/
theorem shannon_n4_size3 :
    ∃ f : BooleanFunction 4, ∀ c : Circuit 4, c.size ≤ 3 → c.eval ≠ f :=
  shannon_circuit_lower_bound (by norm_num)

/-- Concrete non-vacuity check: for `n = 4` and `d = 1`, `2 ^ (1 + 1) ≤ 3 + 1`,
so there exists a 4-bit Boolean function not computed by any circuit of depth `≤ 1`. -/
theorem shannon_n4_depth1 :
    ∃ f : BooleanFunction 4, ∀ c : Circuit 4, c.depth ≤ 1 → c.eval ≠ f :=
  shannon_depth_lower_bound (S := 3) (by norm_num) (by norm_num)

/-- Sharp threshold for `S = 1`: for all `n ≥ 1`, there exists an `n`-bit Boolean function
not computed by any circuit of size `≤ 1` (at `n = 0` both 0-ary functions are constants). -/
theorem shannon_size_one_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    ∃ f : BooleanFunction n, ∀ c : Circuit n, c.size ≤ 1 → c.eval ≠ f := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · refine ⟨fun x => !(x 0), fun c hc heval => ?_⟩
    cases c with
    | input i =>
      have hi : i = 0 := Fin.ext (by omega)
      subst hi
      have h0 := congrFun heval (fun _ => false)
      simp [eval] at h0
    | const b =>
      have h0 := congrFun heval (fun _ => false)
      have h1 := congrFun heval (fun _ => true)
      cases b <;> simp [eval] at h0 h1
    | not c' => have := size_pos c'; simp [size] at hc; omega
    | and c₁ c₂ => have := size_pos c₁; have := size_pos c₂; simp [size] at hc; omega
    | or c₁ c₂ => have := size_pos c₁; have := size_pos c₂; simp [size] at hc; omega
  · apply shannon_circuit_lower_bound (S := 1)
    induction n, hn2 using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have hpow : 2 ^ (2 ^ (k + 1)) = 2 ^ (2 ^ k) * 2 ^ (2 ^ k) := by
        rw [Nat.pow_succ, Nat.mul_two, Nat.pow_add]
      have hge : 2 ≤ 2 ^ (2 ^ k) := by
        have : 2 ≤ 2 ^ k := by
          have : 1 ≤ k := by omega
          exact Nat.le_self_pow (by omega) 2
        exact le_trans (by omega) (Nat.pow_le_pow_right (by omega) (by omega : 1 ≤ 2 ^ k))
      simp only [pow_one] at ih ⊢
      rw [hpow]
      have h_mul : 2 * 2 ^ (2 ^ k) ≤ 2 ^ (2 ^ k) * 2 ^ (2 ^ k) :=
        Nat.mul_le_mul_right _ hge
      omega

/-- Restricting input `i` to constant `b : Bool` in a circuit. -/
def restrict {n : ℕ} (i : Fin n) (b : Bool) : Circuit n → Circuit n
  | input j => if j = i then const b else input j
  | const c => const c
  | not c => not (c.restrict i b)
  | and c₁ c₂ => and (c₁.restrict i b) (c₂.restrict i b)
  | or c₁ c₂ => or (c₁.restrict i b) (c₂.restrict i b)

theorem restrict_size_le {n : ℕ} (i : Fin n) (b : Bool) (c : Circuit n) :
    (c.restrict i b).size ≤ c.size := by
  induction c with
  | input j => by_cases h : j = i <;> simp [restrict, h, size]
  | const _ => simp [restrict, size]
  | not c ih => simp [restrict, size, ih]
  | and c₁ c₂ ih₁ ih₂ => simp [restrict, size]; omega
  | or c₁ c₂ ih₁ ih₂ => simp [restrict, size]; omega

theorem restrict_depth_le {n : ℕ} (i : Fin n) (b : Bool) (c : Circuit n) :
    (c.restrict i b).depth ≤ c.depth := by
  induction c with
  | input j => by_cases h : j = i <;> simp [restrict, h, depth]
  | const _ => simp [restrict, depth]
  | not c ih => simp [restrict, depth, ih]
  | and c₁ c₂ ih₁ ih₂ => simp [restrict, depth]; omega
  | or c₁ c₂ ih₁ ih₂ => simp [restrict, depth]; omega

theorem eval_restrict {n : ℕ} (i : Fin n) (b : Bool) (c : Circuit n) (x : Fin n → Bool) :
    (c.restrict i b).eval x = c.eval (Function.update x i b) := by
  induction c with
  | input j =>
    by_cases h : j = i
    · subst h; simp [restrict, eval, Function.update_self]
    · simp [restrict, eval, h, Function.update_of_ne]
  | const _ => simp [restrict, eval]
  | not c ih => simp [restrict, eval, ih]
  | and c₁ c₂ ih₁ ih₂ => simp [restrict, eval, ih₁, ih₂]
  | or c₁ c₂ ih₁ ih₂ => simp [restrict, eval, ih₁, ih₂]

/-- Dual circuit: swaps `const b` with `const (!b)` and `and` with `or`. -/
def dual {n : ℕ} : Circuit n → Circuit n
  | input j => input j
  | const b => const (!b)
  | not c => not c.dual
  | and c₁ c₂ => or c₁.dual c₂.dual
  | or c₁ c₂ => and c₁.dual c₂.dual

theorem dual_size {n : ℕ} (c : Circuit n) : c.dual.size = c.size := by
  induction c <;> simp [dual, size, *]

theorem dual_depth {n : ℕ} (c : Circuit n) : c.dual.depth = c.depth := by
  induction c <;> simp [dual, depth, *]

/-- **De Morgan duality for circuits:** `c.dual` on negated inputs computes the negation
of `c` on the original inputs. -/
theorem eval_dual {n : ℕ} (c : Circuit n) (x : Fin n → Bool) :
    c.dual.eval (fun i => !(x i)) = !(c.eval x) := by
  induction c with
  | input j => simp [dual, eval]
  | const b => simp [dual, eval]
  | not c ih => simp [dual, eval, ih]
  | and c₁ c₂ ih₁ ih₂ => simp [dual, eval, ih₁, ih₂, Bool.not_and]
  | or c₁ c₂ ih₁ ih₂ => simp [dual, eval, ih₁, ih₂, Bool.not_or]

theorem dual_dual {n : ℕ} (c : Circuit n) : c.dual.dual = c := by
  induction c <;> simp [dual, *]

end Circuit

/-!
## Impagliazzo's Five Worlds (Problem 7: Which Computational Universe Do We Live In?)

Defines `ImpagliazzoModel` extending `ComplexityModel` with average-case NP easiness
(`hasAvgCaseNP`), one-way functions (`hasOWF`), and public-key encryption (`hasPKE`),
together with the standard implication chain `hasPKE → hasOWF → ¬ hasAvgCaseNP → PNeNP`,
and proves that the five worlds (`Algorithmica`, `Heuristica`, `Pessiland`, `Minicrypt`,
`Cryptomania`) form an exhaustive, pairwise-disjoint partition.
-/

/-- A complexity model equipped with Impagliazzo's five-worlds primitives and the
standard implications between them. -/
structure ImpagliazzoModel extends ComplexityModel where
  /-- Average-case NP is easy (`DistNP ⊆ AvgP`). -/
  hasAvgCaseNP : Prop
  /-- One-way functions exist. -/
  hasOWF : Prop
  /-- Public-key encryption exists. -/
  hasPKE : Prop
  /-- Public-key encryption implies one-way functions. -/
  pke_implies_owf : hasPKE → hasOWF
  /-- One-way functions imply hard-on-average NP problems. -/
  owf_implies_not_avgCaseNP : hasOWF → ¬ hasAvgCaseNP
  /-- Hard-on-average NP implies worst-case `P ≠ NP`. -/
  not_avgCaseNP_implies_pNeNP : ¬ hasAvgCaseNP → PNeNP toComplexityModel

/-- **Algorithmica**: `P = NP` (worst-case NP is easy). -/
def Algorithmica (M : ImpagliazzoModel) : Prop :=
  ¬ PNeNP M.toComplexityModel

/-- **Heuristica**: `P ≠ NP`, but NP is easy on average (`DistNP ⊆ AvgP`). -/
def Heuristica (M : ImpagliazzoModel) : Prop :=
  PNeNP M.toComplexityModel ∧ M.hasAvgCaseNP

/-- **Pessiland**: hard-on-average NP exists, but one-way functions do not exist. -/
def Pessiland (M : ImpagliazzoModel) : Prop :=
  ¬ M.hasAvgCaseNP ∧ ¬ M.hasOWF

/-- **Minicrypt**: one-way functions exist, but public-key encryption does not exist. -/
def Minicrypt (M : ImpagliazzoModel) : Prop :=
  M.hasOWF ∧ ¬ M.hasPKE

/-- **Cryptomania**: public-key encryption exists. -/
def Cryptomania (M : ImpagliazzoModel) : Prop :=
  M.hasPKE

/-- The five Impagliazzo worlds are exhaustive: every `ImpagliazzoModel` inhabits
at least one of the five worlds. -/
theorem impagliazzo_five_worlds_exhaustive (M : ImpagliazzoModel) :
    Algorithmica M ∨ Heuristica M ∨ Pessiland M ∨ Minicrypt M ∨ Cryptomania M := by
  by_cases hP : PNeNP M.toComplexityModel
  · by_cases hA : M.hasAvgCaseNP
    · exact Or.inr (Or.inl ⟨hP, hA⟩)
    · by_cases hO : M.hasOWF
      · by_cases hK : M.hasPKE
        · exact Or.inr (Or.inr (Or.inr (Or.inr hK)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hO, hK⟩)))
      · exact Or.inr (Or.inr (Or.inl ⟨hA, hO⟩))
  · exact Or.inl hP

/-- The five Impagliazzo worlds are pairwise disjoint: no `ImpagliazzoModel`
inhabits two distinct worlds. -/
theorem impagliazzo_five_worlds_pairwise_disjoint (M : ImpagliazzoModel) :
    (Algorithmica M → ¬ Heuristica M) ∧
    (Algorithmica M → ¬ Pessiland M) ∧
    (Algorithmica M → ¬ Minicrypt M) ∧
    (Algorithmica M → ¬ Cryptomania M) ∧
    (Heuristica M → ¬ Pessiland M) ∧
    (Heuristica M → ¬ Minicrypt M) ∧
    (Heuristica M → ¬ Cryptomania M) ∧
    (Pessiland M → ¬ Minicrypt M) ∧
    (Pessiland M → ¬ Cryptomania M) ∧
    (Minicrypt M → ¬ Cryptomania M) := by
  refine ⟨fun h1 h2 => h1 h2.1,
    fun h1 h2 => h1 (M.not_avgCaseNP_implies_pNeNP h2.1),
    fun h1 h2 => h1 (M.not_avgCaseNP_implies_pNeNP (M.owf_implies_not_avgCaseNP h2.1)),
    fun h1 h2 => h1 (M.not_avgCaseNP_implies_pNeNP (M.owf_implies_not_avgCaseNP (M.pke_implies_owf h2))),
    fun h1 h2 => h2.1 h1.2,
    fun h1 h2 => M.owf_implies_not_avgCaseNP h2.1 h1.2,
    fun h1 h2 => M.owf_implies_not_avgCaseNP (M.pke_implies_owf h2) h1.2,
    fun h1 h2 => h1.2 h2.1,
    fun h1 h2 => h1.2 (M.pke_implies_owf h2),
    fun h1 h2 => h1.2 h2⟩

end PostMillenniumProblems.Complexity
