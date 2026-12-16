module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.Perm.Fin

/-!
# Palomar Challenge: Real-Rootedness & Strict Consecutive Interlacing for Pattern-Avoiding Big-Descent Polynomials

Self-contained, Mathlib-only specification of the **3 selected direct `Equiv.Perm (Fin n)`
headline theorems** developed in *Real-Rootedness and Strict Consecutive Interlacing for
Pattern-Avoiding Big-Descent Polynomials: Resolution of Elizalde–Rivera–Zhuang Conjecture 4.4*
(Yoon-Jong Lee, 2026; archival release `doi:10.5281/zenodo.24854628`), addressing the open core of:

- Sergi Elizalde, Johnny Rivera Jr., and Yan Zhuang (`[ERZ26]`),
  *"Counting Pattern-Avoiding Permutations by Big Descents"*,
  *Annals of Combinatorics* (2026), DOI `10.1007/s00026-026-00805-1`, `arXiv:2408.15111v2`
  (Section 4.2, Conjecture 4.4);
- Per Alexandersson, *"Real-rooted polynomials: open problems"* (`2026-12-04`, listing `{132}` open)
  and *"Interlacing polynomials"* (Wagner `[Wag92]` strict interlacing convention).

1. **`BigDescents.mainTheorem1A_proved` (`MainTheorem1AStatement`):** Direct `Equiv.Perm (Fin n)`
   proof for the single-pattern class `Π = {132}` & `{213}`: for every `n ≥ 0`,
   `B_n(t; 132)` and `B_n(t; 213)` have simple strictly negative real roots (hence are real-rooted),
   with exact degree `⌊(2n - 2)/3⌋` and constant term `B_n(0; 132) = n` for all `n ≥ 1`.
2. **`BigDescents.mainTheorem1B_proved` (`MainTheorem1BStatement`):** Direct `Equiv.Perm (Fin n)`
   strict consecutive interlacing `B_n(t; 132) ≺_strict B_{n+1}(t; 132)` and `{213}` for all `n ≥ 2`.
3. **`BigDescents.mainTheorem2_master` (`MainTheorem2Statement`):** Direct `Equiv.Perm (Fin n)`
   proof for the non-trivial 2-pattern class `Π = {231, 321}` & `{312, 321}`: for every `n ≥ 0`,
   simple strictly negative real roots (hence real-rooted), exact degree `⌊n/3⌋`, every root `< -5/27`,
   and strict consecutive interlacing for all `n ≥ 3`.

Scope & priority note: This `Challenge.lean` isolates 3 selected direct `Equiv.Perm (Fin n)`
theorems developed in the accompanying work under 200 lines for direct human audit. Prior art
(`[ERZ26]` Thm 4.5 for `{231}`/`{312}` and Alexandersson Oct 2026 for `{321}`) is excluded and
attributed; no exhaustive literature search across the wider combinatorics / real-rootedness
literature was performed for the full package (including strict consecutive interlacing), so
global priority relative to the broader literature is unknown. Companion theorems
(`RevCompInvarianceStatement`, `MainTheorem3Statement` covering `{213, 231}`, formula-level
`B123Formula`, trivial 2-pattern classes including `{123, 321}` where `B_n = 0` for `n ≥ 5`,
and `B_7(t; 123, 132)`, plus `NonVacuityStatement`) remain in `BigDescents/` outside `comparator.json`.
-/

@[expose] public section

namespace BigDescents

open Finset Polynomial

/-! ### 1. Big Descents & Pattern Avoidance (`[ERZ26]` §1) -/

/-- Number of big descents `bdes(π) = |{ k ∈ [n-1] : π(k) > π(k+1) + 1 }|` of a permutation
    `π ∈ 𝔖_n` (`[ERZ26]` §1, 0-indexed on `Fin n`). -/
def bdes : ∀ {n : ℕ}, Equiv.Perm (Fin n) → ℕ
  | 0, _ => 0
  | _ + 1, π =>
    (Finset.univ.filter fun k : Fin _ => (π k.succ).val + 1 < (π k.castSucc).val).card

/-- `π ∈ 𝔖_n` contains an occurrence of pattern `σ ∈ 𝔖_m` iff there exists a strictly increasing
    subsequence of indices `f : Fin m → Fin n` whose values under `π` have the exact same relative
    order as `σ` (`[ERZ26]` §1). -/
def ContainsPat {m n : ℕ} (σ : Equiv.Perm (Fin m)) (π : Equiv.Perm (Fin n)) : Prop :=
  ∃ f : Fin m → Fin n, StrictMono f ∧ ∀ i j : Fin m, (σ i < σ j ↔ π (f i) < π (f j))

/-- `π ∈ 𝔖_n` avoids pattern `σ ∈ 𝔖_m` iff it contains no occurrence of `σ`. -/
def AvoidsPat {m n : ℕ} (σ : Equiv.Perm (Fin m)) (π : Equiv.Perm (Fin n)) : Prop :=
  ¬ ContainsPat σ π

/-- `π ∈ 𝔖_n` avoids a finite pattern set `pats ⊆ 𝔖_m` iff it avoids every `σ ∈ pats`. -/
def AvoidsSet {m n : ℕ} (pats : Finset (Equiv.Perm (Fin m))) (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ σ ∈ pats, AvoidsPat σ π

/-- The set `𝔖_n(pats)` of all permutations in `𝔖_n` avoiding every pattern in `pats`. -/
noncomputable def avoidingPerms {m : ℕ} (n : ℕ) (pats : Finset (Equiv.Perm (Fin m))) :
    Finset (Equiv.Perm (Fin n)) :=
  @Finset.filter _ (AvoidsSet pats) (Classical.decPred _) Finset.univ

/-- Big-descent distribution polynomial `B_n(t; pats) = ∑_{π ∈ 𝔖_n(pats)} t^{bdes(π)}` (`[ERZ26]` §1). -/
noncomputable def bigDescentPoly {m : ℕ} (n : ℕ) (pats : Finset (Equiv.Perm (Fin m))) :
    Polynomial ℝ :=
  ∑ π ∈ avoidingPerms n pats, Polynomial.X ^ (bdes π)

/-! ### 2. Length-3 Patterns & Degree Function (`[ERZ26]` Table 1) -/

/-- Pattern `132` (`[0, 2, 1]` on `Fin 3`). -/
def pat132 : Equiv.Perm (Fin 3) := Equiv.swap 1 2

/-- Pattern `213` (`[1, 0, 2]` on `Fin 3`, reverse-complement of `132`). -/
def pat213 : Equiv.Perm (Fin 3) := Equiv.swap 0 1

/-- Pattern `231` (`[1, 2, 0]` on `Fin 3`). -/
def pat231 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2

/-- Pattern `312` (`[2, 0, 1]` on `Fin 3`, reverse-complement of `231`). -/
def pat312 : Equiv.Perm (Fin 3) := Equiv.swap 1 2 * Equiv.swap 0 1

/-- Pattern `321` (`[2, 1, 0]` on `Fin 3`). -/
def pat321 : Equiv.Perm (Fin 3) := Equiv.swap 0 2

/-- Exact degree `d_n = ⌊(2n - 2)/3⌋` of `B_n(t; 132)` for `n ≥ 1` (`0` for `n = 0`). -/
def deg132 (n : ℕ) : ℕ :=
  (2 * n - 2) / 3

/-! ### 3. Real-Rootedness, Simple Negative Roots & Wagner–Alexandersson Strict Interlacing -/

/-- Standard real-rootedness of a nonzero real polynomial (`P ≠ 0 ∧ P.Splits`). -/
def IsRealRooted (P : Polynomial ℝ) : Prop :=
  P ≠ 0 ∧ P.Splits

/-- Stronger simple strictly negative real-rootedness: positive leading coefficient and
    `P.natDegree` strictly increasing negative real roots. -/
def HasSimpleNegativeRoots (P : Polynomial ℝ) : Prop :=
  0 < P.leadingCoeff ∧
  ∃ r : Fin P.natDegree → ℝ,
    StrictMono r ∧ ∀ i : Fin P.natDegree, r i < 0 ∧ P.eval (r i) = 0

/-- Strict consecutive interlacing `f ≺_strict g` (Wagner `[Wag92]` / Alexandersson convention):
    both polynomials have positive leading coefficients and simple real roots, and either:
    - `deg g = deg f + 1` with `rg(0) < rf(0) < rg(1) < … < rf(d-1) < rg(d)`, or
    - `deg g = deg f` with `rf(0) < rg(0) < rf(1) < … < rf(d-1) < rg(d-1)`. -/
def StrictInterlaces (f g : Polynomial ℝ) : Prop :=
  0 < f.leadingCoeff ∧ 0 < g.leadingCoeff ∧
  ∃ (rf : Fin f.natDegree → ℝ) (rg : Fin g.natDegree → ℝ),
    StrictMono rf ∧ StrictMono rg ∧
    (∀ i : Fin f.natDegree, f.eval (rf i) = 0) ∧
    (∀ j : Fin g.natDegree, g.eval (rg j) = 0) ∧
    ((∃ h : g.natDegree = f.natDegree + 1,
        (∀ i : Fin f.natDegree, rg (i.castSucc.cast h.symm) < rf i) ∧
        (∀ i : Fin f.natDegree, rf i < rg (i.succ.cast h.symm))) ∨
     (∃ h : g.natDegree = f.natDegree,
        (∀ i : Fin f.natDegree, rf i < rg (i.cast h.symm)) ∧
        (∀ (i j : Fin f.natDegree), i.val + 1 = j.val → rg (i.cast h.symm) < rf j)))

/-! ### 4. Headline Proposition Specifications & Palomar Compared Declarations -/

def MainTheorem1AStatement : Prop :=
  (∀ n : ℕ, HasSimpleNegativeRoots (bigDescentPoly n {pat132})) ∧
  (∀ n : ℕ, IsRealRooted (bigDescentPoly n {pat132})) ∧
  (∀ n : ℕ, HasSimpleNegativeRoots (bigDescentPoly n {pat213})) ∧
  (∀ n : ℕ, IsRealRooted (bigDescentPoly n {pat213})) ∧
  (∀ n : ℕ, 1 ≤ n → (bigDescentPoly n {pat132}).natDegree = deg132 n) ∧
  (∀ n : ℕ, 1 ≤ n → (bigDescentPoly n {pat132}).eval 0 = (n : ℝ))

def MainTheorem1BStatement : Prop :=
  (∀ n : ℕ, 2 ≤ n → StrictInterlaces (bigDescentPoly n {pat132}) (bigDescentPoly (n + 1) {pat132})) ∧
  (∀ n : ℕ, 2 ≤ n → StrictInterlaces (bigDescentPoly n {pat213}) (bigDescentPoly (n + 1) {pat213}))

def MainTheorem2Statement : Prop :=
  (∀ n : ℕ, HasSimpleNegativeRoots (bigDescentPoly n {pat231, pat321})) ∧
  (∀ n : ℕ, IsRealRooted (bigDescentPoly n {pat231, pat321})) ∧
  (∀ n : ℕ, HasSimpleNegativeRoots (bigDescentPoly n {pat312, pat321})) ∧
  (∀ n : ℕ, IsRealRooted (bigDescentPoly n {pat312, pat321})) ∧
  (∀ n : ℕ, (bigDescentPoly n {pat231, pat321}).natDegree = n / 3) ∧
  (∀ n : ℕ, ∀ r : ℝ, (bigDescentPoly n {pat231, pat321}).eval r = 0 → r < -(5 / 27 : ℝ)) ∧
  (∀ n : ℕ, 3 ≤ n →
    StrictInterlaces (bigDescentPoly n {pat231, pat321}) (bigDescentPoly (n + 1) {pat231, pat321})) ∧
  (∀ n : ℕ, 3 ≤ n →
    StrictInterlaces (bigDescentPoly n {pat312, pat321}) (bigDescentPoly (n + 1) {pat312, pat321}))

/-- **Main Theorem 1A (`{132}` & `{213}` simple negative roots, exact degree & `B_n(0) = n`).** -/
theorem mainTheorem1A_proved : MainTheorem1AStatement := by sorry

/-- **Main Theorem 1B (`{132}` & `{213}` strict consecutive interlacing for all `n ≥ 2`).** -/
theorem mainTheorem1B_proved : MainTheorem1BStatement := by sorry

/-- **Main Theorem 2 (`{231, 321}` & `{312, 321}` simple negative roots `< -5/27`, exact degree `⌊n/3⌋`, strict interlacing).** -/
theorem mainTheorem2_master : MainTheorem2Statement := by sorry

end BigDescents

end
