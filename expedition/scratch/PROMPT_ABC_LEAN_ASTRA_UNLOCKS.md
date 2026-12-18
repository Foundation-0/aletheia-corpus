You are executing Wave 3A (GPT-6.3-Astra SECONDARY FRONTIER PURE-MATH UNLOCK) for LPI-144 (`lsernau/abc-lean`).

CRITICAL CONSTRAINTS:
- READ-ONLY against `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/repo/` (a local `lake build` is actively compiling `repo/.lake/` right now — DO NOT run `lake`/`lean` inside `repo/` and DO NOT edit any file inside `repo/`!).
- Write ALL your deliverables inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/` (create directory if needed).
- Strictly follow Laws 2, 3, 4, 5: zero hand-waving, verbatim file:line citations, exact inequalities, zero `sorry`s in Lean proofs!

Your 3 Concrete Frontier Math Missions:

### Mission 1 — Brand-New Complete Lean 4 Proofs of Open Erdős Problem #936 (All 4 Parts) & #208 from `AbcConjecture`
Read:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/repo/src/Theorems/Abc.lean` (exact signature of `Theorems.abc`, `Theorems.abc_explicit`, `Theorems.abc_finite`)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/ERDOS_TARGETS_SUMMARY.md` and `ERDOS_COROLLARY_TARGETS.md` (if present)
- If local `formal-conjectures` clone exists under `[REDACTED_SECRET:unix_home_path]/Projects/` or `scratch/`, inspect `FormalConjectures/ErdosProblems/936.lean` and `208.lean` (or inspect via `gh api repos/google-deepmind/formal-conjectures/contents/FormalConjectures/ErdosProblems/936.lean` read-only) so your theorem statements match `google-deepmind/formal-conjectures` **EXACTLY**!

Deliverable 1A: Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/Erdos936FromAbc.lean`:
- Define `AbcConjecture` matching `Theorems.abc` (`∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → (c : ℝ) ≤ K * (UniqueFactorizationMonoid.radical (a * b * c) : ℕ) ^ (1 + ε)`).
- Prove ALL FOUR theorems of **Erdős Problem #936** with **ZERO `sorry`s** using pure Mathlib (no custom repo imports needed in this file, so it works BOTH in `formal-conjectures` Lean 4.34.1 AND in `abc-lean` Lean 4.36.0 when instantiated with `@Theorems.abc`!):
  1. `erdos_936_two_pow_add_one_of_abc (h_abc : AbcConjecture) : {n : ℕ | Nat.Powerful (2 ^ n + 1)}.Finite`
  2. `erdos_936_two_pow_sub_one_of_abc (h_abc : AbcConjecture) : {n : ℕ | Nat.Powerful (2 ^ n - 1)}.Finite`
  3. `erdos_936_factorial_add_one_of_abc (h_abc : AbcConjecture) : {n : ℕ | Nat.Powerful (n.factorial + 1)}.Finite`
  4. `erdos_936_factorial_sub_one_of_abc (h_abc : AbcConjecture) : {n : ℕ | Nat.Powerful (n.factorial - 1)}.Finite`
  (Match exact `Nat.Powerful` / `Filter.Eventually` / `Set.Finite` predicates used by `formal-conjectures` `936.lean` AND include the elementary Chebyshev/primorial bound `radical (n!) ≤ 4 ^ n` cleanly proved from `Nat.choose (2 * m) m ≤ 4 ^ m` or Mathlib's `primorial` lemma!)
- Also write a tiny wrapper `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/Erdos936Unconditional.lean` that imports `Theorems.Abc` + `Erdos936FromAbc` and discharges all 4 parts unconditionally!
- Also inspect **Erdős #208** (and `#373`, `#935`, `#977`, `#393`, `#367`): assess exact Lean proof path for #208 (write `Erdos208FromAbc.lean` if clean & self-contained, otherwise give exact theorem blueprint + obstruction/lemma breakdown).

### Mission 2 — Sharpening `lsernau/abc-lean`'s Double-Exponential Constant `exp(2^(2^(12n+89)))`
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/ENGINE_DISSECTION_AND_SOP27.md` plus the exact source files inside `repo/src/New/WittVanishing/Main.lean`, `repo/src/New/Vojta/Abc/AuxiliaryPolynomial.lean`, and `repo/src/New/Vojta/Abc/Rational.lean`.
- Perform an **exact algebraic & Lean-level sharpness audit** on Bottlenecks #1 and #2:
  * Where does `2^35` in `InVanishingRange` actually come from? Can it be cut to `2^10` (or even polynomial in `κ` — collapsing the double exponential `exp(2^(2^(12n+89)))` to single-exponential `exp(2^(O(n)))` or better!), OR is there a genuine mathematical obstruction forcing the double exponential? **BE BRUTALLY HONEST (Law 3/4)!**
  * Where does `j = 2900` / `D = 512(l+3)` / `12n + 89` come from? Give the exact tightened inequality & best provable constant with exact `file:line` references and kill-gate check.

### Mission 3 — Exact Operator Bridge: `Seed` Functional vs Our `Foundation-0/math0` Catalytic Strassen Converse (`PQ-07`)
Read `repo/src/New/Seed/` top files AND search `[REDACTED_SECRET:unix_home_path]/Projects/math0/` or `[REDACTED_SECRET:unix_home_path]/Projects/expedition/` for our own `Strassen` / `PQ-07` Lean/math files.
- Check whether `Seed`'s `Functional` on `TensorClass (𝓞 K) (Fin 4)` (monotone under Strassen `≼`, multiplicative under Kronecker `⊗`) is genuinely an element of the **Strassen asymptotic spectrum** of 4-tensors over `𝓞 K`!
- Answer: (a) Can a **direct explicit construction** (e.g., quantum functionals / gauge-invariant Strassen spectral points / Christandl–Vrana–Zuiddam / our catalytic Strassen framework) replace the 30-file Cantor-diagonal + Pratt-Shellsort `Seed` construction, OR why does `Seed` need a non-tree functional over `𝓞 K` (non-archimedean / arithmetic ring) where standard $\mathbb{C}$-quantum functionals don't directly apply? (b) What exact new theorem can be transferred back into `Foundation-0/math0`?

Deliverables:
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/Erdos936FromAbc.lean` (and `Erdos936Unconditional.lean`, plus `Erdos208FromAbc.lean` if cleanly provable)
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/ASTRA_FRONTIER_UNLOCK_REPORT.md`
3. Compact executive summary (`<=36` lines!): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/astra_unlocks/FINDINGS.md`
