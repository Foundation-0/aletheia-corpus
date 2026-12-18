# Pure-Mathematics Full-Resolution Research Task: Erdős Problem #686 (ALETHEIA-SCOPE: pure-math)

## Objective
Attempt a **complete full resolution** of **Erdős Problem #686** (whether every integer $N \ge 2$ can be written as a ratio of two disjoint equal-length blocks of consecutive integers: $N = \frac{\prod_{i=1}^k (m+i)}{\prod_{i=1}^k (n+i)}$ with $m \ge n + k$ — verify the exact verbatim statement first!).

## Step 1 — Read Exact Problem Statement & Forum Evidence First (Mandatory)
Read the exact record for `#686` in:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/FULL_SOLVE_CANDIDATES_RANKED.json`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/FULL_SOLVE_CANDIDATES_RANKED.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_live_evidence/extracted.json`
Verify every quantifier ($k \ge 2$? disjointness $m \ge n + k$? $N \ge 2$ or $N \ge 1$?), known small representations, and every forum comment / trap in `falsification_trap_check`!

## Step 2 — Mathematical Strategy (Open to BOTH Full Proof AND Full Disproof!)
- **Direction A (`EXACT_PROOF` — Full YES Solve):**
  Can EVERY integer $N \ge 2$ be represented by a clean parametric algebraic construction?
  - Notice: if $k=1$, $N = m/n$ is trivial, so the problem requires $k \ge 2$!
  - For $k=2$: $N = \frac{(m+1)(m+2)}{(n+1)(n+2)}$ is a Pell-type equation $(2m+3)^2 - N(2n+3)^2 = 1 - N$ (Wait: check when Pell has infinitely many solutions vs when $N$ is a square! If $N = t^2$, $(2m+3)^2 - t^2(2n+3)^2 = 1 - t^2$ has NO large solutions for $k=2$!).
  - What about $k=3$? $N = \frac{(m+1)(m+2)(m+3)}{(n+1)(n+2)(n+3)}$ — e.g. for $N = t^2$ or $N = t^3$ or general $N$, can a higher $k$ (like $k=3, 4, 5, \dots$ or $k$ depending on $N$, or a telescoping identity where $m = n + d$ cancels almost everything, OR an explicit polynomial identity in $N$!) represent ALL integers $N$?!
  - WAIT A SECOND! Test telescoping / near-consecutive / factorial-ratio identities: e.g., what if $m + 1, \dots, m + k$ and $n + 1, \dots, n + k$ are NOT required to have $m = \text{linear}(n)$ — what if $k$ grows with $N$, e.g. $k = N - 1$ or $k = f(N)$?!
  - Check **exact small $N$ computationally first** ($N = 2, 3, \dots, 200$, especially perfect powers $N = 4, 8, 9, 16, 25, 27, 32, 36, 49, 64, 81, 100$ and prime powers)! Look for patterns in $(N, k, m, n)$!
- **Direction B (`DISPROOF_COUNTEREXAMPLE` — Full NO Solve):**
  If a specific integer $N$ (such as $N = 4$, or a specific $N$ flagged in the forum!) appears unrepresentable across huge searches, investigate whether an exact $p$-adic valuation / Kummer / binomial / Chebyshev / Sylvester–Schur / prime-divisor / Thue–Mahler / modular obstruction proves NO $(k, m, n)$ works for that single $N$! Proving even ONE integer $N \ge 2$ is unrepresentable completely resolves `#686`!

## Step 3 — Strict Verification Bar
Save all work cleanly in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_686/`.
- **If you prove YES (all $N \ge 2$ representable):**
  - Provide a completely self-contained, airtight mathematical proof covering EVERY integer $N \ge 2$ (no handwaving on edge cases like $N=2, 3, 4$, squares, cubes, powers of 2!).
  - Write TWO independent zero-shared-code exact integer verifiers (`0` floats, `0` bare `assert`s, `3/3` R4 parity) that explicitly construct and verify $(k, m, n)$ for every $N \in [2, 10000]$ (checking disjointness $m \ge n + k$, exact integer product identity, and rejecting `>=25` negative controls!).
  - Formalize the universal construction in Lean 4 if elementary!
- **If you prove NO (specific $N_0$ unrepresentable):**
  - Write a complete self-contained mathematical proof with every finite case verified by TWO independent zero-shared-code exact integer verifiers (`0` floats, `3/3` R4 parity, `>=25` negative controls).
- **Honesty Rule:** NEVER exaggerate or weaken the statement. If unresolved, set `STATUS=PARTIAL_UNSOLVED` and report exact coverage, parametric families proved, and remaining uncovered $N$.

## Step 4 — Compact Receipt
Write `<=25` lines to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/full_solve_686_receipt.txt`:
```
PROBLEM=#686
STATUS=FULL_SOLVE_PROVED | FULL_SOLVE_DISPROVED | PARTIAL_UNSOLVED
CLOSURE_TYPE=PROOF | COUNTEREXAMPLE | EXPLICIT_CONSTRUCTION | OBSTRUCTION_ONLY
EXACT_RESULT=<1-2 crisp sentences>
WITNESS_OR_PROOF_PATH=<path>
INDEPENDENT_ORACLE=PASS | FAIL | NA
NEGATIVE_CONTROLS=<K/K>
LEAN4_STATUS=VERIFIED_0_SORRY | NOT_ATTEMPTED | PARTIAL
R4_PARITY=3/3 | NA
CORE_FLOATS=0
BARE_ASSERTS=0
PYCACHE=0
HONEST_CONFIDENCE=HIGH | MEDIUM | LOW
KNOWN_GAPS_OR_CAVEATS=<none or exact description>
```
