# Pure-Mathematics Full-Resolution Research Task: Erdős Problem #835 (`LPI-129`)

## Objective
Attempt a **complete full resolution** of **Erdős Problem #835** (large set / partition of $\binom{[2k]}{k}$ into color classes with no two disjoint blocks of the same color, or exact middle-level Steiner/Kneser coloring — verify the exact verbatim statement first!).

## Step 1 — Read Exact Problem Statement & Forum Evidence First (Mandatory)
Read the exact record for `#835` in:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/FULL_SOLVE_CANDIDATES_RANKED.json`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/FULL_SOLVE_CANDIDATES_RANKED.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_live_evidence/extracted.json`
Verify every quantifier (is it "Does there exist $k > 2$ such that the $k$-subsets of $\{1,\dots,2k\}$ can be $k+1$-colored so that every $(k+1)$-subset contains all $k+1$ colors — wait: or every color class is a Steiner system / $t$-design / middle-level partition?" — read the EXACT verbatim statement and ALL forum comments in `falsification_trap_check` FIRST!).

## Step 2 — Mathematical & Computational Strategy (Aim for Complete Closure!)
- **Primary Direction (`EXPLICIT_CONSTRUCTION` — Full YES Solve!):**
  Notice why `#835` is an extraordinary finite-witness target: if the question asks **"Does there exist some $k > 2$..."**, then constructing a SINGLE explicit finite partition/coloring for ONE concrete $k$ (e.g., $k = 3$, $k = 4$, $k = 5$, or $k = 6$ via automorphism-group orbits like $PGL(2, q)$, $PSL(2, q)$, $A_n$, cyclic/dihedral orbits, Kramer–Mesner exact-cover / SAT / CP-SAT / Dancing Links DLX / ILP in C++ `g++ -O3`!) **COMPLETELY CLOSES ERDŐS PROBLEM #835** WITH AN IRREFUTABLE FINITE CERTIFICATE!!
  - Wait: check in the forum evidence which small $k$ ($k=3, 4, \dots$) are already proved impossible vs still open! Focus immediately on the smallest OPEN $k$ (and symmetry-reduced orbit search via Kramer–Mesner matrices + SAT/DLX/ILP!).
- **Secondary Direction (`EXACT_PROOF` / Obstruction):** If the statement requires ALL $k$ or if small-$k$ SAT/orbit search reveals a structural obstruction, analyze whether a general design-theoretic / polynomial / linear-algebraic proof closes it!

## Step 3 — Strict Verification Bar
Save all work cleanly in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_835/`.
- If you find an explicit valid construction (or complete proof):
  - Build TWO independent zero-shared-code exact integer verifiers (`0` floats, `0` bare `assert`s, `3/3` R4 parity) checking EVERY single subset and condition of the exact verbatim statement, plus `>=25` negative controls (swapping colors, omitting subsets, perturbing blocks — all rejected!).
  - Formalize in Lean 4 if feasible.
- **Honesty Rule:** If unresolved, set `STATUS=PARTIAL_UNSOLVED` and report exact group-orbit / SAT search frontiers and structural obstructions.

## Step 4 — Compact Receipt
Write `<=25` lines to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/full_solve_835_receipt.txt`:
```
PROBLEM=#835
STATUS=FULL_SOLVE_PROVED | FULL_SOLVE_DISPROVED | PARTIAL_UNSOLVED
CLOSURE_TYPE=EXPLICIT_CONSTRUCTION | PROOF | COUNTEREXAMPLE | OBSTRUCTION_ONLY
EXACT_RESULT=<1-2 crisp sentences>
K_VALUE=<int or NA>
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
