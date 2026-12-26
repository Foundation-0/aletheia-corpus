# Pure-Mathematics Full-Resolution Research Task: Erdős Problem #273 (`LPI-129`)

## Objective
Attempt a **complete full resolution** of **Erdős Problem #273** (distinct covering system of $\mathbb{Z}$ whose moduli are all of the form $p - 1$ for primes $p \ge 5$).

## Step 1 — Read Exact Problem Statement & Forum Evidence First (Mandatory)
Before doing any mathematics, read the exact record for `#273` in:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/FULL_SOLVE_CANDIDATES_RANKED.json`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/FULL_SOLVE_CANDIDATES_RANKED.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_live_evidence/extracted.json`
Verify every quantifier, condition (distinct moduli, all of the form $p-1$ with $p \ge 5$ prime, finite set of congruences covering every integer), edge cases, and forum notes in `falsification_trap_check`.

## Step 2 — Mathematical Strategy (Aim for Complete Closure!)
- **Primary Direction (`EXPLICIT_CONSTRUCTION` — Full YES Solve):** Construct an explicit finite set of congruences $a_i \pmod{p_i - 1}$ with distinct primes $p_i \ge 5$ whose union is ALL of $\mathbb{Z}$.
  - Leverage smooth/highly-composite-factor shifted primes $p - 1$ (e.g., primes $p$ where $p - 1$ divides $2^a 3^b 5^c 7^d 11^e \dots$ or structured LCMs $M = \operatorname{lcm}(p_i - 1)$).
  - Note the huge reciprocal sum $\sum_{p \ge 5} \frac{1}{p-1} = \infty$, and notice that small shifted primes ($4, 6, 10, 12, 16, 18, 22, 28, 30, 36, 40, 42, 46, 52, 58, 60, 66, 70, 72, 78, 82, 88, 96, 100, 102, 106, 108, 112, 126, 130, 136, 138, 148, 150, 156, 162, 166, 172, 178, 180, 190, 192, 196, 198, 210, \dots$) pack extraordinarily densely into $2$-smooth / $3$-smooth / $5$-smooth / $7$-smooth / $11$-smooth / $13$-smooth / $17$-smooth LCM lattices!
  - Use the exact covering-tree / hierarchical residue-splitting / SAT / CP-SAT / ILP / distortion-method construction strategy (e.g. start by covering modulo $2^a 3^b 5^c 7^d \dots$, tracking remaining uncovered residue classes at each prime-power refinement layer, and choosing shifted primes $p-1 \mid M$ to cover every remaining branch cleanly! Note: check carefully that every modulus $m_i$ has $m_i + 1$ prime and $m_i \ge 4$, and all $m_i$ are strictly distinct!).
  - You have full access to Python, C/C++ (`g++ -O3`), Z3/PySAT/ortools/scipy if installed — compile fast C++ branch-and-bound / SAT / exact-cover solvers to search structured LCMs systematically!
- **Secondary Direction (If an Obstruction Emerges):** Check whether any structural obstruction (e.g., Hough/BBMST distortion method, $2$-adic or $3$-adic density, or residue-class parity) prevents such a covering — only claim `FULL_SOLVE_DISPROVED` if you have a complete airtight universal proof!

## Step 3 — Strict Verification Bar (Required Before Claiming Full Resolution!)
Save all work cleanly in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_273/`.
If you achieve a complete covering system (or complete impossibility proof):
1. **Two independent zero-shared-code exact integer verifiers** (`0` floats, `0` bare `assert`s, `3/3` R4 parity: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`):
   - Verify EVERY modulus $m_i \ge 4$, EVERY $m_i$ is strictly distinct, EVERY $p_i = m_i + 1$ is provably prime (deterministic Miller–Rabin / trial division / Pratt certificate), and EVERY residue class $x \in \{0, 1, \dots, M-1\}$ (or every leaf of an exact exhaustive CRT refinement tree covering $\mathbb{Z}/M\mathbb{Z}$ with exact partition sum $= 1$) is covered by at least one congruence $x \equiv a_i \pmod{m_i}$!
   - Test `>=25` adversarial negative-control mutants (dropping 1 congruence, changing 1 prime to composite, duplicating 1 modulus, perturbing 1 residue) — ALL must be rejected!
2. **Lean 4 formalization** (if Lean/Lake is available and certificate size permits, compile and verify with zero `sorry` and zero custom axioms!).
3. **Honesty Rule:** NEVER exaggerate or weaken the statement. If unresolved after thorough search, set `STATUS=PARTIAL_UNSOLVED` and report exact search bounds, best uncovered density achieved, and sharpest structural lemmas.

## Step 4 — Compact Receipt
Write `<=25` lines to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/full_solve_273_receipt.txt`:
```
PROBLEM=#273
STATUS=FULL_SOLVE_PROVED | FULL_SOLVE_DISPROVED | PARTIAL_UNSOLVED
CLOSURE_TYPE=EXPLICIT_CONSTRUCTION | PROOF | OBSTRUCTION_ONLY
EXACT_RESULT=<1-2 crisp sentences>
NUM_CONGRUENCES=<int or NA>
MAX_PRIME=<int or NA>
LCM_FACTORS=<factorization or NA>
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
