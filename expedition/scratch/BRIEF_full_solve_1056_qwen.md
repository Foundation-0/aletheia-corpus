# Pure-Mathematics Full-Resolution Research Task: Erdős Problem #1056 (ALETHEIA-SCOPE: pure-math)

## Objective
Attempt a **complete full resolution** of **Erdős Problem #1056** (arbitrarily many consecutive intervals of integers whose products are all $\equiv 1 \pmod p$ for some prime $p$).

## Step 1 — Read Exact Problem Statement & Forum Evidence First (Mandatory)
Read the exact record for `#1056` in:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/FULL_SOLVE_CANDIDATES_RANKED.json`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/FULL_SOLVE_CANDIDATES_RANKED.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_live_evidence/extracted.json`
Verify every quantifier (for every $k \ge 1$, does there exist a prime $p$ and integers $a_1 < a_2 < \dots < a_{k+1}$ — check whether $a_i$ must lie in $[1, p-1]$ or arbitrary consecutive blocks, whether consecutive intervals are $[a_j+1, a_{j+1}]$ so $\prod_{m=a_j+1}^{a_{j+1}} m \equiv 1 \pmod p$, i.e. $a_1! \equiv a_2! \equiv \dots \equiv a_{k+1}! \pmod p$!!).
WAIT A SECOND! Check if $\prod_{m=a_j+1}^{a_{j+1}} m \equiv 1 \pmod p$ for $1 \le j \le k$ is literally equivalent to $k+1$ **distinct factorials** $a_1! \equiv a_2! \equiv \dots \equiv a_{k+1}! \pmod p$ with $0 \le a_1 < a_2 < \dots < a_{k+1} < p$ (check exact wording in `FULL_SOLVE_CANDIDATES_RANKED.json` and note that Formal Conjectures PR 10564 already did $k = 4, 5, 6$ — our goal is ALL $k \ge 1$!).

## Step 2 — Mathematical Strategy (Aim for Complete ALL-$k$ Closure!)
- Check carefully what is required for ALL $k$:
  - If the condition is $a_1! \equiv a_2! \equiv \dots \equiv a_{k+1}! \pmod p$ with $0 \le a_1 < \dots < a_{k+1} < p$:
    - Notice how Wilson's theorem symmetry $(p - 1 - r)! \equiv (-1)^{r+1} (r!)^{-1} \pmod p$ pairs factorials, AND how prime factors of differences $b! - a!$ behave!
    - Can you force $k+1$ factorials to be congruent modulo a SINGLE prime $p$?
    - Look at $f(n) = n! \bmod p$! Actually, we need a prime $p > a_{k+1}$ dividing $\gcd(a_2! - a_1!, a_3! - a_2!, \dots, a_{k+1}! - a_k!)$!
    - Wait: $a_{j+1}! - a_j! = a_j! \left( \frac{a_{j+1}!}{a_j!} - 1 \right)$!
    - Since $p > a_{k+1}$, $p \nmid a_j!$, so we need a single prime $p > a_{k+1}$ dividing $\gcd_{j=1}^k \left( \prod_{m=a_j+1}^{a_{j+1}} m - 1 \right)$!!
    - Look at the reverse viewpoint: fix a prime $p$ and look at the multiplicative walk $F_n = n! \pmod p$ for $n = 0, 1, \dots, p-1$. Does the maximum multiplicity of a value of $n! \bmod p$ grow unboundedly with $p$?
    - Explore:
      1. Exact algebraic / cyclotomic / polynomial constructions of $(a_1, \dots, a_{k+1})$ whose block-products minus 1 share a guaranteed large prime factor $p > a_{k+1}$ (e.g. via Wilson's theorem, Mobius/cyclotomic factors, symmetry $x \mapsto p - x$, or smooth-group / Kummer / subgroup constructions!).
      2. Check if there is an elementary counting / pigeonhole / Chebotarev / prime-divisor-of-factorial-values / character-sum / Weil-bound / multiplicative-order proof that $\max_c \#\{0 \le n < p : n! \equiv c \pmod p\} \to \infty$ (or for an explicit sequence of primes $p$!).
      3. Also test computationally for small $k$ ($k = 7, 8, 9, 10$) to see WHICH primes $p$ and WHICH tuples $(a_1, \dots, a_{k+1})$ achieve large $k$, and extract the exact algebraic structure behind them!

## Step 3 — Strict Verification Bar
Save all work cleanly in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_1056/`.
- Only claim `FULL_SOLVE_PROVED` (or `FULL_SOLVE_DISPROVED`) if you prove the COMPLETE statement for ALL $k$ (not just another finite $k$!).
- If you achieve a complete all-$k$ proof/construction:
  - Write a completely self-contained mathematical proof with every step justified rigorously.
  - Verify all explicit cases and lemmas with TWO independent zero-shared-code exact integer verifiers (`0` floats, `0` bare `assert`s, `3/3` R4 parity, `>=25` negative controls).
  - Formalize in Lean 4 if feasible.
- **Honesty Rule:** If you only find new finite $k$ (e.g. $k = 7, 8, \dots$) without closing all $k$, set `STATUS=PARTIAL_UNSOLVED` honestly and report the new finite witnesses and exact obstruction!

## Step 4 — Compact Receipt
Write `<=25` lines to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/full_solve_1056_receipt.txt`:
```
PROBLEM=#1056
STATUS=FULL_SOLVE_PROVED | FULL_SOLVE_DISPROVED | PARTIAL_UNSOLVED
CLOSURE_TYPE=EXPLICIT_CONSTRUCTION | PROOF | OBSTRUCTION_ONLY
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
