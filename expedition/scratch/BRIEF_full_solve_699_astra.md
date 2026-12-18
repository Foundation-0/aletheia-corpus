# Pure-Mathematics Full-Resolution Research Task: Erdős Problem #699 (`LPI-129`)

## Objective
Attempt a **complete full resolution** of **Erdős Problem #699** (common large prime factor in two binomial coefficients $\binom{n}{i}$ and $\binom{n}{j}$).

## Step 1 — Read Exact Problem Statement & Forum Evidence First (Mandatory)
Read the exact record for `#699` in:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/FULL_SOLVE_CANDIDATES_RANKED.json`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/FULL_SOLVE_CANDIDATES_RANKED.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_live_evidence/extracted.json`
Check the exact verbatim statement: "Is it true that for every $1 \le i < j \le n/2$ there exists a prime $p \ge i$ dividing $\gcd(\binom{n}{i}, \binom{n}{j})$?" (verify exact inequalities: $p \ge i$ vs $p > i$, $i < j \le n/2$, edge cases $i=1,2$, and every forum comment in `falsification_trap_check`!).

## Step 2 — Mathematical & Computational Strategy (Aim for Complete Closure!)
- **Direction A (`DISPROOF_COUNTEREXAMPLE` — Full NO Solve):**
  By Kummer's theorem, a prime $p$ divides $\binom{n}{i}$ iff adding $i$ and $n-i$ in base $p$ produces at least one carry — equivalently, for $p \ge i$ and $p > n/2$? Wait:
  - When does a prime $p \ge i$ divide BOTH $\binom{n}{i}$ AND $\binom{n}{j}$?
  - For primes $p > n$: $p$ never divides either.
  - For primes $n/2 < p \le n$: $p \mid \binom{n}{i}$ iff $n - p < i$ (i.e. $p > n - i$!). And since $j > i$, any prime $p \in (n - i, n]$ automatically divides BOTH $\binom{n}{i}$ AND $\binom{n}{j}$!
  - WHOA!! Look at what that immediately implies: if there is a prime in $(n - i, n]$, it AUTOMATICALLY works (provided $n - i \ge i - 1$, which holds since $i < j \le n/2$)!
  - Therefore, ANY counterexample $(n, i, j)$ MUST have:
    1. **NO prime in $(n - i, n]$** (so $n$ lies inside a large prime gap of length $\ge i$! Even better: $i$ is smaller than the prime gap ending at or after $n$!).
    2. **AND** for EVERY prime $p \in [i, n - i]$, $p$ does NOT divide $\gcd(\binom{n}{i}, \binom{n}{j})$ — i.e., for every prime $p \in [i, n - i]$, EITHER $n \bmod p^r \ge i \bmod p^r$ (no base-$p$ carry for $i$) OR no base-$p$ carry for $j$!
  - WAIT A SECOND!! Look how insanely fast that makes a C++ (`g++ -O3`) prime-gap + base-$p$ carry search!!
    - You ONLY need to check $(n, i)$ where $n$ is at the end of a large prime gap (e.g., prime gaps around $n$ up to $10^{12}$ or huge known prime-gap champions, or structured CRT constructions where $n \equiv -1 \pmod{\prod \text{small primes}}$ so there is a prime gap AND $n \bmod p$ avoids carries for $i$ or $j$!)!
    -Wait: if $p \in (n/2, n-i]$, $p$ divides $\binom{n}{j}$ iff $p > n - j$, and $p$ NEVER divides $\binom{n}{i}$ because $p \le n - i$!
    - So primes in $(n/2, n]$ ONLY work if $p > n - i$ (which fails whenever there is NO prime in $(n-i, n]$)!
    - And for primes $p \in [i, n/2]$, $\binom{n}{i}$ is divisible by $p$ iff there is a carry in $i + (n-i)$ base $p$ — for $p > i$, the base-$p$ representation of $i$ is a SINGLE digit $i$! So $p \mid \binom{n}{i} \iff (n \bmod p) < i$!!
    - WAIT A SECOND!! CHECK THAT!! For ANY prime $p > i$:
      - $i$ has only ONE digit in base $p$ (namely $i$)!
      - So adding $i$ and $(n - i)$ in base $p$ produces a carry IF AND ONLY IF $(n \bmod p) < i$!
      - Therefore, for $p > i$, $p \mid \binom{n}{i} \iff (n \bmod p) < i$!
      - And if $p$ ALSO satisfies $p > j$, then $p \mid \binom{n}{j} \iff (n \bmod p) < j$ — which ALREADY holds whenever $(n \bmod p) < i$!
      - So ANY prime $p > j$ with $(n \bmod p) < i$ divides BOTH $\binom{n}{i}$ and $\binom{n}{j}$!
      - Wait: what about primes $p \in [i, j]$? For $p \in (i, j]$, $p \mid \binom{n}{i} \iff (n \bmod p) < i$, AND we ALSO need NO carry in base $p$ for $j$ — i.e., $n \bmod p^r \ge j \bmod p^r$ in EVERY base-$p$ digit!
    - THAT'S AN EXACT CRT + PRIME-GAP + CARRY SYSTEM!
    - Test BOTH:
      1. Fast C++ search (`g++ -O3`) over prime gaps and CRT-engineered $(n, i, j)$ (up to huge $n$, including $n$ constructed via CRT so $n \bmod p \ge i$ for primes $p > j$, and base-$p$ digits avoid carries for $p \in [i, j]$!) for an **EXACT FINITE COUNTEREXAMPLE**!
      2. AND simultaneously analyze the **PROOF direction** (Sylvester–Schur / Erdős–Selfridge / Hanson / Nagura / Schoenfeld explicit prime-gap + smooth-number bounds on $\prod_{k=0}^{i-1} (n-k)$) — can an explicit prime-distribution + carry argument close `#699` completely if no counterexample exists?!

## Step 3 — Strict Verification Bar
Save all work cleanly in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_699/`.
- If you find a counterexample $(n, i, j)$: verify with TWO independent zero-shared-code exact integer verifiers (`0` floats, `0` bare `assert`s, `3/3` R4 parity) directly computing prime factorizations of $\binom{n}{i}$ and $\binom{n}{j}$ (or checking every prime $i \le p \le n$ via Legendre's formula $v_p(\binom{n}{k}) = \sum_{r \ge 1} (\lfloor n/p^r \rfloor - \lfloor k/p^r \rfloor - \lfloor (n-k)/p^r \rfloor)$ — exact even for huge $n$!), plus `>=25` negative controls, plus Lean 4 formalization!
- If you prove the universal YES theorem: write a complete self-contained proof with zero gaps, verify all finite threshold cases in exact integer arithmetic (`3/3` R4 parity), and formalize in Lean 4 if feasible.
- **Honesty Rule:** If neither full closure is achieved, set `STATUS=PARTIAL_UNSOLVED` and report exact verified range and obstructions.

## Step 4 — Compact Receipt
Write `<=25` lines to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/full_solve_699_receipt.txt`:
```
PROBLEM=#699
STATUS=FULL_SOLVE_PROVED | FULL_SOLVE_DISPROVED | PARTIAL_UNSOLVED
CLOSURE_TYPE=COUNTEREXAMPLE | PROOF | OBSTRUCTION_ONLY
EXACT_RESULT=<1-2 crisp sentences>
COUNTEREXAMPLE_N_I_J=<(n,i,j) or NA>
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
