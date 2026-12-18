ALETHEIA-SCOPE: pure-math

# Pure-Mathematics Full-Resolution Research Task: Erdős Problem #276 (Opus High)

## Objective
Attempt a **complete full resolution** of **Erdős Problem #276** — whether there exists a Fibonacci-type sequence $a_{n+2} = a_{n+1} + a_n$ of composite integers with $\gcd(a_0, a_1) = 1$ that has **no finite covering system of primes** (i.e. no finite set of primes $P$ such that every $a_n$ has a prime factor in $P$).

## Step 0 — Read Dossier & Verify Exact Statement (Mandatory)
1. Read the `#276` target dossier in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/WAVE2_FULL_SOLVE_TARGETS.md` (and `WAVE2_FULL_SOLVE_TARGETS.json`).
2. Verify the exact statement, forum thread on `erdosproblems.com/276`, `teorth/erdosproblems`, and confirm no complete resolution appeared in `humanfia/math`, `1337isnot1337/solved-conjectures`, or `0thernes`.

## Step 1 — Full-Closure Mathematical Investigation
Work inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_276/`.
- Analyze BOTH directions rigorously:
  - **Structural Construction (YES):** Can one construct $(a_0, a_1)$ coprime such that every $a_n$ is composite YET no finite prime set covers all $n$ — e.g., combining a finite covering system on all residue classes EXCEPT one infinite sparse residue/recurrence family where every uncovered term is algebraically forced to factor (Aurifeuillean / algebraic identity / Sophie Germain / Lucas–Lehmer / norm-form / square/cube identity on a sparse subsequence, or a recursive covering using infinitely many primes without a finite subcover)? Examine carefully why a linear recurrence $a_n = a_0 F_{n-1} + a_1 F_n$ has period $\pi(p)$ mod $p$, and test whether an explicit algebraic factorization identity can cover a residual arithmetic progression without any finite prime set!
  - **Impossibility / Obstruction (NO):** Or prove that any prime-covering-free coprime Lucas sequence contains infinitely many primes (unlikely unconditionally since it would imply Bunyakovsky/infinitely many Fibonacci primes, so think carefully about why YES is the realistic unconditional direction — and also isolate any sharp unconditional obstructions!).
- Wrap every compiled helper with `timeout -k 5 <seconds>` and ensure ZERO child processes survive exit.

## Step 2 — Rigorous Verification Standard
- Write a complete self-contained mathematical report (`REPORT.md`).
- Build two independent zero-shared-code exact-integer Python verification oracles (`0` floats in core, `0` bare `assert`s, `>= 25` adversarial negative controls, `3/3` R4 parity under `-I -B`, `-I -O -B`, `-I -B -W error`, `PYCACHE=0`).
- Formalize key proved theorems (or full proof) in Lean 4 (`lake build` + `leanchecker --fresh` RC=0, `0 sorry`, standard axioms only) whenever feasible.

## Step 3 — Compact Receipt (<= 20 Lines)
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/full_solve_276_receipt.txt`:
`PROBLEM=#276`
`STATUS=<FULL_SOLVE_PROVED|FULL_SOLVE_DISPROVED|PARTIAL_UNSOLVED|ALREADY_SOLVED_IN_PRIOR_ART>`
`CLOSURE_TYPE=<PROOF|COUNTEREXAMPLE|OBSTRUCTION_ONLY|PARTIAL>`
`PRIOR_ART_CHECK=<summary>`
`EXACT_RESULT=<1-2 concise sentences>`
`WITNESS_OR_PROOF_PATH=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_276/REPORT.md`
`INDEPENDENT_ORACLE=<PASS|NA>`
`NEGATIVE_CONTROLS=<pass/total>`
`LEAN4_STATUS=<VERIFIED_0_SORRY|PARTIAL|NOT_ATTEMPTED>`
`R4_PARITY=<3/3|NA>`
`CORE_FLOATS=0`
`BARE_ASSERTS=0`
`PYCACHE=0`
`HONEST_CONFIDENCE=<HIGH|MEDIUM|LOW>`
`KNOWN_GAPS_OR_CAVEATS=<honest gaps or NONE>`
