# Pure-Mathematics Full-Resolution Follow-Up: Erdős Problem #276 (Astra Ultra)

## Objective
Attempt a **complete full resolution** of **Erdős Problem #276** — whether there exists a Fibonacci-type sequence $a_{n+2} = a_{n+1} + a_n$ of composite integers with $\gcd(a_0, a_1) = 1$ that has **no finite covering system of primes** (no finite set of primes $P$ dividing every $a_n$).

## Step 0 — Absorb Prior Investigation (Do Not Redo Prior Work)
Read the prior brief, dossier, and partial files first:
- Dossier: `#276` section of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/WAVE2_FULL_SOLVE_TARGETS.md`
- Prior brief: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/BRIEF_full_solve_276_opus.md`
- Prior working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_276/` (and `/tmp/nistal276/` if present — inspect what Opus already computed on Pisano periods/ranks and Nistal's preprint!).
The prior Opus run hit its 30-minute timeout while actively testing covering/rank constructions. Absorb all its exact notes and calculations directly so you pick up at full depth without repeating work!

## Step 1 — Full-Closure Mathematical Investigation
Work inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_276_astra/`.
- Verify live-open status on `erdosproblems.com/276` and public prior-art repos (`humanfia/math`, `1337isnot1337/solved-conjectures`, `0thernes`).
- Focus intensely on BOTH structural avenues:
  1. **Explicit Construction (YES):** Can one combine a finite prime covering of all residue classes mod $M$ EXCEPT a sparse/structured subset of indices $n$ where $a_n$ is algebraically forced to be composite (e.g. $a_n$ falls into an algebraic factorization identity, norm-form, Aurifeuillean / Lucas-identity, or infinite non-finite-subcover prime-rank construction)? Check carefully whether the Graham–Knuth–Vsemirnov / Ismailescu–Son / Dubickas–Novikas / Nistal covering constructions can be modified so the uncovered residue classes are forced composite by an **algebraic identity** rather than a finite set of primes!
  2. **Structural Obstruction / Sharp Partial Theorem:** If an algebraic factorization on an uncovered residue progression is provably impossible for linear recurrences $a_{n+2}=a_{n+1}+a_n$, prove that exact algebraic obstruction (e.g. via Galois/Frobenius/Skolem–Mahler–Lech/primitive-prime-divisor/Carmichael theorem!) and establish the sharpest unconditional theorem!
- Wrap every compiled helper with `timeout -k 5 <seconds>` and guarantee ZERO child processes survive exit.

## Step 2 — Rigorous Verification Standard
- Write `REPORT.md`, two independent zero-shared-code exact-integer verification oracles (`0` floats in core, `0` bare `assert`s, `>= 25` negative controls, `3/3` R4 parity, `PYCACHE=0`), and Lean 4 formalization (`0 sorry`, `leanchecker --fresh` RC=0) where feasible.

## Step 3 — Compact Receipt (<= 20 Lines)
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/full_solve_276_astra_receipt.txt` with exact fields `PROBLEM=#276`, `PRIOR_MODEL_DIR=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_276`, `STATUS`, `CLOSURE_TYPE`, `PRIOR_ART_CHECK`, `EXACT_RESULT`, `WITNESS_OR_PROOF_PATH=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_276_astra/REPORT.md`, `INDEPENDENT_ORACLE`, `NEGATIVE_CONTROLS`, `LEAN4_STATUS`, `R4_PARITY`, `CORE_FLOATS=0`, `BARE_ASSERTS=0`, `PYCACHE=0`, `HONEST_CONFIDENCE`, `KNOWN_GAPS_OR_CAVEATS`.
