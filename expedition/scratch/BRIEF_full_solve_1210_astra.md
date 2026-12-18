# Pure-Mathematics Full-Resolution Follow-Up: Erdős Problem #1210 (Astra Ultra)

## Objective
Attempt a **complete full resolution** of **Erdős Problem #1210** — uniform reciprocal weight bound for pairwise-coprime sets (verify exact statement on `erdosproblems.com/1210`!).

## Step 0 — Absorb Prior Investigation (Do Not Redo Prior Work)
Read the prior brief, dossier, and ALL files already produced by the prior Opus run:
- Dossier: `#1210` section of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/WAVE2_FULL_SOLVE_TARGETS.md`
- Prior working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_1210/` — specifically inspect `evidence/`, `explore/`, `lean/`, `verify/claims_1210.txt`, `verify/claims_neg.txt`, `verify/verifier_a.py`, and `verify/verifier_b.c`!
The prior Opus run reached its 30-minute timeout right after building both verifiers (`verifier_a.py`, `verifier_b.c`), `claims_1210.txt`, `claims_neg.txt`, and `lean/` (before writing `REPORT.md`). Absorb everything it discovered and proved so you immediately build strictly beyond it!

## Step 1 — Full-Closure Mathematical Investigation
Work inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_1210_astra/`.
- Confirm live-open status on `erdosproblems.com/1210`, `teorth/erdosproblems`, `humanfia/math`, `1337isnot1337/solved-conjectures`, and `0thernes`.
- Push hard on BOTH full-closure avenues (using exact weighted-packing LP duality over disjoint prime supports!):
  1. **Uniform Proof (YES):** Can an exact nonnegative prime-weight assignment $w(p)$ (or superadditive / logarithmic / Mertens-weighted dual certificate) uniformly dominate the reciprocal weight of every element $a$ in a pairwise-coprime set across ALL $n$, or can a sharp two-regime (small prime factors vs large smooth/semiprime elements) dual certificate close the problem globally?
  2. **Counterexample Construction (NO):** If the conjectured uniform constant or asymptotic fails, construct an explicit verified family of pairwise-coprime sets (e.g., matching small primes with carefully balanced large primes / smooth products via greedy or LP-primal pairing) that exceeds the bound — or prove the sharpest unconditional upper/lower bounds and isolate the exact primal-dual gap!
- Wrap every compiled helper with `timeout -k 5 <seconds>` and guarantee ZERO child processes survive exit.

## Step 2 — Rigorous Verification Standard
- Write `REPORT.md`, two independent zero-shared-code exact-rational/integer verification oracles (`0` floats in core, `0` bare `assert`s, `>= 25` negative controls, `3/3` R4 parity, `PYCACHE=0`), and Lean 4 formalization (`0 sorry`, `leanchecker --fresh` RC=0) for all proved theorems/lemmas (building cleanly on Opus's `lean/` if helpful).

## Step 3 — Compact Receipt (<= 20 Lines)
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/full_solve_1210_astra_receipt.txt` with exact fields `PROBLEM=#1210`, `PRIOR_MODEL_DIR=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_1210`, `STATUS`, `CLOSURE_TYPE`, `PRIOR_ART_CHECK`, `EXACT_RESULT`, `WITNESS_OR_PROOF_PATH=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_1210_astra/REPORT.md`, `INDEPENDENT_ORACLE`, `NEGATIVE_CONTROLS`, `LEAN4_STATUS`, `R4_PARITY`, `CORE_FLOATS=0`, `BARE_ASSERTS=0`, `PYCACHE=0`, `HONEST_CONFIDENCE`, `KNOWN_GAPS_OR_CAVEATS`.
