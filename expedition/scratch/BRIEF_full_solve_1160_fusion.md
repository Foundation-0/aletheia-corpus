# Pure-Mathematics Full-Resolution Research Task: Erdős Problem #1160 (Devin Fusion)

## Objective
Attempt a **complete full resolution** of **Erdős Problem #1160** — whether $g(n) \le g(2^k)$ for all $n \le 2^k$, where $g(n)$ is the number of non-isomorphic groups of order $n$ (verify exact statement on `erdosproblems.com/1160`!).

## Step 0 — Read Dossier & Verify Exact Statement (Mandatory)
1. Read the `#1160` target dossier in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/WAVE2_FULL_SOLVE_TARGETS.md` (and `WAVE2_FULL_SOLVE_TARGETS.json`).
2. Verify the exact statement, known Higman–Sims bounds $g(2^k) = 2^{\frac{2}{27}k^3 + O(k^{8/3})}$ vs Pyber's upper bound on $g(n)$, forum posts on `erdosproblems.com/1160`, `teorth/erdosproblems`, and confirm no complete resolution appeared in `humanfia/math`, `1337isnot1337/solved-conjectures`, or `0thernes`. If already solved, report `STATUS=ALREADY_SOLVED_IN_PRIOR_ART`.

## Step 1 — Full-Closure Mathematical Investigation
Work inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_1160/`.
- Compare $g(n)$ for composite $n = 2^a \cdot m \le 2^k$ (especially $n = 3 \cdot 2^{k-2}$, $n = 5 \cdot 2^{k-3}$, $n = 7 \cdot 2^{k-3}$, $n = 9 \cdot 2^{k-4}$, $n = 15 \cdot 2^{k-4}$, $n = 3^b$!) against $g(2^k)$ via explicit automorphism/extension counts and exact SmallGroups / $p$-group enumeration bounds — can a small-to-medium $k$ provide a counterexample $g(n) > g(2^k)$ (DISPROVED), OR can Pyber + Higman–Sims explicit constants prove $g(n) \le g(2^k)$ for all $n \ge N_0$ leaving a finite checkable range (PROVED)?
- Wrap every compiled helper with `timeout -k 5 <seconds>` and guarantee ZERO child processes survive exit.

## Step 2 — Rigorous Verification Standard
- Write `REPORT.md`, two independent zero-shared-code exact-integer verification oracles (`0` floats in core, `0` bare `assert`s, `>= 25` negative controls, `3/3` R4 parity, `PYCACHE=0`), and Lean 4 formalization where feasible.

## Step 3 — Compact Receipt (<= 20 Lines)
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/full_solve_1160_receipt.txt` with exact fields `PROBLEM=#1160`, `STATUS`, `CLOSURE_TYPE`, `PRIOR_ART_CHECK`, `EXACT_RESULT`, `WITNESS_OR_PROOF_PATH=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_1160/REPORT.md`, `INDEPENDENT_ORACLE`, `NEGATIVE_CONTROLS`, `LEAN4_STATUS`, `R4_PARITY`, `CORE_FLOATS=0`, `BARE_ASSERTS=0`, `PYCACHE=0`, `HONEST_CONFIDENCE`, `KNOWN_GAPS_OR_CAVEATS`.
