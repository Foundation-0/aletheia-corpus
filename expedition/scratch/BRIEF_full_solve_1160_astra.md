# Pure-Mathematics Adversarial Audit & Independent Closure: Erdős Problem #1160 (Astra Ultra)

## Objective
Follow up on **Erdős Problem #1160** ($g(n) \le g(2^k)$ for all $n \le 2^k$, where $g(n)$ counts groups of order $n$ up to isomorphism) after the prior Devin Fusion run (`full_solve_1160/`).

## Step 0 — Absorb Prior Investigation & Prior-Art Claim
Read the prior working directory and receipt first:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/full_solve_1160_receipt.txt`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_1160/REPORT.md` (and any saved copies of Heugh v5 `Zenodo 10.5281/zenodo.24912759` and the two eventual arXiv papers inside `full_solve_1160/`).
The prior run found an **unreviewed** all-orders affirmative proof claim by Heugh v5 (`Zenodo 10.5281/zenodo.24912759`), plus two eventual arXiv results, and independently proved/verified all odd $n$, all dyadic $n$, and all $n \le 2^k$ for $k \le 12$ ($g(3072) \le 21{,}905{,}225{,}344{,}632{,}268{,}945 < 1{,}057{,}757{,}010{,}876{,}089{,}922{,}270 \le g(4096)$), leaving even mixed orders beyond $k=12$ uncovered independently.

## Step 1 — Adversarial Audit + Independent Closure of the Remaining Regime
Work inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_1160_astra/`.
Do TWO concrete, high-value things (honest Law 4 accounting — never claim priority over valid prior art!):
1. **Line-by-Line Adversarial Audit of Heugh v5 (`Zenodo 10.5281/zenodo.24912759`):**
   - Check every structural inequality, Sims / Pyber / BNV / Higman–Sims constant, Hall–Senior / Sylow reduction, and finite case-check boundary in Heugh v5!
   - Is Heugh v5's all-orders proof **mathematically complete and gap-free**, OR does it contain a real gap, missing case, or misquoted constant (especially in the intermediate even-mixed-order regime $12 < k < k_{\text{asymptotic}}$)?
2. **Independent Proof / Strengthening on Even Mixed Orders ($k > 12$):**
   - Independently establish the sharpest **self-contained, exact-rational/integer verified** bound bridging $k=12$ up to the asymptotic threshold (closing even mixed orders $n = 2^a m \le 2^k$ with $m > 1$ odd, $k > 12$), OR if Heugh v5 has a genuine gap, repair/close that exact gap cleanly and document the exact line of Heugh v5 where the gap occurred!
   - If Heugh v5 is completely sound, explicitly mark `STATUS=PRIOR_ART_VERIFIED_AND_HARDENED` (or `ALREADY_SOLVED_IN_PRIOR_ART`) and document your independent audit + any new Lean 4 formalizations or sharper explicit bounds! If Heugh v5 has a fatal unfixable error and you construct an independent complete proof, mark `STATUS=FULL_SOLVE_PROVED` and document the prior-art flaw rigorously!
- Wrap every compiled helper with `timeout -k 5 <seconds>` and guarantee ZERO child processes survive exit.

## Step 2 — Rigorous Verification Standard
- Write `REPORT.md`, two independent zero-shared-code exact-integer/rational verification oracles (`0` floats in core, `0` bare `assert`s, `>= 25` negative controls, `3/3` R4 parity, `PYCACHE=0`), and Lean 4 formalization (`0 sorry`, `leanchecker --fresh` RC=0) for all new proved lemmas/theorems.

## Step 3 — Compact Receipt (<= 20 Lines)
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/full_solve_1160_astra_receipt.txt` with exact fields `PROBLEM=#1160`, `PRIOR_MODEL_DIR=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_1160`, `STATUS`, `CLOSURE_TYPE`, `PRIOR_ART_CHECK`, `EXACT_RESULT`, `WITNESS_OR_PROOF_PATH=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_1160_astra/REPORT.md`, `INDEPENDENT_ORACLE`, `NEGATIVE_CONTROLS`, `LEAN4_STATUS`, `R4_PARITY`, `CORE_FLOATS=0`, `BARE_ASSERTS=0`, `PYCACHE=0`, `HONEST_CONFIDENCE`, `KNOWN_GAPS_OR_CAVEATS`.
