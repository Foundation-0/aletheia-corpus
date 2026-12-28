# Brief: OPUS56_PLAY2_OPEN_CONJECTURES (Play 2 Rank 4 — First-Formalization & Frontier Attack on Open Conjectures in Init-Only Lean 4.37.1)

You are executing a **pure-mathematics frontier strike** targeting freshly-opened, unformalized open conjectures from `google-deepmind/formal-conjectures` using **Init-only Lean 4.37.1** (`0 sorry`, `0` custom axioms, `0 Classical.choice`, `0 Mathlib`, `leanchecker --fresh RC=0`) and zero-shared-code exact-integer Python verification.

## Scope & Strict Purity Mandate
This task is **100% pure mathematics**: elementary number theory (divisor sums / factorial equations — Erdős #388), extremal set theory (Lubell bounds for forbidden subposets — `arXiv:2612.37543`), and Ramsey / hypergraph combinatorics (wild-matching Ramsey growth — `arXiv:2612.40025`).

## Workspace & Output Root
- Working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_open_conjectures/`
- Ship-ready deliverable directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_open_conjectures/deliverable/`
- Main report: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_open_conjectures/OPUS56_PLAY2_CONJECTURES_REPORT.md`
- **STRICT 3RD-PARTY RULE:** Do **NOT** open any PR or comment on `google-deepmind/formal-conjectures`! Read-only `gh issue view` / `gh api` ONLY. Stage our verified study for our own org repo (`Foundation-0/math0`) AND optionally note a held 3rd-party candidate file for future PI review.
- **LEAN POOL SERIALIZATION:** Another pure-math worker may also invoke Lean. Wrap every `lake build` and `leanchecker --fresh` call cleanly using `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --pool lean --exec -- <cmd>` (or serialize cleanly if `--pool lean` is supported — check `--help` first!) and limit compile parallelism (`-j2`) so host RAM stays healthy.

## Step 1: Read-Only Excavation of the Live Open Issues (NO Guessing!)
Inspect the exact live problem statements via `gh issue view` (read-only):
1. `gh issue view 12719 -R google-deepmind/formal-conjectures` (Erdős #388)
2. `gh issue view 12704 -R google-deepmind/formal-conjectures` and `12705` (Sharp Lubell bound for a forbidden triple, `arXiv:2612.37543`)
3. `gh issue view 12714 -R google-deepmind/formal-conjectures` and `12715` (Wild-matching Ramsey growth, `arXiv:2612.40025`)
4. Also check `gh pr list -R google-deepmind/formal-conjectures --search "388 OR 37543 OR 40025" --state all --limit 15` to verify NONE of them already has a merged solution or complete formalization!

## Step 2: Select the Highest-+EV Open Target & Push Genuine New Mathematics!
Do **NOT** just write an empty conjecture signature with `sorry`! Choose the sharpest target (ideally **BOTH** Erdős #388 AND one of Sharp Lubell `2612.37543` / Wild-Matching Ramsey `2612.40025`, OR go maximally deep on the #1 target where genuine new mathematical progress is possible!):
1. **Exact First-Formalization (Init-Only Lean 4.37.1):** Formalize the exact open mathematical definitions and conjecture statements cleanly with ZERO ambiguity, ZERO Mathlib, ZERO `Classical.choice`, ZERO `sorry`! (Of course an open conjecture itself is stated as a `def Conjecture : Prop := ...`, NOT postulated as an axiom or `sorry`!)
2. **Push Genuine New Structural Progress (Proof / Sharp Bound / Exhaustive Finite Obstruction / Counterexample Search):**
   - For **Erdős #388** (consecutive factorial / divisor-sum / product equation — verify exact live statement from `#12719`!):
     - Prove **general unconditional algebraic obstructions** (e.g., $p$-adic valuation / Legendre valuation bounds, prime-gap / Bertrand / modular obstructions eliminating infinite parametric subfamilies!) in Init-only Lean 4.37.1!
     - Run an exact-integer Python search over large finite ranges to check for unknown solutions or counterexamples, AND certify exact finite-range non-existence / complete solution censuses directly in Init-only Lean 4.37.1!
   - For **Sharp Lubell Bound (`arXiv:2612.37543`)** or **Wild-Matching Ramsey (`arXiv:2612.40025`)**:
     - Prove the exact base cases, exact extremal lower-bound witness families (achieving the sharp constant!), exact finite-`n` exactness certificates, and general structural reduction lemmas (e.g., LYM/chain-partition inequalities, exact forbidden-subposet density inequalities, or counterexample discovery if any sharp constant fails at small `n`!) in Init-only Lean 4.37.1!
   - **Adversarial False-Claim Negations:** Prove explicit negations of natural over-strong / shifted variants (`n` too small, constant tightened by $\epsilon$, dropped hypothesis) so zero vacuity is mathematically certified!

## Step 3: Mandatory Verification & Ship-Ready Packaging
1. **Lean 4.37.1 Full Fresh Verification:**
   - `lake build` -> `RC=0`
   - `$HOME/.local/bin/leanchecker --fresh` on ALL modules -> `RC=0`
   - `#print axioms` audit saved in `deliverable/axiom_audit.txt`: ZERO `sorryAx`, ZERO `Classical.choice`, ZERO custom axioms!
2. **Independent Exact-Integer Python Cross-Oracle + Tamper Suite (R4 Parity):**
   - Passing 100% under `python3 -I -B`, `-I -O -B`, `-I -B -W error` (0 bare `assert`s in library code, 0 `__pycache__`).
3. **Public Prose Gate (`apros 0/0`):**
   - Write `deliverable/README.md` and `PR_BODY.md` (for `Foundation-0/math0`, strictly honest about what is proved unconditionally vs what remains open in the conjecture, ZERO internal IDs, ZERO em dashes, ZERO `[REDACTED_SECRET:unix_home_path]` paths) passing `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict` with `0` errors and `0` warnings!
4. **Manifest:** `deliverable/SHA256SUMS` covering every file in `deliverable/` (`sha256sum -c SHA256SUMS` 100% OK).

Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_open_conjectures/OPUS56_PLAY2_CONJECTURES_REPORT.md` with exact live issue numbers verified, exact theorem counts, exact new mathematical results / obstructions / counterexamples found, `leanchecker --fresh` receipt, and recommended `Foundation-0/math0` study path.
