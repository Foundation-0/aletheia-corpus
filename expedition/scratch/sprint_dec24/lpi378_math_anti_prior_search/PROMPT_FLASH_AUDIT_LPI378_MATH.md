# Independent Cross-Family Adversarial Audit — Blind-Chart Carry-Free Rectangles & Transfer Obstructions

You are an independent cross-family mathematical & formal-verification auditor.
Audit the sealed deliverable directory:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi378_math_anti_prior_search/deliverable/`

## Verification Checklist (Execute Directly — Zero Trust of Prior Claims)
1. **Integrity & Checksums:**
   - Run `sha256sum -c SHA256SUMS` inside `deliverable/` and report exact pass/fail count.
2. **Code Hygiene & 3-Mode Python Parity:**
   - Scan `verify_exact_oracle.py` and `run_all.py` (and any scripts in `src/`) for bare `assert` statements (must be 0; flag any bare assert as a `BLOCKER`).
   - Run `verify_exact_oracle.py` under all three interpreter modes:
     - `python3 -I -B`
     - `python3 -I -O -B`
     - `python3 -I -B -W error`
     confirming exit 0 and byte-identical JSON output.
3. **Lean 4 Fresh Kernel Replay (`lean/AntiPriorChartObstruction.lean`):**
   - Inspect `lean/AntiPriorChartObstruction.lean` for `sorry`, `axiom`, `admit`, `native_decide`, `unsafe`, `implemented_by`, or vacuous theorems.
   - Count named `theorem` declarations (claimed: 56).
   - Run fresh Lean build + `$HOME/.local/bin/leanchecker --fresh` (clean any `.lake/` cache added during audit before finishing so `SHA256SUMS` stays intact!) and confirm standard axioms only.
4. **Independent Zero-Shared-Code Math Spot-Check (in `/tmp`, delete before exit):**
   - Write a short standalone Python script using pure `int` arithmetic (zero shared code) to independently verify for small cutoffs $N \in [4, 34]$:
     - Corner-deficit identity $2 F_n - F_{a+1} F_{b+1} = F_{a-2} F_{b-2}$ for all $a,b \ge 2, a+b=n+1$ up to $n=25$.
     - Brute-force exact maximum carry-free Zeckendorf rectangle area $\max |A||B|$ ($|A|,|B| \ge 2$) and exact count of ordered inclusion-maximal carry-free rectangles for $N \in \{4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15\}$ — verify BOTH equal $2 F_n$ for $F_{n+1} < N \le F_{n+2}$!
     - Verify the count of tied ordered peaks formula $2 + 2\mathbf{1}\{N \ge F_{n+2} - (2 - (n \bmod 2))\}$ for $n=4, 5$ ($N \in [6, 21]$).
     - Verify binary vs Zeckendorf peak area & maximal-rectangle count at $N=16$ and $N=32$ (Zeckendorf peak area 26 with 2 peaks; binary peak area 32 with 30 peaks).
     - Verify the Beatty-floor counterexample $1+3=4$ giving $1+4 \ne 6$, and the root 3 of $x^2 - x - 1 \equiv 0 \pmod 5$ failing to lift mod 25.
5. **Law-4 Honesty & `apros` Hygiene Scan:**
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on `README.md`, `FINDINGS.md`, and `WHY_PEEL_AND_THEOREMS.md`.
   - Grep the entire `deliverable/` tree for `/home/`, `shahid`, `LPI-`, `SOP-`, `Track S`, `CS-`, `EXP-Q`, `Why-Peel`, or em-dashes (`\u2014`). Note any filename or prose items (`WHY_PEEL_AND_THEOREMS.md` title/codename!) to clean before shipping to `Foundation-0/math0`.

## Output
Write your concise, evidence-backed verdict to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi378_math_anti_prior_search/AUDIT_FLASH_VERDICT.md`
with top-line verdict (`PASS`, `PASS_WITH_MINOR_FIXES`, or `FAIL`), exact check table, independent spot-check table, and exact pre-ship fixes if any.
