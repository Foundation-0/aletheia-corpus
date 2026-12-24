# Task: Fast Finish W2-3 Erdős #361 (`vibe/mistral-5-0-flash`)

**ROOT CAUSE OF PRIOR TIMEOUTS ALREADY DIAGNOSED:**
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_erdos361_qwen/verify_erdos361_wall.py` (43 KB) has an exact branch-and-bound search for `Q3` ($F_{1/2}(n)$) that scales cleanly up to `n=96` (9.6s, uncapped) and `n=112` (51s, uncapped), then hits `30,000,000 nodes CAPPED` at `n>=114` (taking ~12s per even `n`, causing timeouts on 3x R4 parity!).

## Fast Steps (Finish in <3 minutes!)
1. Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_erdos361_qwen/verify_erdos361_wall.py`.
2. Lower the Q3 branch-and-bound maximum `n` to `96` (so EVERY `n` in `[2..96]` is 100% **exact and uncapped** and each run completes in ~12 seconds — zero `CAPPED` rows, zero weakened checks! Note the already-completed exact uncapped `n=98..112` values from `run_stderr.txt` in `REPORT.md`). Also fix any remaining bug if one appears after the Q3 section, keeping zero bare `assert`s and exact `int`/`fractions.Fraction` arithmetic.
3. Run 3x R4 parity:
   - `python3 -I -B verify_erdos361_wall.py > run1.out`
   - `python3 -I -O -B verify_erdos361_wall.py > run2.out`
   - `python3 -I -B -W error verify_erdos361_wall.py > run3.out`
   Confirm all 3 exit `0`, have byte-identical SHA-256, and leave zero `__pycache__`.
4. Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_2612_28414/FINDINGS.md` for paper context, then write both deliverables in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_erdos361_qwen/`:
   - `FINDINGS.md` (**STRICTLY `<=35` lines**):
     * Exact verdict on the $d > 1/2$ wall for $V_G(\nu;d)$ vs $B_G(\nu;d)$ (involution window $(1-d, d)$ width $2d-1$, exact witness/formula where $V_G$ breaks past $d=1/2$).
     * Exact verdict on `Q3`: $F_{1/2}(n) = \lceil n/6\rceil + 1$ verified **100% exact & uncapped** for ALL even $32 \le n \le 96$ in `verify_erdos361_wall.py` (plus `98..112` exact uncapped in `run_stderr.txt`; exceptions at $n \le 30$ listed).
     * Exact diff vs `1337isnot1337/solved-conjectures` (`erdos-361-critical`) and concrete witness for `erdosproblems.com/361` $n/3$ vs $n/6+o(n)$ discrepancy.
     * 3x R4 parity SHA-256 + check counts + SHA-256 of `REPORT.md`.
   - `REPORT.md`: full structured report with tables, exact formulas, SOP-27 Why-Peel bedrock, and staged PR candidates (DO NOT push or open any PRs).
