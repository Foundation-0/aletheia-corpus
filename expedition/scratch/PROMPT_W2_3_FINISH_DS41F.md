# Task: Finish W2-3 Erdős #361 Past-d=1/2 Wall Audit & Write `FINDINGS.md` + `REPORT.md`

Previous workers (`opencode-go/glm-5.3` + `hermes/tencent/hy4`) already authored and partially debugged `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_erdos361_qwen/verify_erdos361_wall.py` (43 KB), with the latest error captured in `run_stderr.txt`.

## Steps (Fast, Focused, Complete!)
1. Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_erdos361_qwen/run_stderr.txt` and `verify_erdos361_wall.py`. Fix any remaining bug(s) in `verify_erdos361_wall.py` WITHOUT weakening any mathematical assertion or check (keep exact `int`/`fractions.Fraction` arithmetic, zero bare `assert`s, zero `__pycache__`).
2. Run 3x R4 parity checks on `verify_erdos361_wall.py`:
   - `python3 -I -B verify_erdos361_wall.py > run1.out`
   - `python3 -I -O -B verify_erdos361_wall.py > run2.out`
   - `python3 -I -B -W error verify_erdos361_wall.py > run3.out`
   Verify all three exit `0`, produce byte-identical SHA-256 outputs, and leave zero `__pycache__`.
3. Also briefly check `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_2612_28414/FINDINGS.md` (for context on `arXiv:2612.28414v1`, `Q3`, `erdosproblems.com/361` typo, and `1337isnot1337/solved-conjectures` `erdos-361-critical`).
4. Write both deliverables in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_erdos361_qwen/`:
   - `FINDINGS.md` (**STRICTLY `<=35` lines**):
     * Exact verdict on the $d > 1/2$ wall for $V_G(\nu;d)$ vs $B_G(\nu;d)$ (involution window $(1-d, d)$, where $V_G$ fails or splits past $d=1/2$, exact rational values & counterexamples).
     * Exact verdict on `Q3` ($F_{1/2}(n) = \lceil n/6 \rceil + 1$ for even $n \ge 32$ — small-$n$ exact DP/ILP values & crossover witnesses).
     * Diff vs `1337isnot1337/solved-conjectures` (`erdos-361-critical`) and concrete witness for the `erdosproblems.com/361` $n/3$ vs $n/6+o(n)$ statement discrepancy.
     * Exact 3x R4 parity receipt (SHA-256, check counts, 0 `__pycache__`, 0 bare asserts).
   - `REPORT.md`: full structured report with tables, exact formulas, SOP-27 Why-Peel bedrock, and staged upstream/org PR candidates (DO NOT push or open any PRs).
