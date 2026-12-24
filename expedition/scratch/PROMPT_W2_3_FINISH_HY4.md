# Continuation W2-3 (Fast Finish): Erdős #361 Past d=1/2 Wall + Q3 + 1337isnot1337 Diff

Work inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_erdos361_qwen/`.
The prior run ALREADY wrote a 43 KB exact solver at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_erdos361_qwen/verify_erdos361_wall.py` before timing out!

## Focused Tasks (Do NOT re-read all of raw_paper.txt — jump straight to running & finishing!)
1. Inspect & run `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_erdos361_qwen/verify_erdos361_wall.py` under `python3 -I -B` (check runtime, ensure 0 bare `assert`s, fix any bug or timeout, and run full 3x R4 parity: `-I -B`, `-I -O -B`, `-I -B -W error`, zero `__pycache__`).
2. Extract and verify the exact mathematical verdict on all 3 goals from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/PROMPT_W2_ERDOS361_QWEN.md`:
   - **(a) $V_G(\nu; d)$ for $d \in (1/2, 1)$:** Does $(d - 1/2) + B_G(\nu; 1-d)$ hold across all tested $(G, \nu, d)$, OR does an exact finite-group witness beat it (revealing a new 4th extremal family)? State and prove the exact theorem (or counterexample + new construction) cleanly!
   - **(b) Question `Q3` ($F_{1/2}(n) = \lceil n/6 \rceil + 1$ for even $n \ge 32$):** Report the exact finite range verified and the exact structural obstruction/barrier for removing the tower-type $o(n)$ term.
   - **(c) `1337isnot1337/solved-conjectures` (`erdos-361-critical`) & `erdosproblems.com/361` diff:** Inspect `1337isnot1337/solved-conjectures` `erdos-361-critical` via read-only `gh api` (if not already checked in `verify_erdos361_wall.py`) and confirm the exact `n/3` vs `n/6` upstream discrepancy with an explicit small-$n$ witness.
3. Write:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_erdos361_qwen/REPORT.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_erdos361_qwen/FINDINGS.md` (**strictly <=35 lines**: headline theorem/counterexample for $d > 1/2$, Q3 exact results, `1337isnot1337` diff verdict, 3x R4 parity receipt, and next `math0` PR recommendation).

Do NOT push to GitHub or open PRs. Keep Python clean (`python3 -I -B`, zero `__pycache__`).
