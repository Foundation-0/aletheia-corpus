You are conducting a BLINDED independent mathematical, symbolic, and formal verification audit of a theorem wave located at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_cm_asd/`.

STRICT RULES:
- Treat every claim skeptically; verify symbolically, numerically, and against exact Lean 4 (`v4.36.0`) and Python outputs.
- Do NOT mention any AI model, vendor, CLI, or agent names in the audit report.
- Do NOT write bytecode (`PYTHONDONTWRITEBYTECODE=1`; use `python3 -I -B`).
- Do NOT modify any files inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_cm_asd/`.
- Keep shell commands fast and bounded; do NOT re-run slow multi-minute brute-force grids.

CONTEXT:
An independent probe script `/var/tmp/qwen_cm_asd_probe.py` (`16.3 KB`) was already prepared in `/var/tmp/`.
1. Run `PYTHONDONTWRITEBYTECODE=1 python3 -I -B /var/tmp/qwen_cm_asd_probe.py` and capture its exact results (if `/var/tmp/qwen_cm_asd_probe.py` has any bug or takes >60s, inspect it and run targeted fast exact checks instead).
2. Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_cm_asd/FINDINGS.md`, `CmAsdCore.lean`, and `lean.log` / `replay.log` (in slices `<= 450` lines) to verify:
   - Exact mathematical proof soundness of:
     (a) All-$r$ genus-1 CM modular ASD congruence for $s \in \{3, 4\}$: $\Delta_r - p a_p(E_s)\Delta_{r-1} + p^3 \Delta_{r-2} \equiv 0 \pmod{p^{2r-1}}$ for all $m \in \mathbb{Z}$, $n \ge 1$, $p \ge 5$ prime, $r \ge 2$ ($\Delta_0=0$), and sharpness at $p=m=13, n=5$ (orders `3,5,7,9`).
     (b) $s=6$ split Jacobian quadratic equal-trace congruence and Euler-product congruence mod $p^{2r-2}$ for $r \ge 4$, sharp at $p=7, s=6, m=-1, n=1, r=4$ (order `6`, no common quadratic trace at $p=7$).
     (c) Exact $p=5$ $\mathbb{Q}_5$-locus theorem (for all $c \in \mathbb{Q}_5$, all $s, R \ge 1$, centers $0$ and only for $s \le 2$ also $-4 \pmod{5^{R+2}}$).
   - Exact Lean 4 scope honesty: confirm `CmAsdCore.lean` has 0 `sorry`, 0 `axiom`, 0 warnings, passes `leanchecker --fresh`, and explicitly distinguish which statements are formally Lean-verified (`7 []` + `5 [propext]`) vs proved in prose + checked by exact Python/C++ replay (`2,090` cases).
   - Check for ANY hidden gaps, edge cases ($m=0$, $p \mid n$, $p \mid m$, inert primes like $p=5, s=3, m=n=1$ giving `[3,5,8,10]`, rational vs integer $c$, sign/indexing bugs, overclaims).
3. Write the complete blinded audit report to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/BLIND_AUDIT_CM_ASD_ALLR.md`
   Include:
   - Overall Verdict: `PASS`, `PASS_WITH_MINOR_NOTES`, or `FAIL`
   - Explicit checklist of BLOCKING issues (if any) and MINOR issues (if any)
   - Exact probe output summary & edge-case checks (including $m=0$, $p \mid n$, inert primes, $s=6$ sharpness, $p=5$ locus boundary)
   - Honest scope & novelty (`N0`/`N1`/`N2`) accounting and exact Lean vs prose boundary.

Finish cleanly within 6 minutes and print a compact 8-line summary at the end.
