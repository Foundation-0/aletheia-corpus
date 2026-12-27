# Independent Cross-Family Adversarial Audit — OpenAI Dec-25 Papers 2 & 8 Open Seams

You are an independent cross-family mathematical & formal-verification auditor.
Audit the sealed deliverable directory:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_openai_math_dec25/paper2_paper8_open_seams_strike/deliverable/`

## Verification Checklist (Execute Directly — Zero Trust of Prior Claims)
1. **Integrity & Checksums:**
   - Run `sha256sum -c SHA256SUMS` inside `deliverable/` and report exact pass/fail count.
2. **3-Mode Python R4 Parity & Zero Bare Asserts:**
   - Check `verify_p2_p8_seams.py` and `extract.py` for bare `assert` statements (must be 0; flag any bare assert as a `BLOCKER`!).
   - Run `verify_p2_p8_seams.py` under all three interpreter modes:
     - `python3 -I -B`
     - `python3 -I -O -B`
     - `python3 -I -B -W error`
   - Verify exit code 0 and byte-identical output/receipt across all 3 modes.
3. **Lean 4 Fresh Kernel Replay & Axiom/Hygiene Audit:**
   - Inspect `Paper2Paper8Seams.lean` for `sorry`, `axiom`, `admit`, `native_decide`, `unsafe`, `implemented_by`, or vacuous theorems (`True`, unused hypotheses, constant witnesses).
   - Run `replay_lean.sh` (or direct `lean` + `$HOME/.local/bin/leanchecker --fresh` if installed) and confirm exact declarations + standard axioms only (`propext`, `Quot.sound`, `Classical.choice` or zero axioms).
4. **Mathematical & Law-4 Substance Audit:**
   - Read `FINDINGS.md`, `PAPER2_PAPER8_SEAMS_REPORT.md`, and `receipt.json`.
   - Independently spot-check with a small scratch script (in `/tmp`, delete before exit) or exact arithmetic:
     - P2 triangle correction: $T = \sum_\xi \operatorname{Re}\operatorname{tr}(C_\xi^* B_\xi A_\xi^*)$, sharp range $(-4\lambda abc, 0)$ for compact edges, separating guard $S=0$.
     - P8 lifting counts: verify independently that exactly 32 of 64 ordered unit pairs lift over $(\mathbb{Z}/4)[U]/U^2$ with 4 preimages each, and that for $N = 2^k$ ($k=2,3$) fixed-sign words, the normalized coboundary obstruction has $N-k-1$ independent bits and exactly $2N$ words lift (precisely affine Boolean exponents).
   - Check for overclaiming, Law-4 scope honesty, internal ID leaks (`Track S*`, `LPI-*`, `SOP-*`, `/home/`), or em-dashes (`\u2014`) in user-facing markdown (`README.md`, `FINDINGS.md`, `PAPER2_PAPER8_SEAMS_REPORT.md`). Note any `apros` cleanup needed before PR shipping.

## Output
Write your concise, evidence-backed verdict to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_openai_math_dec25/paper2_paper8_open_seams_strike/AUDIT_FLASH_VERDICT.md`

Include:
- Top-line verdict: `PASS`, `PASS_WITH_MINOR_FIXES`, or `FAIL`
- Exact check table (SHA256SUMS, bare asserts, 3-mode parity, Lean fresh replay, independent math spot-check, Law-4/hygiene)
- Exact blockers or minor fixes (if any) before shipping to `Foundation-0/math0`.
