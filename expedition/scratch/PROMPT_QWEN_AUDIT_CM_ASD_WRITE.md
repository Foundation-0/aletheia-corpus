You are finalizing a BLINDED independent mathematical, symbolic, and formal verification audit of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_cm_asd/` and writing the official report to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/BLIND_AUDIT_CM_ASD_ALLR.md`

IMPORTANT EFFICIENCY INSTRUCTION (DO NOT TIME OUT!):
- In your immediately preceding run (which timed out at 480s right as you finished verification), you ALREADY independently verified:
  1. `/var/tmp/qwen_cm_asd_checker.out` (`leanchecker --fresh CmAsdCore` -> `RC=0`, `0` sorry, `0` non-standard axioms).
  2. All 4 SHA-256 checksums (`deep.csv` `f049a843...`, `verify_asd.log` `58c40145...`, `verify_bridge.log` `3d4a3dbc...`, `verify_locus.log` `e80e9d71...`).
  3. Symbolic `PF = -4y` across modes `-2..2` through $t^{12}$ (`True`), $m=0$ center identity ($N=1..10$, `True`), `H_alpha(0) = -log(4^{p-1})/p` constant-term check (`14/3 ≡ 3 mod 5`), `s=6` equal-trace (`p=5,11,13`) and `s=6, p=7, m=-1` sharpness (`P2,P3,P4` orders `[3,5,6]`), and `CmAsdCore.lean` exact scope (e.g. `poisson` over `Nat` encoding $A^2+2y^2 = 4yA+1+y^4$ is the constant-mode numerator identity, not the full $PF=-4y$ formal-series bridge).
- **DO NOT re-run `leanchecker`, `lake build`, or slow grid scripts!**
- Spend at most 2–3 quick read calls on `FINDINGS.md` and `CmAsdCore.lean` (in `<= 450L` slices) + `/var/tmp/qwen_cm_asd_checker.out` to double-check exact theorem names, line anchors, and any subtle prose/Lean scope caveats or minor issues (including checking whether Theorem 1/2/3 prose proofs have ANY remaining logical gaps, unstated hypotheses, or notation ambiguities!).
- Then IMMEDIATELY write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/BLIND_AUDIT_CM_ASD_ALLR.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ext_qwen_audit_cm_asd_finish_receipt.txt` (compact `<= 12`-line receipt with Verdict, blocking/minor counts, and key findings).

STRICT BLINDING & HYGIENE:
- ZERO AI model, vendor, tier, CLI, or agent names in `BLIND_AUDIT_CM_ASD_ALLR.md`.
- ZERO host paths (`[REDACTED_SECRET:unix_home_path]`) in `BLIND_AUDIT_CM_ASD_ALLR.md` (use relative paths like `track1a_cm_asd/FINDINGS.md`).
- Include:
  1. Overall Verdict (`PASS`, `PASS_WITH_MINOR_NOTES`, or `FAIL`)
  2. Explicit BLOCKING list (if any) and MINOR / SCOPE NOTES list (including exact Lean `CmAsdCore.lean` vs. prose proof boundary — specifically noting `poisson`, `7 [] + 5 [propext]`, and what is NOT yet in Lean)
  3. Theorem-by-theorem symbolic & edge-case audit (`Theorem 1` all-$r$ $s\in\{3,4\}$, `Theorem 2` $s=6$ split Jacobian & Euler product, `Theorem 3` exact $p=5$ $\mathbb{Q}_5$-locus, plus $m=0$, $p\mid n$, inert primes)
  4. Honest Law-4 novelty & scope accounting (`N0`/`N1`/`N2`) and exact prerequisites before Paper v3 or Palomar submission.
