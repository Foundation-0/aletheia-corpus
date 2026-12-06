# Worker Brief: `w1-w4-p1-closer` (Surgical Closure of `SPRINT-P1-1` in `W1` & `W4R2-P1-1` in `W4`)

**Mission:** Close the two exact surgical P1s identified in `$HOME/Projects/expedition/verification/reports/AUDIT_ASTRA_W123_W4R2_DEC05.md` (`#6997`):

1. **`SPRINT-P1-1` (`studies/astra-ws-sprint/` + `$HOME/Projects/expedition/scratch/ASTRA_WEIGHT_SPACE_SPRINT_RECEIPT.md`):**
   - `SPRINT_RECEIPT.md:32` overstated `CSR.WellFormed` coverage while `WSCompilerCert.lean:1048-1050,1167-1228` assumed `c.WellFormed` without proving `csrFromRules_wellFormed` / `csrUpdate_wellFormed`.
   - **Best fix (Law 2 Steelman!):** Read the relevant `<=120L` slice of `WSCompilerCert.lean` around lines `1020-1250`, PROVE `csrFromRules_wellFormed` and `csrUpdate_wellFormed` in Pure-`Init` Lean `4.36.0` (literal `[]` axioms on `#print axioms`, `0` sorry/admit, `0` warnings, verified in isolated temp `lake build` + `$HOME/.local/bin/leanchecker --fresh RC=0`, zero `.lake/` left behind!), OR if any precondition is genuinely needed (e.g., sorted/bounded rule indices), prove the exact conditioned theorem AND state the exact precondition honestly in `STAGE1_REPORT.md`, `STAGE1_VERDICT.json`, and `ASTRA_WEIGHT_SPACE_SPRINT_RECEIPT.md`! Update theorem count & hashes everywhere consistently (`--check` MUST pass!).

2. **`W4R2-P1-1` (`studies/astra-ws-wave2/w4_cwc_siliquant/` + `$HOME/Projects/expedition/scratch/ASTRA_WS_WAVE2_RECEIPT.md`):**
   - `STAGE1_REPORT.md:25` and `ASTRA_WS_WAVE2_RECEIPT.md:24` falsely claim uniform/exact `d_E^2 = 8` instead of **minimum `d_E^2 = 8` (pairwise squared Euclidean distances in `{8, 16, 24}` for `d_H in {4, 8, 12}` — wait: verify the exact set of pairwise squared distances in `w4_cwc_siliquant` code/Lean first!)**.
   - Fix EVERY occurrence of that overstatement across `STAGE1_REPORT.md`, `STAGE1_VERDICT.json` (if present), and `ASTRA_WS_WAVE2_RECEIPT.md` so prose, JSON, and Lean `CWCSiliQuantCert.lean` match 100% verbatim!

## Verification Gates
- **NEVER run unbounded `grep -R`**.
- Re-run `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) on BOTH `W1` and `W4` (`--check`, unit tests, R5 tests -> `0 B` stderr, bit-exact JSON!).
- Re-run isolated `lake build` + live `#print axioms` + `$HOME/.local/bin/leanchecker --fresh` (`RC=0`) on `W1` (`WSCompilerCert.lean`, confirming `0` disallowed axioms and `0 .lake/` left in `studies/`).
- Run `$HOME/.local/bin/aletheia audit-check` (`--safety-scan --include-host-hygiene`) on both directories + updated receipts (`PASS`, `PYCACHE=0`, `0` `/home/` leaks).
- Save concise closure receipt to `$HOME/Projects/expedition/scratch/W1_W4_P1_CLOSURE_RECEIPT.md`.

### Final Turn Rule (`SOP-17`)
Post ONE concise `post_message` (`<= 8` lines, `<= 1,500 B`) with `[done]`, exact closure details for `SPRINT-P1-1` (new `W1` theorem count + `leanchecker --fresh RC=0`) and `W4R2-P1-1`, `3x -I` + `audit-check` status, updated SHA-256s, and receipt path, then call `swarm_wait(since=...)` in the SAME final turn.
