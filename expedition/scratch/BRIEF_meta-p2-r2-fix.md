# Brief: meta-p2-r2-fix

Role: Surgical R2 fix engineer closing `3/3 P1 + 9/9 P2` from `AUDIT_META_WAVE2_P2_R1_DEC05.md` on Meta Wave-2 Phase-2 (`run_meta_wave2.py @ 2910390a`, `test_meta_wave2.py @ 559968dc`, `$0.00` live spend — local code + tests ONLY!).

## Context
- Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md`.
- Read `$HOME/Projects/expedition/verification/reports/AUDIT_META_WAVE2_P2_R1_DEC05.md` (`sha256:006ab87d...`) for every exact line number and P1/P2 finding.

## Exact Fixes Required
1. **P1-1 (CRITICAL):** Wire Phase-1 `verified_outputs` dedup AND mandatory canary-pass receipt check directly into `execute_live_batches` / `main()` default `--phase2 --mode batch` path so live Phase-2 CANNOT launch without verified dedup AND a passing 3-family canary receipt!
2. **P1-2 (CRITICAL):** On exhausted `5xx` retries (`500`/`502`/`503`/`504`), write an explicit fail-closed tombstone record with conservative spend accounting (NEVER raise `Wave2Error` releasing `$0` without tombstoning and risking duplicate re-dispatch/overbill on resume!). Add unit tests reproducing the exact `504` re-dispatch vector!
3. **P1-3:** Correct `META_WAVE2_PHASE2_PREP_RECEIPT.md:44` so it accurately reports Phase-1 `wonder` (`medium@6144`) and `spark` (`low@4096`/`medium@6144`) rather than overstating `low@6144`, AND enforce the 3-family (`ember` + `spark` + `wonder`) canary gate in `main()` before live `--phase2` execution!
4. **P2-1..9:** Close all 9 non-blocking P2 items per `AUDIT_META_WAVE2_P2_R1_DEC05.md` cleanly.
5. **Full Verification (`$0.00` live spend! NEVER read/log `chabi/meta.txt`!):**
   - Extend `test_meta_wave2.py` with non-vacuous regression tests for `P1-1`, `P1-2` (`504` tombstone + no re-dispatch), and `P1-3` (3-family canary gate enforcement!).
   - Run `5/5` bit-exact matrix (`3x -I -B`, `-I -O -B`, `-I -B -W error`, `0 B` stderr) with live `leanchecker --fresh`!
   - Confirm `staged_phase2/SHA256SUMS` `17/17 OK` & Phase-1 `staged/` `14/14` untouched, `audit-check --safety-scan --include-host-hygiene PASS`, `PYCACHE=0`.
6. Write concise R2 closure receipt to `$HOME/Projects/expedition/scratch/META_WAVE2_P2_R2_CLOSURE_RECEIPT.md`.

## Constraints
- **ZERO live API calls (`$0.00` spend)!** NEVER touch/print `chabi/meta.txt`!
- Final turn: `post_message` (`<=8L / <=1,500 B` `[done]` with file SHA-256s, `3/3 P1 + 9/9 P2` status, test counts, receipt path + SHA-256) + `swarm_wait`.
