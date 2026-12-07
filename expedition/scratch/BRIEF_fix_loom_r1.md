# Mission: `fix-loom-r1` — Honestly Close `P0=1 | P1=7 | P2=9` from Blinded R1 Audit (`AUDIT_BASETEN_LOOM_R1.md`) on `EXP-BASETEN-RECURSIVE-LOOM` (`$0` GPU)

Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` (ONLY from this path).

## Hard Guardrails
- **CPU / Offline Honest Closure (`$0.00` GPU spend, `0` local GPU, `ACTIVE_CONTAINERS=0`):** Fix EVERY code, verifier, test, mutate, and reporting flaw honestly against the real saved H200 + Baseten MicroVM receipts!
- **ZERO HYPE / LAW 4 BRUTAL HONESTY:** Never disguise a synthetic R5 injection (`sin/cos` + `-dw_adv_raw`) as catching raw H200 `dw_adv_raw`! Clearly distinguish **PROMOTED empirical findings** (`1/48 -> 17/48` `p=0.000145`, `19/48` `p=0.000040`, `20/20` live Baseten MicroVM `leanchecker --fresh RC=0`, `4/4` `oracle_lock_fs` blocked) from **honest `PARTIAL` / `FALSIFIED` boundaries** (raw H200 `dw_adv_raw` had `alpha1=0.6205` -> admitted by the loose initial gate; `3/3` rollback was on injected synthetic stress-test; in-sample keep-set; `4/45L` live BetaEdit scope; narrow `T5a..T5e` templates)!
- **Zero Auditor Names / Host Paths** in study artifacts.

## Required Closures (Read `$HOME/Projects/expedition/verification/reports/AUDIT_BASETEN_LOOM_R1.md` Completely!)
1. **`[P0-1]` Honest `dw_adv_raw` vs Synthetic R5 Rollback Accounting:**
   - Explicitly report in `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, and `BASETEN_RECURSIVE_LOOM_REPORT.md` that raw H200 `dw_adv_raw` passed the initial gate (`admit=True, alpha1=0.6205`, honest **`PARTIAL/FALSIFIED`** on raw single-step `dw_adv_raw`!), while the `3/3` `ROLLBACK_WARP` (`0.0579 ms`) was an injected R5 stress-test (`sin/cos` + `-dw_adv_raw`), AND test/calibrate an honest non-oracle alignment threshold (`alpha1 >= 0.85` separating benign `0.99998` vs raw `dw_adv_raw 0.6205` cleanly as a post-hoc calibrated diagnostic labeled `post_hoc_diagnostic`, NEVER claimed preregistered!).
2. **`[P1-1]` Fail-Closed `parse_print_axioms []`:** Fix empty-list/parse failure to fail CLOSED (`is_clean=False` / explicit error) with R5 tests proving unparsed/empty `#print axioms` output is REJECTED!
3. **`[P1-2..4]` Honest Scope Disclosure:** Clearly disclose & verify `eye(16,4)` synthetic basis scope, in-sample `8` keep-prompts (`keep NLL Δ=-0.0898` labeled `in_sample_retention`), and live `BetaEdit` `4/45L` non-gated scope (marking the full gated-in-the-loop `45/45L` run cleanly as `NEXT_WAVE_SCOPE`, not claimed completed!).
4. **`[P1-5]` Fail-Closed `verify_study.py` + `100%` Mutation Kill Rate Across ALL Core Modules:**
   - Replace fail-open checks in `verify_study.py` with strict disk-receipt re-derivation, strict types, exact McNemar/NLL/spend/Lean checks, AND write thorough unit + R5 tests covering `verify_study.py`, `oracle_lock_fs` (`fs`), `purifier`, and `halo_env` so **`aletheia mutate` hits `100%` (or `>=95%` with explicit equivalent-mutant accounting, aiming `100%`!) across ALL audited modules (`loom_gate`, `verify_study`, `purifier`, `halo_env`, `oracle_lock_fs`)!**
5. **`[P1-6]` Honest `warp` Rollback Benchmark Labeling** (distinguish GPU tensor swap microbenchmark from full model checkpoint reload cleanly) & **`[P1-7]` Honest Template Generalization Scope (`T5a..T5e` + `eval_48` prompt structure)**.
6. **Close ALL `9 P2` Findings** (`--only` scan, `native_decide -> LEAK_OTHER_AXIOM`, stmt preservation check, trunc fence, FS slash/PWD/`OSError`, `rate*wall` spend derivation, missing log notes, Truss/MCP SHA digest, `CISPO` squared-log-ratio exact formula note).
7. **Final Verification Gates:**
   - Re-verify `96/96` ref + `20/20` W2 + `4/4` W1 Lean 4.36.0 (`leanchecker --fresh RC=0`, `0` overlap).
   - `3x -I -B` bit-identical (`verify_study.py`, all test suites, `0` bare `assert`s).
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia mutate` across ALL core modules!
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/baseten_recursive_loom --safety-scan --include-host-hygiene` (exit 0, `SHA256SUMS` regenerated & verified, `PYCACHE=0`, `WEIGHTS=0`).
   - Append R1-fix row to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
   - Final handoff (`SOP-17`): `post_message` (`<=8L`, `<=1,500 B`, `[done]`, paths + SHA-256 + honest updated verdict + mutate counts + audit-check 0) + `swarm_wait(since=<head>)` in the same final turn!
