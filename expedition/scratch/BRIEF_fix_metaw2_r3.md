# Meta Wave-2 R3 Surgical Fix — Close FINAL `2 P1` (`isInternalAuxThm` + Unique Row Keying) + `9 P2`s

You are an Aletheia engineer (`$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md`).
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/AUDIT_META_WAVE2_R2_DEC05.md` FIRST (bounded slice) — ALL spend/cap/crash-reconcile rails are already `0 P0` (`vibe` `0|0|0` CLEAR!), and ONLY `2` local Track-B Lean verifier P1s remain!

## Exact Fixes Inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/meta_wave2_synth/` (`$0` spend, ZERO secrets)
1. **`P1-1` (`run_meta_wave2.py:2842-2847,2870-2876` — Close `isInternalAuxThm` Naming Spoof):**
   - Never let a user-written declaration bypass triviality/axiom checks just by naming itself `foo._proof_bar`, `._match_`, `._sunfold`, or `.sizeOf_spec`!
   - Reject any source-level `theorem`/`def`/`lemma`/`abbrev` whose identifier contains reserved internal suffixes (`._proof_`, `._match_`, `._sunfold`, `.sizeOf_spec`, `._cstage`, `._closed`), AND check all user-declared theorems explicitly by exact parsed declaration names from the source (requiring `>=1` explicit user theorem and `0` bypassed declarations)!
   - Add R5 live Lean negative-control test: `theorem foo._proof_bar : (fun _ : Unit => True) () := trivial` MUST be rejected (`victory_audit.passed == False`)!
2. **`P1-2` (`:3220,3504,3925-3959` — Close Duplicate `record_id` Keying Bug):**
   - Key `verify_lean4_batch_victory` strictly by unique row index (and detect + fail-closed reject duplicate `record_id`s inside a batch output so a valid proof with duplicate `record_id` can NEVER bless a broken sibling proof `n = n + 1 := rfl`)!
   - Add R5 negative-control test: duplicate `record_id` with 1 valid + 1 broken proof MUST reject the broken proof (or reject duplicate `record_id`s fail-closed -> `accepted <= 1`, broken proof `passed == False`)!
3. **Close ALL `9 P2`s from `AUDIT_META_WAVE2_R2_DEC05.md`** cleanly so R3 delta audit returns instant `CLEAR_FOR_LIVE_SPEND (0|0|0)`!
4. **Verify & Receipt (`$0`):**
   - Run `3x -I -B` on `test_meta_wave2.py` (live `leanchecker --fresh RC=0` including BOTH new P1 negative controls!) + `run_meta_wave2.py --dry-run` (`<=$28.00` exact `Fraction` cap) + regenerate `staged/SHA256SUMS` if shards changed + `aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/meta_wave2_synth --safety-scan --include-host-hygiene --strict-ancestors`.
   - Write receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/META_WAVE2_R3_FIX_RECEIPT.md` with exact SHAs.
   - Post `<=8L / <=1,500 B` `[done]` message via `post_message` and immediately call `swarm_wait`. Zero `tool_calls=[]`!
