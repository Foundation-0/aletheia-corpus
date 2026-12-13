# FINDINGS — VIBE-E11 Blinded Audit of `Moissanite-Labs/siliquant#165`
- **Commit:** `bfbb008b47bc21a1d61ff483719c6128ea1a4036` (`feat/sleep-consolidation-nanbeige43-part2`, 11 files)
- **Reviewer:** `vibe/mistral-large-4-0` (`--read-only --thinking low --timeout 360`, `rc=0`, `130.6s`, 11/11 files read)
- **Verdict:** **`PASS_WITH_NITS`** (`0` blockers)
- **CI Status:** `12/12 PASS` (`Verify Sleep-Consolidation`, `CodeQL` python/c-cpp/actions/summary, 3x `CI/cpu-parity-and-hygiene`, `hub-check`)
- **CodeQL Alert #6:** **`FIXED`** (`py/clear-text-logging-sensitive-data` on `64dd4a81` resolved in `bfbb008b`; `0` open alerts on PR/repo)
- **Local `check.sh` Parity:** `0` bare asserts, `8/8` `SHA256SUMS` OK, 3-mode `-I` parity byte-identical, `96/96` AST (`80` pos + `16` neg) & `54/54` tamper mutants killed (`0` survivors)
- **Math/Numbers:** Exact match on AM–GM bound (`0.8173 <= 1.001`), Gibbs (`<= 1.4219` vs `2.2969`), BF16 (`-42.41%`/`-68.93%`), 4b RTN (`-3.21%`), 3b RTN (`-34.90%`, `3.39x` PPL), `5.0x` `a_rel` shift, NVML (`3.50368 Wh`), spend (`$0.3724`/`$0.3733`)
- **Caveats/Honesty:** `null_unif_aggr` BF16 win (`0.69412` vs `0.94594`), `6/16->5/16` 4b prompt drop, 3b gap vs Part-1 (`2.33749` vs `1.6794`), and `P1c/P2a/P2b/P3` strictly `UNRUN` (`weights_sha256_after: null`) all honestly disclosed
- **Nits (non-blocking):**
  1. `verify_sleep_part2_receipts.py:1347` floor check is `>= 48` AST mutants vs advertised/actual `96/96`.
  2. `STUDY.md:31` "roughly 6x faster than full `eigh`" is not derivable from Part-2 receipts alone (hedged as approximate).
  3. Note: GPU runner script (`script_sha256 6b9b6300...`) is not in PR #165 (hash-only provenance, disclosed); minor unasserted `p0_log["global_max_abs"]` in `verify_log_crosscheck`.
- **Snapshot Cleanup:** `$HOME/.cache/aletheia-snaps/sq165_audit/` deleted & parent `rmdir`'d cleanly.
- **Full Report:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/VIBE_E11_SILIQUANT_165_DEC13.md`
