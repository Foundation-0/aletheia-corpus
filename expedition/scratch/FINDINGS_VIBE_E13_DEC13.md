# FINDINGS — VIBE-E13 Blinded Audit of `Moissanite-Labs/siliquant#168`

- **Verdict:** `PASS WITH NITS` (0 blockers; blinded `vibe/mistral-large-4-0` returned `PASS WITH NITS` in 105.4s, 28 `read_file` calls, 0 bash).
- **Commit:** `52c913d98b299a08653cfe3bc48f1c7a71e80dd1` (`feat/sleep-consolidation-nanbeige43-part2b`).
- **CI & CodeQL:** `12/12` `COMPLETED / SUCCESS`, `mergeStateStatus: CLEAN` (all 4 CodeQL checks, Part-2B 3-mode verifier/mutant CI, Python 3.11–3.13 CI).
- **Gates & Emergent:** `10/10` `MATCH` (`4 VERIFIED`: `P0_parity`, `P2a`, `P2b` `11.01x` KLD & `-46.1%->+363.5%` AdvAmp, `zero_drift`; `2 PARTIAL`: `P1b_uncapped_3b`, `torpor_freeze`; `3 FALSIFIED`: `P1c_4b`, `P1c_3b`, `P3_braid`; emergent `rem_only(0.30)+4b`: `+0.00281` KLD, `-10.0%` DreamAmp, `-3.6%` AdvAmp).
- **Verifier/Mutants/Hygiene:** `15/15` `SHA256SUMS` OK, `0` bare asserts, 3-mode byte-identical parity, `23/23` tamper + `215/215` AST mutants `100%` killed, `0` weights, `0` secret/host-path/internal-ID/AI leaks, clean British-English prose.
- **Pre-Merge Recommended Doc Fix (`STUDY.md`, 13 non-gate transcription mismatches vs sealed receipts):**
  1. `STUDY.md:47-52` (caught by blinded reviewer): P2 null-control Holonomy rows `5.3534/5.3672/5.4460` -> `5.3436/5.3505/5.3682` (`orth`), `5.3834/5.4480/5.3847` -> `5.3967/5.5155/5.4911` (`raw`).
  2. `STUDY.md:67` (`wt_safe_1`): 4b RTN PPL `35.12` -> `35.80`; 3b RTN `201.96, 1/16` -> `251.75, 0/16`.
  3. `STUDY.md:70,72,89`: BF16 KLD `wt_a5e-2_g0.35` `0.67461` (`0.6746`) -> `1.31885` (`1.3188`); `wt_a1.5e-1_g0.35` `1.97049` -> `2.86693`.
  4. `STUDY.md:68,73,74`: `global_max_abs` `torpor_4b` `1.3850`->`1.3828`, `torpor_3b` `1.1961`->`1.1953`, `null_unif` `1.3828`->`0.8906`.
- **Other Nits:** (a) unpinned `revision=` on `from_pretrained(..., trust_remote_code=True)` (`run_sleep_part2b.py:3511-3517`) & `hf_hub_download` (`:1506`); (b) `test_mutants.py:62-67` `copy_study_tree` lacks `u+w` on read-only checkouts; (c) label `rem_only+4b` explicitly exploratory (`STUDY.md:107`).
- **Cleanup:** Isolated snapshot `$HOME/.cache/aletheia-snaps/sq168_audit/` fully deleted (`chmod -R u+w`, `rm -rf`, `rmdir`).
- **Full Report:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/VIBE_E13_SILIQUANT_168_DEC13.md`
