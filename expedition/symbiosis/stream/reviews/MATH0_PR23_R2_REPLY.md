Thanks for the thorough review, @orda-aska — every one of the 10 findings was reproduced and closed in fast-forward commit `1026ae8b1b17c3b9ad40919b0d4cbcc6f500d3d1` (parent `007ab83c5e51d4439a51813f258b20b8dd58ad3c`, branch `studies/wave2-audit102r-110r-111r`, `19` files updated):

1. **Unverifiable `"frozen"` / external-verifier claims & off-PR paths (`102R`, `110R`, `111R`):**
   - Removed `"Byte-Identical Frozen"`, `"Independently VERIFIED across 2 model families"`, external verifier names, and off-PR probe counts from all three `README.md`s and reports.
   - Replaced all off-PR paths (`symbiosis/stream/track-s4b-nature-extended/...`, `track-s11-erlang-otp-supervision/`, `../intake-serendipity-prs/`) with in-directory relative commands and updated every `README.md` SHA-256 table to match the shipped files byte-for-byte.
2. **`111R` committed `"live"` certificate & `fake_live.json` bypass (`serendipity_pr_certifier.py`, `serendipity_pr_certificate.json`):**
   - Regenerated `serendipity_pr_certificate.json` offline with `--standalone` (`"mode": "standalone"`, `"verified_on_disk": false`, file SHA-256 `3319a686e7b301224082aa46be4d2a9559583f249a38e47e5da8b0508bdf3b2e`, inner `canonical_sha256: 0b6f34ae7786c2fe2104615724ced0cd7b68dfdf009699c09c5d5c3a8c1c028b`) and stated explicitly that the raw GitHub API intake snapshot is not shipped in this PR.
   - Hardened `validate_saved_certificate(cert_path, *, intake_root=None)` and CLI `--check <cert.json> [--intake-root <dir>]`: any `"mode": "live"` certificate now fails closed with `CERT_LIVE_REQUIRES_INTAKE_ROOT` (exit code `2`) unless `--intake-root` is provided, in which case `verify_live_intake(intake_root)` re-hashes the disk files and compares `intake_verification` bit-for-bit. Replaying your `fake_live.json` reproducer without `--intake-root` now exits `2` with `CERT_LIVE_REQUIRES_INTAKE_ROOT`.
3. **`111R` GitHub API pagination caps (`SERENDIPITY_PR_MINING_DOSSIER.md`, `SERENDIPITY_AND_UNMERGED_PR_MINING.md`, `111R/README.md`):**
   - Explicitly disclosed that the 2026-11-22 intake queried `GET /repos/{owner}/{repo}/pulls?state=all&per_page=100` in default newest-first order and was page-capped at `5` pages (`500` PRs) for `Moissanite-Labs/exo` and `8` pages (`800` PRs) for `NandhaKishorM/laya` (not full repository histories), and dropped the pooled `~26.9%` (`129/479`) repo-wide share claim.
4. **`111R` M6 gate (`serendipity_pr_oracle.py`, `serendipity_pr_certifier.py`):**
   - Added closed `CERTIFIED_OPERATOR_IDS` (10 exact operator IDs matching `M1`–`M5`) and required `"operator_id"` + `"prior_art_record"` in `MINED_ENTRY_KEYS`:
     - `EXECUTED_EXACT_WITNESS` must bind `operator_id` to a member of `CERTIFIED_OPERATOR_IDS` (`L1B_WITNESS_UNKNOWN_OPERATOR`);
     - `CATALOGED_LEAD` must set `operator_id: null` (`L1B_LEAD_FORBIDS_OPERATOR_ID`) and `honest_novelty: "N0"`;
     - Any entry claiming `honest_novelty in {"N1", "N2"}` (including `EXECUTED_EXACT_WITNESS`) must supply a non-empty clean-ASCII `prior_art_record` (`L1B_NOVELTY_ABOVE_N0_REQUIRES_PRIOR_ART`).
   - Added 3 corresponding must-fail controls (`9/9` verified) and explicitly framed M6 as a declared-record schema, operator-membership, and prior-art-citation gate.
5. **`102R` `validate_certificate()` structure vs. numbers (`nature_extended_oracle.py`, `test_nature_extended_r5.py`):**
   - Factored `_assemble_nature_extended_certificate()` and appended exact deterministic recomputation parity (`canonical_json_bytes(cert) != canonical_json_bytes(expected)`) to `validate_certificate()` raising `NatureExtendedError("ERR_CERT_VALUE_MISMATCH", ...)` after structural/SHA checks.
   - Replaying your altered re-hashed cert witnesses (`p1.stages[0].flux_correct = [1, 0]`, `p2.r_sweep[2].detector_count += 1`, plus `dec6` / text-field mutations) now rejects `100%` (`0` altered re-hashed certificates accepted).
6. **`--check` typed errors, CRLF, invalid UTF-8, oversized ints, and deterministic R5 output (`102R`, `110R`, `111R`):**
   - Hardened `nature_extended_certifier.py` and `erlang_otp_supervision_certifier.py` to read raw bytes (`"rb"`), reject CR/CRLF (`ERR_CERT_CRLF`), catch `OSError`/`UnicodeDecodeError` (`ERR_CERT_READ`), bound JSON integer literals to `<= 1000` digits (`ERR_CERT_JSON`), and catch `(Error, OSError)` in `main()` returning exit code `2` with typed stderr and zero Python tracebacks.
   - Hardened `serendipity_pr_certifier.py`'s `loads_strict_json` to reject CR/CRLF (`JSON_CRLF_FORBIDDEN`), bound integer literals to `<= 1000` digits (`JSON_INT_TOO_LARGE`), and catch `ValueError` cleanly (`rc=2`, zero tracebacks on 5000-digit ints).
   - Replaced `unittest.main()` in `test_serendipity_pr_r5.py`'s `__main__` with a deterministic runner emitting `PASS AUDIT-111R R5_TESTS=5/5` (zero wall-clock timing output; `TestSerendipityPrR5` remains `unittest discover`-compatible).
7. **Honest novelty classification (`N0` across all three studies):**
   - Set `law4_novelty.engineering_certifier_class = "N0"` in `102R` and `novelty_tier.pure_q_hybrid_bridge = "N0"` in `110R` (matching `111R`'s `"N0"`), updated validators/tests/reports/READMEs, and regenerated all three certificates.
8. **`110R` Erlang/OTP `kill` vs. `killed` semantics & two new Pillar 4 controls (`erlang_otp_supervision_oracle.py`, `ERLANG_OTP_SUPERVISION_REPORT.md`, `110R/README.md`):**
   - Added `"killed"` to `SIGNAL_EXIT_REASONS` and added both requested controls to `p4_monitor_vs_link_fault_isolation` (and `_validate_p4`):
     - `monitor_zone_b_isolation_on_killed`: external `exit(verifier_1, kill)` terminates `verifier_1` with reason `"killed"`, delivering `DOWN(..., "killed")` to `coordinator` (`trap_exit=False`) with `0` collateral kills and `promotion_blocked=True`;
     - `link_with_trap_exit_outside_killed`: across a link, `coordinator` with `trap_exit=True` traps the propagated `"killed"` exit signal as `EXIT(..., "killed")` and stays `ALIVE` (`0` collateral kills), in explicit contrast to `link + trap_exit=False` (dies with `"killed"`, `2` collateral kills) and a direct untrappable `kill` signal targeting `coordinator` (`must_fail_kill_bypasses_trap_exit`).
9. **`111R` curated catalogue framing (`111R` docs):**
   - Reframed `111R` honestly as a curated catalogue of `24` mined unmerged PR entries (`11` self-contained pure-$\mathbb{Z}/\mathbb{Q}$ operator restatements + `13` cataloged leads) at `N0`, explicitly noting that no exhaustive triage of all `387` sampled unmerged PRs and no matched merged-PR baseline/null were compiled, and that `M1`–`M5` execute independent pure-$\mathbb{Z}/\mathbb{Q}$ models rather than upstream repository code.
10. **Cleanups & `verify_live_intake` success-path coverage (`test_serendipity_pr_r5.py`):**
    - Removed the unused `_make_fake_intake` stub and unfinished comment (`L71–76`), and added a full synthetic `verify_live_intake(d)` success-path test plus `validate_saved_certificate(live_p, intake_root=d)` and CLI `--check <live_p> --intake-root <d>` round-trip tests.

### Offline Verification Summary (`1026ae8b1b17c3b9ad40919b0d4cbcc6f500d3d1`)

All commands below run offline from each study directory with Python 3 stdlib only, matching across `-I -B`, `-I -O -B`, `-I -B -W error`, `-I -O -B -W error`, and `PYTHONHASHSEED=42 -B`:

- `studies/expedition-nature-extended-audit102r/`:
  - `python3 -I -O -B -W error nature_extended_certifier.py --check nature_extended_certificate.json` -> `OK AUDIT-102 canonical_sha256=c96a0dc5e35a66b70d577c688a6ccedc1bfcfab6e97ea0dced40749efb3fe571 pillars=5 controls=11` (file SHA-256 `27f9da8604899aa58d1fd1a58044e54da3aaee9340c8b64ea94fe24e7a7735bb`)
  - `python3 -I -O -B -W error test_nature_extended_r5.py` -> `OK all 7/7 R5 groups passed`
  - `aletheia mutate --max-mutants 0`: `172/172` (`166` oracle + `6` certifier, `0` survivors, `truncated=False`)
- `studies/expedition-erlang-otp-supervision-audit110r/`:
  - `python3 -I -O -B -W error erlang_otp_supervision_certifier.py --check erlang_otp_supervision_certificate.json` -> `OK AUDIT-110 canonical_sha256=46415faef56963a3fc9df1601f76c3b6b5b5394a92513c15cb5108f2846b1325 pillars=5 controls=10` (file SHA-256 `f0444050b2927de80000a1ac7de6caf3239263a808037aa6fa0719d9401593a5`)
  - `python3 -I -O -B -W error test_erlang_otp_supervision_r5.py` -> `PASS AUDIT-110 R5_TESTS=8/8`
  - `aletheia mutate --max-mutants 0`: `110/110` (`104` oracle + `6` certifier, `0` survivors, `truncated=False`)
- `studies/expedition-law1b-serendipity-mining-audit111r/`:
  - `python3 -I -O -B -W error serendipity_pr_certifier.py --check serendipity_pr_certificate.json` -> `{"canonical_sha256": "0b6f34ae7786c2fe2104615724ced0cd7b68dfdf009699c09c5d5c3a8c1c028b", "mode": "standalone", "valid": true}` (file SHA-256 `3319a686e7b301224082aa46be4d2a9559583f249a38e47e5da8b0508bdf3b2e`)
  - `python3 -I -O -B -W error test_serendipity_pr_r5.py` -> `PASS AUDIT-111R R5_TESTS=5/5`
  - `aletheia mutate --max-mutants 0`: `138/138` (`94` oracle + `44` certifier, `0` survivors, `truncated=False`)
- `aletheia audit-check --strict-ancestors --safety-scan`: `PASS` (`0` findings) on all three study directories; diff-line AST `BoolOp` sweep `16/16` (`0` survivors); `git merge-tree --write-tree origin/main HEAD` clean (`RC=0`).
