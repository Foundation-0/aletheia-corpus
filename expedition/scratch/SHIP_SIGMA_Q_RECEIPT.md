# Ship Receipt: `EXP-SIGMA-QUARTER-OPTIMALITY` -> `Foundation-0/wc-opti` (`SOP-11b`)

- **Status:** `[PRE-AUDIT / TEAM-OPEN]` (`isPrivate: true` verified via `gh repo view`)
- **Upstream Source:** `$HOME/Projects/expedition/studies/sigma_quarter_commensurability/` @ `132e067` (prereg `a2b225c`, 13 tracked files)
- **Target Repo & Paths:** `Foundation-0/wc-opti` `main` (`experiments/convergence_wave_p393_p400/sigma_quarter_commensurability/`, `experiments/convergence_wave_p393_p400/README.md`)
- **Landed Commit:** `65ebb82ebf1443a7c10ef5f49723416afa7ca72f` (`394b352..65ebb82 main -> main`)
- **Commit URL:** https://github.com/Foundation-0/wc-opti/commit/65ebb82ebf1443a7c10ef5f49723416afa7ca72f
- **Issue #2 Signpost (`@43therean`):** https://github.com/Foundation-0/wc-opti/issues/2#issuecomment-7389425952
- **Hygiene & Readiness Sanitization:** `verification/AUDIT_LOG.md` scrubbed `AUDIT-401` -> `VER-401` (`sha256: 4678304929043a57fb5cdd9c61b87950069ed863ec79801b062ed567fb35dce5`, canonical upstream `511982642afed846bc86514b60771168e58b8fb02f0c2a6fda0ac54c7e5c6845`) for `scripts/check_submission_readiness.py` compliance; `PREREGISTRATION.md` and `results.json` untouched.
- **Verification Gates Passed (in isolated clone prior to commit/push):**
  - `aletheia audit-check ...sigma_quarter_commensurability --safety-scan --include-host-hygiene --lean-audit --allow-project-import Spec`: `PASS` (`files_scanned=13`, `lean_files_checked=2`, `lean_findings_count=0`, `crlf_count=0`, `pycache_count=0`, `leak_count=0`, `safety_findings_count=0`, `path_findings_count=0`, `WEIGHTS=0`)
  - `aletheia audit-check ...README.md --safety-scan --include-host-hygiene`: `PASS` (`files_scanned=1`, `0` findings)
  - `scripts/check_submission_readiness.py`: `PASS` (`files=125`, `total_bytes=2825217`, `manifests=2`, `errors=0`)
  - `verify_sigma_quarter.py` `3x -I -B` (`-I -B`, `-I -O -B`, `-I -B -W error`, via `.venvs/aletheia-gpu`): `sha256: db4c3c861de35e809c5a6241bb1d3feba21a04190ebea0e7c8ae0516fead2650` (bit-identical to `results.json`)
  - `test_sigma_quarter.py` `3x -I -B`: `{"r5_controls_verified": 18, "status": "PASS", "tests_passed": 4}`
  - `tests/test_opti_converge_v3.py`: `5/5 OK` (`0.410s`); `tests/test_opti_synth_v2.py`: `5/5 OK` (`1.187s`)
- **Snapshot Cleanup:** `$HOME/.cache/aletheia-snaps/ship_sigma_q/` removed (`SNAP_GONE=1`).
