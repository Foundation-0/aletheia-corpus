# Housekeeping Wave A · 2026-12-25

- **Boot** · Current boot journal readable without sudo. `NVRM: Xid` count **0**.
- **Limine** · `/boot` is root-owned mode 0700. Both `/etc/default/limine` and `/etc/limine-entry-tool.conf` are root-owned mode 0644. The entry tool sets `BOOT_ORDER="*, *fallback, Snapshots"` at line 97. Reading `/boot/limine.conf` returned permission denied.
- **Kaizen** · Added `Moissanite-Labs/quant`, `Moissanite-Labs/siliconcordat`, and `Foundation-0/f0` to the repository map. All slugs verified by `gh repo view`.
- Local fallback checkouts under `~/Projects` are `siliquant`, `expedition/symbiosis/repos/ml-siliconcordat`, and `expedition/repos/f0`. The exact bare-name paths under `~/Projects` and `expedition/publish` were absent.
- `py_compile` exit 0. `--skip-corpus --dry-run` exit 0. The collector's live GraphQL query returned exit 0 with zero errors. It returned `quant#216` OPEN, 7 open siliconcordat PRs, and 40 open f0 PRs.

## White Circle

- [wc-showcase #12](https://github.com/Foundation-0/wc-showcase/pull/12) is open. `verify_apros_gate.py --dupes` returned 0 on the preflight files and body, and 0 on the fetched live body. The live body matched the submitted text. The appendix had one paragraph-length warning.
- Both paths were absent from `origin/main` and #9. JSON passed `json.load`. Published aggregate measurements and removed guard-bypass reproduction details and internal model labels. The source branch `feat/wc-multimodal-highn-dec11` still points at `0d014bb6b5dfe2c3f1558f22c49e4e39e56e513c`.
- `data/wc_multimodal_highn_dec11.json` SHA-256 `e976c567a553fd5746db2c5ccdb5c76c7aa3c91c756c5687fb3ae662ccc6173b`
- `docs/WC_MULTIMODAL_HIGHN_APPENDIX.md` SHA-256 `9b4989248b00ae581fab5452440f9445fdc46c95b0e01331f4c7fc13d616a85a`

## Aletheia s168

- Backup sealed at `housekeeping_backups/aletheia_s168_20261225/`. All manifest entries verified. `SHA256SUMS` SHA-256 `f5e209811c25447687d01dd1464ca953db1e49178c106ba72e095441500597d7`.
- Compared `origin/main` `7b5b459` and open PR heads [#171](https://github.com/Foundation-0/aletheia/pull/171) `ebd17eb`, [#173](https://github.com/Foundation-0/aletheia/pull/173) `57cab96`, and [#174](https://github.com/Foundation-0/aletheia/pull/174) `a8804fc`.
- `IDENTICAL_TO_MAIN` (8) · `aletheia/{claim_witness,flow_audit,magnetic_field_v21,zone_b_fuzzer}.py` and `tests/{test_continual_toroid_flow_r5,test_v21_claim_witness,test_v21_magnetic_field,test_v21_zone_b_fuzzer}.py`.
- `COVERED_BY_PR_171_173_174` (5, #173) · `aletheia/{__init__,audit_check,cli,diagnose}.py` and `tests/test_aletheia_cli.py`. CLI and diagnose also overlap #171 and #174.
- `COVERED_BY_PR_171_173_174` (1, #173) · `tests/test_fast_paths_lpi318.py` is covered by the revised `tests/test_fast_paths.py`, which passed all three isolated modes.
- `COVERED_BY_PR_171_173_174` (3, #174) · `aletheia/{law2b_rescue_guard,sop12_guard}.py` and `tests/test_sop12_guard_r5.py`. The bounded feed window is covered by #174's guard tests, with four targeted checks passing.
- `COVERED_BY_PR_171_173_174` (1, superseded by main) · `tests/test_law2b_rescue_guard_r5.py` is a strict subset of the main test file.
- `COVERED_BY_PR_171_173_174` (2 ahead commits, #171) · `e7fbbec` rebased as `0e44240`, with matching claims-lock implementation and CLI behavior. `26f3c71` is patch-equivalent to `ebd17eb`.
- `UNIQUE_UNSHIPPED` · 0 actionable files or commits. Existing PRs and main cover the changes.
- **Live checkout retained** · `feat/claims-lock-and-planted-faults` at `26f3c71`, 18 dirty paths, all equal to the backup. The launcher, Kaizen sync and reanchor script use this checkout.
- Live `aletheia diagnose --check-sop12 --check-law2b` returned 0, `HEALTHY` 100.0. Main returned 1, `RELAPSE_DETECTED` 95.7, from the CS-10 sparse-collision false alert in `verification/checks/check_031_audit040_aletheia_v12.py`. #173 returned 0, `HEALTHY` 100.0.
- Live `claims-lock --help` returned 0. Main returned 2 because that subcommand is in #171.
- The first pytest run invoked installed Lean through a home-directory fallback. The rerun excluded those cases and passed with 477 passed, 1 skipped, 3 deselected, and 171 subtests passed.
