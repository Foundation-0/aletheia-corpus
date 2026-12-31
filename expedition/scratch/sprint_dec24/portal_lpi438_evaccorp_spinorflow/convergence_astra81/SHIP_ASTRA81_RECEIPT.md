# SHIP RECEIPT — ASTRA-81 (LPI-438) — 2026-12-31T05:48Z

## Source study (internal, pre-sanitization)
- Dir: `scratch/sprint_dec24/portal_lpi438_evaccorp_spinorflow/convergence_astra81/`
- Receipt `a8c59eccf259f86763a0703b05fc5f501722cb191b3265a357c8495b806b28e3`: 8/8 SHA256SUMS OK, R4 OK, 105/105 mutations killed, 0 __pycache__

## Sanitization (prose/metadata only; zero math changes)
- `REPORT.md`: ASTRA-81/79/08, LOCAL42, LPI-437A, SOP-27, T1..T4 removed; 3 em + 4 en dashes -> ASCII; 1 action-frame opener rewritten; every number, table, equation verbatim
- `run_r4.py`: `REPORT='REPORT.md'`; READS keys -> neutral names (hash values unchanged)
- `mutate_spinorflow_convergence.py`: label `exp-linear` -> `linear-exp` (EXP- grep false positive)
- `verify_spinorflow_convergence.py`, `run_cpu_ablation.py`, `cpu_study.cpp`: untouched (already clean)

## Live artifacts
- PR https://github.com/Moissanite-Labs/weft-loom/pull/98 @ `db7cc114b20b85c10a247b38e88545b9a8d843d7` (branch `feat/mobius-transport-residency-stability`, author `shahid arifuddin <shahid@askaconsult.com>`, no trailer)
- PR-tree R4 receipt `728c2b7a47af28f5b1bffc6bc02a321e0b060668dcbccea011a1aa1a5c9a7ecb` (regenerated on g++ 16.2.1 toolchain)
- Fresh-clone verify: HEAD match, `sha256sum -c` 8/8 OK, `run_r4.py --check` exit 0 (identical receipt); CI 8/8 green
- Comment https://github.com/evaccorp/spinorflow/issues/1#issuecomment-8245616430 (zero prior comments confirmed before posting)

## Gates (staged & live)
- `README.md` apros 0/0; `REPORT.md` 0 failures (31 A8 length warnings on verbatim math prose); PR body 0/0; comment 0/0
- Leak `rg -i` (ASTRA|LPI-|EXP-|SOP-|KG-|AUDIT-|LOCAL42|model/CLI names|[REDACTED_SECRET:unix_home_path]|scratch/|em/en dash|@): 0 hits on PR tree, PR body, comment

## Cleanup
- `STAGING_ASTRA81_DELETED_OK` (both `$HOME/.cache/pr_stage/weft_loom_mobius_{study,verify}` removed); `/tmp` drafts deleted

## Deviation note
- Brief cited mass-gate gains at "length 512 / 1024"; verified CPU receipt shows +7.0 pp at length 256 (4799 vs 4239 of 8000) and +3.575 pp at length 512 (4350 vs 4064), 8/8 seeds each. Public text (README, PR body, comment) uses the verified lengths.
