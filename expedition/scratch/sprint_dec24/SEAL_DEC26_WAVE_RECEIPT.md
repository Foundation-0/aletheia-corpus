# Dec 26 Research Wave Seal

- `cartography/PI_IDEAS_LEDGER.md:4793, 4803–4822 · ML-6 HOLD, LPI-364/365/366 and Dec 26 sweep` · SHA-256 `e553a37e64fce8391eb7cb05394a5d59f561d9e3a6ec1c50f4c5b19b830271ed`
- `cartography/EXPERIMENTATION_QUEUE.md:18–22, 56, 473–474 · cap, Door 1, math0#347 and P813` · SHA-256 `d4cd008f0ff41875b673b4c0ba7531ab0d816bace5a2cf3b47652cd4cc80cc1f`
- `cartography/EXPERIMENTATION_QUEUE_ARCHIVE_DEC25.md:25–49 · ML-6 CLOSED/HOLD and four historical rows` · SHA-256 `e0fe94d44f297e632c990c8822ccd9782543349e83987cbbe3aaaa689a2edb5a`
- `cartography/CONVERGENCE_WEAVES.md:1371–1375 · CONV-813 and Portal 813` · SHA-256 `0f6503d2b36b53dbbb40f55cf4559d8b8a83095ae9c8b312a50bf6de35f91c49`
- `cartography/UPSTREAM_PR_QUEUE.md:777, 789–796 · ML-6 hold, math0#347 OPEN and Cale peer staging` · SHA-256 `85c4ea10fc4edccc7b7e983c21f249afb8a9030661c6bc6dd19148ea4ad4f9d3`
- `cartography/UNLOCK_FRONTIER.md:2908–2913 · ML-7A/B/C/D, LV26-01/02 and peer follow-up` · SHA-256 `65aae2fbb6af778e903176abd835da4f7e6b1f18ccb820cc1a646b0a8c2a521c`
- `verification/AUDIT_LOG.md:11185–11192 · source audits, K-16, fallback guard and Door 1 preregistration` · SHA-256 `854e28bf5b26817ec2dc2834a2278b35abdff17a0d696adbcf364e85319977de`
- `cartography/crystals/coordinator_crystal.md:230, 233, 241–246 · ML-6, sweep reset, LPI-364/365 and Door 1` · SHA-256 `9edaf8cc0d2c11798ce52a912898ed6b1ad42d17b96a1a06c98693b9cd7f5539`

- Open WIP `29 -> 25/25`, counting legacy `OPEN`/`RUNNING`. Retired historical execution rows `LPI-256/258/281/286` to the archive.
- `crystal_formula_check.py` · `4/4 PASS` (convergence-weaver, coordinator, definition-root, kaizen-core). Coordinator `32603 B`, all `461/461` original formulas preserved, `463` total.
- `epistemic_health_check.py` · `HEALTHY (alerts=0, warns=1)`, `K-11: PASS`. `K-16: WARN (open_pi=38, stale=21, portals_72h=17, closed_72h=1)`. K-16 R4 self-tests `3/3 PASS`.
- SOP-8 `python3 -I -B tools/compile_aletheia_corpus.py --verify-only` · `valid=true`, `90,197` files, `0` live secrets. Corpus `0476dac65b00` clean. Verification covers the existing snapshot.
- After the coordinator compiles, verifies and commits the updated snapshot, the push command is `git -C [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-corpus push origin HEAD:refs/heads/corpus/sync-2026-12-24-clean`.
- CPU-only seal. Zero GPU dispatch, Lean builds, GitHub mutations, pushes, Claude on ML tracks or changes to the excluded tree.
