# Ship Receipt: `ship-wave-team` (`P393–P400` Convergence Wave -> `Foundation-0/wc-spec` & `Foundation-0/wc-opti`)

- **Worker:** `ship-wave-team` (`shipper`)
- **Date (UTC):** `2026-12-03`
- **Privacy Verification:** Both target repositories verified `isPrivate == true` via `gh repo view`:
  - `Foundation-0/wc-spec` (`isPrivate: true`, default branch `main`)
  - `Foundation-0/wc-opti` (`isPrivate: true`, default branch `main`)
- **Execution Scope:** Zero local GPU (`CUDA_VISIBLE_DEVICES=""`), zero interference with active `$HOME/Projects/wc-*` or `$HOME/Projects/expedition/studies/*` working trees (exported strictly from committed `HEAD` trees via `git archive` and pushed via isolated clones in `$HOME/.cache/aletheia-snaps/team_push_wave/`, subsequently deleted: `SNAP_GONE=1`).

---

## 1. Published Commits & Issue Comments

| Repository | `main` Commit SHA | Files Added/Modified | Merge-Tree vs PR `#4` | Issue Collab Comment URL |
|---|---|---:|---|---|
| **`Foundation-0/wc-spec`** | [`efdca0f1bfddf72209f96ac80b2f535c9e769bd7`](https://github.com/Foundation-0/wc-spec/commit/efdca0f1bfddf72209f96ac80b2f535c9e769bd7) (`a40404c..efdca0f`) | `35` (`experiments/INDEX.md` + `experiments/convergence_wave_p393_p400/**`) | `CLEAN` (`origin/analysis/r04-paired-proof-retention`) | https://github.com/Foundation-0/wc-spec/issues/1#issuecomment-7388638186 |
| **`Foundation-0/wc-opti`** | [`148ba255e8a908bd8aea8a75187785d29a79c1cf`](https://github.com/Foundation-0/wc-opti/commit/148ba255e8a908bd8aea8a75187785d29a79c1cf) (`ec0ba76..148ba25`) | `35` (`experiments/INDEX.md` + `experiments/convergence_wave_p393_p400/**`) | `CLEAN` (`origin/analysis/r04-rotation-sensitivity`) | https://github.com/Foundation-0/wc-opti/issues/2#issuecomment-7388689710 |

---

## 2. Upstream Study Snapshots Shipped (`253` Pure-`Init` Lean `4.36.0` Theorems)

1. **`p393_p395_cgls_grind`** (committed `HEAD`: `432637dd0c3b9c2f3315442866e02ef6bd95e038`, plan `a6210e238cca`, `84/84` thms `9 [] + 75 [propext]`):
   - `wc-spec`: `experiments/convergence_wave_p393_p400/p393_p395_grind_omega_tomography/`
   - `wc-opti`: `experiments/convergence_wave_p393_p400/p393_p398_cgls_abba_thermal/`
2. **`p396_cispo_muon_exact`** (committed `HEAD`: `ef16aabe4f0b1b4830d32f96e2c129428b9cf69c`, plan `98203aeb217d`, `87/87` thms `4 [] + 14 [propext] + 69 [propext, Quot.sound]`):
   - `wc-spec`: `experiments/convergence_wave_p393_p400/p396_cispo_anti_collapse/`
   - `wc-opti`: `experiments/convergence_wave_p393_p400/p396_polar_express_192d/`
   - *Repo-hygiene sanitization note:* Removed the single internal policy tag from `PREREGISTRATION.md` (`sha256: 7e3c883b0cfc2804cebb4bbea705129f7de716496fdfbe838a4d0b66e562b94d`, pre-sanitization `ef16aab` SHA `34ebaf9c4b4ac8e6c8a1903653fea1fb7f0e8de123163bf377b672fc7a0e7bc1`), updated `verify_p396.py` + `REPORT.md`, and regenerated `results.json` via `verify_p396.py --write-results` (`overall_pass=True`, `full_torch_verified`, `12/12` `test_p396.py`, isolated `lake build` + `leanchecker --fresh Spec,VerifyAxioms` `RC=0`).
3. **`p400_beckmann_bbp_exact`** (committed `HEAD`: `9e961d4`, plan `e03438a24ef8`, `82/82` thms `11 [] + 5 [propext] + 66 [propext, Quot.sound]`, blinded R2 `PASS` `0|0|4`):
   - `wc-spec`: `experiments/convergence_wave_p393_p400/p400_bbp_early_stopping/`
   - `wc-opti`: `experiments/convergence_wave_p393_p400/p400_beckmann_hodge_bbp/`
   - *Repo-hygiene sanitization note:* Omitted expedition-only `cartography/` & `verification/` directories, removed the single internal policy tag from `PREREGISTRATION.md` (`sha256: e7883c8cf8ef60a9d8cb1435dd5126a6bc326aa24169c1e836fce1da9fb6a249`, pre-sanitization `9e961d4` SHA `3f4f2169efdedb8ce0cae5752ffdebe993560f1f13ba4e3f672794e5bb3f5cb6`) and `REPORT.md`, updated `verify_p400.py`, and regenerated `results.json` via `verify_p400.py --live-lean --write-results results.json --check-report REPORT.md` (`overall_pass=True`, `KG_LEAN_LIVE=True`, `ALL_TESTS_PASSED`).

---

## 3. Pre-Push Verification & Hygiene Gates

- **`aletheia audit-check --safety-scan --include-host-hygiene`:**
  - `wc-spec/experiments/convergence_wave_p393_p400` (`34` files, re-run after final `README.md` edit): **`PASS` (`0` findings, `crlf=0`, `pycache=0`, `leak=0`, `bare_assert=0`)**.
  - `wc-spec/experiments` (`55` files): **`PASS` (`0` findings)**.
  - `wc-opti/experiments/convergence_wave_p393_p400` (`34` files): **`PASS` (`0` findings, `crlf=0`, `pycache=0`, `leak=0`, `bare_assert=0`)**.
  - `wc-opti/experiments` (`52` files): **`PASS` (`0` findings)**.
- **Repository Readiness & Existing Suites:**
  - `wc-spec` `scripts/check_submission_readiness.py`: **`PASS`** (`passed: true`, `files_checked: 126`, `weights_in_git: 0`, `errors: []`).
  - `wc-spec` standalone suites (`test_spec_v1.py`, `test_spec_synth_v2.py`, `test_spec_converge_v3.py`, `test_spec_portal_harden.py`, `test_round4_t2_recovery.py`): **`5/5 PASS`** (`test_spec_synth_v2.py` re-run after final `README.md` edit).
  - `wc-opti` `scripts/check_submission_readiness.py`: **`PASS`** (`files=111`, `manifests=2`, `errors=0`).
  - `wc-opti` `pytest -q tests/`: **`22 passed in 2.45s`** + standalone `test_opti_v1.py` (`8/8`), `test_opti_synth_v2.py` (`5/5`), `test_opti_converge_v3.py` (`5/5`), `test_opti_r3.py` (`4/4`), `round_01..03/verify.py`, `round_04/verify.py` + `test_round4.py` (`10/10`) **`PASS`**.
- **Staged Convergence Wave Verifiers & Tests (inside both repos):**
  - `wc-spec`: `verify_p393_p395.py --check` (`overall_pass=True`), `verify_p396.py --check-results` (`full_torch_verified`, `overall_pass=True`), `verify_p400.py --check-report` (`RC=0`), `test_p393_p395.py` (`PASS`), `test_p396.py` (`12/12`), `test_p400.py` (`PASS`).
  - `wc-opti`: `verify_p393_p395.py --check` (`overall_pass=True`), `verify_p396.py --check-results` (`3x -I` bit-identical `0877e9098a2892f1...`), `verify_p400.py --check-report` (`RC=0`), `test_p393_p395.py` (`3x -I` bit-identical `18ae45cb38c7a1ea...`), `test_p396.py` (`12/12`), `test_p400.py` (`3x -I` bit-identical `4b1b884b080b6bb3...`).
- **Snapshot Cleanup:** `SNAP_GONE=1` (`$HOME/.cache/aletheia-snaps/team_push_wave/` removed).

---

## 4. Staged File SHA-256 Prefix Manifest (`35` files/repo)

- `wc-spec` (`efdca0f1bfdd`): `experiments/INDEX.md` (`4539764ebe018b4f`), `convergence_wave_p393_p400/README.md` (`0a160f2c95fef94b`), `p393_p395_grind_omega_tomography/{PREREGISTRATION.md:f5f1085db4091938, REPORT.md:021d7e3e8ba655d7, Spec.lean:39796be516de7dc2, VerifyAxioms.lean:04a20f0ff9325262, results.json:619c39c817e2b9d5, test_p393_p395.py:bd9e6b0dea2c9215, verify_p393_p395.py:bc402b900f4b869e}`, `p396_cispo_anti_collapse/{PREREGISTRATION.md:7e3c883b0cfc2804, REPORT.md:f77c51d815a968c1, Spec.lean:a51983b448f535fe, VerifyAxioms.lean:2a0c43f53c01a16a, cispo_objective.py:700f24264ef14114, results.json:d629a1f5f0a51c8e, test_p396.py:80a86dffb8ba97b6, verify_p396.py:d11b230c4c21e895}`, `p400_bbp_early_stopping/{PREREGISTRATION.md:e7883c8cf8ef60a9, REPORT.md:49ad5148a4032ed3, Spec.lean:b919407743e183d4, VerifyAxioms.lean:dc93b7dc24b982fc, bbp_early_stop.py:4e73e5047ed0e050, results.json:3e019460dd889b79, test_p400.py:23b229c312348ba0, verify_p400.py:0f15c40ef086c097}`.
- `wc-opti` (`148ba255e8a9`): `experiments/INDEX.md` (`c44129b738688499`), `convergence_wave_p393_p400/README.md` (`f97c8d13db7f3de9`), plus identical `p393_p398_cgls_abba_thermal/`, `p396_polar_express_192d/`, and `p400_beckmann_hodge_bbp/` SHA-256 trees.
