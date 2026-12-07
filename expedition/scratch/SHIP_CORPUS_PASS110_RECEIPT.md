# Wave-1 Private Collab Ship, `aletheia diagnose`, & Corpus Pass #110 Receipt

- **Worker:** `team-shipper-corpus` (`shipper` profile)
- **Board Assignment:** `#6190`
- **Execution Policy:** CPU-only (`0` GPU), `PYTHONDONTWRITEBYTECODE=1`, `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`), standalone `git`/`gh` commands, zero force-pushes, zero weakening of `aletheia` gates.

---

## 1. Task 1 — Private Team Collab Pushes (`SOP-11b`)

Live `gh repo view --json isPrivate` verified `isPrivate: true` prior to shipping on `Foundation-0/wc-opti`, `Foundation-0/wc-spec`, `Foundation-0/wc-showcase`, and `Foundation-0/aletheia-corpus`.

| Repo (`isPrivate: true`) | Branch | Old HEAD -> New HEAD | Shipped Wave-1 Blinded-PASS Studies | Tracker Signpost |
|---|---|---|---|---|
| `Foundation-0/wc-opti` | `main` | `179ae59` -> `2c32e7905a6950a56218c550ff07aa92ef4489fa` | `EXP-BREV-BLACKWELL-PTX` (`R2 PASS` `f5b4c4df`, `experiments/brev_blackwell_ptx/` `62` files + `results/BREV_BLACKWELL_PTX_REPORT.md`); `EXP-B200-FRONTIER-2026-3ARCH` (`R2 PASS` `213e26bb`, `experiments/nebius_b300_70b/` `6` files + `results/NEBIUS_B300_70B_REPORT.md`) | `https://github.com/Foundation-0/wc-opti/issues/2#issuecomment-7401904064` |
| `Foundation-0/wc-spec` | `main` | `0ce4143` -> `ee3dbfdd1b8c9d5e3b67a1ff2ff2f6c3b6ad9e84` | `EXP-BASETEN-RECURSIVE-LOOM` (`3-arch R3 PASS` `08633f26`, `experiments/baseten_recursive_loom/` `29` files + `results/BASETEN_RECURSIVE_LOOM_REPORT.md`) | `https://github.com/Foundation-0/wc-spec/issues/1#issuecomment-7401905793` |
| `Foundation-0/wc-showcase` | PR `#1` untouched | `qualia-extract -> main` (`OPEN`, `MERGEABLE`) | **Untouched** (`qualia session extraction - DO NOT MERGE`, `15` files strictly under `Qualia-session-extraction/*`). Non-conflicting `main` update target noted: `data/metrics.json` + `scripts/sync_metrics.py` are disjoint from PR `#1` paths (left unpushed per instruction). | — |

### Task 1 Verification Gates
- **`Foundation-0/wc-opti` (`$HOME/Projects/wc-opti`):**
  - `check_submission_readiness.py --repo $HOME/Projects/wc-opti`: `[readiness] status=PASS files=215 total_bytes=7395594 manifests=2 errors=0`.
  - `aletheia audit-check --safety-scan --include-host-hygiene`: `PASS` (`0` findings, `0` leaks, `0` `__pycache__` across `216` scanned files, `WEIGHTS=0`).
  - `3x -I`: PASS across `verify_blackwell_study.py --check`, `test_blackwell_study.py` (`10` tests `OK`), `verify_b200_frontier_2026.py --check --report results/NEBIUS_B300_70B_REPORT.md` (`3/3` identical JSON), and `test_b200_frontier_2026.py` (`9` tests `OK`).
- **`Foundation-0/wc-spec` (`$HOME/Projects/wc-spec`):**
  - `check_submission_readiness.py --repo $HOME/Projects/wc-spec`: `passed: true, files_checked: 202, total_bytes: 5202611, weights_in_git: 0, errors: []`.
  - `aletheia audit-check --safety-scan --include-host-hygiene`: `PASS` (`0` findings, `0` leaks, `0` `__pycache__` across `197` scanned files, `WEIGHTS=0`).
  - `3x -I`: PASS across `src/verify_study.py` (`8/8` gates, `3/3` bit-identical SHA-256 `c8b6f1053b22391c72de4553e5541f0afb1627b85585d790b3c6cb64c52e799a`) and `pytest -q -p no:cacheprovider tests/` (`21 passed in 0.84s`).

---

## 2. Task 2 — `aletheia diagnose` Hardening (`CS-05`, `CS-10`, `CS-12`)

- **Command:** `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia diagnose $HOME/Projects/expedition --json`
- **Before -> After Score:** **`81.7` (`alert_count: 3`) -> `95.0` (`alert_count: 1`, `warning_count: 0`)**
- **Pattern Status Transitions:**
  - `CS-05` (*Glass Gate*): `ALERT (risk_score=100)` -> **`CLEAR (risk_score=0)`**
  - `CS-12` (*Trust-Boundary Shadow*): `ALERT (risk_score=60)` -> **`CLEAR (risk_score=0)`**
  - `CS-10` (*Sparse-Collision Denominator Collapse*): `ALERT (risk_score=60)` -> **`ALERT (risk_score=60)`** (intentionally left untouched — see below)
  - `CS-01..CS-04`, `CS-06..CS-09`, `CS-11`: `CLEAR (risk_score=0)`
- **Hygiene Cleanup:** Removed `27` stale untracked `.pyc` files under `$HOME/Projects/expedition/publish/aletheia/aletheia/__pycache__/`; verified `0` `.pyc`/`__pycache__` across `publish/aletheia`, `verification`, `probes`, and `synthesis`.
- **Clean Edits Applied (`7` files; zero edits to `aletheia` rules):**
  1. `verification/checks/check_015_aletheia_framework.py`: eliminated `CS-05` false-positive regex trigger on negative fixture literal; `3x -I` PASS (`C15_OK`).
  2. `verification/checks/check_057_audit067_aletheia_v140.py`: eliminated `CS-12` false-positive regex triggers in comment/docstring/test fixture (`re.compile` hex digest string); `3x -I` bit-identical SHA-256 `670590150d437a641444ec6062862dd2569139bdedc4040b53025183d3c1287b` (`C57_OK`).
  3. `probes/fractals/probe_all_n_theorem.py`: replaced bare `assert` with explicit `ValueError`; `3x -I` PASS (`FRACTALS_OK`).
  4. `probes/fractals/probe_dn_fold_exact.py`: added `-I`-safe sibling import path + replaced `2` bare `assert`s with `ValueError`; `3x -I` PASS (`FRACTALS_OK`).
  5. `probes/fractals/probe_e8_spinor_fold.py`: replaced `2` bare `assert`s with `ValueError`; `3x -I` PASS (`FRACTALS_OK`).
  6. `probes/gravity/probe4_witness_zeno_schur.py`: Part B tolerance replaced with exact `Fraction(1, 10**12)`, Part C RK4 float bound written as `10.0 ** -11`; `3x -I` bit-identical `80e337204a863b149fe5b451f953d97f41c27b71042c81829651d31a873c131d`; downstream `check_011` `rc=0`.
  7. `synthesis/optimal_inertia_rank.py`: Check 5 rational `ln` bracket in exact `Fraction`; `3x -I` bit-identical `bdee02a0e2526dfb50546d43079e49d42b7650e5df8f3918d23d49ce941ae161`; downstream `check_004` `rc=0` & `check_012` `rc=0`.
  - `aletheia audit-check --safety-scan --include-host-hygiene` on all `7` edited `.py` scripts confirmed `bare_assert_count=0`, `safety_scan.clean=true`, `syntax_error_count=0`, `pycache_count=0` (pre-existing internal `$HOME/Projects/expedition` path strings remain in `check_015`, `check_057`, `probe4_witness_zeno_schur`, `optimal_inertia_rank` and are sanitized at corpus compile time).
- **Why `CS-10` (`verification/checks/check_031_audit040_aletheia_v12.py`) Was Left Untouched:**
  - `check_031` asserts exact historical `v1.2.0` state against `$HOME/Projects/expedition/publish/aletheia` (`__version__ == "1.2.0"`, `len(patterns) == 11`), while on-disk `publish/aletheia` is `v1.4.0` (`12` patterns). Consequently `check_031` fails `3x -I` at runtime as-is and cannot pass `3x -I` without falsifying its `v1.2.0` test assertions. Under the brief's constraint (*fix only if clean, safe, and `3x -I` tests pass on every edited check script*), `check_031` was preserved unaltered.

---

## 3. Task 3 — `Foundation-0/aletheia-corpus` Pass #110 FF Archival Sync (`SOP-8`)

- **Repo (`isPrivate: true`):** `$HOME/Projects/expedition/publish/aletheia-corpus` (`Foundation-0/aletheia-corpus`)
- **Branch & FF Ancestry:** `corpus/bulk-initial-import` — `8e0ee8817d04166b37f5fff331608c7fe3999d38` -> **`22a41ce7d31b80839816bccb5feb667dcf99c7bb`** (`git rev-list --left-right --count origin/corpus/bulk-initial-import...HEAD`: `0 1`; zero force-push; `PR #2` `outside/pulse-check-prereg` @ `425ab56f49b903f0aad92a00d0d248928f64a115` untouched).
- **Build Command:** `PYTHONDONTWRITEBYTECODE=1 nice -n 10 python3 -I -B tools/compile_aletheia_corpus.py --corpus-root $HOME/Projects/expedition/publish/aletheia-corpus --include-torus --stage-label sync-wave1-pass110`
- **Pass 110 Quarantine Additions (`compile_aletheia_corpus.py`):**
  - Excluded active WIP studies under `expedition/studies/`: `hist0ria_ab_fusion`, `cooper_conj112_lean`.
  - Excluded `expedition/scratch/cluster_a_cache` (`hist0ria_pr1` `license:null` source cache) plus scratch files `STAGE_B3_PRIVATE_ADDENDUM.md`, `STAGE_B3_OPERATOR_IR.md` (preserving `STAGE_B3_PUBLIC_IR.md`), `compile_stage_b3_ir.py`, and `BRIEF_team_shipper_corpus.md`.
  - Sanitized `expedition/scratch/BRIEF_stage_b3_weaver.md` and registered `SHIP_CORPUS_PASS110_RECEIPT.md` alongside prior non-exportable peer/recon, `license:null`, `chabi/`, `w31_src/`, `private-publish/`, `.lake/`, `__pycache__/`, `.sqlite`, weights, and ELF exclusions.
- **Snapshot Metrics & Secret Scrubbing (`SECRET_SCRUB_RECEIPT.json` + `CORPUS_MANIFEST.json`):**
  - `stage`: `sync-wave1-pass110`
  - `swarm_cutoff_seq`: `#6193` (`6,189` board messages; `25` core agents)
  - `total_tracked_files`: **`13,274`** (`+584` net files over Pass 109's `12,690`; `0` deleted historical paths; `22` settled studies incl. `14` newly archived studies)
  - `total_uncompressed_bytes`: `2,093,547,129` (`sharded_sources: []`)
  - `max_single_file_bytes`: `82,491,577` (`transcripts/coordinator/transcript_full.jsonl` < `95 MiB`)
  - `total_redactions`: `598,389` across `1,063` files; `post_scrub_verification.passed: true`; **`live_secrets_remaining: 0`**
- **Verification Gates Passed:**
  - `3x -I --self-test`: PASS bit-identical `91cf20bbbedba64f68fa169b3496112a17ccdc78db5ef30a02f0475abeb611cc`.
  - `sha256sum -c SHA256SUMS --quiet`: PASS (`rc=0`, all `13,274` entries).
  - `3x -I --verify-only`: PASS bit-identical `605a1fa9232b6d0d688095556b70e0877950952db5b72e98a67109e6512242dc` (`"valid": true`, `"live_secrets_remaining": 0`, `"total_files_verified": 13274`).
  - `aletheia audit-check --safety-scan --include-host-hygiene`: PASS (`leaks=0, safety=0, skip=0, pycache=0`) on all `5` root/tooling files (`--safety-max-file-bytes 10485760`) and all `14` newly compiled `expedition/studies/*` directories.
  - Merge-cleanliness: `git merge-tree --write-tree HEAD origin/main` `rc=0` (`80a27c7adb221f4d486ca8e43120a4299db6a3fb`), `git merge-tree --write-tree HEAD origin/outside/pulse-check-prereg` `rc=0` (`264c309aa2fa92e69f0258bb21d8519f3a9e7293`).
  - Remote parity verified: `git ls-remote origin refs/heads/corpus/bulk-initial-import` -> `22a41ce7d31b80839816bccb5feb667dcf99c7bb`; `gh pr view 1 --repo Foundation-0/aletheia-corpus` -> `OPEN`, `headRefOid=22a41ce7d31b80839816bccb5feb667dcf99c7bb`.
