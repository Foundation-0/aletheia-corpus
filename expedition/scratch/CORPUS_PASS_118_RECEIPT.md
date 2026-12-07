# Corpus Pass `#118` + Wave-4 Merge (`87->89`) + `CS-10` Diagnosis Receipt (`SOP-8`, `Foundation-0/aletheia-corpus`)

- **Swarm Assignment:** `#6672` (`@corpus-sync-118`) + `#6675` (`@coordinator` ruling: stay on `corpus/bulk-initial-import` -> PR `#1`, leave `main` & PR `#2` untouched)
- **Date (UTC):** `2026-12-05`
- **Compliance:** `SOP-8`, `SOP-20`, `SOP-22b`, `$0.00` CPU-only + `ASan+UBSan`, `WEIGHTS=0`, `ELF=0`, `PYCACHE=0`, `.lake=0`, `live_secrets_remaining=0`, `host_paths=0`.

---

## 1. Wave-4 Portal Card Merge (`87 -> 89`, `P472..P473`) & Whole-89 Native C11 `braid_hypergraph`

- **Input Bundle Verified (`3x -I` bit-exact):**
  - `scratch/CARDS_PORTAL_DEC05_W4.json` (`sha256:cbcee8bf168bd9c0c84a6761eccc241f60c958c0dff8fb647c1b4c0b61c5c5fb`, `2` cards `TMP_W4_1..2`) & `scratch/PORTAL_DEC05_W4_REPORT.md` (`sha256:653d704bdd3f23c1691041d29159bad320775f49b17772cc91ebc52a5ff3af53`).
  - `scratch/verify_portal_dec05_w4.py --json` (`3x -I` stdout `sha256:b7d4620780120dd34c7822e8c541f65e8b1efd40fa7b1a695a6cc354b054992c`, `9/9` R5 PASS).
- **Idempotent Atomic Merge (`scratch/merge_dec05_w4_cards.py`, `aletheia audit-check PASS`):**
  - Remapped `portal:TMP_W4_1_trip_thoughtful_pretraining -> portal:P472_trip_thoughtful_pretraining` (`Portal 472:`) & `portal:TMP_W4_2_toporobrel_intertwiner_ph -> portal:P473_toporobrel_intertwiner_ph` (`Portal 473:`).
  - Post-merge `cartography/operator_cards.json`: **`89` cards** (`7/7` pillars, `0` duplicate IDs/titles, `ingested_cli_cards: 28 -> 30`, `audit-check PASS`), File SHA-256 **`9700b8eead7ba978ca597fb88a5f563f8551cf0de1fa775f56c56036510d4b43`**, `deterministic_payload_sha256` **`b2c0db35897c9356cabcd6ff1aa23f870de9733897f4b014d6e12f55049ce530`**.
  - Idempotency Pass #2 (`merge_dec05_w4_run2.json`): `added_count=0, skipped_count=2`, identical File/Payload SHA-256.
- **Whole-89 Native C11 `braid_hypergraph` & Pure-Python Parity:**
  - `scratch/sili_standby_accel/bench_native_kernels.py --mode cpu --out-json scratch/native_accel_89_cpu_bench.json`: **`100.000%` exact set, DI-hazard bitmask, & reduced rational Smith `EV/cost` parity** (`cards_total=89`, `c11_avx2_ms=0.0779`, `py_pair_triple_ms=11.382` -> **`146.08x`**, `py_match_all_full_ms=103.808`, `checksum_fnv1a=0xc21593b033f2901d`).
  - `scratch/sili_standby_accel/build/test_braid_san` (`ASan+UBSan`): **`PASS` (`8/8` R5 controls)**.
  - `tools/braid_matcher.py` `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`):
    - `--selftest --json`: `47070e1da2b0290a91f8cbadaf679ee61e749f3ad63a7f13356709b68c3a9486`
    - `--match-all --json`: `3501ae3ef97a2c059b59da28bda7780dba6fbce58bc8e9683eb597c277c114aa`
    - `--resurrect-kills --json`: `c05a8e812563913bbd0cc456db0272b4c9136e7870f64353b2a6af76eff1d3c0`
    - `--emit-top-braids 5 --json`: `1b9cbbc10ab2290e8e64693c3cbf2b2890a9bbcefb00ff4d73d5705b75da8dd9`
  - `tools/forward_unlock_explorer.py --self-test` (`3x -I`): `77decefa3a57b824668e42a51f510a36eccf7e9f328509cc6b03ddfb1a8cab62`.
  - **89-Card Counts (`87 -> 89`):** Pairwise `298 -> 328` (`+30`, `231` unexplored cross-pillar), Triplewise `430 -> 484` (`+54`, `387` unexplored cross-pillar), 2-hop `626 -> 689` (`+63`), 3-hop `896 -> 1,319` (`+423`), Firewall Rejections `20 -> 20` (`5` permanent kills), Unresolved Locks `49 -> 49` (`3` unlocked [`P455`, `P456`, `P457`] & `3` opened [`P472` x2, `P473` x1]), Direct Resurrections `51 -> 58` (`+7`), 2-hop Resurrection Chains `17 -> 20` (`+3`), DI-Flagged Braids `1,530 -> 2,029`.
- **Ledger & Live Repo Updates:**
  - Appended `§32` to `cartography/UNLOCK_FRONTIER.md` (`audit-check PASS`, `0` leaks) and `Portals 472–473` to `cartography/frontier_portals.md` (`0` new leaks; confirmed `Foundation-0/aletheia-frontier-specs` live public `isPrivate: false`, `main @ ba65f0db3ba1d138273609b4e536c9bf2467c90b`, and `79jke/radius-three-parity#1` live `OPEN`, `headRefName: fix/kernel-alternating-and-fourth-rule`).

---

## 2. `CS-10` Alert Root-Cause Diagnosis (`aletheia diagnose`)

- **Observed Output (`PYTHONPATH=.../aletheia-s168-velocity-engine python3 -B -m aletheia diagnose`):**
  - Default 12-pattern mode: `overall_status = RELAPSE_DETECTED`, `health_score = 95.0`, `alert_count = 1`, `warning_count = 0`; with `--check-sop12 --check-law2b`: `health_score = 95.7`, `alert_count = 1`, `warning_count = 0`.
  - **Exact Evidence Emitted:** `verification/checks/check_031_audit040_aletheia_v12.py: scatter_reduce_('mean', include_self=False) divides by collision count c_j instead of global W`.
- **Root Cause (Verified Read-Only — Zero Suppression of `aletheia diagnose`):**
  1. Neither `cartography/frontier_portals.md` nor `verification/AUDIT_LOG.md` triggered `CS-10` (`diagnose.py:504-510` markdown scan yielded `0` hits).
  2. `diagnose_expedition()` (`publish/aletheia-s168-velocity-engine/aletheia/diagnose.py:302,494-503`) scans all `*.py` files under `py_scan_dirs = [root / "verification", root / "probes", root / "synthesis"]` with `_SCATTER_MEAN_RE = r"scatter_reduce_\s*\(\s*['\"]mean['\"][^)]*include_self\s*=\s*False"`, skipping only files containing `"fixed_denominator"` or `"sum_over_w"`.
  3. **`verification/checks/check_031_audit040_aletheia_v12.py:105`** (the Nov 21 AUDIT-040 verification test suite) writes a synthetic negative-control fixture (`bad_cs10.py`) inside a temporary directory (`"def f(x, idx, src):\n    return x.scatter_reduce_('mean', idx, src, include_self=False)\n"`) to verify that `aletheia diagnose` detects `CS-10`. Because that test file resides inside `verification/checks/` and lacks `"fixed_denominator"`/`"sum_over_w"`, `diagnose.py` matches line 105 as text.
  4. **Conclusion:** Benign test-fixture self-match in the existing Nov 21 `AUDIT-040` check script; `0` actual model/experiment/ledger files trigger `CS-10`. Neither `aletheia diagnose` nor `check_031_audit040_aletheia_v12.py` was altered or weakened.

---

## 3. `SOP-8` Sync to `Foundation-0/aletheia-corpus` (Pass `#118`)

- **Branch, Visibility & PR Governance (`isPrivate: true` Verified):**
  - `gh repo view Foundation-0/aletheia-corpus --json isPrivate,defaultBranchRef`: **`isPrivate: true`**, `defaultBranchRef: main`.
  - Per `@coordinator` `#6675`, pushed via standalone FF `git -C ... push origin corpus/bulk-initial-import` (`861662b4..2660ca88`, zero `--force`):
    - **Local `HEAD` & `origin/corpus/bulk-initial-import`:** **`2660ca88d4ef8465f657638df704edb05fc7c913`** (`git rev-list --left-right --count` = `0 0`).
    - **PR `#1` (`corpus/bulk-initial-import` -> `main`):** `OPEN`, `MERGEABLE`, updated to `2660ca88d4ef8465f657638df704edb05fc7c913`.
    - **PR `#2` (`outside/pulse-check-prereg` -> `main`):** `OPEN`, `MERGEABLE`, strictly **untouched** at **`425ab56f49b903f0aad92a00d0d248928f64a115`**.
    - **`origin/main`:** untouched at `e63ac7cf01d8f6543daa8136838fc7b0a76a4730`.
    - **`git merge-tree --write-tree`:** `CLEAN` vs `origin/main` (`790138c500ed876e18b0ee7ad00e0b57e131edde`) & `CLEAN` vs `origin/outside/pulse-check-prereg` (`c5f291d0be2fdc624f6ed8fc68adb1b4c8df4f9f`).
  - **Diff Summary:** `438` files changed (`415` added, `23` modified, **`0` deleted**; `+173,830 / -305`).
- **Milestones Captured & Compiler Exclusions (`compile_aletheia_corpus.py`):**
  - Archived `Foundation-0/aletheia-frontier-specs` (`expedition/standalone-projects/aletheia-frontier-specs`, `15` Apache-2.0 tracked files), `apros` global skill (`expedition/skills/apros`, `2` files) + `SOP-24` plugin updates + `data/model_pareto_db.json` & `PARETO_MODEL_DB_RECEIPT.md`, `79jke/radius-three-parity#1` receipts/audits, `ahrazzle/SiliGoedel-V3` R4 `[BLINDED PASS]` (`SILIGOEDEL_HOTFIX_R4_RECEIPT.md`, `AUDIT_SILIGOEDEL_V3_R1..R4`), `kindelia/Kindelia` `#332-#334` & PR3 R4 (`KINDELIA_PR3_HOTFIX_R4_RECEIPT.md`, `AUDIT_KINDELIA_*`), `P451..P473` + `87->89` store/braid/UNLOCK_FRONTIER §32, Track 2B R6 `CLEAR_FOR_LIVE_SPEND` (`AUDIT_TRACK2B_V5_R6_DEC05.md`), Meta Wave-2 R3 `CLEAR_FOR_LIVE_SPEND` (`AUDIT_META_WAVE2_R3_DEC05.md` + `LIVE_META_WAVE2_RECEIPT.md`), `CORPUS_PASS117_RECEIPT.md`, and `swarm`/`transcripts` through cutoff seq `#6678` (`6,674` messages, `25` archived agents).
  - Strictly excluded `eqb_tmp` (unlicensed `eka-1-technical-report` raw scrapes), active concurrent WIP (`eka1_adapter`, `platos_key_excavation`, `live_halo_flagship_v5`, `live_track2b_v5`, `track-s175f-*`, `track-s207-*`, `track-s261-transverse-interp`), `chabi/*`, raw `tokenizer.json`/`vocab.json`, `cluster_a_cache`, `fv_codegen_raw`, weights, ELF/`.o`/`.so`, `.lake`, `__pycache__`, and `license: null` clones; preserved all `380` carried-forward files (`0` deletions).
- **Mandatory Verification Gates (All Passed Pre-Push):**
  - `compile_aletheia_corpus.py --self-test` (`3x -I`): bit-exact **`91cf20bbbedba64f68fa169b3496112a17ccdc78db5ef30a02f0475abeb611cc`**.
  - `compile_aletheia_corpus.py --verify-only` (`-I -B`, `-I -O -B`, `-I -B -W error`): **`3/3` bit-exact** **`2760f79150e12b8baf1e8a4d00c2ceb2cc2b93865fa3806fdc6cd4fa2380167c`** (`valid=true`, `total_files_verified=14544`, `total_uncompressed_bytes=2194140416`, `max_single_file_bytes=85869972 < 95 MiB`, `recorded_redactions=601388` across `1,171` files, **`live_secrets_remaining=0`**).
  - `sha256sum -c SHA256SUMS --quiet`: **`CORPUS_SHA256SUMS_OK`** (`rc=0`, `100%` PASS).
  - Hygiene scans: `host_paths=0`, `WEIGHTS=0`, `ELF=0`, `PYCACHE=0`, `.lake=0`, `0` unlicensed third-party code; `aletheia audit-check --safety-scan --include-host-hygiene` **`PASS`** on all `6/6` root/tooling corpus files (`--safety-max-file-bytes 10485760`) and this receipt.
- **Root Artifact SHA-256 Digests (`aletheia-corpus @ 2660ca88`):**
  - `SHA256SUMS`: `9ec1d89f5b4350688b845facd728bdc850a6de1e65f788424ecfce989e4dbdfe`
  - `SECRET_SCRUB_RECEIPT.json`: `423b0b5f4e7b193249e56038ae9cdbfc49fbdb1784ac237319b9ee61f6e1d067`
  - `CORPUS_MANIFEST.json`: `f968c1dcf24fc6f9fafbdd1b7cc82f1dd80aca0dcba421f82f5c759ca41fa534`
  - `README.md`: `1a8ee9ab4399eaf803874a90aac94bf2b76b4c5363ab42064d3413502ab32e11`
  - `.gitignore`: `83ed9bb55f3ebbe19a74aea9cc7ef287c308ecfa13e9b46bd1d18f7791a3fba0`
  - `tools/compile_aletheia_corpus.py`: `30b630333bb75d96c80a01877146e8770cee2ee812d2aef8e0aca35a7ebb0f64`
