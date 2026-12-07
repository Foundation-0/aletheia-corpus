# Moissanite-Labs Public Repo PR Execution Receipt (`SOP-14` / `SOP-15`)

- **Executed (UTC):** `2026-11-29T23:28Z` -> `2026-11-30T00:00Z`
- **Owner:** `@pr-moissanite-stack` (helpers `ml-silistack`, `ml-silikernels`, `ml-weft-silisense` integrated, independently verified via `gh pr view`, and killed)
- **Compliance Summary:** `7/7` PRs `OPEN`, `isDraft=false`, `MERGEABLE`, `isPrivate=false` on `5/5` target repos, **`74/74` GitHub Actions / CodeQL / DCO / Hub checks GREEN (`0` failed)**, `0` duplicate `codeql.yml`, `0` GPU model loads (strictly CPU-only), `0` Claude invocations, `0` internal-ID leaks across all PR diffs / commits / bodies / tracker comments (`grep` + `aletheia audit-check --safety-scan --include-host-hygiene` `PASS`), `git commit -s` DCO signed on every commit, `0` `--draft`/`--admin`/`--force`, and `0` remaining `$HOME/.cache/pr-stage/ml-*` directories.

---

## 1. Master PR Receipt Table (`7/7` PRs, `5/5` Public Repos)

| Plan ID | Public Repository (`isPrivate=false`) | Branch -> `main` | PR URL | Head Commit SHA | CI + CodeQL Status | Breakthrough Tracker Comment (`SOP-15`) |
|---|---|---|---|---|---|---|
| **`PR-02`** | `Moissanite-Labs/silistack` | `feat/smoke-runner-and-hf-audit` | https://github.com/Moissanite-Labs/silistack/pull/2 | `b1e1a508dff94811bcd885f6cd07ca601df14dcd` | **`7/7` GREEN** (`MERGEABLE`) | https://github.com/Moissanite-Labs/silistack/issues/1#issuecomment-7264718480 |
| **`PR-03`** | `Moissanite-Labs/silikernels` | `feat/had16-avx512-rht-splitscale` | https://github.com/Moissanite-Labs/silikernels/pull/21 | `59e4f02d0b75568605f3dd9bb38beffd40b30a74` | **`19/19` GREEN** (`MERGEABLE`) | https://github.com/Moissanite-Labs/silikernels/issues/2#issuecomment-7264865636 |
| **`PR-11`** | `Moissanite-Labs/silikernels` | `feat/v720-64b-packet-lut-lean4` | https://github.com/Moissanite-Labs/silikernels/pull/22 | `a0ed4a50a4d80146aeb0e4f73458128cf8e0e04b` | **`19/19` GREEN** (`MERGEABLE`) | https://github.com/Moissanite-Labs/silikernels/issues/2#issuecomment-7264865636 |
| **`PR-04`** | `Moissanite-Labs/siliquant` | `studies/kv-cache-kbias-had16-v720-showdown` | https://github.com/Moissanite-Labs/siliquant/pull/135 | `514311ff73cda185ceeaa21eafcc0db28534b592` | **`6/6` GREEN** (`MERGEABLE`) | https://github.com/Moissanite-Labs/siliquant/issues/77#issuecomment-7264779650 |
| **`PR-21`** | `Moissanite-Labs/siliquant` | `feat/codecs-had16-256d-and-kbias-kv` | https://github.com/Moissanite-Labs/siliquant/pull/134 | `cd8c4f63bf542a4f98706e9c0677a592192b68a8` | **`5/5` GREEN** (`MERGEABLE`) | https://github.com/Moissanite-Labs/siliquant/issues/77#issuecomment-7264779650 |
| **`PR-17`** | `Moissanite-Labs/weft` | `feat/mesanet-spd-cg-readout-guard` | https://github.com/Moissanite-Labs/weft/pull/242 | `2c0d4953e507d565df3390c32e81b145767252e4` | **`13/13` GREEN** (`MERGEABLE`) | https://github.com/Moissanite-Labs/weft/issues/241#issuecomment-7264796418 |
| **`PR-18`** | `Moissanite-Labs/silisense` | `feat/nvml-thread-safety-and-isa-sentinel` | https://github.com/Moissanite-Labs/silisense/pull/18 | `239b83ebef45b4c09990f5430396dad4a2cdb858` | **`5/5` GREEN** (`MERGEABLE`) | https://github.com/Moissanite-Labs/silisense/issues/1#issuecomment-7264877280 |

---

## 2. Per-PR Verification Gates, CI Runs, & Pinned Artifact SHA-256s

### `PR-02` — `Moissanite-Labs/silistack#2`
- **Code Scanning / `codeql.yml`:** `not-configured` (existing `.github/workflows/codeql.yml` on `main` preserved untouched; `0` duplicate added).
- **Path / Conflict Check:** Built directly atop existing `origin/feat/smoke-runner-and-hf-audit` (`da270f32a7f1`); `git merge-tree` `8a3ee5c187ca4027370a199ff1df4f26c0f9f24a` (`RC=0`).
- **Verification:** `make test-3mode` (`9/9` CPU tests PASS, `3x -I` bit-identical); `3x -I` `silistack/cli.py smoke --offline --json` bit-identical (`smoke_receipt_sha256=c0d4c0ce380788df`, `manifest_sha256=abc7a05a93cc83f1`); live `smoke --online` `13/13` repos PASS (`receipt=d7903023b2b04c43`); `grep` `0` hits; `audit-check` PASS (`16/16` files).
- **CI Runs:** CI https://github.com/Moissanite-Labs/silistack/actions/runs/46325014604 | CodeQL https://github.com/Moissanite-Labs/silistack/actions/runs/46325014571
- **Key Artifact SHA-256s:**
  - `stack_manifest.json`: `714ccd209981391439b8cd0a69260633c39f95d992d463edcbc1def0158a02c8`
  - `silistack/smoke.py`: `c5246db1ffcbde86813f2d593e4d41b9e5e3a119192b0af7d4c43a5d66adfbed`
  - `silistack/cli.py`: `92efc94e248fc20fe58e20231ac700f5140aad499439b5c28174d9611600d98b`
  - `silistack/errors.py`: `5dc7d3da7dc6f3829fe014dce12dcc8845786ba73798cfc36ea9ba6dc8217f19`
  - `tests/test_silistack_cpu.py`: `e9e7aaa2b0cebc1e9b5d9f99971e561dc39b89a0a497d9966dbeec6b05b76a3e`
  - `.github/workflows/ci.yml`: `d175e73fbb0dc2d35e908a7ac9be4a4a9b97595902be6df51a48f03bbc9c563e`

### `PR-03` — `Moissanite-Labs/silikernels#21`
- **Code Scanning / `codeql.yml`:** `configured` -> `0` `codeql.yml` added.
- **Path / Conflict Check:** Strictly additive `had16_avx512_rht/` + `.github/workflows/verify-had16-avx512-rht.yml`; disjoint from `PR-11`; `git merge-tree` `9fa6b78549cc` (`RC=0`).
- **Verification:** C11 `-O2 -std=c11 -Wall -Wextra -Werror -lm` + `-O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all -lm` (`RC=0`, `0` stderr, bit-identical JSON, live AVX2/AVX-512F/BW/VL/VNNI `max_abs_err=0`, `u<=128` guard / `u=129 -> -2`, `64/64` Freivalds, `768/768` 256-D anti-collapse); `3x -I` bit-identical `--live-c --check --json` (`payload_sha256=cd45d86a...`, `20/20` R5 killed) & `--test` (`4/4` OK); `make test-cpu`, `make verify-holosphere-avx512`, `make verify-readme-figures` PASS; `grep` `0` hits; `audit-check` PASS.
- **CI Runs:** `verify-had16-avx512-rht` https://github.com/Moissanite-Labs/silikernels/actions/runs/46325541543 | CI https://github.com/Moissanite-Labs/silikernels/actions/runs/46325541572 | CodeQL https://github.com/Moissanite-Labs/silikernels/actions/runs/46325538749
- **Key Artifact SHA-256s:**
  - `had16_avx512_rht/had16_avx512_kernel.c`: `af010a2679cb9529c000579cc332a8e92df68ad7d3c64fb5de24486e0d09e48d`
  - `had16_avx512_rht/had16_avx512_verify.py`: `38a570c2f5fd3a30a3f8bbb61ef36dd23d9b7b976db9784b1af004e0171360d0`
  - `had16_avx512_rht/verdict.json`: `516a60bc05c2e813e37243a53ce18e12ed4d6e46702a45d703bd4a65a51e13fd`
  - `had16_avx512_rht/README.md`: `6876448fdd0b61079298fa4e91ed97981b3f48e40de18dbd0b00c263130e55ce`
  - `had16_avx512_rht/REPORT.md`: `7c7d44c09caadc903a9467501314ae66f4c988705af99bbf12f1ea140b9c3bd5`
  - `.github/workflows/verify-had16-avx512-rht.yml`: `b21b8f7b98f3883d0d50662d7a4f0278735b82e3689977e057a9b7a540756e71`

### `PR-11` — `Moissanite-Labs/silikernels#22`
- **Code Scanning / `codeql.yml`:** `configured` -> `0` `codeql.yml` added.
- **Path / Conflict Check:** Disjoint from `PR-03`; preserves `lean/ProximityBarrierSilicon.lean` untouched; `git merge-tree` `f1374c520f68` (`RC=0`).
- **Verification:** Pure-`Init` Lean `4.36.0` (`packages=[]`): `lake build ProximityBarrierSilicon SixHundredCellPacketLUT` + `lake env leanchecker --fresh SixHundredCellPacketLUT` + `VerifyPacketLUTAxioms.lean == lean/packet_lut_axiom_audit.log` (`6/6` zero-axiom theorems, `0` `Classical.choice`/`propext`/`Quot.sound`/`sorryAx`); `3x -I` bit-identical `verify/verify_v720_packet_lut.py --check` (`65,536/65,536` exhaustive bijection, `15/15` Lean constants bound, `16/16` R5 controls killed) & `tests/test_v720_packet_lut_r5.py` (`5/5` OK); `make test-cpu` PASS; `grep` `0` hits; `audit-check` (+ `--lean-audit`) PASS (`8/8` files); `0` `.lake/` residue.
- **CI Runs:** `verify-v720-packet-lut` https://github.com/Moissanite-Labs/silikernels/actions/runs/46325872906 | CI https://github.com/Moissanite-Labs/silikernels/actions/runs/46325872910 | CodeQL https://github.com/Moissanite-Labs/silikernels/actions/runs/46325871602
- **Key Artifact SHA-256s:**
  - `lean/SixHundredCellPacketLUT.lean`: `fb56ab96dacb6bdc9976b9bafa1e2d5ad7557c3b28a02d12a0c1d730469ae7e7`
  - `lean/VerifyPacketLUTAxioms.lean`: `9d81617036697b182969ebb25ff9722d015d4f45f6868feb7d0ab880a94a1aec`
  - `lean/packet_lut_axiom_audit.log`: `bb7f0752c88ace4905001a42d03f15cc712c0aaa2f79d243de7f02ac6d6ea6fa`
  - `lean/lakefile.toml`: `21d6d227eef1beedf79a799acf2abec5b51b87c8340131b270190a6776223b22`
  - `lean/lake-manifest.json`: `d964076b56e44152e1648a2118681d2cdfae92d1dc262a266845c96cd73a88f0`
  - `verify/verify_v720_packet_lut.py`: `61a9f863d59ea71d9c5470494cbfb5b3260e066868afeab1045e71521109e158`
  - `tests/test_v720_packet_lut_r5.py`: `ed68e96f7e3e5ac4d2009e1affda53ca7c8df6773bdb9310bf640047307d2bb7`
  - `.github/workflows/verify-v720-packet-lut.yml`: `88ae30dc8e96ced18076f1061d9caa4c1e8c8036befee54d16fc9a1040d603a6`

### `PR-04` — `Moissanite-Labs/siliquant#135`
- **Code Scanning / `codeql.yml`:** `configured` -> `0` `codeql.yml` added.
- **Path / Conflict Check:** `0` path overlap with `#129` (`siliquant/codecs/*`) and `#134` (`siliquant/kv_codecs/*`), disjoint from `#126`'s study folder (`studies/ternary-a16-carving-lockout/`); regenerated `docs/data.json` & `docs/hub.html` cleanly from `main @ 275ee6c2eff1`; `git merge-tree` `6506c1c7da740ac18840f007d14259b98907d5a0` (`RC=0`).
- **Verification:** `site/build_hub.py --check` PASS & `site/test_build_hub.py` `12/12` OK (including `-W error`); `3x -I` bit-identical `verify_kv_showdown_offline.py --check --json` (`19de8059e79ebe2eb56862bd436968f46f2ed30403fcf7289741c05cb3d98080`); `test_kv_showdown_r5.py` `17/17` OK across all 3 isolated modes; `grep` `0` hits; `audit-check` PASS (`8/8` study files + `1/1` workflow); covers `0-bpw` `k_bias`, Full-128D `H_8 kron Had.16.3`, `Paley P_128`, `V720-64B`, `4-tok` sink redundancy, pruning soundness, and honest negative zero-label QA self-distillation with `UNCONTROLLED_LAPTOP_NOT_CLAIMED` disclosure.
- **CI Runs:** `offline-verify` https://github.com/Moissanite-Labs/siliquant/actions/runs/46325318094/job/141542639103 | `hub-check` https://github.com/Moissanite-Labs/siliquant/actions/runs/46325318064/job/141542638559 | CodeQL https://github.com/Moissanite-Labs/siliquant/runs/141542760228
- **Key Artifact SHA-256s:**
  - `studies/kv-cache-kbias-had16-v720-showdown/README.md`: `7f99128f9ee8ee34a8cdbfd089bd18a4d87360940f8c568d9537e2f23bf51ddf`
  - `studies/kv-cache-kbias-had16-v720-showdown/REPORT.md`: `dc3ec1d23f1c1239965ee210684968c5db446d6c11886f5498bc54b191c8bc3b`
  - `studies/kv-cache-kbias-had16-v720-showdown/verify_kv_showdown_offline.py`: `bb1fe51ed0d75a5c850d8b5194469029a8e700d672b353d55b1d27a335bc111e`
  - `studies/kv-cache-kbias-had16-v720-showdown/test_kv_showdown_r5.py`: `ddec3f9722ba72dad5147873d0d8da3d54365815cd9e4c12ba2ad005882ff153`
  - `studies/kv-cache-kbias-had16-v720-showdown/kbias_had16_verdict.json`: `1ef54c542be944191a93c058b03fb3dce9de81224941705a328ead48349f0773`
  - `studies/kv-cache-kbias-had16-v720-showdown/full128_had16_verdict.json`: `4bcca3bb084ae76de51bd2d3a6fe60d357e98be408aaf3bcb840b2dcae558e05`
  - `studies/kv-cache-kbias-had16-v720-showdown/kv_26arm_showdown_verdict.json`: `3de14e48e0fe4e028129b6b7a0038d81bba1d4e1cab92c7716b1dc91581c3bc7`
  - `studies/kv-cache-kbias-had16-v720-showdown/qa_selfdistill_negative_verdict.json`: `cea89e9459770c388e940286f2a1e664f69d03f1d5de105ab1b324052a88baf0`
  - `.github/workflows/verify-kv-kbias-showdown.yml`: `7756e90a5ba4d7ec7c725d68b8121238fbfc1ca15471f262eb9b3676206cf5ff`
  - `docs/data.json`: `971347b8400718a07e472621a908bca5863acba64984fcb50728a1b144293ae3`
  - `docs/hub.html`: `f1fb50f32b3fe9a30f93b90287cbc4a0288cb6f7d42af6ab53576e29594273a5`

### `PR-21` — `Moissanite-Labs/siliquant#134`
- **Code Scanning / `codeql.yml`:** `configured` -> `0` `codeql.yml` added.
- **Path / Conflict Check:** Placed under standalone subpackage `siliquant/kv_codecs/` + `tests/test_siliquant_v2_kv_codecs_cpu.py` + `.github/workflows/verify-kv-codecs.yml` — **0 path overlap** with `#129` (`siliquant/__init__.py`, `siliquant/codecs/*`, `tests/test_siliquant_v2_cpu.py`, `Makefile`, `README.md`, `pyproject.toml`, `.github/workflows/ci.yml`), `#126`, AND `PR-04` (`#135`); `git merge-tree` `ef46939a172278134f176f9cd6aea0c60bc94acc` (`RC=0`).
- **Verification:** `3x -I` bit-identical JSON parity (`7592eb36a6231239b1f193e635b47f5391215c9b2d8e398d4b1865d9269ce1e1`); `9/9` CPU tests PASS across `-I -B`, `-I -O -B`, `-I -B -W error`; `0` bare `assert`s; `grep` `0` hits; `audit-check` PASS (`5/5` package files, `1/1` test, `1/1` workflow).
- **CI Runs:** `cpu-verify` https://github.com/Moissanite-Labs/siliquant/actions/runs/46324604766/job/141540378785 | CodeQL https://github.com/Moissanite-Labs/siliquant/runs/141540531000
- **Key Artifact SHA-256s:**
  - `siliquant/kv_codecs/__init__.py`: `78d1cf9ac31e1d76a06fb17920fb85c3cc4dfef583f5b9daa518c87ba774cc92`
  - `siliquant/kv_codecs/had16_256d.py`: `7b38193ba2646e78aac6482f7f655ffe2810087be219b76bf932826d552f0cd5`
  - `siliquant/kv_codecs/kv_kbias.py`: `e515299cb53679227e23ffb664ed48591acd0e11c07870e746cf5ece754f0747`
  - `siliquant/kv_codecs/full128_rht.py`: `2167ef2771fb6eedfb87c8e969657c21772cb375d1af6a37f37f6195f6256f33`
  - `siliquant/kv_codecs/v720_64b.py`: `d3f3799fb0ef823ac579ab1feb59492e9a06988672e753500326dc569b033e52`
  - `tests/test_siliquant_v2_kv_codecs_cpu.py`: `55854a7943086e7608f6e3264886943edbf472d7904c98093bd4852a9299dadb`
  - `.github/workflows/verify-kv-codecs.yml`: `e378623f4784e8c45689f91fcb81d770ac83042c6281b246d14c9a81f0eb650c`

### `PR-17` — `Moissanite-Labs/weft#242`
- **Code Scanning / `codeql.yml`:** `configured` -> `0` `codeql.yml` added.
- **Path / Conflict Check:** `check_lanes.py`-compliant `studies/mesanet-spd-cg-readout-guard/`; `0` overlap with `#240/#239/#182/#181/#180/#173/#171`; `git merge-tree` `34e302a827d5` (`RC=0`).
- **Verification:** `test_check_lanes.py` `5/5` OK, `scripts/check_lanes.py` PASS, `scripts/check_links.py` `199/199`, `3x -I` `--check --json` bit-identical (`4ee59ff6...`), `3x -I` `unittest` `7/7` OK (`14/14` semantic negative controls rejected), `grep` `0` hits, `audit-check` PASS (`4/4` files).
- **CI Runs:** CI https://github.com/Moissanite-Labs/weft/actions/runs/46324825023 | DCO https://github.com/Moissanite-Labs/weft/actions/runs/46324825056 | CodeQL https://github.com/Moissanite-Labs/weft/actions/runs/46324821719
- **Key Artifact SHA-256s:**
  - `studies/mesanet-spd-cg-readout-guard/README.md`: `47740ceae7f8c8772a9baac45370ffa3f6bf809c0525df8cba674084b19acb20`
  - `studies/mesanet-spd-cg-readout-guard/mesanet_spd_cg_guard.py`: `c7b302a6a1c1265488705d55884b20fd17b28510ecd069ea7180109a7cbd25b5`
  - `studies/mesanet-spd-cg-readout-guard/test_mesanet_spd_cg_guard.py`: `d7b5a6582b8bb118bbe5f86df55c2538483984dec9748d72f5ec32b0834d199c`
  - `studies/mesanet-spd-cg-readout-guard/mesanet_spd_guard_certificate.json`: `4ee59ff6c0f4ffe4a956c1b3bde9bca80bcd4a15cafcd7277f7d5fa156523134`

### `PR-18` — `Moissanite-Labs/silisense#18`
- **Code Scanning / `codeql.yml`:** `configured` -> `0` `codeql.yml` added.
- **Path / Conflict Check:** `0` overlap with draft `PR #6` (`razor.py`, `tests/run_all.py`, `tests/test_razor_r5.py`); auto-discovered by `tests/run_all.py`; `git merge-tree` `b127fbe6db0b` (`RC=0`).
- **Verification:** `make audit-hygiene` PASS (`test_repo_hygiene_r5.py` `2/2`, `readme_pins.py` `8/8`, `test_readme_receipt_pins_r5.py` `3/3`); `make test-3mode` PASS; `3x -I` `tests/run_all.py` `55/55` PASS (`+8` new R5 suites, `0` skips, `0` live sensor/GPU opens, `summary_sha256=01637a632269aad9b0d01cd08fead25ffc14d87f6e1873b8f5d53557fa55c5b5`); `3x -I` `nvml_thread_guard.py --self-test --json` bit-identical (`281ed5cd771da5500f20ca74568cc0ba0657fc7858781059d19287ac103f935b`); `grep` `0` hits; `audit-check` PASS.
- **CI Runs:** CI https://github.com/Moissanite-Labs/silisense/actions/runs/46325674735 | CodeQL https://github.com/Moissanite-Labs/silisense/actions/runs/46325672791
- **Key Artifact SHA-256s:**
  - `silisense/nvml_thread_guard.py`: `8217696a8ebb277699ece0a9dac9afb22aa634d34087253e776121c8194d13ae`
  - `tests/test_nvml_thread_safety_r5.py`: `36c272f7d6041a12c5c77d11d7f0bf5cf380c4b18657cd9abae78ad61649949e`
  - `docs/NVML_THREAD_SAFETY_AND_ISA_GUARDS.md`: `aace82ea1cfd1eeab674bb91ff0c9ad8fa5a53312028fe5ea5d0136fbc096beb`

---

## 3. Cleanup & Helper Lifecycle Verification

- `$HOME/.cache/pr-stage/ml-*`: `0` directories remaining (all 7 staging clones deleted post-push & CI verification).
- Helpers spawned and killed after integration & live verification: `ml-silistack` (`killed`), `ml-silikernels` (`killed`), `ml-weft-silisense` (`killed`).
