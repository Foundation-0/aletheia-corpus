# Promotion Receipt: `ml-siliquant-promoter` (`Moissanite-Labs/siliquant` PR #141 + Issue #140)

- **Date (UTC):** `2026-12-06`
- **Target Repo:** `Moissanite-Labs/siliquant` (`isPrivate = false`, default branch `main`, CodeQL default setup = `configured`)
- **Branch & Commit:** `feat/feistel-had163-rho-star @ f6515d78d21c745ffbd9ad9da96535afaeab034d` (`MERGEABLE`, `mergeStateStatus = CLEAN`, `git merge-tree --write-tree origin/main HEAD` clean)
- **PR URL:** https://github.com/Moissanite-Labs/siliquant/pull/141 (`7/7` CI & CodeQL checks `SUCCESS`)
- **Breakthrough Tracker Issue Update:** https://github.com/Moissanite-Labs/siliquant/issues/140#issuecomment-7452421215 (cross-referencing `Moissanite-Labs/pc-wsc`)
- **Ported Study Directory:** `$HOME/Projects/siliquant/studies/feistel-had163-rho-star/` (`19` files, plus `.github/workflows/verify-feistel-had163-rho-star.yml`, `docs/data.json`, `docs/hub.html`)

## 1. Source Blinded-PASS Provenance (Read-Only, Untouched)

1. `uzu-feistel-had163-braid`: `$HOME/Projects/expedition/verification/reports/AUDIT_UZU_FEISTEL_BRAID_R2_DEC05.md` (`BLINDED_PASS`, `P0: 0 | P1: 0`, `47/47` Pure-`Init` Lean `4.36.0` + `D1_no_diag` C11/Python).
2. `astra-braid-wave3/b1_chantless_feistel`: `$HOME/Projects/expedition/verification/reports/AUDIT_ASTRA_BRAID_W3_DEC05.md` (`BLINDED_PASS`, `P0: 0 | P1: 0`, `142/142` Pure-`Init` Lean `4.36.0` + $\rho^*$ crossover).

## 2. Independent Verification Inside `Moissanite-Labs/siliquant`

| Gate | Command / Scope | Observed Result |
|---|---|---|
| **Lean `4.36.0` Pure-`Init` (`189/189`)** | `verify_feistel_had163.py --check --run-lean` (isolated `/tmp` `lake build`, live `VerifyAxiomsBF16.lean` + `VerifyAxiomsChantless.lean`, `4/4` `leanchecker --fresh`, `0` `.lake/` left in repo) | **`PASS`**: `lake build` `RC=0` (`0` warnings); **`189/189` public theorems** (`47` `BF16BitPack` [`8 []`, `7 [propext]`, `32 [propext, Quot.sound]`] + `142` `ChantlessFeistelCert` [`42 []`, `35 [propext]`, `2 [Quot.sound]`, `63 [propext, Quot.sound]`], total `50 [] / 42 [propext] / 2 [Quot.sound] / 95 [propext, Quot.sound]`, `0` `Classical.choice`/`sorryAx`/`Lean.ofReduceBool`/`Lean.trustCompiler`/custom); **`4/4` `leanchecker --fresh RC=0`** |
| **C11 `-pedantic-errors` & `ASan+UBSan`** | `make -C studies/feistel-had163-rho-star test-cpu test-asan clean` (`-std=c11 -O2 -Wall -Wextra -Werror -pedantic-errors` and `-fsanitize=address,undefined -fno-sanitize-recover=all`, builds in `/tmp`, cleaned) | **`PASS` (`RC=0`, `0 B` stderr, `0` ELF left behind)**: `biased_weights_exact_max = 109`, `bf16_or_4300_exact_domain_count = 129`, `bf16_or_4300_first_break = 129`, `bf16_colsum_dot_max_abs_err = 0.000000000000`, `3/3` negative controls caught; `-O2` ratio `0.990181 <= 1.15` (`1.7244` vs `1.7415 ns/w`, unrotated per-row `13.9946 ns/w`); `ASan+UBSan` ratio `0.778596` (`stderr = 0 B`) |
| **`3x -I` `verify_feistel_had163.py` (Full + `--check`)** | `-I -B`, `-I -O -B`, `-I -B -W error` on full simulation and `--check` | **`6/6 RC=0`, `0 B` stderr**: full run `canonical_sha256 = 0bb814be84fe1029d8ab92bf5abe0485c380dfc331b51c5b300257c7ee8265e4` (`VmHWM = 36.86 / 36.93 / 37.22 MiB`); `--check` `1,714 B` bit-identical (`50e5f2556fde4b7cf268cc6c8055bd4506580db5accac7d5bb6eb2dca1388542`), `18,464 B` report parity (`REPORT_D1_NO_DIAG.md`) |
| **`3x -I` `verify_b1_crossover.py`** | `-I -B`, `-I -O -B`, `-I -B -W error` (reads `/proc/self/status` `VmHWM` first with `ru_maxrss` fallback) | **`3/3 RC=0`, `0 B` stderr**: bit-identical `965 B` stdout (`sha256: 2f145f5eca5ae6431c63fb0259c8a3a58e40953e68a448910c9385cf64efcb77`), bit-identical `400,298 B` `b1_results.json` (`sha256: fb31d07817b8650b6bd5a8521d36057c4352afcfbb958a2fddb167e986031f3a`), `VmHWM = 34,044 KiB` |
| **Research Hub & GitHub Actions + CodeQL** | `site/build_hub.py --check`, `site/test_build_hub.py` (`12/12`), and live PR #141 CI (`ubuntu-latest`) | **`PASS` (`7/7` CI `SUCCESS`, `mergeStateStatus = CLEAN`)**: `Verify Feistel-Had.16.3 D1_no_diag and rho* Crossover Study`, `site hub check`, `Verify BF16 TBE & bf16x Codec Study`, and all `4` `CodeQL` checks (`actions`, `c-cpp`, `python`, PR gate) `SUCCESS` |
| **`aletheia audit-check` & `apros` (`SOP-24`)** | `--lean-audit --allow-project-import BF16BitPack --allow-project-import ChantlessFeistelCert --safety-scan --include-host-hygiene` on study dir + workflow + receipt | **`PASS`**: `0` internal IDs (`Track S*`, `EXP-*`, `KG-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `#6xxx`), `0` host paths, `0` vendor/model/CLI names, `0` banned hub terms, `0` `.lake/`, `PYCACHE=0`, `ELF=0`, `WEIGHTS=0`, `CRLF=0`; clean-room attribution (`trymirai/uzu` MIT & `DeusExperiments/chantless` Apache-2.0) |

## 3. Clean-Up Note

- `$HOME/Projects/siliquant` clean on `feat/feistel-had163-rho-star @ f6515d78d21c745ffbd9ad9da96535afaeab034d` (`0` `.lake/`, `PYCACHE=0`, `ELF=0`, `0` uncommitted changes).
- Receipt audited via `aletheia audit-check --safety-scan --include-host-hygiene`.
