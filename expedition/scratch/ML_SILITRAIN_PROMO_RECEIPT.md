# Promotion Receipt: `ml-silitrain-promoter` (`Moissanite-Labs/silitrain` PR #3 + Issue #1)

- **Date (UTC):** `2026-12-06`
- **Target Repo:** `Moissanite-Labs/silitrain` (`isPrivate = false`, default branch `main`, CodeQL default setup = `not-configured`)
- **Branch & Commit:** `feat/weight-space-surgery-certs @ fa02cb32797dfc97c02c4209c4274c5b3973dde9` (`MERGEABLE`, `mergeStateStatus = CLEAN`, `git merge-tree --write-tree origin/main HEAD` and `origin/feat/grand-convergence-bio-jerk-s5 HEAD` both clean)
- **PR URL:** https://github.com/Moissanite-Labs/silitrain/pull/3 (`8/8` CI & CodeQL checks `SUCCESS`)
- **Breakthrough Tracker Issue Update:** https://github.com/Moissanite-Labs/silitrain/issues/1#issuecomment-7452750908 (cross-referencing `Moissanite-Labs/pc-wsc`)
- **Promoted Directory & CI Workflow:** `$HOME/Projects/silitrain/studies/weight-space-surgery-certs/` (`31` files) + `$HOME/Projects/silitrain/.github/workflows/weight-space-surgery-certs.yml`

## 1. Source Blinded-PASS Provenance (Read-Only, Untouched)

1. **`W8` `PRCollapseWhiteningCert`:** `$HOME/Projects/expedition/verification/reports/AUDIT_R2_W789_DEC05.md` (`BLINDED_PASS`, `P0: 0 | P1: 0`, `264` Pure-`Init` Lean `4.36.0` theorems + exact-$\mathbb{Q}$ / `64`-D oracle).
2. **`B2` `OrthGateWhiteCert`:** `$HOME/Projects/expedition/verification/reports/AUDIT_ASTRA_BRAID_W3_DEC05.md` (`BLINDED_PASS`, `P0: 0 | P1: 0`, `148` Pure-`Init` Lean `4.36.0` theorems + exact-$\mathbb{Q}$ sparse gate + `W_white` transport).
3. **`WeightSpaceHolonomy`:** `$HOME/Projects/expedition/verification/reports/AUDIT_ASTRA_LEAN_SPRINT_DEC05.md` (`BLINDED_PASS`, `P0: 0 | P1: 0`, `167/167 []` Pure-`Init` Lean `4.36.0` theorems, `13/13` AST signature locks).
4. **`W2` `OrthNull-SVD` & `W3` `FULL_BRAID`:** `$HOME/Projects/expedition/verification/reports/AUDIT_ASTRA_W123_W4R2_DEC05.md` (`BLINDED_PASS`, `P0: 0 | P1: 0`, `W1` explicitly excluded).

## 2. Independent Verification Inside `Moissanite-Labs/silitrain`

| Gate | Command / Scope | Observed Result |
|---|---|---|
| **Lean `4.36.0` Pure-`Init` (`579/579`)** | `verify_lean_certs.py --run-lean --json` (isolated `/tmp` `lake build`, live `VerifyAxioms.lean`, `6/6` `leanchecker --fresh`, `0` `.lake/` in repo) | **`PASS` (`RC=0`, `0` warnings):** `PRCollapseWhiteningCert` `264/264` (`122 [] / 142 {propext, Quot.sound}`, sha `07775d13...`); `OrthGateWhiteCert` `148/148` (`12 [] / 136 {propext, Quot.sound}`, sha `348bd7ee...`); `WeightSpaceHolonomy` `167/167 []` (`13/13` AST locks, sha `e803cec3...`); total **`301 [] / 278 {propext, Quot.sound}`**, `0` disallowed axioms, **`6/6` `leanchecker --fresh RC=0`** |
| **`3x -I` Python Parity (`10` Runs × `3` Modes)** | `-I -B`, `-I -O -B`, `-I -B -W error` (`0 B` stderr, bit-exact stdout across all 3 modes) | **`30/30 RC=0`, `0 B` stderr:** `verify_lean_certs.py --json` (`abe6225ba3c0ec8d`), `verify_w8_pr_wwhite.py --check` (`b00a2a1d2c167060`, `w8_results.json` `bfdc03f3...`), `test_w8_pr_wwhite.py` (`14/14`, `742458d550cd4211`), `verify_b2_orthgate.py --check` (`fad09d23c1697143`, `b2_results.json` `15c572d5...`), `w2_lora_surgery.py --check` & `--check-ci` (`76c9817ecf70da4d`), `test_w2_lora_surgery.py` (`16/16`, `43c32cf3dcb76813`), `w3_micro_braid.py --check` & `--check-ci` (`c08a1a6830383054`), `test_w3_micro_braid.py` (`11/11`, `c23af458eedc4cae`) |
| **Existing `silitrain` CPU Suite & GitHub CI** | `make -C $HOME/Projects/silitrain test-3mode` + live PR #3 CI (`ubuntu-latest`) | **`PASS` (`8/8` GitHub Actions & CodeQL `SUCCESS`):** `make test-3mode` `7/7` (`863a4817...`, `R4_3X_ISOLATED_PARITY_PASS=1`), `CI` (`3.11`/`3.12`/`3.13`, `17s`/`12s`/`21s`), `Verify Weight-Space Surgery & Whitening Certificates` (`Lean 4.36.0` `7m20s` + `W2/W3` `1m39s`), and `CodeQL` (`actions`, `python`, gate) `SUCCESS` |
| **`aletheia audit-check` & `apros` (`SOP-24`)** | `--safety-scan --include-host-hygiene` on `studies/weight-space-surgery-certs/`, `.github/workflows/weight-space-surgery-certs.yml`, and receipt | **`PASS`**: `0` leaks, `0` internal IDs (`Track S*`, `EXP-*`, `KG-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `#6xxx`/`#7xxx`), `0` vendor/model/CLI names, `0` bare `assert`s, `PYCACHE=0`, `0 .lake/`, `ELF=0`, `WEIGHTS=0`, `CRLF=0` |

## 3. Clean-Up Note

- `$HOME/Projects/silitrain` clean on `feat/weight-space-surgery-certs @ fa02cb32797dfc97c02c4209c4274c5b3973dde9` (`0 .lake/`, `PYCACHE=0`, `ELF=0`, `0` uncommitted changes).
- Receipt audited via `aletheia audit-check --safety-scan --include-host-hygiene`.
