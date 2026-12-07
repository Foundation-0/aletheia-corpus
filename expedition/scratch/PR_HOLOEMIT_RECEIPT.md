# PR Promotion Receipt — `Moissanite-Labs/holoemit#3`

- **Repository:** `Moissanite-Labs/holoemit` (`isPrivate: false`, `defaultBranch: main`, `license: apache-2.0`, `code-scanning/default-setup: configured`)
- **PR URL:** https://github.com/Moissanite-Labs/holoemit/pull/3 (`state: OPEN`, `isDraft: false`, `mergeable: MERGEABLE`, NOT merged)
- **Branch & Commit SHA:** `feat/lean4-ptx-ir-lift` @ `dc0ec927e10105fed4f70d37b8ef3c1669c27535` (add-only: `27` new files, `+6995/-0`, `0` edits to existing repo files, `merge-tree` conflict-free vs `docs/github-pages-site` `#2`)
- **Breakthrough Tracker Signpost:** Issue `#1` (`https://github.com/Moissanite-Labs/holoemit/issues/1#issuecomment-7401953559`)
- **Staging Clone:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/stage_holoemit_pr` (clean `git status --short`, zero `.lake`/`__pycache__`; `$HOME/Projects/holoemit` untouched)

## Local Verification Gate Summary

1. **Baseline `HoloEmit` Regression (`make verify test lean`):**
   - `make verify`: PASS (`payload_sha256: a0aab74e7e5694a6ee1b8a4158eda49e3fe9284eb4c3e8e8afaeab02c05ce4c1`)
   - `make test`: PASS (`3x` isolated `-I -B -W error` / `-I -B` / `-I -O -B`, `5/5 OK`)
   - `make lean`: PASS (`lake build` 24 jobs, `leanchecker --fresh HoloEmit RC=0`, `AxiomAudit.lean` `24/24` theorems)
2. **IR-Lift Live Lean `4.36.0` + Offline `ptxas` (`oracle.py --live-lean --live-ptxas --check`):**
   - `lake build -R RC=0`, `-DwarningAsError=true RC=0`, `VerifyAxioms.lean` **`107/107`** (`12` `[]`, `15` `[propext]`, `80` `[propext, Quot.sound]`, `0` `Classical.choice`, `0` `sorryAx`, `0` `Lean.ofReduceBool`)
   - `lake env leanchecker --fresh HoloEmitLift RC=0`
   - `8/8` `holoemit-lift-dump` byte-exact parity against `studies/holoemit_ir_lift/emitted_ptx/*.ptx`
   - Offline CPU `ptxas` (`CUDA_VISIBLE_DEVICES=""`): `8/8` `sm_90`/`sm_120` modules assembled cleanly (`0 B` stack, `0 B` spill stores, `0 B` spill loads)
   - Disk parity exact (`CHECK_EXACT_MATCH`), `VERDICT.json` (`sha256:04aafc8f6546a0af2acc56f64177f11957b04999cd4b7da68091bfa42097665c`, `payload_sha256:4c3fdc23204d8948ab394cf97fba9ff1900f787788c3a1cb499012c6c574ef3c`), `REPORT.md` (`sha256:a5e5535f6c6305fb4867f2c40c357f4625de6995042c4329500e6a538323431f`), `SHA256SUMS` (`25/25 OK`, `sha256:bea1df06450f08a310f04a202964963d65b97b06bef6e8a2ad763a0543db66dc`)
3. **Isolated `3x -I` Python Parity (`-I -B`, `-I -O -B`, `-I -B -W error`):**
   - `test_holoemit_lift.py`: `6/6 OK` across all `3` modes (includes `N-1`/`N-2` lexer & `lakefile.toml` sub-table tests)
   - `oracle.py --test` (`16/16` negative controls): bit-identical (`sha256:67b4e7720da708d6af7a06af7f4fac88e2af83774a6bf05b733fbb6c1367abc3`)
   - `oracle.py` (static audit): bit-identical (`sha256:c1fa5be61246da50bde59df0ae42a1a78dbdd70a6b3e9a04fac53cc939ac84c0`)
4. **Hygiene & Zero-Leak Scrub (`aletheia audit-check` + `rg` + `git diff --cached --check`):**
   - Whole staged repo (`stage_holoemit_pr`, `45` files): `status=PASS`, `0` findings (`crlf=0`, `pycache=0`, `leak=0`, `safety=0`)
   - `studies/holoemit_ir_lift` (`--lean-audit --allow-project-import HoloEmitLift --scripts oracle.py test_holoemit_lift.py --safety-scan --include-host-hygiene`): `status=PASS`, `26` files, `r4=2/2`, `lean=8/8`, `0` findings
   - `PR_HOLOEMIT_BODY.md` & `ISSUE1_SIGNPOST.md`: `audit-check` `status=PASS`, `0` findings

## Live GitHub Actions CI (`10/10` PASS)

- `CodeQL` (`3s`) & `CodeQL/Analyze (actions)` (`39s`): PASS
- `IR-Lift Formal & PTX Verification`: `ir-lift-python-verify (3.11/3.12/3.13)` (`8s`/`11s`/`10s`) + `ir-lift-lean436-formal-kernel` (`1m22s`): PASS
- `HoloEmit Formal & Reference Verification`: `python-verify (3.11/3.12/3.13)` (`7s`/`8s`/`9s`) + `lean436-formal-kernel` (`1m47s`): PASS
