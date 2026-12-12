# Wave 3 PR Publisher Receipt — 11 December 2026

## Published Pull Requests (`apros`-vetted, 0 new repos, 0 pushes to `main`)
1. **`Foundation-0/gravity` PR #34**: https://github.com/Foundation-0/gravity/pull/34
   - Head: `fix/exact-rational-shell-envelope` @ `474fd4947bdd27f7da3d9efcc7600abaacc82aa6` -> Base: `astra63/rising-baryon-null` (`0e4a574fad216780d594db81d335c71e6a6ecffc`, PR #33)
   - Diff hygiene grep (`added lines` internal IDs/host paths/asserts): `0` hits; `bare_assert_count`: `0`
   - `aletheia audit-check`: `PASS` on `research/astra63-shell-null`, `c/`, and all 11 changed text files (`--safety-scan --include-host-hygiene`)
   - Replay: `python3 -I -B verify.py` (`PASS all checks`), `decide.py UGC00731` regression (`reject_halo=false`, `reject_wave=false`), C11 + `certify.py --c` (`69/69` mutations refused, `24/24` gas shapes)
2. **`Foundation-0/ground0` PR #29**: https://github.com/Foundation-0/ground0/pull/29
   - Head: `feat/theorem-accrual-barba-relativistic-weightspace` @ `aae93c148085af9249ae36ae133162d4759b291e` -> Base: `main` (`fe1284d81a2f5334886acc2bec7a90ee9e97b3fb`)
   - Accrued: `packages/relativistic-verge-causalgram-lean` (`181 []`), `packages/gauge-quotient-weightspace-lean` (`55 pub + 35 priv []`), and 4 `theorems/` dossiers (`barba-completion-dyadic-extremal` `401 []` source `N1` candidate + `389/389` mutants; `relativistic-verge-invariants` `121/121` exact-Q; `gauge-quotient-pte-obstruction` `(1,5,8,12)` vs `(2,3,10,11)`; `tropical-farkas-and-gl-merge` `27` Farkas bundles + `2,012` GL/ReLU equalities)
   - Hygiene grep (`packages/` new, `theorems/`, added lines in `README.md`/`packages/README.md`/workflow): `0` hits; `bare_assert_count`: `0` across all `8` Python files
   - `aletheia audit-check`: `PASS` on `[REDACTED_SECRET:unix_home_path]/Projects/ground0-accrual-w1` (`399` files) and `--safety-scan --include-host-hygiene` on `theorems/` & both new `packages/`
   - Verifiers: `verify_ground0.py` (`10111` checks, `0` findings, 3-mode identical `PASS`), `verify_lean_packages.py` (`34` pkgs, `7548` pub + `65` priv, 3-mode identical `PASS`), `sha256sum -c SHA256SUMS` (`398` files OK), all Python oracles `PASS` (0 Lean rebuilds)
