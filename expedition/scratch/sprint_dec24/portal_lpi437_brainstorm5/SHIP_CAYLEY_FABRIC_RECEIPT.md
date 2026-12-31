# Ship Receipt — Cayley-432 Fabric (Deliverable 1 verify + Deliverable 2 ship + 5 comments + cleanup)

Timestamp (UTC): 2026-12-31T07:22:12Z
Runner account: ahrazzle

## Deliverable 1 — siliconcordat/loom PR #16 (pre-existing; verified, not redone)

- PR: https://github.com/siliconcordat/loom/pull/16
- Branch: `study/cayley-fabric-eval` ; commit: `5521f45b7e4cd7c5c997b3a1b54590b1c30c41e2` ; base `main`
- State: OPEN, MERGEABLE
- CI: `gh pr checks 16` => "no checks reported on the 'study/cayley-fabric-eval' branch" (repo has no CI workflows)
- PR body apros gate (`verify_apros_gate.py --dupes --strict`): staged 0 failures / 0 warnings; live-fetched 0 / 0
- Fresh shallow clone (`--depth 1 -b study/cayley-fabric-eval`, HEAD `5521f45`):
  - `sha256sum -c SHA256SUMS.txt` => 12/12 OK
  - `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C python3 -I -B cayley_fabric/run_r4.py --check` => `run_r4 --check: OK` (exit 0)
  - `__pycache__` count: 0 ; leak grep: 0

## Deliverable 2 — Foundation-0/math0 PR #529 (new this pass)

- PR: https://github.com/Foundation-0/math0/pull/529
- Branch: `study/cayley-432-congestion-certs` ; commit: `ac2d00057686c9e8af69dcbd9a1135455438b628` ; base `main` ; body starts `Refs #522.` and cross-links https://github.com/siliconcordat/loom/pull/16
- State: OPEN, MERGEABLE
- CI GREEN (`gh pr checks 529` exit 0):
  - `3x -I Python Parity (3.11)` pass (53s) ; `(3.12)` pass (56s) ; `(3.13)` pass (1m0s)
  - CodeQL `Analyze (actions)` pass (46s) ; `Analyze (python)` pass (5m6s) ; `CodeQL` pass
- New CI workflow added: `.github/workflows/cayley-432-congestion-certs-ci.yml` (matrix python 3.11/3.12/3.13; sha256sum -c + `run_r4.py --check` + __pycache__ guard)
- PR body apros gate: staged 0/0 ; live-fetched 0/0
- README apros gate: staged 0/0 ; fresh-clone 0/0 (three A8 paragraph warnings fixed by re-splitting paragraphs; all figures, the loom PR #16 cross-link and the honest non-conversion statement preserved)
- Fresh shallow clone (`--depth 1 -b study/cayley-432-congestion-certs`, HEAD `ac2d0005`):
  - `sha256sum -c SHA256SUMS.txt` => 8/8 OK
  - `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C python3 -I -B run_r4.py --check` => `run_r4 --check: OK` (exit 0)
  - `__pycache__` count: 0 ; leak grep: 0 ; bare `assert` count: 0
- `run_r4.py --check` also OK (exit 0) on Python 3.11.18, 3.12.16, 3.13.18 and 3.14.8
- Cross-version byte parity confirmed: verifier stdout sha256 `81b1e00d7efa029343d423a79da7564eedeafe681b2a634e5b85676303edf84f` and mutator stdout sha256 `5abc5d7547398ef41ed3a7510b74140cad29c68591964ca149ac0ecc5f06e734` identical across 3.11.18 / 3.12.16 / 3.13.18 / 3.14.8
- R4_RECEIPT.json: `battery_sha256` `f50ed96fbbc078ed103a7821a418c9766cdd74163a28cfed781bba3cc0ea7fa4` ; `n_verify_checks` 62 ; `n_mutants` 21 ; `n_mutants_killed` 21 ; `lint_ok`/`probes_ok`/`verify_ok`/`mutate_ok` all true ; sealed on python 3.14.8
- Bundle contents (studies/cayley-432-congestion-certs/): topologies.py, math_certs.py, verify_cayley_432_certs.py, mutate_cayley_432_certs.py, run_r4.py, README.md, data/d_3_6.json, math_cert_results.json, R4_RECEIPT.json, SHA256SUMS.txt
- Headline exact result: equal-split peak arc load 1551/2 (Cayley-432) vs 2303/2 (Kautz-432) = exactly -16/49 (-32.65%); README and PR body state this does NOT convert to a matched-budget end-to-end/energy win under wire length and ID-local TP/CP p99 tail

## Coordinated issue comments (5) — all posted, live-fetched, gate 0/0, leak 0, footer line present

1. siliconcordat/loom#15  — https://github.com/siliconcordat/loom/issues/15#issuecomment-8247478184
2. Foundation-0/math0#522 — https://github.com/Foundation-0/math0/issues/522#issuecomment-8247478532
3. Moissanite-Labs/kernels#113 — https://github.com/Moissanite-Labs/kernels/issues/113#issuecomment-8247478876
4. Moissanite-Labs/train#8 — https://github.com/Moissanite-Labs/train/issues/8#issuecomment-8247479141
5. Foundation-0/math0#54 — https://github.com/Foundation-0/math0/issues/54#issuecomment-8247479505

- Duplicate check before posting: 0 matching ahrazzle comments on all five issues
- Each comment ends with the exact line: `Posted via an automated research workflow on behalf of ahrazzle.`
- Each live-fetched body re-checked with `verify_apros_gate.py --dupes --strict` => 0 failures / 0 warnings; leak grep => 0

## Gate summary

- apros `verify_apros_gate.py --dupes --strict`: 0 failures / 0 warnings on every staged AND live-fetched PR body, README, and issue comment (loom PR #16 body, math0 PR #529 body, math0 README, 5 issue comments)
- Leak check (home paths, LPI-/, SOP-, EXP-Q, AUDIT-, W18-, W19-, CS-<digit>, cayley-fabric-swarm, @lead): 0 on all shipped files and all live-fetched text
- Bare `assert` in shipped Python: 0 ; `__pycache__`: 0
- File permissions normalized to 0644 before commit (two files were 0600)

## Cleanup

- Staging directory `$HOME/.cache/pr_stage/cayley_fabric_ship/` deleted recursively (read-only `sources/interconnects/` dirs required `chmod -R u+w` first) and confirmed absent.

STAGING_CAYLEY_DELETED_OK
