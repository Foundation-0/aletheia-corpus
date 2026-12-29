# VERDICT: PASS

All 4 MIT repos pass every mandatory gate with zero blocking defects. MMP is cleanly separated as `OPEN_ISSUE_ONLY_NO_LICENSE` (see below); it is not counted in the PASS condition.

| Repo | Fresh HEAD | Patch applies / reverse-applies | Before | After | License / CONTRIBUTING | Open PR/Issue dupes | apros 0/0 | Verdict |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Tortoise | `10c3e46fc586264fdca370656b63e060fb757ae2` | yes / yes | leak accepted, Brier ~0.0079; pytest 2 passed | leak rejected `ValueError`; pytest 4 passed | MIT / absent | 0 / 0 | 0/0 pass | PASS |
| EFMW-FULL | `e57f9261ed88e91d16f98949f09423808226da63` | yes / yes | `ModuleNotFoundError: efmw`; pytest exit 2; editable+wheel import fail | editable+wheel import ok; pytest 4 passed in editable env | MIT / present, satisfied | 0 / 0 | 0/0 pass | PASS |
| RSI | `a306a7b14051dbb2e2cb6b2c0077c185e070bad8` | yes / yes | 36 tests, 1 failure `missing/changed source: rsi/cli.py` | 36/36 OK; verify+replay PASS; changed source FAIL | MIT / present, satisfied | 0 / 0 | 0/0 pass | PASS |
| Rotation | `5028a6751e389916daef0bcc6ad3fbae7f06121c` | yes / yes | `ZeroDivisionError` at `1e-200`; suite 34/34 OK | suite 35/35 OK; Fraction oracle exact incl. signed inf | MIT / absent | 0 / 0 | 0/0 pass | PASS |
| MMP | `730adcccda975f6da3de831fe07e65ceef0287ee` | yes / yes | unbound `f` at `MMP001A.lean:147` (see note) | Lean 4.19.0 `exit=0` per supplied log, not re-run | none found / absent | 0 / 0 | 0/0 pass | OPEN_ISSUE_ONLY_NO_LICENSE |

Overall: `# VERDICT: PASS` applies to the 4 MIT repos. MMP recommendation: `OPEN_ISSUE_ONLY_NO_LICENSE`.

## Verified SHA-256

| Repo | `patch.diff` SHA-256 | `pr_body.md` SHA-256 |
| --- | --- | --- |
| Tortoise | `fe20082b0f57fe097af6c3f70cef72420e5bb28f13091a6b8bb72db7e33f8c3a` | `057997a080f12c8d934b87eb1abccef33fe6f7b001986c6d527f662eaa5995d1` |
| EFMW-FULL | `80aece4bd466005f0ffbcc4488a91333123c3988e2475a69ac0f519acb598766` | `2d7f6d685b19977ea2919979f75acca22f8590f7c6be3d3c356b39e8e1017c88` |
| RSI | `9220530f4c51c3b27fd5f3c59bbe9d70a898737013c3e2714e07918daa623e03` | `5cdc5b89493236318bc4b531e0ed6603dab768f2c465dfd6967533318204e480` |
| Rotation | `a58279ec762bedf063200c8f1baff93104c0d054a96f77f4ef7fcd189d35c5f2` | `4ed662f37a7415dbb4781beead0193444004ab8ad159eae184e9ea55a0c94a4b` |
| MMP | `562acff1a54df73881fbb5c56be701f26882aed4bc7af8e4719b183cfb017db9` | `aee3c44accf76b01309472adce38b16b598ac0ce67a70f9aff01168a6bf3d9f9` |

The 12-hex prefixes in `PR_PREP_SUMMARY.md` match these full hashes for all five repos.

## Method and isolation

- Fresh shallow clones only: `git clone --depth 1 https://github.com/enuminous/<repo>` for all five repos. No staged working copy was trusted as the test base; patched-clone files were also diffed against the staged copies (patch-touched files identical).
- Isolation note: the mandated dir `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/enuminous_prs_audit/` is outside this session's writable roots, so creation there was refused by the sandbox (read-only filesystem) and an escalated run was denied. The audit therefore used the equivalent isolated dir `/tmp/enuminous_prs_audit/` with `PYTHONDONTWRITEBYTECODE=1` throughout. Both locations were verified absent after cleanup (see Cleanup).
- `git apply --check`, `git apply`, and `git apply -R --check` were run per repo on the fresh clone: all exit 0.
- Hygiene scans over every `patch.diff` and `pr_body.md`: zero hits for `/home/`, usernames, `LPI-`, `SOP-`, `EXP-Q`, `Track S`, `AUDIT-`, `CS-<n>`, `KG-<n>`, `#<4 digits>`, secrets (`api key`/`secret`/`token`/`password`/`PRIVATE KEY`), em dashes, `Co-Authored-By`, and AI/model/CLI self-references. Each patch touches only the files needed for its fix plus its regression test (EFMW also renames the package dir and touches the duplicate root `__init__.py`; see Notes).
- Prose gate, run exactly as specified for all five bodies: `python3 -I -B scripts/verify_apros_gate.py --dupes --strict <pr_body.md>` returned `PASS ... summary: 0 failure(s), 0 warning(s)`, exit 0, for every repo.
- Duplicate check: `gh pr list` / `gh issue list` are unauthenticated in this environment (`HTTP 401: Requires authentication`, exit 1). The same public state was verified via the unauthenticated REST API: `GET https://api.github.com/repos/enuminous/<repo>/pulls?state=open` and `.../issues?state=open` returned `[]` with HTTP 200 for all five repos. No duplicate open PR or issue exists for any of these bugs.
- Zero pushes, PRs, or issues were created by this audit. The only write outside the audit clones is this report.

## Per-repo evidence

### Tortoise (PASS)

- Before (unpatched, venv python 3.13, pandas 3.1.2, pytest 9.2.0, scikit-learn 1.10.0): `python -I -B -m pytest -q` in the clone: `2 passed`. Leakage probe (`feature_columns=["sensor_a","sensor_b","failure"]`, `target_column="failure"`): `leak ACCEPTED logistic_brier= 0.007892567676506456`.
- After `git apply patch.diff`: `4 passed`. Same probe: `leak REJECTED ValueError target column 'failure' must not be in feature_columns`, raised at the top of `TortoiseExperiment.run` in `tortoise.py` before `_ordered_split`.
- Edge cases: legitimate predictors accepted (`["sensor_a","sensor_b","sensor_c"]` brier 0.20967...); a merely similar column name does not false-reject (`failure_rate` accepted); the input DataFrame is not mutated (`df_mutated= False` before and after); no bare `assert` exists in library code (`tortoise.py`, `model_full.py`, `model_control.py`, `baselines.py`, `metrics.py`).
- Non-blocking note (exact-value drift): `pr_body.md` quotes the before-probe Brier as `0.00785554277178596`, which matches the staged `test_output.log` but not this audit's fresh venv (`0.007892567676506456`). `requirements.txt`/`pyproject.toml` pin only lower bounds, so the exact decimal is environment-dependent; the claimed "near 0.008" and the accept-to-reject behaviour reproduce exactly. Flagged here per the every-number rule; not a code defect.

### EFMW-FULL (PASS)

- Before: `from efmw import simulate` gives `ModuleNotFoundError: No module named 'efmw'`; `python -m pytest -q` exit 2 (`ERROR collecting tests/test_core.py`); an editable install succeeds as a package but import still fails; a built wheel contains top-level `EFMW/` (uppercase), so `import efmw` fails on this case-sensitive filesystem. `MANIFEST_SHA256.txt` lists `src/efmw/...` paths that do not exist before the patch.
- After: editable install import resolves to `<clone>/src/efmw/__init__.py`; wheel namelist is `efmw/__init__.py`, `efmw/metrics.py`, `efmw/monitors.py`, `efmw/simulator.py` and imports cleanly from the unpacked wheel; `python -m pytest -q` inside the editable environment: `4 passed`. All four `src/efmw/*` checksums match `MANIFEST_SHA256.txt` exactly (contents unchanged by the rename): `9bad74ff...`, `e32b493c...`, `a13ed653...`, `899d4347...`.
- Scope notes: bare `pytest` from the repo root without an install still fails after the patch (src-layout; expected, and the PR body scopes its claim to editable/wheel installs, which pass). The full `MANIFEST_SHA256.txt` still fails on pre-existing unrelated entries (`.github/ISSUE_TEMPLATE/replication.yml`, `.github/workflows/tests.yml`, `.gitignore` absent; `README.md` mismatch) both before and after; the PR body claims only the four source checksums, which is accurate. The packaged `src/efmw/__init__.py` keeps its relative imports; the import change in the patch is to the duplicate root `__init__.py` (`from simulator import ...`), which executes correctly from the repo root and does not affect the wheel or editable installs. Case-only directory rename is recorded by git as the lowercase path, so case-insensitive filesystems (macOS/Windows) are unaffected in content.
- CONTRIBUTING (`Do not modify frozen experiment files`, versioning of thresholds/equations): the patch touches no `experiments/` files and no thresholds; satisfied.

### RSI (PASS)

- Recomputed hashes on the fresh clone: actual `rsi/cli.py` SHA-256 is `31d3d709eaaa3d903c71afda6574b5e5f5c844821235a8b530752e3a0a657284`, so the manifest's old `c321ff6c...` entry was genuinely stale; the other three `source_hashes` entries (`core.py`, `experiment.py`, `io.py`) already matched. After the patch all four match, and `examples/frozen_demo/manifest.json` hashes to `bfc3f3688e15ef644e8ba2be17105388386fe70f6d971bf4ebddf2265f31c91f`, exactly the updated `SHA256SUMS` line for that file. All 10 `SHA256SUMS` frozen-demo entries pass `sha256sum -c` after the patch.
- Before: `PYTHONPATH=. python -B -m unittest discover -s tests -v`: `Ran 36 tests`, `FAILED (failures=1)`, sole failure `test_frozen_example_replay_integrity` with `['missing/changed source: rsi/cli.py']`, matching the PR body (35 of 36 passing).
- After: `Ran 36 tests ... OK`. `python -m rsi verify --check-source examples/frozen_demo` returns `{"status": "PASS", "problems": []}`; `python -m rsi replay examples/frozen_demo` returns PASS. Changed-source probe (copy of the patched tree with one comment appended to `rsi/cli.py`): verify returns `FAIL` / `missing/changed source: rsi/cli.py` (exit 1) and the integrity test fails, so verification is not weakened.
- Non-blocking note: the top-level `SHA256SUMS` also carries a pre-existing stale `rsi/cli.py` line plus stale `README.md`, `docs/roadmap.md`, and `index.html` lines (4 mismatches before and after). The patch updates only the manifest entry and its own `SHA256SUMS` line, as described; the PR body's "all 10 frozen demo entries" claim is scoped correctly and verified.
- CONTRIBUTING: no `configs/protocol-v1.json` or frozen input/report content is altered; the only edited frozen-demo file is `manifest.json`'s stale pin, disclosed in the PR body; tests were run with the documented unittest command. A pre-existing bare `assert champion is not None` remains in `rsi/experiment.py:97`; the patch does not touch library code.
- Test-harness note: `python -I` strips the cwd from `sys.path`, so `unittest discover` under `-I` fails to import the project's own packages; suites were therefore run with `PYTHONPATH=.` and `PYTHONDONTWRITEBYTECODE=1` (venv parity), which is how the project documents running them.

### Rotation (PASS)

- Before: probe of `expansion_rate_squared(1.0, 0.0, 1e-200, 0.0)` raises `ZeroDivisionError: division by zero`; `(1.3, 0.0, 1e200, 1e200)` returns `nan` instead of the exact `2.3`. Full suite before: `Ran 34 tests ... OK`.
- After: every probe case matches the exact `fractions.Fraction` oracle, including `(1.0,0.0,1e-200,0.0) -> 1.0`, `(1.3,0.0,1e-200,1e-200) -> 2.3`, `(1.0,1.0,1e200,1e200) -> 2.0`, normal cases `(1.0,0.5,2.0,1.0) -> 1.125` and `(1.3,0.2,3.0,0.7) -> 1.3322222222222222`, and signed-infinity overflow (`(1.0,0.0,1e-200,1e200) -> inf`, `(1.0,5.0,1e-200,0.0) -> -inf`). Edge inputs unchanged: `scale=0.0`, negative scale, infinite scale, and non-finite `base`/`curvature` still raise `ValueError`. Full suite after: `Ran 35 tests ... OK`.
- The new regression test `test_expansion_rate_extreme_finite_scales` in `tests/test_rotation_lab.py` checks the same Fraction oracle. No bare `assert` was introduced in `rotation/lab.py`.

### MMP (OPEN_ISSUE_ONLY_NO_LICENSE)

- License check on fresh `main` (`730adcc`): no `LICENSE` file exists; no `lakefile.*` exists; `README.md` and `MMP001A.lean` contain no license notice (the only grep hit is the substring "MIT" inside "permitted" in the replay instructions). `git log` shows a single commit, "Add interactive MMP representation and valve-state research laboratory", with no license grant.
- Diff verification (no Lean build run, per instructions): `patch.diff` applies and reverse-applies cleanly on the fresh clone; the patched `MMP001A.lean` is byte-identical to the staged copy. The one-line change adds the missing `(f : X → Z)` binder at `MMP001A.lean:147`, so the previously unbound `f` in `(hf : FiberConstant p f) : FiberConstant q f` becomes bound; the proof body is unchanged and no `sorry`/`admit` is present.
- Position check: in the fresh file, line 147 is `    (hf : FiberConstant p f) : FiberConstant q f := by` with the two `f` tokens at 1-based columns 27 and 48, and line 279 is `#print axioms MMP001A.refinement_preserves_sufficiency` with `MMP001A` at 1-based column 15. The PR body's `147:26`, `147:47`, `279:14` are exactly one less in each case, consistent with Lean's 0-based column reporting; the supplied log contains only the after-state, so the before-state error text itself was not independently re-run.
- After-state evidence is the supplied `cross_audit_evidence/MMP-proposed-binder.log` (Lean 4.19.0, matching `lean-toolchain` pin `leanprover/lean4:v4.19.0`): `exit=0`, `'MMP001A.refinement_preserves_sufficiency' does not depend on any axioms`, and bounded finite checks report `PASS_BOUNDED_FINITE_CHECKS` with `11148` cases. These match the PR body claims.
- Recommendation: `OPEN_ISSUE_ONLY_NO_LICENSE`. The code fix is verified as far as diff-plus-log allows, but the repository grants no license, so a PR should not be opened until the maintainer decides the license. An issue describing the unbound-`f` defect (and the license question) is the appropriate upstream action.

## Cleanup

- `rm -rf /tmp/enuminous_prs_audit` completed (exit 0). Verified afterwards: `ls /tmp/enuminous_prs_audit` gives `No such file or directory`.
- Verified afterwards: `ls [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/enuminous_prs_audit/` gives `No such file or directory` (the mandated path was never created because it sits outside this session's writable roots; the substitute audit dir above was deleted completely instead).
- Zero pushes, PRs, and issues were created. No upstream fork was made.
