# MATH0 C11 PR Receipt — Sidon-Ramsey SR(13) >= 180 & Extremal Witnesses

## Live PR

- URL: https://github.com/Foundation-0/math0/pull/486
- State: OPEN, base `main`, head `feat/sidon-ramsey-sr13-extremal-witnesses`
- headRefOid: `288e5e36645749639853b538d574861d224b5fd9` (verified live via `gh pr view`)
- Commit: `288e5e36` "Add Sidon-Ramsey SR(13) >= 180 study with 13 tighter ex(n, C4) bounds"
- Live PR body fetched back via `gh pr view --json body`: identical to the staged body (one trailing newline normalized by GitHub); automated-posting disclosure line present exactly once.

## Files changed (12, all under `studies/sidon-ramsey-sr13-extremal-witnesses/`)

- `README.md`, `SOURCES.md`, `verification.txt`, `SHA256SUMS`, `replay.sh`
- `verify_sr13_c4.py`, `witness_sr13_179.txt`, `witness_dual_certificates.txt`
- `lean/SidonRamseySR13.lean`, `lean/Audit.lean`, `lean/lakefile.toml`, `lean/lean-toolchain`

Note: the previous run's stage was missing `SHA256SUMS` (required by `replay.sh`) and `verification.txt` (linked from `README.md`); both were generated during this verification pass so the study replays cleanly from a fresh extraction.

## Lean 4.37.1 receipt

- `lean/lean-toolchain` = `leanprover/lean4:v4.37.1`; `lakefile.toml` default target `SidonRamseySR13`.
- Ran once under `host_resource_guard.py --exec --pool lean --min-mem-gib 10 --timeout-seconds 900` (retry loop needed: host was saturated by competing parallel sessions' Lean jobs; guard correctly serialized):
  - `lake build`: completed successfully (5 jobs).
  - `lake env leanchecker --fresh SidonRamseySR13`: exit 0.
  - `lake env lean Audit.lean`: `'SR13_lower' does not depend on any axioms`; `'sound' does not depend on any axioms`.
- Zero `sorry` / `admit` / `axiom` / `native_decide` / `unsafe` in sources (only hits are the `#print axioms` audit commands themselves).
- Full `replay.sh` also run end-to-end under the same guard: RC=0 (checksums OK, 3 Python modes byte-identical, build clean, axiom audit clean).
- `.lake/` and `lake-manifest.json` deleted from `lean/` before committing; committed tree contains sources only.

## 3-mode R4 receipt

- Modes: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`, all with `PYTHONDONTWRITEBYTECODE=1` and `CUDA_VISIBLE_DEVICES=""`.
- All three exit 0, empty stderr, byte-identical stdout.
- SHA-256 of each mode's stdout: `4fd6e84c7e86d836eda585e7553b55dc346168cca0ec13bee47d901fb81bb47f`.
- Zero bare `assert` statements in `verify_sr13_c4.py` (explicit `require` checks only).
- Recorded in the committed `verification.txt`.

## Zero-leak receipt

- Grep of all staged file contents and filenames for `C11`, `CLOUD_C11`, `Door *`, `META-*`, `LPI-*`, `/home/`, `/tmp/`, username, and model/vendor/CLI names: zero hits.

## apros gate receipt

`verify_apros_gate.py --dupes --strict`, all PASS with 0 failures / 0 warnings:

- `README.md`: 0/0
- `SOURCES.md`: 0/0
- `verification.txt`: 0/0
- PR body (staged file): 0/0
- PR body (live, re-fetched): 0/0

PR body ends with the automated-posting disclosure line as a last-line blockquote.

## Cleanup confirmation

- `$HOME/.cache/pr_stage/math0-c11` deleted after live verification.
- `$HOME/.cache/pr_stage/c11_PR_BODY.md` deleted after live verification.
- Working tree of the stage clone was clean except the study directory at commit time (`git status --porcelain` showed only `?? studies/sidon-ramsey-sr13-extremal-witnesses/` before `git add`).
