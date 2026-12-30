# MATH0 C09 PR Receipt — FMM Wave-2 Circuit Reductions

- **PR:** https://github.com/Foundation-0/math0/pull/490 (OPEN)
- **Repo:** Foundation-0/math0, base `main`, head `feat/fmm-wave2-circuit-reductions`
- **headRefOid (live):** `6b6f3071f7e8df618c9df8d0e3a31b7b333766ca` — matches local commit `6b6f3071`
- **Title:** Add exact matrix multiplication witnesses: 300 additions for 2x6x8, 616 nonzeros for 4x4x4 at rank 48
- **Committed files (7):** `studies/fmm-wave2-circuit-reductions/{README.md, SHA256SUMS, Wave2.lean, gates.txt, lakefile.toml, lean-toolchain, verify.py}`
- **PR drafts:** `pr_title.txt`, `pr_body.md` moved out of the clone to this workdir before commit; NOT committed.

## Verification evidence (re-run on staged bytes, 2026-12-29)

1. **Artifact scan:** zero `.lake/`, `lake-manifest.json`, `*.olean`, `__pycache__`, `*.log` in the study dir before commit.
2. **Python verifier 3x** (`[REDACTED_SECRET:unix_home_path]/.cache/optifab_venv/bin/python3`, numpy 2.5.5; `PYTHONDONTWRITEBYTECODE=1`, `OPENBLAS_NUM_THREADS=1`, `OMP_NUM_THREADS=1`):
   - `-I -B` RC=0, `-I -O -B` RC=0, `-I -B -W error` RC=0
   - All three outputs byte-identical (md5 `08e12d96c4c1c681ec2306201aaefdae`) and identical to the original workdir runs.
   - Zero bare `assert` statements in `verify.py` (all checks via `need()` raising `ValueError`).
   - Output: 4x4x4 rank 48 support 616 OK; gate mutations 300/300; 2x6x8 rank 75 OK; 2x5x5 rank 40 support 290 OK; 9x11x11 rank 702 support 30,029 OK (240/240 mutation hits each).
3. **Lean (under `flock [REDACTED_SECRET:unix_home_path]/.cache/aletheia-pools/lean.lock`):** `Wave2.lean` imports only `Init`; no `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`. `lake build` RC=0 (Lean 4.37.1), `lake env leanchecker --fresh Wave2` RC=0, `#print axioms certificate` reports "does not depend on any axioms". `.lake/` and `lake-manifest.json` removed before commit.
4. **SHA256SUMS:** fresh, covers all 6 payload files; `sha256sum -c SHA256SUMS` RC=0 (all OK).
5. **apros gate** (`verify_apros_gate.py --dupes --strict`): PASS 0 failures / 0 warnings on `README.md`, `pr_title.txt`, `pr_body.md`, and on the live PR body fetched via `gh pr view`.
6. **Live PR:** `gh pr view 490` confirms state OPEN, headRefOid `6b6f3071...`, body matches the approved draft (only a trailing newline added by the API).

## Cleanup

- Stage clone `$HOME/.cache/pr_stage/math0-c09` deleted after push + PR verification.
- PR title/body drafts retained in this workdir (`pr_title.txt`, `pr_body.md`).
